// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Cutsat.CommRing
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Cutsat.Types public import Lean.Meta.Tactic.Grind.Arith.CommRing.RingId import Lean.Meta.Tactic.Grind.Simp import Lean.Meta.Tactic.Grind.Arith.Cutsat.Util import Lean.Meta.Tactic.Grind.Arith.Cutsat.Var import Lean.Meta.Tactic.Grind.Arith.CommRing.Reify import Lean.Meta.Tactic.Grind.Arith.CommRing.DenoteExpr import Lean.Meta.Tactic.Grind.Arith.CommRing.SafePoly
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
extern lean_object* l_Lean_Nat_mkType;
lean_object* l_Lean_mkNatLit(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getIntExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_getIntModuleVirtualParent;
struct lean_results_1 l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_reify_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Grind_CommRing_Expr_toPolyM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_preprocessLight___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_toPoly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_instBEqPoly_beq(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Int_Internal_Linear_Poly_pp___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__0 = (const lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__0_value;
static const lean_string_object l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__1 = (const lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__1_value;
static const lean_ctor_object l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__2_value_aux_0),((lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__2 = (const lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__2_value;
static const lean_string_object l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__3 = (const lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__3_value;
static const lean_string_object l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__4 = (const lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__4_value;
static const lean_ctor_object l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__5_value_aux_0),((lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__5 = (const lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_isNonlinear___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isNonlinear___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_isNonlinear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isNonlinear___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_getGeneration___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_getGeneration___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_getGeneration(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_getGeneration___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "failed to find instance"};
static const lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3_spec__7___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 81, 239, 34, 203, 244, 36, 133)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Semiring"};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__4_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__4_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__6_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__5_value),LEAN_SCALAR_PTR_LITERAL(7, 205, 186, 60, 7, 38, 135, 75)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__6_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__7_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__8 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__8_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__9 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__7_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__9_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__10 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__10_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Ring"};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNeg"};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(100, 233, 103, 154, 53, 22, 86, 139)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__4_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__4;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__4_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 49, 23, 61, 125, 46, 165, 129)}};
static const lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__1;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "npow"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__4_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 91, 39, 101, 227, 157, 49, 255)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMul"};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 107, 107, 59, 202, 230, 169, 251)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toMul"};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__4_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__3_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__2_value),LEAN_SCALAR_PTR_LITERAL(232, 23, 103, 115, 5, 120, 143, 98)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denoteMon_go___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denoteMon_go___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__0;
static const lean_string_object l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__1 = (const lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__1_value;
static const lean_string_object l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lia"};
static const lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__2 = (const lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__2_value;
static const lean_string_object l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assert"};
static const lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__3 = (const lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__3_value;
static const lean_string_object l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "nonlinear"};
static const lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__4 = (const lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__4_value;
static const lean_ctor_object l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__5_value_aux_0),((lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(24, 23, 180, 58, 194, 72, 175, 153)}};
static const lean_ctor_object l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__5_value_aux_1),((lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(198, 137, 50, 202, 239, 114, 140, 141)}};
static const lean_ctor_object l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__5_value_aux_2),((lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(51, 45, 160, 130, 43, 179, 195, 57)}};
static const lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__5 = (const lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__5_value;
static const lean_string_object l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__6 = (const lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__6_value;
static const lean_ctor_object l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__7 = (const lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__7_value;
static lean_once_cell_t l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__8;
static const lean_string_object l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " ===> "};
static const lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__9 = (const lean_object*)&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__9_value;
static lean_once_cell_t l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__10;
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_normCommRing_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_isNonlinear___redArg(lean_object* v_p_11_, lean_object* v_a_12_, lean_object* v_a_13_){
_start:
{
if (lean_ptr_tag(v_p_11_) == 1)
{
lean_object* v_v_15_; lean_object* v_p_16_; lean_object* v___y_17_; uint8_t v___y_18_; 
v_v_15_ = lean_ctor_get(v_p_11_, 1);
v_p_16_ = lean_ctor_get(v_p_11_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_v_15_, v_a_12_, v_a_13_);
v___y_17_ = _res.v0;
v___y_18_ = _res.v1;
}
if (v___y_18_ == 0)
{
lean_object* v___y_19_; uint8_t v___y_20_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_v_15_, v_a_12_, v_a_13_);
v___y_19_ = _res.v0;
v___y_20_ = _res.v1;
}
if (v___y_20_ == 0)
{
lean_object* v___x_25_; uint8_t v___x_26_; 
v___x_25_ = ((lean_object*)(l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__2));
v___x_26_ = l_Lean_Expr_isAppOf(v___y_17_, v___x_25_);
lean_dec(v___y_17_);
if (v___x_26_ == 0)
{
lean_object* v___x_27_; uint8_t v___x_28_; 
v___x_27_ = ((lean_object*)(l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__5));
v___x_28_ = l_Lean_Expr_isAppOf(v___y_19_, v___x_27_);
lean_dec(v___y_19_);
if (v___x_28_ == 0)
{
v_p_11_ = v_p_16_;
goto _start;
}
else
{
goto v___jp_21_;
}
}
else
{
lean_dec(v___y_19_);
goto v___jp_21_;
}
v___jp_21_:
{
uint8_t v___x_22_; uint8_t v_tag_23_; lean_object* v___x_24_; 
v___x_22_ = 1;
v_tag_23_ = 0;
v___x_24_ = lean_box(v___x_22_);
struct lean_results_1 _res = {v___x_24_, v_tag_23_};
return _res;
}
}
else
{
uint8_t v_tag_31_; 
lean_dec(v___y_17_);
v_tag_31_ = 1;
struct lean_results_1 _res = {v___y_19_, v_tag_31_};
return _res;
}
}
else
{
uint8_t v_tag_32_; 
v_tag_32_ = 1;
struct lean_results_1 _res = {v___y_17_, v_tag_32_};
return _res;
}
}
else
{
uint8_t v___x_33_; uint8_t v_tag_34_; lean_object* v___x_35_; 
v___x_33_ = 0;
v_tag_34_ = 0;
v___x_35_ = lean_box(v___x_33_);
struct lean_results_1 _res = {v___x_35_, v_tag_34_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isNonlinear___redArg___boxed(lean_object* v_p_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
lean_object* v_res_40_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_isNonlinear___redArg(v_p_36_, v_a_37_, v_a_38_);
v_res_40_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_40_, 0, _res.v0);
}
lean_dec_ref(v_a_38_);
lean_dec(v_a_37_);
lean_dec_ref(v_p_36_);
return v_res_40_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_isNonlinear(lean_object* v_p_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
return l_Int_Internal_Linear_Poly_isNonlinear___redArg(v_p_41_, v_a_42_, v_a_50_);
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isNonlinear___boxed(lean_object* v_p_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_){
_start:
{
lean_object* v_res_67_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_isNonlinear(v_p_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_);
v_res_67_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_67_, 0, _res.v0);
}
lean_dec(v_a_65_);
lean_dec_ref(v_a_64_);
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
lean_dec(v_a_57_);
lean_dec(v_a_56_);
lean_dec_ref(v_p_55_);
return v_res_67_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go___redArg(lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_){
_start:
{
if (lean_ptr_tag(v_a_68_) == 0)
{
uint8_t v_tag_73_; 
v_tag_73_ = 0;
struct lean_results_1 _res = {v_a_69_, v_tag_73_};
return _res;
}
else
{
lean_object* v_v_74_; lean_object* v_p_75_; lean_object* v___y_76_; uint8_t v___y_77_; 
v_v_74_ = lean_ctor_get(v_a_68_, 1);
v_p_75_ = lean_ctor_get(v_a_68_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_v_74_, v_a_70_, v_a_71_);
v___y_76_ = _res.v0;
v___y_77_ = _res.v1;
}
if (v___y_77_ == 0)
{
lean_object* v___y_78_; uint8_t v___y_79_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v___y_76_, v_a_70_);
v___y_78_ = _res.v0;
v___y_79_ = _res.v1;
}
lean_dec(v___y_76_);
if (v___y_79_ == 0)
{
uint8_t v___x_80_; 
v___x_80_ = lean_nat_dec_le(v___y_78_, v_a_69_);
if (v___x_80_ == 0)
{
lean_dec(v_a_69_);
v_a_68_ = v_p_75_;
v_a_69_ = v___y_78_;
goto _start;
}
else
{
lean_dec(v___y_78_);
v_a_68_ = v_p_75_;
goto _start;
}
}
else
{
lean_dec(v_a_69_);
struct lean_results_1 _res = {v___y_78_, v___y_79_};
return _res;
}
}
else
{
uint8_t v_tag_85_; 
lean_dec(v_a_69_);
v_tag_85_ = 1;
struct lean_results_1 _res = {v___y_76_, v_tag_85_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go___redArg___boxed(lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
lean_object* v_res_91_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go___redArg(v_a_86_, v_a_87_, v_a_88_, v_a_89_);
v_res_91_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_91_, 0, _res.v0);
}
lean_dec_ref(v_a_89_);
lean_dec(v_a_88_);
lean_dec_ref(v_a_86_);
return v_res_91_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go(lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go___redArg(v_a_92_, v_a_93_, v_a_94_, v_a_102_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go___boxed(lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
lean_object* v_res_120_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go(v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
lean_dec(v_a_116_);
lean_dec_ref(v_a_115_);
lean_dec(v_a_114_);
lean_dec_ref(v_a_113_);
lean_dec(v_a_112_);
lean_dec_ref(v_a_111_);
lean_dec(v_a_110_);
lean_dec(v_a_109_);
lean_dec_ref(v_a_107_);
return v_res_120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_getGeneration___redArg(lean_object* v_p_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
lean_object* v___x_125_; 
v___x_125_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing_0__Int_Internal_Linear_Poly_getGeneration_go___redArg(v_p_121_, v___x_125_, v_a_122_, v_a_123_);
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_getGeneration___redArg___boxed(lean_object* v_p_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_){
_start:
{
lean_object* v_res_132_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_getGeneration___redArg(v_p_128_, v_a_129_, v_a_130_);
v_res_132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_132_, 0, _res.v0);
}
lean_dec_ref(v_a_130_);
lean_dec(v_a_129_);
lean_dec_ref(v_p_128_);
return v_res_132_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_getGeneration(lean_object* v_p_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_){
_start:
{
return l_Int_Internal_Linear_Poly_getGeneration___redArg(v_p_133_, v_a_134_, v_a_142_);
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_getGeneration___boxed(lean_object* v_p_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_){
_start:
{
lean_object* v_res_159_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_getGeneration(v_p_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_);
v_res_159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_159_, 0, _res.v0);
}
lean_dec(v_a_157_);
lean_dec_ref(v_a_156_);
lean_dec(v_a_155_);
lean_dec_ref(v_a_154_);
lean_dec(v_a_153_);
lean_dec_ref(v_a_152_);
lean_dec(v_a_151_);
lean_dec_ref(v_a_150_);
lean_dec(v_a_149_);
lean_dec(v_a_148_);
lean_dec_ref(v_p_147_);
return v_res_159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f___redArg(lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_){
_start:
{
lean_object* v___y_167_; uint8_t v___y_168_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getIntExpr___redArg(v_a_160_);
v___y_167_ = _res.v0;
v___y_168_ = _res.v1;
}
if (v___y_168_ == 0)
{
return l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v___y_167_, v_a_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_);
}
else
{
uint8_t v_tag_171_; 
v_tag_171_ = 1;
struct lean_results_1 _res = {v___y_167_, v_tag_171_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f___redArg___boxed(lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f___redArg(v_a_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
lean_dec(v_a_175_);
lean_dec_ref(v_a_174_);
lean_dec(v_a_173_);
lean_dec_ref(v_a_172_);
return v_res_179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f(lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f___redArg(v_a_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f___boxed(lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_){
_start:
{
lean_object* v_res_204_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f(v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_);
v_res_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_204_, 0, _res.v0);
}
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
lean_dec(v_a_194_);
lean_dec(v_a_193_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___lam__0(uint8_t v_a_205_, lean_object* v_s_206_){
_start:
{
lean_object* v_vars_207_; lean_object* v_varMap_208_; lean_object* v_varsHistory_209_; lean_object* v_natToIntMap_210_; lean_object* v_natDef_211_; lean_object* v_dvds_212_; lean_object* v_lowers_213_; lean_object* v_uppers_214_; lean_object* v_diseqs_215_; lean_object* v_elimEqs_216_; lean_object* v_active_217_; lean_object* v_elimStack_218_; lean_object* v_occurs_219_; lean_object* v_assignment_220_; lean_object* v_nextCnstrId_221_; uint8_t v_caseSplits_222_; lean_object* v_steps_223_; lean_object* v_penalties_224_; lean_object* v_numReorderRequests_225_; lean_object* v_conflict_x3f_226_; lean_object* v_diseqSplits_227_; lean_object* v_divMod_228_; lean_object* v_nonlinearOccs_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_236_; 
v_vars_207_ = lean_ctor_get(v_s_206_, 0);
v_varMap_208_ = lean_ctor_get(v_s_206_, 1);
v_varsHistory_209_ = lean_ctor_get(v_s_206_, 2);
v_natToIntMap_210_ = lean_ctor_get(v_s_206_, 3);
v_natDef_211_ = lean_ctor_get(v_s_206_, 4);
v_dvds_212_ = lean_ctor_get(v_s_206_, 5);
v_lowers_213_ = lean_ctor_get(v_s_206_, 6);
v_uppers_214_ = lean_ctor_get(v_s_206_, 7);
v_diseqs_215_ = lean_ctor_get(v_s_206_, 8);
v_elimEqs_216_ = lean_ctor_get(v_s_206_, 9);
v_active_217_ = lean_ctor_get(v_s_206_, 10);
v_elimStack_218_ = lean_ctor_get(v_s_206_, 11);
v_occurs_219_ = lean_ctor_get(v_s_206_, 12);
v_assignment_220_ = lean_ctor_get(v_s_206_, 13);
v_nextCnstrId_221_ = lean_ctor_get(v_s_206_, 14);
v_caseSplits_222_ = lean_ctor_get_uint8(v_s_206_, sizeof(void*)*22);
v_steps_223_ = lean_ctor_get(v_s_206_, 15);
v_penalties_224_ = lean_ctor_get(v_s_206_, 16);
v_numReorderRequests_225_ = lean_ctor_get(v_s_206_, 17);
v_conflict_x3f_226_ = lean_ctor_get(v_s_206_, 18);
v_diseqSplits_227_ = lean_ctor_get(v_s_206_, 19);
v_divMod_228_ = lean_ctor_get(v_s_206_, 20);
v_nonlinearOccs_229_ = lean_ctor_get(v_s_206_, 21);
v_isSharedCheck_236_ = !lean_is_exclusive(v_s_206_);
if (v_isSharedCheck_236_ == 0)
{
v___x_231_ = v_s_206_;
v_isShared_232_ = v_isSharedCheck_236_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_nonlinearOccs_229_);
lean_inc(v_divMod_228_);
lean_inc(v_diseqSplits_227_);
lean_inc(v_conflict_x3f_226_);
lean_inc(v_numReorderRequests_225_);
lean_inc(v_penalties_224_);
lean_inc(v_steps_223_);
lean_inc(v_nextCnstrId_221_);
lean_inc(v_assignment_220_);
lean_inc(v_occurs_219_);
lean_inc(v_elimStack_218_);
lean_inc(v_active_217_);
lean_inc(v_elimEqs_216_);
lean_inc(v_diseqs_215_);
lean_inc(v_uppers_214_);
lean_inc(v_lowers_213_);
lean_inc(v_dvds_212_);
lean_inc(v_natDef_211_);
lean_inc(v_natToIntMap_210_);
lean_inc(v_varsHistory_209_);
lean_inc(v_varMap_208_);
lean_inc(v_vars_207_);
lean_dec(v_s_206_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_236_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v___x_234_; 
if (v_isShared_232_ == 0)
{
v___x_234_ = v___x_231_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v_vars_207_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v_varMap_208_);
lean_ctor_set(v_reuseFailAlloc_235_, 2, v_varsHistory_209_);
lean_ctor_set(v_reuseFailAlloc_235_, 3, v_natToIntMap_210_);
lean_ctor_set(v_reuseFailAlloc_235_, 4, v_natDef_211_);
lean_ctor_set(v_reuseFailAlloc_235_, 5, v_dvds_212_);
lean_ctor_set(v_reuseFailAlloc_235_, 6, v_lowers_213_);
lean_ctor_set(v_reuseFailAlloc_235_, 7, v_uppers_214_);
lean_ctor_set(v_reuseFailAlloc_235_, 8, v_diseqs_215_);
lean_ctor_set(v_reuseFailAlloc_235_, 9, v_elimEqs_216_);
lean_ctor_set(v_reuseFailAlloc_235_, 10, v_active_217_);
lean_ctor_set(v_reuseFailAlloc_235_, 11, v_elimStack_218_);
lean_ctor_set(v_reuseFailAlloc_235_, 12, v_occurs_219_);
lean_ctor_set(v_reuseFailAlloc_235_, 13, v_assignment_220_);
lean_ctor_set(v_reuseFailAlloc_235_, 14, v_nextCnstrId_221_);
lean_ctor_set(v_reuseFailAlloc_235_, 15, v_steps_223_);
lean_ctor_set(v_reuseFailAlloc_235_, 16, v_penalties_224_);
lean_ctor_set(v_reuseFailAlloc_235_, 17, v_numReorderRequests_225_);
lean_ctor_set(v_reuseFailAlloc_235_, 18, v_conflict_x3f_226_);
lean_ctor_set(v_reuseFailAlloc_235_, 19, v_diseqSplits_227_);
lean_ctor_set(v_reuseFailAlloc_235_, 20, v_divMod_228_);
lean_ctor_set(v_reuseFailAlloc_235_, 21, v_nonlinearOccs_229_);
lean_ctor_set_uint8(v_reuseFailAlloc_235_, sizeof(void*)*22, v_caseSplits_222_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
lean_ctor_set_uint8(v___x_234_, sizeof(void*)*22 + 1, v_a_205_);
return v___x_234_;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___lam__0___boxed(lean_object* v_a_237_, lean_object* v_s_238_){
_start:
{
uint8_t v_a_112949__boxed_239_; lean_object* v_res_240_; 
v_a_112949__boxed_239_ = lean_unbox(v_a_237_);
v_res_240_ = l_Int_Internal_Linear_Poly_normCommRing_x3f___lam__0(v_a_112949__boxed_239_, v_s_238_);
return v_res_240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1_spec__4(lean_object* v_msgData_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
lean_object* v___x_247_; lean_object* v_env_248_; uint8_t v___x_249_; lean_object* v_env_250_; lean_object* v___x_251_; lean_object* v_toCold_252_; lean_object* v_mctx_253_; lean_object* v_lctx_254_; lean_object* v_options_255_; lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v_tag_258_; 
v___x_247_ = lean_st_ref_get(v___y_245_);
v_env_248_ = lean_ctor_get(v___x_247_, 0);
lean_inc_ref(v_env_248_);
lean_dec(v___x_247_);
v___x_249_ = 0;
v_env_250_ = l_Lean_Environment_setRecordingDeps(v_env_248_, v___x_249_);
v___x_251_ = lean_st_ref_get(v___y_243_);
v_toCold_252_ = lean_ctor_get(v___y_244_, 0);
v_mctx_253_ = lean_ctor_get(v___x_251_, 0);
lean_inc_ref(v_mctx_253_);
lean_dec(v___x_251_);
v_lctx_254_ = lean_ctor_get(v___y_242_, 2);
v_options_255_ = lean_ctor_get(v_toCold_252_, 2);
lean_inc_ref(v_options_255_);
lean_inc_ref(v_lctx_254_);
v___x_256_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_256_, 0, v_env_250_);
lean_ctor_set(v___x_256_, 1, v_mctx_253_);
lean_ctor_set(v___x_256_, 2, v_lctx_254_);
lean_ctor_set(v___x_256_, 3, v_options_255_);
v___x_257_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_257_, 0, v___x_256_);
lean_ctor_set(v___x_257_, 1, v_msgData_241_);
v_tag_258_ = 0;
struct lean_results_1 _res = {v___x_257_, v_tag_258_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1_spec__4___boxed(lean_object* v_msgData_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
lean_object* v_res_265_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1_spec__4(v_msgData_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_);
v_res_265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_265_, 0, _res.v0);
}
lean_dec(v___y_263_);
lean_dec_ref(v___y_262_);
lean_dec(v___y_261_);
lean_dec_ref(v___y_260_);
return v_res_265_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11___redArg(lean_object* v_msg_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_){
_start:
{
lean_object* v_ref_272_; lean_object* v___y_273_; uint8_t v___y_274_; lean_object* v___x_275_; uint8_t v_tag_276_; 
v_ref_272_ = lean_ctor_get(v___y_269_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1_spec__4(v_msg_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_);
v___y_273_ = _res.v0;
v___y_274_ = _res.v1;
}
lean_inc(v_ref_272_);
v___x_275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_275_, 0, v_ref_272_);
lean_ctor_set(v___x_275_, 1, v___y_273_);
v_tag_276_ = 1;
struct lean_results_1 _res = {v___x_275_, v_tag_276_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11___redArg___boxed(lean_object* v_msg_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_){
_start:
{
lean_object* v_res_283_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11___redArg(v_msg_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
v_res_283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_283_, 0, _res.v0);
}
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
lean_dec(v___y_279_);
lean_dec_ref(v___y_278_);
return v_res_283_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___closed__1(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___closed__0));
v___x_286_ = l_Lean_stringToMessageData(v___x_285_);
return v___x_286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7(lean_object* v_type_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_){
_start:
{
lean_object* v___y_300_; uint8_t v___y_301_; 
lean_inc_ref(v_type_287_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_type_287_, v___y_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
if (lean_obj_tag(v___y_300_) == 1)
{
lean_object* v_val_302_; uint8_t v_tag_303_; 
lean_dec_ref(v_type_287_);
v_val_302_ = lean_ctor_get(v___y_300_, 0);
lean_inc(v_val_302_);
lean_dec_ref_known(v___y_300_, 1);
v_tag_303_ = 0;
struct lean_results_1 _res = {v_val_302_, v_tag_303_};
return _res;
}
else
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
lean_dec(v___y_300_);
v___x_304_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___closed__1, &l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___closed__1_once, _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___closed__1);
v___x_305_ = l_Lean_indentExpr(v_type_287_);
v___x_306_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_304_);
lean_ctor_set(v___x_306_, 1, v___x_305_);
return l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11___redArg(v___x_306_, v___y_295_, v___y_296_, v___y_297_, v___y_298_);
}
}
else
{
uint8_t v_tag_309_; 
lean_dec_ref(v_type_287_);
v_tag_309_ = 1;
struct lean_results_1 _res = {v___y_300_, v_tag_309_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7___boxed(lean_object* v_type_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
lean_object* v_res_323_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7(v_type_310_, v___y_311_, v___y_312_, v___y_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_);
v_res_323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_323_, 0, _res.v0);
}
lean_dec(v___y_321_);
lean_dec_ref(v___y_320_);
lean_dec(v___y_319_);
lean_dec_ref(v___y_318_);
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
lean_dec(v___y_315_);
lean_dec_ref(v___y_314_);
lean_dec(v___y_313_);
lean_dec(v___y_312_);
lean_dec_ref(v___y_311_);
return v_res_323_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3_spec__7(lean_object* v_type_324_, lean_object* v_u_325_, lean_object* v_instDeclName_326_, lean_object* v_declName_327_, lean_object* v_expectedInst_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___y_347_; uint8_t v___y_348_; 
v___x_341_ = lean_box(0);
lean_inc_n(v_u_325_, 2);
v___x_342_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_342_, 0, v_u_325_);
lean_ctor_set(v___x_342_, 1, v___x_341_);
v___x_343_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_343_, 0, v_u_325_);
lean_ctor_set(v___x_343_, 1, v___x_342_);
v___x_344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_344_, 0, v_u_325_);
lean_ctor_set(v___x_344_, 1, v___x_343_);
lean_inc_ref(v___x_344_);
v___x_345_ = l_Lean_mkConst(v_instDeclName_326_, v___x_344_);
lean_inc_ref_n(v_type_324_, 3);
v___x_346_ = l_Lean_mkApp3(v___x_345_, v_type_324_, v_type_324_, v_type_324_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7(v___x_346_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
v___y_347_ = _res.v0;
v___y_348_ = _res.v1;
}
if (v___y_348_ == 0)
{
lean_object* v___y_349_; uint8_t v___y_350_; 
lean_inc(v___y_347_);
lean_inc(v_declName_327_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_327_, v___y_347_, v_expectedInst_328_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
v___y_349_ = _res.v0;
v___y_350_ = _res.v1;
}
if (v___y_350_ == 0)
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___y_353_; uint8_t v___y_354_; 
lean_dec(v___y_349_);
v___x_351_ = l_Lean_mkConst(v_declName_327_, v___x_344_);
lean_inc_ref_n(v_type_324_, 2);
v___x_352_ = l_Lean_mkApp4(v___x_351_, v_type_324_, v_type_324_, v_type_324_, v___y_347_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_352_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
v___y_353_ = _res.v0;
v___y_354_ = _res.v1;
}
if (v___y_354_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_353_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
}
else
{
struct lean_results_1 _res = {v___y_353_, v___y_354_};
return _res;
}
}
else
{
uint8_t v_tag_357_; 
lean_dec(v___y_347_);
lean_dec_ref_known(v___x_344_, 2);
lean_dec(v_declName_327_);
lean_dec_ref(v_type_324_);
v_tag_357_ = 1;
struct lean_results_1 _res = {v___y_349_, v_tag_357_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_344_, 2);
lean_dec_ref(v_expectedInst_328_);
lean_dec(v_declName_327_);
lean_dec_ref(v_type_324_);
struct lean_results_1 _res = {v___y_347_, v___y_348_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3_spec__7___boxed(lean_object** _args){
lean_object* v_type_358_ = _args[0];
lean_object* v_u_359_ = _args[1];
lean_object* v_instDeclName_360_ = _args[2];
lean_object* v_declName_361_ = _args[3];
lean_object* v_expectedInst_362_ = _args[4];
lean_object* v___y_363_ = _args[5];
lean_object* v___y_364_ = _args[6];
lean_object* v___y_365_ = _args[7];
lean_object* v___y_366_ = _args[8];
lean_object* v___y_367_ = _args[9];
lean_object* v___y_368_ = _args[10];
lean_object* v___y_369_ = _args[11];
lean_object* v___y_370_ = _args[12];
lean_object* v___y_371_ = _args[13];
lean_object* v___y_372_ = _args[14];
lean_object* v___y_373_ = _args[15];
lean_object* v___y_374_ = _args[16];
_start:
{
lean_object* v_res_375_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3_spec__7(v_type_358_, v_u_359_, v_instDeclName_360_, v_declName_361_, v_expectedInst_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_);
v_res_375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_375_, 0, _res.v0);
}
lean_dec(v___y_373_);
lean_dec_ref(v___y_372_);
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
lean_dec(v___y_365_);
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___lam__0(lean_object* v_a_376_, lean_object* v_s_377_){
_start:
{
lean_object* v_toRing_378_; lean_object* v_invFn_x3f_379_; lean_object* v_divFn_x3f_380_; lean_object* v_zpowFn_x3f_381_; lean_object* v_semiringId_x3f_382_; lean_object* v_commSemiringInst_383_; lean_object* v_commRingInst_384_; lean_object* v_noZeroDivInst_x3f_385_; lean_object* v_fieldInst_x3f_386_; lean_object* v_powIdentityInst_x3f_387_; lean_object* v___x_389_; uint8_t v_isShared_390_; uint8_t v_isSharedCheck_419_; 
v_toRing_378_ = lean_ctor_get(v_s_377_, 0);
v_invFn_x3f_379_ = lean_ctor_get(v_s_377_, 1);
v_divFn_x3f_380_ = lean_ctor_get(v_s_377_, 2);
v_zpowFn_x3f_381_ = lean_ctor_get(v_s_377_, 3);
v_semiringId_x3f_382_ = lean_ctor_get(v_s_377_, 4);
v_commSemiringInst_383_ = lean_ctor_get(v_s_377_, 5);
v_commRingInst_384_ = lean_ctor_get(v_s_377_, 6);
v_noZeroDivInst_x3f_385_ = lean_ctor_get(v_s_377_, 7);
v_fieldInst_x3f_386_ = lean_ctor_get(v_s_377_, 8);
v_powIdentityInst_x3f_387_ = lean_ctor_get(v_s_377_, 9);
v_isSharedCheck_419_ = !lean_is_exclusive(v_s_377_);
if (v_isSharedCheck_419_ == 0)
{
v___x_389_ = v_s_377_;
v_isShared_390_ = v_isSharedCheck_419_;
goto v_resetjp_388_;
}
else
{
lean_inc(v_powIdentityInst_x3f_387_);
lean_inc(v_fieldInst_x3f_386_);
lean_inc(v_noZeroDivInst_x3f_385_);
lean_inc(v_commRingInst_384_);
lean_inc(v_commSemiringInst_383_);
lean_inc(v_semiringId_x3f_382_);
lean_inc(v_zpowFn_x3f_381_);
lean_inc(v_divFn_x3f_380_);
lean_inc(v_invFn_x3f_379_);
lean_inc(v_toRing_378_);
lean_dec(v_s_377_);
v___x_389_ = lean_box(0);
v_isShared_390_ = v_isSharedCheck_419_;
goto v_resetjp_388_;
}
v_resetjp_388_:
{
lean_object* v_id_391_; lean_object* v_type_392_; lean_object* v_u_393_; lean_object* v_ringInst_394_; lean_object* v_semiringInst_395_; lean_object* v_charInst_x3f_396_; uint8_t v_symbolicChar_397_; lean_object* v_mulFn_x3f_398_; lean_object* v_subFn_x3f_399_; lean_object* v_negFn_x3f_400_; lean_object* v_powFn_x3f_401_; lean_object* v_intCastFn_x3f_402_; lean_object* v_natCastFn_x3f_403_; lean_object* v_natSMulFn_x3f_404_; lean_object* v_intSMulFn_x3f_405_; lean_object* v_one_x3f_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_417_; 
v_id_391_ = lean_ctor_get(v_toRing_378_, 0);
v_type_392_ = lean_ctor_get(v_toRing_378_, 1);
v_u_393_ = lean_ctor_get(v_toRing_378_, 2);
v_ringInst_394_ = lean_ctor_get(v_toRing_378_, 3);
v_semiringInst_395_ = lean_ctor_get(v_toRing_378_, 4);
v_charInst_x3f_396_ = lean_ctor_get(v_toRing_378_, 5);
v_symbolicChar_397_ = lean_ctor_get_uint8(v_toRing_378_, sizeof(void*)*16);
v_mulFn_x3f_398_ = lean_ctor_get(v_toRing_378_, 7);
v_subFn_x3f_399_ = lean_ctor_get(v_toRing_378_, 8);
v_negFn_x3f_400_ = lean_ctor_get(v_toRing_378_, 9);
v_powFn_x3f_401_ = lean_ctor_get(v_toRing_378_, 10);
v_intCastFn_x3f_402_ = lean_ctor_get(v_toRing_378_, 11);
v_natCastFn_x3f_403_ = lean_ctor_get(v_toRing_378_, 12);
v_natSMulFn_x3f_404_ = lean_ctor_get(v_toRing_378_, 13);
v_intSMulFn_x3f_405_ = lean_ctor_get(v_toRing_378_, 14);
v_one_x3f_406_ = lean_ctor_get(v_toRing_378_, 15);
v_isSharedCheck_417_ = !lean_is_exclusive(v_toRing_378_);
if (v_isSharedCheck_417_ == 0)
{
lean_object* v_unused_418_; 
v_unused_418_ = lean_ctor_get(v_toRing_378_, 6);
lean_dec(v_unused_418_);
v___x_408_ = v_toRing_378_;
v_isShared_409_ = v_isSharedCheck_417_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_one_x3f_406_);
lean_inc(v_intSMulFn_x3f_405_);
lean_inc(v_natSMulFn_x3f_404_);
lean_inc(v_natCastFn_x3f_403_);
lean_inc(v_intCastFn_x3f_402_);
lean_inc(v_powFn_x3f_401_);
lean_inc(v_negFn_x3f_400_);
lean_inc(v_subFn_x3f_399_);
lean_inc(v_mulFn_x3f_398_);
lean_inc(v_charInst_x3f_396_);
lean_inc(v_semiringInst_395_);
lean_inc(v_ringInst_394_);
lean_inc(v_u_393_);
lean_inc(v_type_392_);
lean_inc(v_id_391_);
lean_dec(v_toRing_378_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_417_;
goto v_resetjp_407_;
}
v_resetjp_407_:
{
lean_object* v___x_410_; lean_object* v___x_412_; 
v___x_410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_410_, 0, v_a_376_);
if (v_isShared_409_ == 0)
{
lean_ctor_set(v___x_408_, 6, v___x_410_);
v___x_412_ = v___x_408_;
goto v_reusejp_411_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v_id_391_);
lean_ctor_set(v_reuseFailAlloc_416_, 1, v_type_392_);
lean_ctor_set(v_reuseFailAlloc_416_, 2, v_u_393_);
lean_ctor_set(v_reuseFailAlloc_416_, 3, v_ringInst_394_);
lean_ctor_set(v_reuseFailAlloc_416_, 4, v_semiringInst_395_);
lean_ctor_set(v_reuseFailAlloc_416_, 5, v_charInst_x3f_396_);
lean_ctor_set(v_reuseFailAlloc_416_, 6, v___x_410_);
lean_ctor_set(v_reuseFailAlloc_416_, 7, v_mulFn_x3f_398_);
lean_ctor_set(v_reuseFailAlloc_416_, 8, v_subFn_x3f_399_);
lean_ctor_set(v_reuseFailAlloc_416_, 9, v_negFn_x3f_400_);
lean_ctor_set(v_reuseFailAlloc_416_, 10, v_powFn_x3f_401_);
lean_ctor_set(v_reuseFailAlloc_416_, 11, v_intCastFn_x3f_402_);
lean_ctor_set(v_reuseFailAlloc_416_, 12, v_natCastFn_x3f_403_);
lean_ctor_set(v_reuseFailAlloc_416_, 13, v_natSMulFn_x3f_404_);
lean_ctor_set(v_reuseFailAlloc_416_, 14, v_intSMulFn_x3f_405_);
lean_ctor_set(v_reuseFailAlloc_416_, 15, v_one_x3f_406_);
lean_ctor_set_uint8(v_reuseFailAlloc_416_, sizeof(void*)*16, v_symbolicChar_397_);
v___x_412_ = v_reuseFailAlloc_416_;
goto v_reusejp_411_;
}
v_reusejp_411_:
{
lean_object* v___x_414_; 
if (v_isShared_390_ == 0)
{
lean_ctor_set(v___x_389_, 0, v___x_412_);
v___x_414_ = v___x_389_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_415_; 
v_reuseFailAlloc_415_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_415_, 0, v___x_412_);
lean_ctor_set(v_reuseFailAlloc_415_, 1, v_invFn_x3f_379_);
lean_ctor_set(v_reuseFailAlloc_415_, 2, v_divFn_x3f_380_);
lean_ctor_set(v_reuseFailAlloc_415_, 3, v_zpowFn_x3f_381_);
lean_ctor_set(v_reuseFailAlloc_415_, 4, v_semiringId_x3f_382_);
lean_ctor_set(v_reuseFailAlloc_415_, 5, v_commSemiringInst_383_);
lean_ctor_set(v_reuseFailAlloc_415_, 6, v_commRingInst_384_);
lean_ctor_set(v_reuseFailAlloc_415_, 7, v_noZeroDivInst_x3f_385_);
lean_ctor_set(v_reuseFailAlloc_415_, 8, v_fieldInst_x3f_386_);
lean_ctor_set(v_reuseFailAlloc_415_, 9, v_powIdentityInst_x3f_387_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6(lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
lean_object* v___y_451_; uint8_t v___y_452_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_, v___y_449_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
lean_object* v_toRing_453_; lean_object* v_addFn_x3f_454_; 
v_toRing_453_ = lean_ctor_get(v___y_451_, 0);
lean_inc_ref(v_toRing_453_);
lean_dec(v___y_451_);
v_addFn_x3f_454_ = lean_ctor_get(v_toRing_453_, 6);
if (lean_obj_tag(v_addFn_x3f_454_) == 1)
{
lean_object* v_val_455_; uint8_t v_tag_456_; 
lean_inc_ref(v_addFn_x3f_454_);
lean_dec_ref(v_toRing_453_);
v_val_455_ = lean_ctor_get(v_addFn_x3f_454_, 0);
lean_inc(v_val_455_);
lean_dec_ref_known(v_addFn_x3f_454_, 1);
v_tag_456_ = 0;
struct lean_results_1 _res = {v_val_455_, v_tag_456_};
return _res;
}
else
{
lean_object* v_type_457_; lean_object* v_u_458_; lean_object* v_semiringInst_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v_expectedInst_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___y_470_; uint8_t v___y_471_; 
v_type_457_ = lean_ctor_get(v_toRing_453_, 1);
lean_inc_ref_n(v_type_457_, 3);
v_u_458_ = lean_ctor_get(v_toRing_453_, 2);
lean_inc_n(v_u_458_, 2);
v_semiringInst_459_ = lean_ctor_get(v_toRing_453_, 4);
lean_inc_ref(v_semiringInst_459_);
lean_dec_ref(v_toRing_453_);
v___x_460_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__1));
v___x_461_ = lean_box(0);
v___x_462_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_462_, 0, v_u_458_);
lean_ctor_set(v___x_462_, 1, v___x_461_);
lean_inc_ref(v___x_462_);
v___x_463_ = l_Lean_mkConst(v___x_460_, v___x_462_);
v___x_464_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__6));
v___x_465_ = l_Lean_mkConst(v___x_464_, v___x_462_);
v___x_466_ = l_Lean_mkAppB(v___x_465_, v_type_457_, v_semiringInst_459_);
v_expectedInst_467_ = l_Lean_mkAppB(v___x_463_, v_type_457_, v___x_466_);
v___x_468_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__8));
v___x_469_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___closed__10));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3_spec__7(v_type_457_, v_u_458_, v___x_468_, v___x_469_, v_expectedInst_467_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_, v___y_449_);
v___y_470_ = _res.v0;
v___y_471_ = _res.v1;
}
if (v___y_471_ == 0)
{
lean_object* v___f_472_; lean_object* v___y_473_; uint8_t v___y_474_; 
lean_inc(v___y_470_);
v___f_472_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___lam__0), 2, 1);
lean_closure_set(v___f_472_, 0, v___y_470_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_472_, v___y_439_, v___y_445_);
v___y_473_ = _res.v0;
v___y_474_ = _res.v1;
}
if (v___y_474_ == 0)
{
uint8_t v_tag_475_; 
lean_dec(v___y_473_);
v_tag_475_ = 0;
struct lean_results_1 _res = {v___y_470_, v_tag_475_};
return _res;
}
else
{
uint8_t v_tag_476_; 
lean_dec(v___y_470_);
v_tag_476_ = 1;
struct lean_results_1 _res = {v___y_473_, v_tag_476_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_470_, v___y_471_};
return _res;
}
}
}
else
{
uint8_t v_tag_477_; 
v_tag_477_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_477_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6___boxed(lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_){
_start:
{
lean_object* v_res_490_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6(v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_);
v_res_490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_490_, 0, _res.v0);
}
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
return v_res_490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4(lean_object* v_type_491_, lean_object* v_u_492_, lean_object* v_instDeclName_493_, lean_object* v_declName_494_, lean_object* v_expectedInst_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___y_512_; uint8_t v___y_513_; 
v___x_508_ = lean_box(0);
v___x_509_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_509_, 0, v_u_492_);
lean_ctor_set(v___x_509_, 1, v___x_508_);
lean_inc_ref(v___x_509_);
v___x_510_ = l_Lean_mkConst(v_instDeclName_493_, v___x_509_);
lean_inc_ref(v_type_491_);
v___x_511_ = l_Lean_Expr_app___override(v___x_510_, v_type_491_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7(v___x_511_, v___y_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_);
v___y_512_ = _res.v0;
v___y_513_ = _res.v1;
}
if (v___y_513_ == 0)
{
lean_object* v___y_514_; uint8_t v___y_515_; 
lean_inc(v___y_512_);
lean_inc(v_declName_494_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_494_, v___y_512_, v_expectedInst_495_, v___y_503_, v___y_504_, v___y_505_, v___y_506_);
v___y_514_ = _res.v0;
v___y_515_ = _res.v1;
}
if (v___y_515_ == 0)
{
lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___y_518_; uint8_t v___y_519_; 
lean_dec(v___y_514_);
v___x_516_ = l_Lean_mkConst(v_declName_494_, v___x_509_);
v___x_517_ = l_Lean_mkAppB(v___x_516_, v_type_491_, v___y_512_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_517_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_);
v___y_518_ = _res.v0;
v___y_519_ = _res.v1;
}
if (v___y_519_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_518_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_);
}
else
{
struct lean_results_1 _res = {v___y_518_, v___y_519_};
return _res;
}
}
else
{
uint8_t v_tag_522_; 
lean_dec(v___y_512_);
lean_dec_ref_known(v___x_509_, 2);
lean_dec(v_declName_494_);
lean_dec_ref(v_type_491_);
v_tag_522_ = 1;
struct lean_results_1 _res = {v___y_514_, v_tag_522_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_509_, 2);
lean_dec_ref(v_expectedInst_495_);
lean_dec(v_declName_494_);
lean_dec_ref(v_type_491_);
struct lean_results_1 _res = {v___y_512_, v___y_513_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4___boxed(lean_object** _args){
lean_object* v_type_523_ = _args[0];
lean_object* v_u_524_ = _args[1];
lean_object* v_instDeclName_525_ = _args[2];
lean_object* v_declName_526_ = _args[3];
lean_object* v_expectedInst_527_ = _args[4];
lean_object* v___y_528_ = _args[5];
lean_object* v___y_529_ = _args[6];
lean_object* v___y_530_ = _args[7];
lean_object* v___y_531_ = _args[8];
lean_object* v___y_532_ = _args[9];
lean_object* v___y_533_ = _args[10];
lean_object* v___y_534_ = _args[11];
lean_object* v___y_535_ = _args[12];
lean_object* v___y_536_ = _args[13];
lean_object* v___y_537_ = _args[14];
lean_object* v___y_538_ = _args[15];
lean_object* v___y_539_ = _args[16];
_start:
{
lean_object* v_res_540_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4(v_type_523_, v_u_524_, v_instDeclName_525_, v_declName_526_, v_expectedInst_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___lam__0(lean_object* v_a_541_, lean_object* v_s_542_){
_start:
{
lean_object* v_toRing_543_; lean_object* v_invFn_x3f_544_; lean_object* v_divFn_x3f_545_; lean_object* v_zpowFn_x3f_546_; lean_object* v_semiringId_x3f_547_; lean_object* v_commSemiringInst_548_; lean_object* v_commRingInst_549_; lean_object* v_noZeroDivInst_x3f_550_; lean_object* v_fieldInst_x3f_551_; lean_object* v_powIdentityInst_x3f_552_; lean_object* v___x_554_; uint8_t v_isShared_555_; uint8_t v_isSharedCheck_584_; 
v_toRing_543_ = lean_ctor_get(v_s_542_, 0);
v_invFn_x3f_544_ = lean_ctor_get(v_s_542_, 1);
v_divFn_x3f_545_ = lean_ctor_get(v_s_542_, 2);
v_zpowFn_x3f_546_ = lean_ctor_get(v_s_542_, 3);
v_semiringId_x3f_547_ = lean_ctor_get(v_s_542_, 4);
v_commSemiringInst_548_ = lean_ctor_get(v_s_542_, 5);
v_commRingInst_549_ = lean_ctor_get(v_s_542_, 6);
v_noZeroDivInst_x3f_550_ = lean_ctor_get(v_s_542_, 7);
v_fieldInst_x3f_551_ = lean_ctor_get(v_s_542_, 8);
v_powIdentityInst_x3f_552_ = lean_ctor_get(v_s_542_, 9);
v_isSharedCheck_584_ = !lean_is_exclusive(v_s_542_);
if (v_isSharedCheck_584_ == 0)
{
v___x_554_ = v_s_542_;
v_isShared_555_ = v_isSharedCheck_584_;
goto v_resetjp_553_;
}
else
{
lean_inc(v_powIdentityInst_x3f_552_);
lean_inc(v_fieldInst_x3f_551_);
lean_inc(v_noZeroDivInst_x3f_550_);
lean_inc(v_commRingInst_549_);
lean_inc(v_commSemiringInst_548_);
lean_inc(v_semiringId_x3f_547_);
lean_inc(v_zpowFn_x3f_546_);
lean_inc(v_divFn_x3f_545_);
lean_inc(v_invFn_x3f_544_);
lean_inc(v_toRing_543_);
lean_dec(v_s_542_);
v___x_554_ = lean_box(0);
v_isShared_555_ = v_isSharedCheck_584_;
goto v_resetjp_553_;
}
v_resetjp_553_:
{
lean_object* v_id_556_; lean_object* v_type_557_; lean_object* v_u_558_; lean_object* v_ringInst_559_; lean_object* v_semiringInst_560_; lean_object* v_charInst_x3f_561_; uint8_t v_symbolicChar_562_; lean_object* v_addFn_x3f_563_; lean_object* v_mulFn_x3f_564_; lean_object* v_subFn_x3f_565_; lean_object* v_powFn_x3f_566_; lean_object* v_intCastFn_x3f_567_; lean_object* v_natCastFn_x3f_568_; lean_object* v_natSMulFn_x3f_569_; lean_object* v_intSMulFn_x3f_570_; lean_object* v_one_x3f_571_; lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_582_; 
v_id_556_ = lean_ctor_get(v_toRing_543_, 0);
v_type_557_ = lean_ctor_get(v_toRing_543_, 1);
v_u_558_ = lean_ctor_get(v_toRing_543_, 2);
v_ringInst_559_ = lean_ctor_get(v_toRing_543_, 3);
v_semiringInst_560_ = lean_ctor_get(v_toRing_543_, 4);
v_charInst_x3f_561_ = lean_ctor_get(v_toRing_543_, 5);
v_symbolicChar_562_ = lean_ctor_get_uint8(v_toRing_543_, sizeof(void*)*16);
v_addFn_x3f_563_ = lean_ctor_get(v_toRing_543_, 6);
v_mulFn_x3f_564_ = lean_ctor_get(v_toRing_543_, 7);
v_subFn_x3f_565_ = lean_ctor_get(v_toRing_543_, 8);
v_powFn_x3f_566_ = lean_ctor_get(v_toRing_543_, 10);
v_intCastFn_x3f_567_ = lean_ctor_get(v_toRing_543_, 11);
v_natCastFn_x3f_568_ = lean_ctor_get(v_toRing_543_, 12);
v_natSMulFn_x3f_569_ = lean_ctor_get(v_toRing_543_, 13);
v_intSMulFn_x3f_570_ = lean_ctor_get(v_toRing_543_, 14);
v_one_x3f_571_ = lean_ctor_get(v_toRing_543_, 15);
v_isSharedCheck_582_ = !lean_is_exclusive(v_toRing_543_);
if (v_isSharedCheck_582_ == 0)
{
lean_object* v_unused_583_; 
v_unused_583_ = lean_ctor_get(v_toRing_543_, 9);
lean_dec(v_unused_583_);
v___x_573_ = v_toRing_543_;
v_isShared_574_ = v_isSharedCheck_582_;
goto v_resetjp_572_;
}
else
{
lean_inc(v_one_x3f_571_);
lean_inc(v_intSMulFn_x3f_570_);
lean_inc(v_natSMulFn_x3f_569_);
lean_inc(v_natCastFn_x3f_568_);
lean_inc(v_intCastFn_x3f_567_);
lean_inc(v_powFn_x3f_566_);
lean_inc(v_subFn_x3f_565_);
lean_inc(v_mulFn_x3f_564_);
lean_inc(v_addFn_x3f_563_);
lean_inc(v_charInst_x3f_561_);
lean_inc(v_semiringInst_560_);
lean_inc(v_ringInst_559_);
lean_inc(v_u_558_);
lean_inc(v_type_557_);
lean_inc(v_id_556_);
lean_dec(v_toRing_543_);
v___x_573_ = lean_box(0);
v_isShared_574_ = v_isSharedCheck_582_;
goto v_resetjp_572_;
}
v_resetjp_572_:
{
lean_object* v___x_575_; lean_object* v___x_577_; 
v___x_575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_575_, 0, v_a_541_);
if (v_isShared_574_ == 0)
{
lean_ctor_set(v___x_573_, 9, v___x_575_);
v___x_577_ = v___x_573_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_581_; 
v_reuseFailAlloc_581_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_581_, 0, v_id_556_);
lean_ctor_set(v_reuseFailAlloc_581_, 1, v_type_557_);
lean_ctor_set(v_reuseFailAlloc_581_, 2, v_u_558_);
lean_ctor_set(v_reuseFailAlloc_581_, 3, v_ringInst_559_);
lean_ctor_set(v_reuseFailAlloc_581_, 4, v_semiringInst_560_);
lean_ctor_set(v_reuseFailAlloc_581_, 5, v_charInst_x3f_561_);
lean_ctor_set(v_reuseFailAlloc_581_, 6, v_addFn_x3f_563_);
lean_ctor_set(v_reuseFailAlloc_581_, 7, v_mulFn_x3f_564_);
lean_ctor_set(v_reuseFailAlloc_581_, 8, v_subFn_x3f_565_);
lean_ctor_set(v_reuseFailAlloc_581_, 9, v___x_575_);
lean_ctor_set(v_reuseFailAlloc_581_, 10, v_powFn_x3f_566_);
lean_ctor_set(v_reuseFailAlloc_581_, 11, v_intCastFn_x3f_567_);
lean_ctor_set(v_reuseFailAlloc_581_, 12, v_natCastFn_x3f_568_);
lean_ctor_set(v_reuseFailAlloc_581_, 13, v_natSMulFn_x3f_569_);
lean_ctor_set(v_reuseFailAlloc_581_, 14, v_intSMulFn_x3f_570_);
lean_ctor_set(v_reuseFailAlloc_581_, 15, v_one_x3f_571_);
lean_ctor_set_uint8(v_reuseFailAlloc_581_, sizeof(void*)*16, v_symbolicChar_562_);
v___x_577_ = v_reuseFailAlloc_581_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
lean_object* v___x_579_; 
if (v_isShared_555_ == 0)
{
lean_ctor_set(v___x_554_, 0, v___x_577_);
v___x_579_ = v___x_554_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v___x_577_);
lean_ctor_set(v_reuseFailAlloc_580_, 1, v_invFn_x3f_544_);
lean_ctor_set(v_reuseFailAlloc_580_, 2, v_divFn_x3f_545_);
lean_ctor_set(v_reuseFailAlloc_580_, 3, v_zpowFn_x3f_546_);
lean_ctor_set(v_reuseFailAlloc_580_, 4, v_semiringId_x3f_547_);
lean_ctor_set(v_reuseFailAlloc_580_, 5, v_commSemiringInst_548_);
lean_ctor_set(v_reuseFailAlloc_580_, 6, v_commRingInst_549_);
lean_ctor_set(v_reuseFailAlloc_580_, 7, v_noZeroDivInst_x3f_550_);
lean_ctor_set(v_reuseFailAlloc_580_, 8, v_fieldInst_x3f_551_);
lean_ctor_set(v_reuseFailAlloc_580_, 9, v_powIdentityInst_x3f_552_);
v___x_579_ = v_reuseFailAlloc_580_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
return v___x_579_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1(lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_){
_start:
{
lean_object* v___y_611_; uint8_t v___y_612_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_);
v___y_611_ = _res.v0;
v___y_612_ = _res.v1;
}
if (v___y_612_ == 0)
{
lean_object* v_toRing_613_; lean_object* v_negFn_x3f_614_; 
v_toRing_613_ = lean_ctor_get(v___y_611_, 0);
lean_inc_ref(v_toRing_613_);
lean_dec(v___y_611_);
v_negFn_x3f_614_ = lean_ctor_get(v_toRing_613_, 9);
if (lean_obj_tag(v_negFn_x3f_614_) == 1)
{
lean_object* v_val_615_; uint8_t v_tag_616_; 
lean_inc_ref(v_negFn_x3f_614_);
lean_dec_ref(v_toRing_613_);
v_val_615_ = lean_ctor_get(v_negFn_x3f_614_, 0);
lean_inc(v_val_615_);
lean_dec_ref_known(v_negFn_x3f_614_, 1);
v_tag_616_ = 0;
struct lean_results_1 _res = {v_val_615_, v_tag_616_};
return _res;
}
else
{
lean_object* v_type_617_; lean_object* v_u_618_; lean_object* v_ringInst_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v_expectedInst_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___y_627_; uint8_t v___y_628_; 
v_type_617_ = lean_ctor_get(v_toRing_613_, 1);
lean_inc_ref_n(v_type_617_, 2);
v_u_618_ = lean_ctor_get(v_toRing_613_, 2);
lean_inc_n(v_u_618_, 2);
v_ringInst_619_ = lean_ctor_get(v_toRing_613_, 3);
lean_inc_ref(v_ringInst_619_);
lean_dec_ref(v_toRing_613_);
v___x_620_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__2));
v___x_621_ = lean_box(0);
v___x_622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_622_, 0, v_u_618_);
lean_ctor_set(v___x_622_, 1, v___x_621_);
v___x_623_ = l_Lean_mkConst(v___x_620_, v___x_622_);
v_expectedInst_624_ = l_Lean_mkAppB(v___x_623_, v_type_617_, v_ringInst_619_);
v___x_625_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__4));
v___x_626_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___closed__6));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4(v_type_617_, v_u_618_, v___x_625_, v___x_626_, v_expectedInst_624_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
if (v___y_628_ == 0)
{
lean_object* v___f_629_; lean_object* v___y_630_; uint8_t v___y_631_; 
lean_inc(v___y_627_);
v___f_629_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___lam__0), 2, 1);
lean_closure_set(v___f_629_, 0, v___y_627_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_629_, v___y_599_, v___y_605_);
v___y_630_ = _res.v0;
v___y_631_ = _res.v1;
}
if (v___y_631_ == 0)
{
uint8_t v_tag_632_; 
lean_dec(v___y_630_);
v_tag_632_ = 0;
struct lean_results_1 _res = {v___y_627_, v_tag_632_};
return _res;
}
else
{
uint8_t v_tag_633_; 
lean_dec(v___y_627_);
v_tag_633_ = 1;
struct lean_results_1 _res = {v___y_630_, v_tag_633_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_627_, v___y_628_};
return _res;
}
}
}
else
{
uint8_t v_tag_634_; 
v_tag_634_ = 1;
struct lean_results_1 _res = {v___y_611_, v_tag_634_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_){
_start:
{
lean_object* v_res_647_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1(v___y_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_);
v_res_647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_647_, 0, _res.v0);
}
lean_dec(v___y_645_);
lean_dec_ref(v___y_644_);
lean_dec(v___y_643_);
lean_dec_ref(v___y_642_);
lean_dec(v___y_641_);
lean_dec_ref(v___y_640_);
lean_dec(v___y_639_);
lean_dec_ref(v___y_638_);
lean_dec(v___y_637_);
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
return v_res_647_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_655_; lean_object* v___x_656_; 
v___x_655_ = lean_unsigned_to_nat(0u);
v___x_656_ = lean_nat_to_int(v___x_655_);
return v___x_656_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0(lean_object* v_k_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_){
_start:
{
lean_object* v___y_675_; uint8_t v___y_676_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
v___y_675_ = _res.v0;
v___y_676_ = _res.v1;
}
if (v___y_676_ == 0)
{
lean_object* v_toRing_677_; lean_object* v_type_678_; lean_object* v_u_679_; lean_object* v_semiringInst_680_; lean_object* v___x_681_; lean_object* v_n_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v_ofNatInst_687_; lean_object* v___y_688_; lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___y_691_; lean_object* v___y_692_; lean_object* v___y_693_; lean_object* v___y_694_; lean_object* v___y_695_; lean_object* v___y_696_; lean_object* v___y_697_; lean_object* v___y_698_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___y_711_; uint8_t v___y_712_; 
v_toRing_677_ = lean_ctor_get(v___y_675_, 0);
lean_inc_ref(v_toRing_677_);
lean_dec(v___y_675_);
v_type_678_ = lean_ctor_get(v_toRing_677_, 1);
lean_inc_ref_n(v_type_678_, 2);
v_u_679_ = lean_ctor_get(v_toRing_677_, 2);
lean_inc(v_u_679_);
v_semiringInst_680_ = lean_ctor_get(v_toRing_677_, 4);
lean_inc_ref(v_semiringInst_680_);
lean_dec_ref(v_toRing_677_);
v___x_681_ = lean_nat_abs(v_k_662_);
v_n_682_ = l_Lean_mkRawNatLit(v___x_681_);
v___x_683_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__1));
v___x_684_ = lean_box(0);
v___x_685_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_685_, 0, v_u_679_);
lean_ctor_set(v___x_685_, 1, v___x_684_);
lean_inc_ref(v___x_685_);
v___x_709_ = l_Lean_mkConst(v___x_683_, v___x_685_);
lean_inc_ref(v_n_682_);
v___x_710_ = l_Lean_mkAppB(v___x_709_, v_type_678_, v_n_682_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_710_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
if (v___y_712_ == 0)
{
if (lean_obj_tag(v___y_711_) == 1)
{
lean_object* v_val_713_; 
lean_dec_ref(v_semiringInst_680_);
v_val_713_ = lean_ctor_get(v___y_711_, 0);
lean_inc(v_val_713_);
lean_dec_ref_known(v___y_711_, 1);
v_ofNatInst_687_ = v_val_713_;
v___y_688_ = v___y_663_;
v___y_689_ = v___y_664_;
v___y_690_ = v___y_665_;
v___y_691_ = v___y_666_;
v___y_692_ = v___y_667_;
v___y_693_ = v___y_668_;
v___y_694_ = v___y_669_;
v___y_695_ = v___y_670_;
v___y_696_ = v___y_671_;
v___y_697_ = v___y_672_;
v___y_698_ = v___y_673_;
goto v___jp_686_;
}
else
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
lean_dec(v___y_711_);
v___x_714_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__5));
lean_inc_ref(v___x_685_);
v___x_715_ = l_Lean_mkConst(v___x_714_, v___x_685_);
lean_inc_ref(v_n_682_);
lean_inc_ref(v_type_678_);
v___x_716_ = l_Lean_mkApp3(v___x_715_, v_type_678_, v_semiringInst_680_, v_n_682_);
v_ofNatInst_687_ = v___x_716_;
v___y_688_ = v___y_663_;
v___y_689_ = v___y_664_;
v___y_690_ = v___y_665_;
v___y_691_ = v___y_666_;
v___y_692_ = v___y_667_;
v___y_693_ = v___y_668_;
v___y_694_ = v___y_669_;
v___y_695_ = v___y_670_;
v___y_696_ = v___y_671_;
v___y_697_ = v___y_672_;
v___y_698_ = v___y_673_;
goto v___jp_686_;
}
}
else
{
uint8_t v_tag_717_; 
lean_dec_ref_known(v___x_685_, 2);
lean_dec_ref(v_n_682_);
lean_dec_ref(v_semiringInst_680_);
lean_dec_ref(v_type_678_);
v_tag_717_ = 1;
struct lean_results_1 _res = {v___y_711_, v_tag_717_};
return _res;
}
v___jp_686_:
{
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v_e_701_; lean_object* v___x_702_; uint8_t v___x_703_; 
v___x_699_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__3));
v___x_700_ = l_Lean_mkConst(v___x_699_, v___x_685_);
v_e_701_ = l_Lean_mkApp3(v___x_700_, v_type_678_, v_n_682_, v_ofNatInst_687_);
v___x_702_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__4, &l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__4_once, _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__4);
v___x_703_ = lean_int_dec_lt(v_k_662_, v___x_702_);
if (v___x_703_ == 0)
{
uint8_t v_tag_704_; 
v_tag_704_ = 0;
struct lean_results_1 _res = {v_e_701_, v_tag_704_};
return _res;
}
else
{
lean_object* v___y_705_; uint8_t v___y_706_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1(v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
lean_object* v___x_707_; uint8_t v_tag_708_; 
v___x_707_ = l_Lean_Expr_app___override(v___y_705_, v_e_701_);
v_tag_708_ = 0;
struct lean_results_1 _res = {v___x_707_, v_tag_708_};
return _res;
}
else
{
lean_dec_ref(v_e_701_);
struct lean_results_1 _res = {v___y_705_, v___y_706_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_718_; 
v_tag_718_ = 1;
struct lean_results_1 _res = {v___y_675_, v_tag_718_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___boxed(lean_object* v_k_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_){
_start:
{
lean_object* v_res_732_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0(v_k_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_, v___y_730_);
v_res_732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_732_, 0, _res.v0);
}
lean_dec(v___y_730_);
lean_dec_ref(v___y_729_);
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
lean_dec(v___y_726_);
lean_dec_ref(v___y_725_);
lean_dec(v___y_724_);
lean_dec_ref(v___y_723_);
lean_dec(v___y_722_);
lean_dec(v___y_721_);
lean_dec_ref(v___y_720_);
lean_dec(v_k_719_);
return v_res_732_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__1(void){
_start:
{
lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_735_ = lean_unsigned_to_nat(0u);
v___x_736_ = l_Lean_Level_ofNat(v___x_735_);
return v___x_736_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15(lean_object* v_u_743_, lean_object* v_type_744_, lean_object* v_semiringInst_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_){
_start:
{
lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___y_767_; uint8_t v___y_768_; 
v___x_758_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__0));
v___x_759_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__1, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__1);
v___x_760_ = lean_box(0);
lean_inc(v_u_743_);
v___x_761_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_761_, 0, v_u_743_);
lean_ctor_set(v___x_761_, 1, v___x_760_);
lean_inc_ref(v___x_761_);
v___x_762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_762_, 0, v___x_759_);
lean_ctor_set(v___x_762_, 1, v___x_761_);
v___x_763_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_763_, 0, v_u_743_);
lean_ctor_set(v___x_763_, 1, v___x_762_);
lean_inc_ref(v___x_763_);
v___x_764_ = l_Lean_mkConst(v___x_758_, v___x_763_);
v___x_765_ = l_Lean_Nat_mkType;
lean_inc_ref_n(v_type_744_, 2);
v___x_766_ = l_Lean_mkApp3(v___x_764_, v_type_744_, v___x_765_, v_type_744_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7(v___x_766_, v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_);
v___y_767_ = _res.v0;
v___y_768_ = _res.v1;
}
if (v___y_768_ == 0)
{
lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v_inst_x27_771_; lean_object* v___x_772_; lean_object* v___y_773_; uint8_t v___y_774_; 
v___x_769_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___closed__3));
v___x_770_ = l_Lean_mkConst(v___x_769_, v___x_761_);
lean_inc_ref(v_type_744_);
v_inst_x27_771_ = l_Lean_mkAppB(v___x_770_, v_type_744_, v_semiringInst_745_);
v___x_772_ = ((lean_object*)(l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__5));
lean_inc(v___y_767_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_772_, v___y_767_, v_inst_x27_771_, v___y_753_, v___y_754_, v___y_755_, v___y_756_);
v___y_773_ = _res.v0;
v___y_774_ = _res.v1;
}
if (v___y_774_ == 0)
{
lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___y_777_; uint8_t v___y_778_; 
lean_dec(v___y_773_);
v___x_775_ = l_Lean_mkConst(v___x_772_, v___x_763_);
lean_inc_ref(v_type_744_);
v___x_776_ = l_Lean_mkApp4(v___x_775_, v_type_744_, v___x_765_, v_type_744_, v___y_767_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_776_, v___y_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_);
v___y_777_ = _res.v0;
v___y_778_ = _res.v1;
}
if (v___y_778_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_777_, v___y_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_);
}
else
{
struct lean_results_1 _res = {v___y_777_, v___y_778_};
return _res;
}
}
else
{
uint8_t v_tag_781_; 
lean_dec(v___y_767_);
lean_dec_ref_known(v___x_763_, 2);
lean_dec_ref(v_type_744_);
v_tag_781_ = 1;
struct lean_results_1 _res = {v___y_773_, v_tag_781_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_763_, 2);
lean_dec_ref_known(v___x_761_, 2);
lean_dec_ref(v_semiringInst_745_);
lean_dec_ref(v_type_744_);
struct lean_results_1 _res = {v___y_767_, v___y_768_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15___boxed(lean_object* v_u_782_, lean_object* v_type_783_, lean_object* v_semiringInst_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_){
_start:
{
lean_object* v_res_797_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15(v_u_782_, v_type_783_, v_semiringInst_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_);
v_res_797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_797_, 0, _res.v0);
}
lean_dec(v___y_795_);
lean_dec_ref(v___y_794_);
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
lean_dec(v___y_789_);
lean_dec_ref(v___y_788_);
lean_dec(v___y_787_);
lean_dec(v___y_786_);
lean_dec_ref(v___y_785_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12___lam__0(lean_object* v_a_798_, lean_object* v_s_799_){
_start:
{
lean_object* v_toRing_800_; lean_object* v_invFn_x3f_801_; lean_object* v_divFn_x3f_802_; lean_object* v_zpowFn_x3f_803_; lean_object* v_semiringId_x3f_804_; lean_object* v_commSemiringInst_805_; lean_object* v_commRingInst_806_; lean_object* v_noZeroDivInst_x3f_807_; lean_object* v_fieldInst_x3f_808_; lean_object* v_powIdentityInst_x3f_809_; lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_841_; 
v_toRing_800_ = lean_ctor_get(v_s_799_, 0);
v_invFn_x3f_801_ = lean_ctor_get(v_s_799_, 1);
v_divFn_x3f_802_ = lean_ctor_get(v_s_799_, 2);
v_zpowFn_x3f_803_ = lean_ctor_get(v_s_799_, 3);
v_semiringId_x3f_804_ = lean_ctor_get(v_s_799_, 4);
v_commSemiringInst_805_ = lean_ctor_get(v_s_799_, 5);
v_commRingInst_806_ = lean_ctor_get(v_s_799_, 6);
v_noZeroDivInst_x3f_807_ = lean_ctor_get(v_s_799_, 7);
v_fieldInst_x3f_808_ = lean_ctor_get(v_s_799_, 8);
v_powIdentityInst_x3f_809_ = lean_ctor_get(v_s_799_, 9);
v_isSharedCheck_841_ = !lean_is_exclusive(v_s_799_);
if (v_isSharedCheck_841_ == 0)
{
v___x_811_ = v_s_799_;
v_isShared_812_ = v_isSharedCheck_841_;
goto v_resetjp_810_;
}
else
{
lean_inc(v_powIdentityInst_x3f_809_);
lean_inc(v_fieldInst_x3f_808_);
lean_inc(v_noZeroDivInst_x3f_807_);
lean_inc(v_commRingInst_806_);
lean_inc(v_commSemiringInst_805_);
lean_inc(v_semiringId_x3f_804_);
lean_inc(v_zpowFn_x3f_803_);
lean_inc(v_divFn_x3f_802_);
lean_inc(v_invFn_x3f_801_);
lean_inc(v_toRing_800_);
lean_dec(v_s_799_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_841_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v_id_813_; lean_object* v_type_814_; lean_object* v_u_815_; lean_object* v_ringInst_816_; lean_object* v_semiringInst_817_; lean_object* v_charInst_x3f_818_; uint8_t v_symbolicChar_819_; lean_object* v_addFn_x3f_820_; lean_object* v_mulFn_x3f_821_; lean_object* v_subFn_x3f_822_; lean_object* v_negFn_x3f_823_; lean_object* v_intCastFn_x3f_824_; lean_object* v_natCastFn_x3f_825_; lean_object* v_natSMulFn_x3f_826_; lean_object* v_intSMulFn_x3f_827_; lean_object* v_one_x3f_828_; lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_839_; 
v_id_813_ = lean_ctor_get(v_toRing_800_, 0);
v_type_814_ = lean_ctor_get(v_toRing_800_, 1);
v_u_815_ = lean_ctor_get(v_toRing_800_, 2);
v_ringInst_816_ = lean_ctor_get(v_toRing_800_, 3);
v_semiringInst_817_ = lean_ctor_get(v_toRing_800_, 4);
v_charInst_x3f_818_ = lean_ctor_get(v_toRing_800_, 5);
v_symbolicChar_819_ = lean_ctor_get_uint8(v_toRing_800_, sizeof(void*)*16);
v_addFn_x3f_820_ = lean_ctor_get(v_toRing_800_, 6);
v_mulFn_x3f_821_ = lean_ctor_get(v_toRing_800_, 7);
v_subFn_x3f_822_ = lean_ctor_get(v_toRing_800_, 8);
v_negFn_x3f_823_ = lean_ctor_get(v_toRing_800_, 9);
v_intCastFn_x3f_824_ = lean_ctor_get(v_toRing_800_, 11);
v_natCastFn_x3f_825_ = lean_ctor_get(v_toRing_800_, 12);
v_natSMulFn_x3f_826_ = lean_ctor_get(v_toRing_800_, 13);
v_intSMulFn_x3f_827_ = lean_ctor_get(v_toRing_800_, 14);
v_one_x3f_828_ = lean_ctor_get(v_toRing_800_, 15);
v_isSharedCheck_839_ = !lean_is_exclusive(v_toRing_800_);
if (v_isSharedCheck_839_ == 0)
{
lean_object* v_unused_840_; 
v_unused_840_ = lean_ctor_get(v_toRing_800_, 10);
lean_dec(v_unused_840_);
v___x_830_ = v_toRing_800_;
v_isShared_831_ = v_isSharedCheck_839_;
goto v_resetjp_829_;
}
else
{
lean_inc(v_one_x3f_828_);
lean_inc(v_intSMulFn_x3f_827_);
lean_inc(v_natSMulFn_x3f_826_);
lean_inc(v_natCastFn_x3f_825_);
lean_inc(v_intCastFn_x3f_824_);
lean_inc(v_negFn_x3f_823_);
lean_inc(v_subFn_x3f_822_);
lean_inc(v_mulFn_x3f_821_);
lean_inc(v_addFn_x3f_820_);
lean_inc(v_charInst_x3f_818_);
lean_inc(v_semiringInst_817_);
lean_inc(v_ringInst_816_);
lean_inc(v_u_815_);
lean_inc(v_type_814_);
lean_inc(v_id_813_);
lean_dec(v_toRing_800_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_839_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
lean_object* v___x_832_; lean_object* v___x_834_; 
v___x_832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_832_, 0, v_a_798_);
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 10, v___x_832_);
v___x_834_ = v___x_830_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v_id_813_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v_type_814_);
lean_ctor_set(v_reuseFailAlloc_838_, 2, v_u_815_);
lean_ctor_set(v_reuseFailAlloc_838_, 3, v_ringInst_816_);
lean_ctor_set(v_reuseFailAlloc_838_, 4, v_semiringInst_817_);
lean_ctor_set(v_reuseFailAlloc_838_, 5, v_charInst_x3f_818_);
lean_ctor_set(v_reuseFailAlloc_838_, 6, v_addFn_x3f_820_);
lean_ctor_set(v_reuseFailAlloc_838_, 7, v_mulFn_x3f_821_);
lean_ctor_set(v_reuseFailAlloc_838_, 8, v_subFn_x3f_822_);
lean_ctor_set(v_reuseFailAlloc_838_, 9, v_negFn_x3f_823_);
lean_ctor_set(v_reuseFailAlloc_838_, 10, v___x_832_);
lean_ctor_set(v_reuseFailAlloc_838_, 11, v_intCastFn_x3f_824_);
lean_ctor_set(v_reuseFailAlloc_838_, 12, v_natCastFn_x3f_825_);
lean_ctor_set(v_reuseFailAlloc_838_, 13, v_natSMulFn_x3f_826_);
lean_ctor_set(v_reuseFailAlloc_838_, 14, v_intSMulFn_x3f_827_);
lean_ctor_set(v_reuseFailAlloc_838_, 15, v_one_x3f_828_);
lean_ctor_set_uint8(v_reuseFailAlloc_838_, sizeof(void*)*16, v_symbolicChar_819_);
v___x_834_ = v_reuseFailAlloc_838_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
lean_object* v___x_836_; 
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 0, v___x_834_);
v___x_836_ = v___x_811_;
goto v_reusejp_835_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v___x_834_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_invFn_x3f_801_);
lean_ctor_set(v_reuseFailAlloc_837_, 2, v_divFn_x3f_802_);
lean_ctor_set(v_reuseFailAlloc_837_, 3, v_zpowFn_x3f_803_);
lean_ctor_set(v_reuseFailAlloc_837_, 4, v_semiringId_x3f_804_);
lean_ctor_set(v_reuseFailAlloc_837_, 5, v_commSemiringInst_805_);
lean_ctor_set(v_reuseFailAlloc_837_, 6, v_commRingInst_806_);
lean_ctor_set(v_reuseFailAlloc_837_, 7, v_noZeroDivInst_x3f_807_);
lean_ctor_set(v_reuseFailAlloc_837_, 8, v_fieldInst_x3f_808_);
lean_ctor_set(v_reuseFailAlloc_837_, 9, v_powIdentityInst_x3f_809_);
v___x_836_ = v_reuseFailAlloc_837_;
goto v_reusejp_835_;
}
v_reusejp_835_:
{
return v___x_836_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12(lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
lean_object* v___y_854_; uint8_t v___y_855_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_);
v___y_854_ = _res.v0;
v___y_855_ = _res.v1;
}
if (v___y_855_ == 0)
{
lean_object* v_toRing_856_; lean_object* v_powFn_x3f_857_; 
v_toRing_856_ = lean_ctor_get(v___y_854_, 0);
lean_inc_ref(v_toRing_856_);
lean_dec(v___y_854_);
v_powFn_x3f_857_ = lean_ctor_get(v_toRing_856_, 10);
if (lean_obj_tag(v_powFn_x3f_857_) == 1)
{
lean_object* v_val_858_; uint8_t v_tag_859_; 
lean_inc_ref(v_powFn_x3f_857_);
lean_dec_ref(v_toRing_856_);
v_val_858_ = lean_ctor_get(v_powFn_x3f_857_, 0);
lean_inc(v_val_858_);
lean_dec_ref_known(v_powFn_x3f_857_, 1);
v_tag_859_ = 0;
struct lean_results_1 _res = {v_val_858_, v_tag_859_};
return _res;
}
else
{
lean_object* v_type_860_; lean_object* v_u_861_; lean_object* v_semiringInst_862_; lean_object* v___y_863_; uint8_t v___y_864_; 
v_type_860_ = lean_ctor_get(v_toRing_856_, 1);
lean_inc_ref(v_type_860_);
v_u_861_ = lean_ctor_get(v_toRing_856_, 2);
lean_inc(v_u_861_);
v_semiringInst_862_ = lean_ctor_get(v_toRing_856_, 4);
lean_inc_ref(v_semiringInst_862_);
lean_dec_ref(v_toRing_856_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___at___00Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12_spec__15(v_u_861_, v_type_860_, v_semiringInst_862_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
if (v___y_864_ == 0)
{
lean_object* v___f_865_; lean_object* v___y_866_; uint8_t v___y_867_; 
lean_inc(v___y_863_);
v___f_865_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12___lam__0), 2, 1);
lean_closure_set(v___f_865_, 0, v___y_863_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_865_, v___y_842_, v___y_848_);
v___y_866_ = _res.v0;
v___y_867_ = _res.v1;
}
if (v___y_867_ == 0)
{
uint8_t v_tag_868_; 
lean_dec(v___y_866_);
v_tag_868_ = 0;
struct lean_results_1 _res = {v___y_863_, v_tag_868_};
return _res;
}
else
{
uint8_t v_tag_869_; 
lean_dec(v___y_863_);
v_tag_869_ = 1;
struct lean_results_1 _res = {v___y_866_, v_tag_869_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_863_, v___y_864_};
return _res;
}
}
}
else
{
uint8_t v_tag_870_; 
v_tag_870_ = 1;
struct lean_results_1 _res = {v___y_854_, v_tag_870_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12___boxed(lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_){
_start:
{
lean_object* v_res_883_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12(v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_);
v_res_883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_883_, 0, _res.v0);
}
lean_dec(v___y_881_);
lean_dec_ref(v___y_880_);
lean_dec(v___y_879_);
lean_dec_ref(v___y_878_);
lean_dec(v___y_877_);
lean_dec_ref(v___y_876_);
lean_dec(v___y_875_);
lean_dec_ref(v___y_874_);
lean_dec(v___y_873_);
lean_dec(v___y_872_);
lean_dec_ref(v___y_871_);
return v_res_883_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9(lean_object* v_pw_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_){
_start:
{
lean_object* v_x_897_; lean_object* v_k_898_; lean_object* v___y_900_; lean_object* v_a_901_; lean_object* v___x_909_; lean_object* v___y_910_; uint8_t v___y_911_; 
v_x_897_ = lean_ctor_get(v_pw_884_, 0);
lean_inc(v_x_897_);
v_k_898_ = lean_ctor_get(v_pw_884_, 1);
lean_inc(v_k_898_);
lean_dec_ref(v_pw_884_);
v___x_909_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___redArg(v___y_885_, v___y_886_, v___y_894_);
v___y_910_ = _res.v0;
v___y_911_ = _res.v1;
}
if (v___y_911_ == 0)
{
lean_object* v_toRingState_912_; lean_object* v_vars_913_; lean_object* v_size_914_; uint8_t v___x_915_; 
v_toRingState_912_ = lean_ctor_get(v___y_910_, 0);
lean_inc_ref(v_toRingState_912_);
lean_dec(v___y_910_);
v_vars_913_ = lean_ctor_get(v_toRingState_912_, 0);
lean_inc_ref(v_vars_913_);
lean_dec_ref(v_toRingState_912_);
v_size_914_ = lean_ctor_get(v_vars_913_, 2);
v___x_915_ = lean_nat_dec_lt(v_x_897_, v_size_914_);
if (v___x_915_ == 0)
{
lean_object* v___x_916_; lean_object* v___x_917_; 
lean_dec_ref(v_vars_913_);
lean_dec(v_x_897_);
v___x_916_ = l_outOfBounds___redArg(v___x_909_);
lean_inc(v___x_916_);
v___x_917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_917_, 0, v___x_916_);
v___y_900_ = v___x_917_;
v_a_901_ = v___x_916_;
goto v___jp_899_;
}
else
{
lean_object* v___x_918_; lean_object* v___x_919_; 
v___x_918_ = l_Lean_PersistentArray_get_x21___redArg(v___x_909_, v_vars_913_, v_x_897_);
lean_dec(v_x_897_);
lean_dec_ref(v_vars_913_);
lean_inc(v___x_918_);
v___x_919_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_919_, 0, v___x_918_);
v___y_900_ = v___x_919_;
v_a_901_ = v___x_918_;
goto v___jp_899_;
}
}
else
{
uint8_t v_tag_920_; 
lean_dec(v_k_898_);
lean_dec(v_x_897_);
v_tag_920_ = 1;
struct lean_results_1 _res = {v___y_910_, v_tag_920_};
return _res;
}
v___jp_899_:
{
lean_object* v___x_902_; uint8_t v___x_903_; 
v___x_902_ = lean_unsigned_to_nat(1u);
v___x_903_ = lean_nat_dec_eq(v_k_898_, v___x_902_);
if (v___x_903_ == 0)
{
lean_object* v___y_904_; uint8_t v___y_905_; 
lean_dec_ref(v___y_900_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getPowFn___at___00Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9_spec__12(v___y_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_);
v___y_904_ = _res.v0;
v___y_905_ = _res.v1;
}
if (v___y_905_ == 0)
{
lean_object* v___x_906_; lean_object* v___x_907_; uint8_t v_tag_908_; 
v___x_906_ = l_Lean_mkNatLit(v_k_898_);
v___x_907_ = l_Lean_mkAppB(v___y_904_, v_a_901_, v___x_906_);
v_tag_908_ = 0;
struct lean_results_1 _res = {v___x_907_, v_tag_908_};
return _res;
}
else
{
lean_dec_ref(v_a_901_);
lean_dec(v_k_898_);
struct lean_results_1 _res = {v___y_904_, v___y_905_};
return _res;
}
}
else
{
lean_dec_ref(v_a_901_);
lean_dec(v_k_898_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_900_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_900_);
lean_dec_ref(v___y_900_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9___boxed(lean_object* v_pw_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_){
_start:
{
lean_object* v_res_934_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9(v_pw_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_, v___y_931_, v___y_932_);
v_res_934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_934_, 0, _res.v0);
}
lean_dec(v___y_932_);
lean_dec_ref(v___y_931_);
lean_dec(v___y_930_);
lean_dec_ref(v___y_929_);
lean_dec(v___y_928_);
lean_dec_ref(v___y_927_);
lean_dec(v___y_926_);
lean_dec_ref(v___y_925_);
lean_dec(v___y_924_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
return v_res_934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___lam__0(lean_object* v_a_935_, lean_object* v_s_936_){
_start:
{
lean_object* v_toRing_937_; lean_object* v_invFn_x3f_938_; lean_object* v_divFn_x3f_939_; lean_object* v_zpowFn_x3f_940_; lean_object* v_semiringId_x3f_941_; lean_object* v_commSemiringInst_942_; lean_object* v_commRingInst_943_; lean_object* v_noZeroDivInst_x3f_944_; lean_object* v_fieldInst_x3f_945_; lean_object* v_powIdentityInst_x3f_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_978_; 
v_toRing_937_ = lean_ctor_get(v_s_936_, 0);
v_invFn_x3f_938_ = lean_ctor_get(v_s_936_, 1);
v_divFn_x3f_939_ = lean_ctor_get(v_s_936_, 2);
v_zpowFn_x3f_940_ = lean_ctor_get(v_s_936_, 3);
v_semiringId_x3f_941_ = lean_ctor_get(v_s_936_, 4);
v_commSemiringInst_942_ = lean_ctor_get(v_s_936_, 5);
v_commRingInst_943_ = lean_ctor_get(v_s_936_, 6);
v_noZeroDivInst_x3f_944_ = lean_ctor_get(v_s_936_, 7);
v_fieldInst_x3f_945_ = lean_ctor_get(v_s_936_, 8);
v_powIdentityInst_x3f_946_ = lean_ctor_get(v_s_936_, 9);
v_isSharedCheck_978_ = !lean_is_exclusive(v_s_936_);
if (v_isSharedCheck_978_ == 0)
{
v___x_948_ = v_s_936_;
v_isShared_949_ = v_isSharedCheck_978_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_powIdentityInst_x3f_946_);
lean_inc(v_fieldInst_x3f_945_);
lean_inc(v_noZeroDivInst_x3f_944_);
lean_inc(v_commRingInst_943_);
lean_inc(v_commSemiringInst_942_);
lean_inc(v_semiringId_x3f_941_);
lean_inc(v_zpowFn_x3f_940_);
lean_inc(v_divFn_x3f_939_);
lean_inc(v_invFn_x3f_938_);
lean_inc(v_toRing_937_);
lean_dec(v_s_936_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_978_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
lean_object* v_id_950_; lean_object* v_type_951_; lean_object* v_u_952_; lean_object* v_ringInst_953_; lean_object* v_semiringInst_954_; lean_object* v_charInst_x3f_955_; uint8_t v_symbolicChar_956_; lean_object* v_addFn_x3f_957_; lean_object* v_subFn_x3f_958_; lean_object* v_negFn_x3f_959_; lean_object* v_powFn_x3f_960_; lean_object* v_intCastFn_x3f_961_; lean_object* v_natCastFn_x3f_962_; lean_object* v_natSMulFn_x3f_963_; lean_object* v_intSMulFn_x3f_964_; lean_object* v_one_x3f_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_976_; 
v_id_950_ = lean_ctor_get(v_toRing_937_, 0);
v_type_951_ = lean_ctor_get(v_toRing_937_, 1);
v_u_952_ = lean_ctor_get(v_toRing_937_, 2);
v_ringInst_953_ = lean_ctor_get(v_toRing_937_, 3);
v_semiringInst_954_ = lean_ctor_get(v_toRing_937_, 4);
v_charInst_x3f_955_ = lean_ctor_get(v_toRing_937_, 5);
v_symbolicChar_956_ = lean_ctor_get_uint8(v_toRing_937_, sizeof(void*)*16);
v_addFn_x3f_957_ = lean_ctor_get(v_toRing_937_, 6);
v_subFn_x3f_958_ = lean_ctor_get(v_toRing_937_, 8);
v_negFn_x3f_959_ = lean_ctor_get(v_toRing_937_, 9);
v_powFn_x3f_960_ = lean_ctor_get(v_toRing_937_, 10);
v_intCastFn_x3f_961_ = lean_ctor_get(v_toRing_937_, 11);
v_natCastFn_x3f_962_ = lean_ctor_get(v_toRing_937_, 12);
v_natSMulFn_x3f_963_ = lean_ctor_get(v_toRing_937_, 13);
v_intSMulFn_x3f_964_ = lean_ctor_get(v_toRing_937_, 14);
v_one_x3f_965_ = lean_ctor_get(v_toRing_937_, 15);
v_isSharedCheck_976_ = !lean_is_exclusive(v_toRing_937_);
if (v_isSharedCheck_976_ == 0)
{
lean_object* v_unused_977_; 
v_unused_977_ = lean_ctor_get(v_toRing_937_, 7);
lean_dec(v_unused_977_);
v___x_967_ = v_toRing_937_;
v_isShared_968_ = v_isSharedCheck_976_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_one_x3f_965_);
lean_inc(v_intSMulFn_x3f_964_);
lean_inc(v_natSMulFn_x3f_963_);
lean_inc(v_natCastFn_x3f_962_);
lean_inc(v_intCastFn_x3f_961_);
lean_inc(v_powFn_x3f_960_);
lean_inc(v_negFn_x3f_959_);
lean_inc(v_subFn_x3f_958_);
lean_inc(v_addFn_x3f_957_);
lean_inc(v_charInst_x3f_955_);
lean_inc(v_semiringInst_954_);
lean_inc(v_ringInst_953_);
lean_inc(v_u_952_);
lean_inc(v_type_951_);
lean_inc(v_id_950_);
lean_dec(v_toRing_937_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_976_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_969_; lean_object* v___x_971_; 
v___x_969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_969_, 0, v_a_935_);
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 7, v___x_969_);
v___x_971_ = v___x_967_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v_id_950_);
lean_ctor_set(v_reuseFailAlloc_975_, 1, v_type_951_);
lean_ctor_set(v_reuseFailAlloc_975_, 2, v_u_952_);
lean_ctor_set(v_reuseFailAlloc_975_, 3, v_ringInst_953_);
lean_ctor_set(v_reuseFailAlloc_975_, 4, v_semiringInst_954_);
lean_ctor_set(v_reuseFailAlloc_975_, 5, v_charInst_x3f_955_);
lean_ctor_set(v_reuseFailAlloc_975_, 6, v_addFn_x3f_957_);
lean_ctor_set(v_reuseFailAlloc_975_, 7, v___x_969_);
lean_ctor_set(v_reuseFailAlloc_975_, 8, v_subFn_x3f_958_);
lean_ctor_set(v_reuseFailAlloc_975_, 9, v_negFn_x3f_959_);
lean_ctor_set(v_reuseFailAlloc_975_, 10, v_powFn_x3f_960_);
lean_ctor_set(v_reuseFailAlloc_975_, 11, v_intCastFn_x3f_961_);
lean_ctor_set(v_reuseFailAlloc_975_, 12, v_natCastFn_x3f_962_);
lean_ctor_set(v_reuseFailAlloc_975_, 13, v_natSMulFn_x3f_963_);
lean_ctor_set(v_reuseFailAlloc_975_, 14, v_intSMulFn_x3f_964_);
lean_ctor_set(v_reuseFailAlloc_975_, 15, v_one_x3f_965_);
lean_ctor_set_uint8(v_reuseFailAlloc_975_, sizeof(void*)*16, v_symbolicChar_956_);
v___x_971_ = v_reuseFailAlloc_975_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
lean_object* v___x_973_; 
if (v_isShared_949_ == 0)
{
lean_ctor_set(v___x_948_, 0, v___x_971_);
v___x_973_ = v___x_948_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_974_; 
v_reuseFailAlloc_974_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_974_, 0, v___x_971_);
lean_ctor_set(v_reuseFailAlloc_974_, 1, v_invFn_x3f_938_);
lean_ctor_set(v_reuseFailAlloc_974_, 2, v_divFn_x3f_939_);
lean_ctor_set(v_reuseFailAlloc_974_, 3, v_zpowFn_x3f_940_);
lean_ctor_set(v_reuseFailAlloc_974_, 4, v_semiringId_x3f_941_);
lean_ctor_set(v_reuseFailAlloc_974_, 5, v_commSemiringInst_942_);
lean_ctor_set(v_reuseFailAlloc_974_, 6, v_commRingInst_943_);
lean_ctor_set(v_reuseFailAlloc_974_, 7, v_noZeroDivInst_x3f_944_);
lean_ctor_set(v_reuseFailAlloc_974_, 8, v_fieldInst_x3f_945_);
lean_ctor_set(v_reuseFailAlloc_974_, 9, v_powIdentityInst_x3f_946_);
v___x_973_ = v_reuseFailAlloc_974_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
return v___x_973_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3(lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_){
_start:
{
lean_object* v___y_1002_; uint8_t v___y_1003_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
v___y_1002_ = _res.v0;
v___y_1003_ = _res.v1;
}
if (v___y_1003_ == 0)
{
lean_object* v_toRing_1004_; lean_object* v_mulFn_x3f_1005_; 
v_toRing_1004_ = lean_ctor_get(v___y_1002_, 0);
lean_inc_ref(v_toRing_1004_);
lean_dec(v___y_1002_);
v_mulFn_x3f_1005_ = lean_ctor_get(v_toRing_1004_, 7);
if (lean_obj_tag(v_mulFn_x3f_1005_) == 1)
{
lean_object* v_val_1006_; uint8_t v_tag_1007_; 
lean_inc_ref(v_mulFn_x3f_1005_);
lean_dec_ref(v_toRing_1004_);
v_val_1006_ = lean_ctor_get(v_mulFn_x3f_1005_, 0);
lean_inc(v_val_1006_);
lean_dec_ref_known(v_mulFn_x3f_1005_, 1);
v_tag_1007_ = 0;
struct lean_results_1 _res = {v_val_1006_, v_tag_1007_};
return _res;
}
else
{
lean_object* v_type_1008_; lean_object* v_u_1009_; lean_object* v_semiringInst_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v_expectedInst_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___y_1021_; uint8_t v___y_1022_; 
v_type_1008_ = lean_ctor_get(v_toRing_1004_, 1);
lean_inc_ref_n(v_type_1008_, 3);
v_u_1009_ = lean_ctor_get(v_toRing_1004_, 2);
lean_inc_n(v_u_1009_, 2);
v_semiringInst_1010_ = lean_ctor_get(v_toRing_1004_, 4);
lean_inc_ref(v_semiringInst_1010_);
lean_dec_ref(v_toRing_1004_);
v___x_1011_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__1));
v___x_1012_ = lean_box(0);
v___x_1013_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1013_, 0, v_u_1009_);
lean_ctor_set(v___x_1013_, 1, v___x_1012_);
lean_inc_ref(v___x_1013_);
v___x_1014_ = l_Lean_mkConst(v___x_1011_, v___x_1013_);
v___x_1015_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__3));
v___x_1016_ = l_Lean_mkConst(v___x_1015_, v___x_1013_);
v___x_1017_ = l_Lean_mkAppB(v___x_1016_, v_type_1008_, v_semiringInst_1010_);
v_expectedInst_1018_ = l_Lean_mkAppB(v___x_1014_, v_type_1008_, v___x_1017_);
v___x_1019_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___closed__4));
v___x_1020_ = ((lean_object*)(l_Int_Internal_Linear_Poly_isNonlinear___redArg___closed__2));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3_spec__7(v_type_1008_, v_u_1009_, v___x_1019_, v___x_1020_, v_expectedInst_1018_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
v___y_1021_ = _res.v0;
v___y_1022_ = _res.v1;
}
if (v___y_1022_ == 0)
{
lean_object* v___f_1023_; lean_object* v___y_1024_; uint8_t v___y_1025_; 
lean_inc(v___y_1021_);
v___f_1023_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___lam__0), 2, 1);
lean_closure_set(v___f_1023_, 0, v___y_1021_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___redArg(v___f_1023_, v___y_990_, v___y_996_);
v___y_1024_ = _res.v0;
v___y_1025_ = _res.v1;
}
if (v___y_1025_ == 0)
{
uint8_t v_tag_1026_; 
lean_dec(v___y_1024_);
v_tag_1026_ = 0;
struct lean_results_1 _res = {v___y_1021_, v_tag_1026_};
return _res;
}
else
{
uint8_t v_tag_1027_; 
lean_dec(v___y_1021_);
v_tag_1027_ = 1;
struct lean_results_1 _res = {v___y_1024_, v_tag_1027_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1021_, v___y_1022_};
return _res;
}
}
}
else
{
uint8_t v_tag_1028_; 
v_tag_1028_ = 1;
struct lean_results_1 _res = {v___y_1002_, v_tag_1028_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3___boxed(lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_){
_start:
{
lean_object* v_res_1041_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3(v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_);
v_res_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1041_, 0, _res.v0);
}
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
return v_res_1041_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denoteMon_go___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__10(lean_object* v_mn_1042_, lean_object* v_acc_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_){
_start:
{
if (!lean_is_scalar(v_mn_1042_))
{
lean_object* v_p_1057_; lean_object* v_m_1058_; lean_object* v___y_1059_; uint8_t v___y_1060_; 
v_p_1057_ = lean_ctor_get(v_mn_1042_, 0);
lean_inc_ref(v_p_1057_);
v_m_1058_ = lean_ctor_get(v_mn_1042_, 1);
lean_inc(v_m_1058_);
lean_dec_ref_known(v_mn_1042_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3(v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
v___y_1059_ = _res.v0;
v___y_1060_ = _res.v1;
}
if (v___y_1060_ == 0)
{
lean_object* v___y_1061_; uint8_t v___y_1062_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9(v_p_1057_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
v___y_1061_ = _res.v0;
v___y_1062_ = _res.v1;
}
if (v___y_1062_ == 0)
{
lean_object* v___x_1063_; 
v___x_1063_ = l_Lean_mkAppB(v___y_1059_, v_acc_1043_, v___y_1061_);
v_mn_1042_ = v_m_1058_;
v_acc_1043_ = v___x_1063_;
goto _start;
}
else
{
lean_dec(v___y_1059_);
lean_dec(v_m_1058_);
lean_dec_ref(v_acc_1043_);
struct lean_results_1 _res = {v___y_1061_, v___y_1062_};
return _res;
}
}
else
{
lean_dec(v_m_1058_);
lean_dec_ref(v_p_1057_);
lean_dec_ref(v_acc_1043_);
struct lean_results_1 _res = {v___y_1059_, v___y_1060_};
return _res;
}
}
else
{
uint8_t v_tag_1056_; 
v_tag_1056_ = 0;
struct lean_results_1 _res = {v_acc_1043_, v_tag_1056_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denoteMon_go___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__10___boxed(lean_object* v_mn_1066_, lean_object* v_acc_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v_res_1080_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denoteMon_go___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__10(v_mn_1066_, v_acc_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_);
v_res_1080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1080_, 0, _res.v0);
}
lean_dec(v___y_1078_);
lean_dec_ref(v___y_1077_);
lean_dec(v___y_1076_);
lean_dec_ref(v___y_1075_);
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec(v___y_1070_);
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
return v_res_1080_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; 
v___x_1081_ = lean_unsigned_to_nat(1u);
v___x_1082_ = lean_nat_to_int(v___x_1081_);
return v___x_1082_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4(lean_object* v_mn_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
if (!lean_is_scalar(v_mn_1083_))
{
lean_object* v_p_1099_; lean_object* v_m_1100_; lean_object* v___y_1101_; uint8_t v___y_1102_; 
v_p_1099_ = lean_ctor_get(v_mn_1083_, 0);
lean_inc_ref(v_p_1099_);
v_m_1100_ = lean_ctor_get(v_mn_1083_, 1);
lean_inc(v_m_1100_);
lean_dec_ref_known(v_mn_1083_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denotePower___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__9(v_p_1099_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
v___y_1101_ = _res.v0;
v___y_1102_ = _res.v1;
}
if (v___y_1102_ == 0)
{
return l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denoteMon_go___at___00Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4_spec__10(v_m_1100_, v___y_1101_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
}
else
{
lean_dec(v_m_1100_);
struct lean_results_1 _res = {v___y_1101_, v___y_1102_};
return _res;
}
}
else
{
lean_object* v___x_1096_; 
v___x_1096_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4___closed__0, &l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4___closed__0_once, _init_l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4___closed__0);
return l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0(v___x_1096_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4___boxed(lean_object* v_mn_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_){
_start:
{
lean_object* v_res_1118_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4(v_mn_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_);
v_res_1118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1118_, 0, _res.v0);
}
lean_dec(v___y_1116_);
lean_dec_ref(v___y_1115_);
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v___y_1108_);
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
return v_res_1118_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1(lean_object* v_k_1119_, lean_object* v_mn_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_){
_start:
{
lean_object* v___x_1133_; uint8_t v___x_1134_; 
v___x_1133_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4___closed__0, &l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4___closed__0_once, _init_l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4___closed__0);
v___x_1134_ = lean_int_dec_eq(v_k_1119_, v___x_1133_);
if (v___x_1134_ == 0)
{
lean_object* v___y_1135_; uint8_t v___y_1136_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getMulFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__3(v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_);
v___y_1135_ = _res.v0;
v___y_1136_ = _res.v1;
}
if (v___y_1136_ == 0)
{
lean_object* v___y_1137_; uint8_t v___y_1138_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0(v_k_1119_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
if (v___y_1138_ == 0)
{
lean_object* v___y_1139_; uint8_t v___y_1140_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4(v_mn_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_);
v___y_1139_ = _res.v0;
v___y_1140_ = _res.v1;
}
if (v___y_1140_ == 0)
{
lean_object* v___x_1141_; uint8_t v_tag_1142_; 
v___x_1141_ = l_Lean_mkAppB(v___y_1135_, v___y_1137_, v___y_1139_);
v_tag_1142_ = 0;
struct lean_results_1 _res = {v___x_1141_, v_tag_1142_};
return _res;
}
else
{
lean_dec(v___y_1137_);
lean_dec(v___y_1135_);
struct lean_results_1 _res = {v___y_1139_, v___y_1140_};
return _res;
}
}
else
{
lean_dec(v___y_1135_);
lean_dec(v_mn_1120_);
struct lean_results_1 _res = {v___y_1137_, v___y_1138_};
return _res;
}
}
else
{
lean_dec(v_mn_1120_);
struct lean_results_1 _res = {v___y_1135_, v___y_1136_};
return _res;
}
}
else
{
return l_Lean_Meta_Sym_Arith_denoteMon___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1_spec__4(v_mn_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1___boxed(lean_object* v_k_1145_, lean_object* v_mn_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_){
_start:
{
lean_object* v_res_1159_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1(v_k_1145_, v_mn_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_);
v_res_1159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1159_, 0, _res.v0);
}
lean_dec(v___y_1157_);
lean_dec_ref(v___y_1156_);
lean_dec(v___y_1155_);
lean_dec_ref(v___y_1154_);
lean_dec(v___y_1153_);
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec(v___y_1148_);
lean_dec_ref(v___y_1147_);
lean_dec(v_k_1145_);
return v_res_1159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2(lean_object* v_p_1160_, lean_object* v_acc_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_){
_start:
{
if (lean_ptr_tag(v_p_1160_) == 0)
{
lean_object* v_k_1174_; lean_object* v___x_1175_; uint8_t v___x_1176_; 
v_k_1174_ = lean_ctor_get(v_p_1160_, 0);
lean_inc(v_k_1174_);
lean_dec_ref_known(v_p_1160_, 1);
v___x_1175_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__4, &l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__4_once, _init_l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0___closed__4);
v___x_1176_ = lean_int_dec_eq(v_k_1174_, v___x_1175_);
if (v___x_1176_ == 0)
{
lean_object* v___y_1177_; uint8_t v___y_1178_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6(v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_);
v___y_1177_ = _res.v0;
v___y_1178_ = _res.v1;
}
if (v___y_1178_ == 0)
{
lean_object* v___y_1179_; uint8_t v___y_1180_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0(v_k_1174_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_);
v___y_1179_ = _res.v0;
v___y_1180_ = _res.v1;
}
lean_dec(v_k_1174_);
if (v___y_1180_ == 0)
{
lean_object* v___x_1181_; uint8_t v_tag_1182_; 
v___x_1181_ = l_Lean_mkAppB(v___y_1177_, v_acc_1161_, v___y_1179_);
v_tag_1182_ = 0;
struct lean_results_1 _res = {v___x_1181_, v_tag_1182_};
return _res;
}
else
{
lean_dec(v___y_1177_);
lean_dec_ref(v_acc_1161_);
struct lean_results_1 _res = {v___y_1179_, v___y_1180_};
return _res;
}
}
else
{
lean_dec(v_k_1174_);
lean_dec_ref(v_acc_1161_);
struct lean_results_1 _res = {v___y_1177_, v___y_1178_};
return _res;
}
}
else
{
uint8_t v_tag_1183_; 
lean_dec(v_k_1174_);
v_tag_1183_ = 0;
struct lean_results_1 _res = {v_acc_1161_, v_tag_1183_};
return _res;
}
}
else
{
lean_object* v_k_1184_; lean_object* v_v_1185_; lean_object* v_p_1186_; lean_object* v___y_1187_; uint8_t v___y_1188_; 
v_k_1184_ = lean_ctor_get(v_p_1160_, 0);
lean_inc(v_k_1184_);
v_v_1185_ = lean_ctor_get(v_p_1160_, 1);
lean_inc(v_v_1185_);
v_p_1186_ = lean_ctor_get(v_p_1160_, 2);
lean_inc_ref(v_p_1186_);
lean_dec_ref_known(v_p_1160_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getAddFn___at___00__private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2_spec__6(v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_);
v___y_1187_ = _res.v0;
v___y_1188_ = _res.v1;
}
if (v___y_1188_ == 0)
{
lean_object* v___y_1189_; uint8_t v___y_1190_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1(v_k_1184_, v_v_1185_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_);
v___y_1189_ = _res.v0;
v___y_1190_ = _res.v1;
}
lean_dec(v_k_1184_);
if (v___y_1190_ == 0)
{
lean_object* v___x_1191_; 
v___x_1191_ = l_Lean_mkAppB(v___y_1187_, v_acc_1161_, v___y_1189_);
v_p_1160_ = v_p_1186_;
v_acc_1161_ = v___x_1191_;
goto _start;
}
else
{
lean_dec(v___y_1187_);
lean_dec_ref(v_p_1186_);
lean_dec_ref(v_acc_1161_);
struct lean_results_1 _res = {v___y_1189_, v___y_1190_};
return _res;
}
}
else
{
lean_dec_ref(v_p_1186_);
lean_dec(v_v_1185_);
lean_dec(v_k_1184_);
lean_dec_ref(v_acc_1161_);
struct lean_results_1 _res = {v___y_1187_, v___y_1188_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2___boxed(lean_object* v_p_1194_, lean_object* v_acc_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_){
_start:
{
lean_object* v_res_1208_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2(v_p_1194_, v_acc_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_);
v_res_1208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1208_, 0, _res.v0);
}
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec(v___y_1204_);
lean_dec_ref(v___y_1203_);
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
lean_dec(v___y_1198_);
lean_dec(v___y_1197_);
lean_dec_ref(v___y_1196_);
return v_res_1208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0(lean_object* v_p_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
if (lean_ptr_tag(v_p_1209_) == 0)
{
lean_object* v_k_1222_; lean_object* v___y_1223_; uint8_t v___y_1224_; 
v_k_1222_ = lean_ctor_get(v_p_1209_, 0);
lean_inc(v_k_1222_);
lean_dec_ref_known(v_p_1209_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0(v_k_1222_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_);
v___y_1223_ = _res.v0;
v___y_1224_ = _res.v1;
}
lean_dec(v_k_1222_);
struct lean_results_1 _res = {v___y_1223_, v___y_1224_};
return _res;
}
else
{
lean_object* v_k_1225_; lean_object* v_v_1226_; lean_object* v_p_1227_; lean_object* v___y_1228_; uint8_t v___y_1229_; 
v_k_1225_ = lean_ctor_get(v_p_1209_, 0);
lean_inc(v_k_1225_);
v_v_1226_ = lean_ctor_get(v_p_1209_, 1);
lean_inc(v_v_1226_);
v_p_1227_ = lean_ctor_get(v_p_1209_, 2);
lean_inc_ref(v_p_1227_);
lean_dec_ref_known(v_p_1209_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_denoteTerm___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__1(v_k_1225_, v_v_1226_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_);
v___y_1228_ = _res.v0;
v___y_1229_ = _res.v1;
}
lean_dec(v_k_1225_);
if (v___y_1229_ == 0)
{
return l___private_Lean_Meta_Sym_Arith_DenoteExpr_0__Lean_Meta_Sym_Arith_denotePoly_go___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__2(v_p_1227_, v___y_1228_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_);
}
else
{
lean_dec_ref(v_p_1227_);
struct lean_results_1 _res = {v___y_1228_, v___y_1229_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0___boxed(lean_object* v_p_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_){
_start:
{
lean_object* v_res_1245_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0(v_p_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_);
v_res_1245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1245_, 0, _res.v0);
}
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
lean_dec(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec(v___y_1235_);
lean_dec(v___y_1234_);
lean_dec_ref(v___y_1233_);
return v_res_1245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg(lean_object* v_cls_1249_, lean_object* v_msg_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_){
_start:
{
lean_object* v_ref_1256_; lean_object* v___y_1257_; uint8_t v___y_1258_; lean_object* v___x_1259_; lean_object* v_traceState_1260_; lean_object* v_env_1261_; lean_object* v_nextMacroScope_1262_; lean_object* v_ngen_1263_; lean_object* v_auxDeclNGen_1264_; lean_object* v_cache_1265_; lean_object* v_recordedDeps_1266_; lean_object* v_messages_1267_; lean_object* v_infoState_1268_; lean_object* v_snapshotTasks_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1297_; 
v_ref_1256_ = lean_ctor_get(v___y_1253_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1_spec__4(v_msg_1250_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
v___x_1259_ = lean_st_ref_take(v___y_1254_);
v_traceState_1260_ = lean_ctor_get(v___x_1259_, 4);
v_env_1261_ = lean_ctor_get(v___x_1259_, 0);
v_nextMacroScope_1262_ = lean_ctor_get(v___x_1259_, 1);
v_ngen_1263_ = lean_ctor_get(v___x_1259_, 2);
v_auxDeclNGen_1264_ = lean_ctor_get(v___x_1259_, 3);
v_cache_1265_ = lean_ctor_get(v___x_1259_, 5);
v_recordedDeps_1266_ = lean_ctor_get(v___x_1259_, 6);
v_messages_1267_ = lean_ctor_get(v___x_1259_, 7);
v_infoState_1268_ = lean_ctor_get(v___x_1259_, 8);
v_snapshotTasks_1269_ = lean_ctor_get(v___x_1259_, 9);
v_isSharedCheck_1297_ = !lean_is_exclusive(v___x_1259_);
if (v_isSharedCheck_1297_ == 0)
{
v___x_1271_ = v___x_1259_;
v_isShared_1272_ = v_isSharedCheck_1297_;
goto v_resetjp_1270_;
}
else
{
lean_inc(v_snapshotTasks_1269_);
lean_inc(v_infoState_1268_);
lean_inc(v_messages_1267_);
lean_inc(v_recordedDeps_1266_);
lean_inc(v_cache_1265_);
lean_inc(v_traceState_1260_);
lean_inc(v_auxDeclNGen_1264_);
lean_inc(v_ngen_1263_);
lean_inc(v_nextMacroScope_1262_);
lean_inc(v_env_1261_);
lean_dec(v___x_1259_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1297_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
uint64_t v_tid_1273_; lean_object* v_traces_1274_; lean_object* v___x_1276_; uint8_t v_isShared_1277_; uint8_t v_isSharedCheck_1296_; 
v_tid_1273_ = lean_ctor_get_uint64(v_traceState_1260_, sizeof(void*)*1);
v_traces_1274_ = lean_ctor_get(v_traceState_1260_, 0);
v_isSharedCheck_1296_ = !lean_is_exclusive(v_traceState_1260_);
if (v_isSharedCheck_1296_ == 0)
{
v___x_1276_ = v_traceState_1260_;
v_isShared_1277_ = v_isSharedCheck_1296_;
goto v_resetjp_1275_;
}
else
{
lean_inc(v_traces_1274_);
lean_dec(v_traceState_1260_);
v___x_1276_ = lean_box(0);
v_isShared_1277_ = v_isSharedCheck_1296_;
goto v_resetjp_1275_;
}
v_resetjp_1275_:
{
lean_object* v___x_1278_; lean_object* v___x_1279_; double v___x_1280_; uint8_t v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1289_; 
v___x_1278_ = lean_box(0);
v___x_1279_ = lean_box(0);
v___x_1280_ = lean_float_of_bits(0ULL);
v___x_1281_ = 0;
v___x_1282_ = ((lean_object*)(l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg___closed__0));
v___x_1283_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1283_, 0, v_cls_1249_);
lean_ctor_set(v___x_1283_, 1, v___x_1279_);
lean_ctor_set(v___x_1283_, 2, v___x_1282_);
lean_ctor_set_float(v___x_1283_, sizeof(void*)*3, v___x_1280_);
lean_ctor_set_float(v___x_1283_, sizeof(void*)*3 + 8, v___x_1280_);
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*3 + 16, v___x_1281_);
v___x_1284_ = ((lean_object*)(l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg___closed__1));
v___x_1285_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1283_);
lean_ctor_set(v___x_1285_, 1, v___y_1257_);
lean_ctor_set(v___x_1285_, 2, v___x_1284_);
lean_inc(v_ref_1256_);
v___x_1286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1286_, 0, v_ref_1256_);
lean_ctor_set(v___x_1286_, 1, v___x_1285_);
v___x_1287_ = l_Lean_PersistentArray_push___redArg(v_traces_1274_, v___x_1286_);
if (v_isShared_1277_ == 0)
{
lean_ctor_set(v___x_1276_, 0, v___x_1287_);
v___x_1289_ = v___x_1276_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___x_1287_);
lean_ctor_set_uint64(v_reuseFailAlloc_1295_, sizeof(void*)*1, v_tid_1273_);
v___x_1289_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
lean_object* v___x_1291_; 
if (v_isShared_1272_ == 0)
{
lean_ctor_set(v___x_1271_, 4, v___x_1289_);
v___x_1291_ = v___x_1271_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1294_; 
v_reuseFailAlloc_1294_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1294_, 0, v_env_1261_);
lean_ctor_set(v_reuseFailAlloc_1294_, 1, v_nextMacroScope_1262_);
lean_ctor_set(v_reuseFailAlloc_1294_, 2, v_ngen_1263_);
lean_ctor_set(v_reuseFailAlloc_1294_, 3, v_auxDeclNGen_1264_);
lean_ctor_set(v_reuseFailAlloc_1294_, 4, v___x_1289_);
lean_ctor_set(v_reuseFailAlloc_1294_, 5, v_cache_1265_);
lean_ctor_set(v_reuseFailAlloc_1294_, 6, v_recordedDeps_1266_);
lean_ctor_set(v_reuseFailAlloc_1294_, 7, v_messages_1267_);
lean_ctor_set(v_reuseFailAlloc_1294_, 8, v_infoState_1268_);
lean_ctor_set(v_reuseFailAlloc_1294_, 9, v_snapshotTasks_1269_);
v___x_1291_ = v_reuseFailAlloc_1294_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
lean_object* v___x_1292_; uint8_t v_tag_1293_; 
v___x_1292_ = lean_st_ref_put(v___y_1254_, v___x_1291_);
v_tag_1293_ = 0;
struct lean_results_1 _res = {v___x_1278_, v_tag_1293_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg___boxed(lean_object* v_cls_1298_, lean_object* v_msg_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v_res_1305_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg(v_cls_1298_, v_msg_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
v_res_1305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1305_, 0, _res.v0);
}
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
return v_res_1305_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__0(void){
_start:
{
lean_object* v___x_1306_; lean_object* v___x_1307_; 
v___x_1306_ = l_Lean_Meta_Grind_Arith_getIntModuleVirtualParent;
v___x_1307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1307_, 0, v___x_1306_);
return v___x_1307_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__8(void){
_start:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1320_ = ((lean_object*)(l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__5));
v___x_1321_ = ((lean_object*)(l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__7));
v___x_1322_ = l_Lean_Name_append(v___x_1321_, v___x_1320_);
return v___x_1322_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__10(void){
_start:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1324_ = ((lean_object*)(l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__9));
v___x_1325_ = l_Lean_stringToMessageData(v___x_1324_);
return v___x_1325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_normCommRing_x3f(lean_object* v_p_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_){
_start:
{
lean_object* v___y_1338_; uint8_t v___y_1339_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_isNonlinear___redArg(v_p_1326_, v_a_1327_, v_a_1335_);
v___y_1338_ = _res.v0;
v___y_1339_ = _res.v1;
}
if (v___y_1339_ == 0)
{
uint8_t v___x_1340_; 
v___x_1340_ = lean_unbox(v___y_1338_);
if (v___x_1340_ == 0)
{
lean_object* v___x_1341_; uint8_t v_tag_1342_; 
lean_dec(v___y_1338_);
lean_dec_ref(v_p_1326_);
v___x_1341_ = lean_box(0);
v_tag_1342_ = 0;
struct lean_results_1 _res = {v___x_1341_, v_tag_1342_};
return _res;
}
else
{
lean_object* v___f_1343_; lean_object* v___y_1344_; uint8_t v___y_1345_; 
lean_inc(v___y_1338_);
v___f_1343_ = lean_alloc_closure((void*)(l_Int_Internal_Linear_Poly_normCommRing_x3f___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1343_, 0, v___y_1338_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getIntRingId_x3f___redArg(v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
if (v___y_1345_ == 0)
{
if (lean_obj_tag(v___y_1344_) == 1)
{
lean_object* v_val_1346_; uint8_t v___x_1347_; lean_object* v___x_1348_; lean_object* v___y_1349_; uint8_t v___y_1350_; 
v_val_1346_ = lean_ctor_get(v___y_1344_, 0);
lean_inc(v_val_1346_);
lean_dec_ref_known(v___y_1344_, 1);
v___x_1347_ = 0;
v___x_1348_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1348_, 0, v_val_1346_);
lean_ctor_set_uint8(v___x_1348_, sizeof(void*)*1, v___x_1347_);
lean_inc_ref(v_p_1326_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg(v_p_1326_, v_a_1327_, v_a_1335_);
v___y_1349_ = _res.v0;
v___y_1350_ = _res.v1;
}
if (v___y_1350_ == 0)
{
lean_object* v___y_1351_; uint8_t v___y_1352_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___y_1349_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
v___y_1351_ = _res.v0;
v___y_1352_ = _res.v1;
}
if (v___y_1352_ == 0)
{
lean_object* v___y_1353_; uint8_t v___y_1354_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_1351_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
v___y_1353_ = _res.v0;
v___y_1354_ = _res.v1;
}
if (v___y_1354_ == 0)
{
lean_object* v___y_1355_; uint8_t v___y_1356_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_getGeneration___redArg(v_p_1326_, v_a_1327_, v_a_1335_);
v___y_1355_ = _res.v0;
v___y_1356_ = _res.v1;
}
if (v___y_1356_ == 0)
{
uint8_t v___x_1357_; lean_object* v___y_1358_; uint8_t v___y_1359_; 
v___x_1357_ = lean_unbox(v___y_1338_);
lean_dec(v___y_1338_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_reify_x3f(v___y_1353_, v___x_1357_, v___x_1348_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
v___y_1358_ = _res.v0;
v___y_1359_ = _res.v1;
}
if (v___y_1359_ == 0)
{
if (lean_obj_tag(v___y_1358_) == 1)
{
lean_object* v_val_1360_; lean_object* v___y_1361_; uint8_t v___y_1362_; 
v_val_1360_ = lean_ctor_get(v___y_1358_, 0);
lean_inc_n(v_val_1360_, 2);
lean_dec_ref_known(v___y_1358_, 1);
{
struct lean_results_1 _res = l_Lean_Grind_CommRing_Expr_toPolyM_x3f(v_val_1360_, v___x_1348_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
v___y_1361_ = _res.v0;
v___y_1362_ = _res.v1;
}
if (v___y_1362_ == 0)
{
if (lean_obj_tag(v___y_1361_) == 1)
{
lean_object* v_val_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1413_; 
v_val_1363_ = lean_ctor_get(v___y_1361_, 0);
v_isSharedCheck_1413_ = !lean_is_exclusive(v___y_1361_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1365_ = v___y_1361_;
v_isShared_1366_ = v_isSharedCheck_1413_;
goto v_resetjp_1364_;
}
else
{
lean_inc(v_val_1363_);
lean_dec(v___y_1361_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1413_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v___y_1367_; uint8_t v___y_1368_; 
lean_inc(v_val_1363_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0(v_val_1363_, v___x_1348_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
v___y_1367_ = _res.v0;
v___y_1368_ = _res.v1;
}
lean_dec_ref_known(v___x_1348_, 1);
if (v___y_1368_ == 0)
{
lean_object* v___y_1369_; uint8_t v___y_1370_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessLight___redArg(v___y_1367_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
v___y_1369_ = _res.v0;
v___y_1370_ = _res.v1;
}
if (v___y_1370_ == 0)
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1371_ = lean_obj_once(&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__0, &l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__0_once, _init_l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__0);
lean_inc(v___y_1369_);
v___x_1372_ = lean_grind_internalize(v___y_1369_, v___y_1355_, v___x_1371_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
if (lean_ptr_tag(v___x_1372_) == 0)
{
lean_object* v___y_1373_; uint8_t v___y_1374_; 
lean_dec_ref_known(v___x_1372_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_toPoly(v___y_1369_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
v___y_1373_ = _res.v0;
v___y_1374_ = _res.v1;
}
if (v___y_1374_ == 0)
{
uint8_t v___x_1382_; 
v___x_1382_ = l_Int_Internal_Linear_instBEqPoly_beq(v_p_1326_, v___y_1373_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; lean_object* v___y_1384_; uint8_t v___y_1385_; 
v___x_1383_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1383_, v___f_1343_, v_a_1327_);
v___y_1384_ = _res.v0;
v___y_1385_ = _res.v1;
}
if (v___y_1385_ == 0)
{
lean_object* v_toCold_1386_; lean_object* v_options_1387_; uint8_t v_hasTrace_1388_; 
lean_dec(v___y_1384_);
v_toCold_1386_ = lean_ctor_get(v_a_1335_, 0);
v_options_1387_ = lean_ctor_get(v_toCold_1386_, 2);
v_hasTrace_1388_ = lean_ctor_get_uint8(v_options_1387_, sizeof(void*)*1);
if (v_hasTrace_1388_ == 0)
{
lean_dec_ref(v_p_1326_);
goto v___jp_1375_;
}
else
{
lean_object* v_inheritedTraceOptions_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v___x_1392_; 
v_inheritedTraceOptions_1389_ = lean_ctor_get(v_toCold_1386_, 11);
v___x_1390_ = ((lean_object*)(l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__5));
v___x_1391_ = lean_obj_once(&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__8, &l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__8_once, _init_l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__8);
v___x_1392_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1389_, v_options_1387_, v___x_1391_);
if (v___x_1392_ == 0)
{
lean_dec_ref(v_p_1326_);
goto v___jp_1375_;
}
else
{
lean_object* v___y_1393_; uint8_t v___y_1394_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_pp___redArg(v_p_1326_, v_a_1327_, v_a_1335_);
v___y_1393_ = _res.v0;
v___y_1394_ = _res.v1;
}
if (v___y_1394_ == 0)
{
lean_object* v___y_1395_; uint8_t v___y_1396_; 
lean_inc(v___y_1373_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_pp___redArg(v___y_1373_, v_a_1327_, v_a_1335_);
v___y_1395_ = _res.v0;
v___y_1396_ = _res.v1;
}
if (v___y_1396_ == 0)
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___y_1400_; uint8_t v___y_1401_; 
v___x_1397_ = lean_obj_once(&l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__10, &l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__10_once, _init_l_Int_Internal_Linear_Poly_normCommRing_x3f___closed__10);
v___x_1398_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___y_1393_);
lean_ctor_set(v___x_1398_, 1, v___x_1397_);
v___x_1399_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1399_, 0, v___x_1398_);
lean_ctor_set(v___x_1399_, 1, v___y_1395_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg(v___x_1390_, v___x_1399_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
v___y_1400_ = _res.v0;
v___y_1401_ = _res.v1;
}
if (v___y_1401_ == 0)
{
lean_dec(v___y_1400_);
goto v___jp_1375_;
}
else
{
uint8_t v_tag_1402_; 
lean_dec(v___y_1373_);
lean_del_object(v___x_1365_);
lean_dec(v_val_1363_);
lean_dec(v_val_1360_);
v_tag_1402_ = 1;
struct lean_results_1 _res = {v___y_1400_, v_tag_1402_};
return _res;
}
}
else
{
uint8_t v_tag_1403_; 
lean_dec(v___y_1393_);
lean_dec(v___y_1373_);
lean_del_object(v___x_1365_);
lean_dec(v_val_1363_);
lean_dec(v_val_1360_);
v_tag_1403_ = 1;
struct lean_results_1 _res = {v___y_1395_, v_tag_1403_};
return _res;
}
}
else
{
uint8_t v_tag_1404_; 
lean_dec(v___y_1373_);
lean_del_object(v___x_1365_);
lean_dec(v_val_1363_);
lean_dec(v_val_1360_);
v_tag_1404_ = 1;
struct lean_results_1 _res = {v___y_1393_, v_tag_1404_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1405_; 
lean_dec(v___y_1373_);
lean_del_object(v___x_1365_);
lean_dec(v_val_1363_);
lean_dec(v_val_1360_);
lean_dec_ref(v_p_1326_);
v_tag_1405_ = 1;
struct lean_results_1 _res = {v___y_1384_, v_tag_1405_};
return _res;
}
}
else
{
lean_object* v___x_1406_; uint8_t v_tag_1407_; 
lean_dec(v___y_1373_);
lean_del_object(v___x_1365_);
lean_dec(v_val_1363_);
lean_dec(v_val_1360_);
lean_dec_ref(v___f_1343_);
lean_dec_ref(v_p_1326_);
v___x_1406_ = lean_box(0);
v_tag_1407_ = 0;
struct lean_results_1 _res = {v___x_1406_, v_tag_1407_};
return _res;
}
v___jp_1375_:
{
lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1379_; 
v___x_1376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1376_, 0, v_val_1363_);
lean_ctor_set(v___x_1376_, 1, v___y_1373_);
v___x_1377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1377_, 0, v_val_1360_);
lean_ctor_set(v___x_1377_, 1, v___x_1376_);
if (v_isShared_1366_ == 0)
{
lean_ctor_set(v___x_1365_, 0, v___x_1377_);
v___x_1379_ = v___x_1365_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v___x_1377_);
v___x_1379_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
uint8_t v_tag_1380_; 
v_tag_1380_ = 0;
struct lean_results_1 _res = {v___x_1379_, v_tag_1380_};
return _res;
}
}
}
else
{
uint8_t v_tag_1408_; 
lean_del_object(v___x_1365_);
lean_dec(v_val_1363_);
lean_dec(v_val_1360_);
lean_dec_ref(v___f_1343_);
lean_dec_ref(v_p_1326_);
v_tag_1408_ = 1;
struct lean_results_1 _res = {v___y_1373_, v_tag_1408_};
return _res;
}
}
else
{
lean_object* v_a_1409_; uint8_t v_tag_1410_; 
lean_dec(v___y_1369_);
lean_del_object(v___x_1365_);
lean_dec(v_val_1363_);
lean_dec(v_val_1360_);
lean_dec_ref(v___f_1343_);
lean_dec_ref(v_p_1326_);
v_a_1409_ = lean_ctor_get(v___x_1372_, 0);
lean_inc(v_a_1409_);
lean_dec_ref_known(v___x_1372_, 1);
v_tag_1410_ = 1;
struct lean_results_1 _res = {v_a_1409_, v_tag_1410_};
return _res;
}
}
else
{
uint8_t v_tag_1411_; 
lean_del_object(v___x_1365_);
lean_dec(v_val_1363_);
lean_dec(v_val_1360_);
lean_dec(v___y_1355_);
lean_dec_ref(v___f_1343_);
lean_dec_ref(v_p_1326_);
v_tag_1411_ = 1;
struct lean_results_1 _res = {v___y_1369_, v_tag_1411_};
return _res;
}
}
else
{
uint8_t v_tag_1412_; 
lean_del_object(v___x_1365_);
lean_dec(v_val_1363_);
lean_dec(v_val_1360_);
lean_dec(v___y_1355_);
lean_dec_ref(v___f_1343_);
lean_dec_ref(v_p_1326_);
v_tag_1412_ = 1;
struct lean_results_1 _res = {v___y_1367_, v_tag_1412_};
return _res;
}
}
}
else
{
lean_object* v___x_1414_; uint8_t v_tag_1415_; 
lean_dec(v___y_1361_);
lean_dec(v_val_1360_);
lean_dec(v___y_1355_);
lean_dec_ref_known(v___x_1348_, 1);
lean_dec_ref(v___f_1343_);
lean_dec_ref(v_p_1326_);
v___x_1414_ = lean_box(0);
v_tag_1415_ = 0;
struct lean_results_1 _res = {v___x_1414_, v_tag_1415_};
return _res;
}
}
else
{
uint8_t v_tag_1416_; 
lean_dec(v_val_1360_);
lean_dec(v___y_1355_);
lean_dec_ref_known(v___x_1348_, 1);
lean_dec_ref(v___f_1343_);
lean_dec_ref(v_p_1326_);
v_tag_1416_ = 1;
struct lean_results_1 _res = {v___y_1361_, v_tag_1416_};
return _res;
}
}
else
{
lean_object* v___x_1417_; uint8_t v_tag_1418_; 
lean_dec(v___y_1358_);
lean_dec(v___y_1355_);
lean_dec_ref_known(v___x_1348_, 1);
lean_dec_ref(v___f_1343_);
lean_dec_ref(v_p_1326_);
v___x_1417_ = lean_box(0);
v_tag_1418_ = 0;
struct lean_results_1 _res = {v___x_1417_, v_tag_1418_};
return _res;
}
}
else
{
uint8_t v_tag_1419_; 
lean_dec(v___y_1355_);
lean_dec_ref_known(v___x_1348_, 1);
lean_dec_ref(v___f_1343_);
lean_dec_ref(v_p_1326_);
v_tag_1419_ = 1;
struct lean_results_1 _res = {v___y_1358_, v_tag_1419_};
return _res;
}
}
else
{
uint8_t v_tag_1420_; 
lean_dec(v___y_1353_);
lean_dec_ref_known(v___x_1348_, 1);
lean_dec_ref(v___f_1343_);
lean_dec(v___y_1338_);
lean_dec_ref(v_p_1326_);
v_tag_1420_ = 1;
struct lean_results_1 _res = {v___y_1355_, v_tag_1420_};
return _res;
}
}
else
{
uint8_t v_tag_1421_; 
lean_dec_ref_known(v___x_1348_, 1);
lean_dec_ref(v___f_1343_);
lean_dec(v___y_1338_);
lean_dec_ref(v_p_1326_);
v_tag_1421_ = 1;
struct lean_results_1 _res = {v___y_1353_, v_tag_1421_};
return _res;
}
}
else
{
uint8_t v_tag_1422_; 
lean_dec_ref_known(v___x_1348_, 1);
lean_dec_ref(v___f_1343_);
lean_dec(v___y_1338_);
lean_dec_ref(v_p_1326_);
v_tag_1422_ = 1;
struct lean_results_1 _res = {v___y_1351_, v_tag_1422_};
return _res;
}
}
else
{
uint8_t v_tag_1423_; 
lean_dec_ref_known(v___x_1348_, 1);
lean_dec_ref(v___f_1343_);
lean_dec(v___y_1338_);
lean_dec_ref(v_p_1326_);
v_tag_1423_ = 1;
struct lean_results_1 _res = {v___y_1349_, v_tag_1423_};
return _res;
}
}
else
{
lean_object* v___x_1424_; uint8_t v_tag_1425_; 
lean_dec(v___y_1344_);
lean_dec_ref(v___f_1343_);
lean_dec(v___y_1338_);
lean_dec_ref(v_p_1326_);
v___x_1424_ = lean_box(0);
v_tag_1425_ = 0;
struct lean_results_1 _res = {v___x_1424_, v_tag_1425_};
return _res;
}
}
else
{
uint8_t v_tag_1426_; 
lean_dec_ref(v___f_1343_);
lean_dec(v___y_1338_);
lean_dec_ref(v_p_1326_);
v_tag_1426_ = 1;
struct lean_results_1 _res = {v___y_1344_, v_tag_1426_};
return _res;
}
}
}
else
{
uint8_t v_tag_1427_; 
lean_dec_ref(v_p_1326_);
v_tag_1427_ = 1;
struct lean_results_1 _res = {v___y_1338_, v_tag_1427_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_normCommRing_x3f___boxed(lean_object* v_p_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_){
_start:
{
lean_object* v_res_1440_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_normCommRing_x3f(v_p_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_);
v_res_1440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1440_, 0, _res.v0);
}
lean_dec(v_a_1438_);
lean_dec_ref(v_a_1437_);
lean_dec(v_a_1436_);
lean_dec_ref(v_a_1435_);
lean_dec(v_a_1434_);
lean_dec_ref(v_a_1433_);
lean_dec(v_a_1432_);
lean_dec_ref(v_a_1431_);
lean_dec(v_a_1430_);
lean_dec(v_a_1429_);
return v_res_1440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1(lean_object* v_cls_1441_, lean_object* v_msg_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_){
_start:
{
return l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___redArg(v_cls_1441_, v_msg_1442_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1___boxed(lean_object* v_cls_1457_, lean_object* v_msg_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
lean_object* v_res_1471_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__1(v_cls_1457_, v_msg_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
v_res_1471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1471_, 0, _res.v0);
}
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec_ref(v___y_1466_);
lean_dec(v___y_1465_);
lean_dec_ref(v___y_1464_);
lean_dec(v___y_1463_);
lean_dec_ref(v___y_1462_);
lean_dec(v___y_1461_);
lean_dec(v___y_1460_);
lean_dec_ref(v___y_1459_);
return v_res_1471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11(lean_object* v_00_u03b1_1472_, lean_object* v_msg_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11___redArg(v_msg_1473_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11___boxed(lean_object* v_00_u03b1_1488_, lean_object* v_msg_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_){
_start:
{
lean_object* v_res_1502_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_getNegFn___at___00Lean_Meta_Sym_Arith_denoteNum___at___00Lean_Meta_Sym_Arith_denotePoly___at___00Int_Internal_Linear_Poly_normCommRing_x3f_spec__0_spec__0_spec__1_spec__4_spec__7_spec__11(v_00_u03b1_1488_, v_msg_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_);
v_res_1502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1502_, 0, _res.v0);
}
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
lean_dec(v___y_1492_);
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
return v_res_1502_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_DenoteExpr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_DenoteExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_DenoteExpr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_DenoteExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SafePoly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_CommRing(builtin);
}
#ifdef __cplusplus
}
#endif
