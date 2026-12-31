// Lean compiler output
// Module: Lean.Meta.Offset
// Imports: public import Lean.Data.LBool public import Lean.Meta.Basic import Lean.Meta.NatInstTesters import Lean.Util.SafeExponentiation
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
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHAddNat___redArg(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHSubNat___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHMulNat___redArg(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHDivNat___redArg(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHModNat___redArg(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstHPowNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_checkExponent(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstPowNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstAddNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstSubNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstMulNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstDivNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstModNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstNatPowNat___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstOfNatNat___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Nat_mkInstHAdd;
extern lean_object* l_Lean_Nat_mkInstAdd;
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isExprDefEqAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_is_expr_def_eq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Bool_toLBool(uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_mkNatAdd(lean_object*, lean_object*);
lean_object* l_OptionT_lift___redArg___lam__0(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_pure(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instMonadMCtxMetaM;
lean_object* l_OptionT_lift(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadMCtxOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instantiateMVars___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__1;
static const lean_closure_object l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_OptionT_lift___redArg___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__4_value)} };
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_evalNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Meta_evalNat___closed__0 = (const lean_object*)&l_Lean_Meta_evalNat___closed__0_value;
static const lean_string_object l_Lean_Meta_evalNat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l_Lean_Meta_evalNat___closed__1 = (const lean_object*)&l_Lean_Meta_evalNat___closed__1_value;
static const lean_ctor_object l_Lean_Meta_evalNat___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_evalNat___closed__2 = (const lean_object*)&l_Lean_Meta_evalNat___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_evalNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 165, 73, 246, 125, 40, 156, 223)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__1 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "pow"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__2 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_evalNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 64, 52, 77, 166, 227, 131, 174)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__3 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mod"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__4 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_evalNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__4_value),LEAN_SCALAR_PTR_LITERAL(244, 133, 16, 0, 168, 19, 182, 179)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__5 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "div"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__6 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_evalNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__6_value),LEAN_SCALAR_PTR_LITERAL(67, 67, 214, 176, 223, 68, 36, 94)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__7 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mul"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__8 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_evalNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__8_value),LEAN_SCALAR_PTR_LITERAL(124, 230, 50, 167, 103, 237, 136, 198)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__9 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sub"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__10 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_evalNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__10_value),LEAN_SCALAR_PTR_LITERAL(9, 137, 41, 185, 216, 152, 145, 196)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__11 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "add"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__12 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_evalNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__12_value),LEAN_SCALAR_PTR_LITERAL(210, 189, 86, 121, 130, 22, 242, 236)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__13 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__15 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__15_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__14 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__14_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__15_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__16 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "NatPow"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__17 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__17_value),LEAN_SCALAR_PTR_LITERAL(36, 252, 247, 75, 236, 16, 44, 32)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__2_value),LEAN_SCALAR_PTR_LITERAL(16, 205, 190, 14, 49, 232, 28, 251)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__18 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__18_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Mod"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__19 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__19_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__19_value),LEAN_SCALAR_PTR_LITERAL(141, 157, 192, 123, 66, 123, 34, 2)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__20_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__4_value),LEAN_SCALAR_PTR_LITERAL(26, 140, 125, 94, 9, 215, 242, 2)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__20 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Div"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__21 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__21_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__21_value),LEAN_SCALAR_PTR_LITERAL(153, 247, 56, 19, 64, 245, 190, 87)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__22_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__6_value),LEAN_SCALAR_PTR_LITERAL(25, 78, 24, 213, 240, 238, 239, 80)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__22 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__22_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Mul"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__23 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__23_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__23_value),LEAN_SCALAR_PTR_LITERAL(155, 25, 183, 66, 31, 85, 84, 65)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__24_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__8_value),LEAN_SCALAR_PTR_LITERAL(124, 210, 233, 157, 130, 57, 249, 157)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__24 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__24_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sub"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__25 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__25_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__25_value),LEAN_SCALAR_PTR_LITERAL(203, 50, 219, 228, 204, 142, 182, 246)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__26_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__10_value),LEAN_SCALAR_PTR_LITERAL(153, 170, 154, 227, 136, 99, 108, 193)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__26 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__26_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Add"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__27 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__27_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__27_value),LEAN_SCALAR_PTR_LITERAL(123, 91, 0, 102, 155, 93, 69, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__28_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__12_value),LEAN_SCALAR_PTR_LITERAL(50, 34, 112, 179, 66, 45, 192, 92)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__28 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__28_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Pow"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__29 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__29_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__30_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__29_value),LEAN_SCALAR_PTR_LITERAL(237, 192, 51, 134, 187, 116, 61, 36)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__30_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__2_value),LEAN_SCALAR_PTR_LITERAL(141, 55, 159, 71, 164, 58, 139, 47)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__30 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__30_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__32 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__32_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__31 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__31_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__33_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__31_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__33_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__32_value),LEAN_SCALAR_PTR_LITERAL(32, 63, 208, 57, 56, 184, 164, 144)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__33 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__33_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__35 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__35_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__34 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__34_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__34_value),LEAN_SCALAR_PTR_LITERAL(93, 4, 3, 35, 188, 254, 191, 190)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__36_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__35_value),LEAN_SCALAR_PTR_LITERAL(120, 199, 142, 238, 9, 44, 94, 134)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__36 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__36_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__38 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__38_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__37 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__37_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__39_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__37_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__39_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__38_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__39 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__39_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__41 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__41_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__40 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__40_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__42_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__40_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__42_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__41_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__42 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__42_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__44 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__44_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__43 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__43_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__45_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__43_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__45_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__44_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__45 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__45_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__47 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__47_value;
static const lean_string_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__46 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__46_value;
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__48_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__46_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__48_value_aux_0),((lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__47_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__48 = (const lean_object*)&l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__48_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_evalPow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_evalPow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchesInstance___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchesInstance___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchesInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchesInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isOffset_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_getOffset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_getOffset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isOffset_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_isNatZero(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_isNatZero___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkOffset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkOffset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isDefEqOffset___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isDefEqOffset___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isDefEqOffset___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isDefEqOffset___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_isDefEqOffset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_evalNat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Meta_isDefEqOffset___closed__0 = (const lean_object*)&l_Lean_Meta_isDefEqOffset___closed__0_value;
static lean_once_cell_t l_Lean_Meta_isDefEqOffset___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_isDefEqOffset___closed__1;
static const lean_closure_object l_Lean_Meta_isDefEqOffset___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_isDefEqOffset___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_isDefEqOffset___closed__2 = (const lean_object*)&l_Lean_Meta_isDefEqOffset___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isDefEqOffset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isDefEqOffset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_instMonadEIO___redArg();
return v___x_1_;
}
}
static lean_object* _init_l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_obj_once(&l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__0, &l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__0_once, _init_l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__0);
v___x_3_ = l_StateRefT_x27_instMonad___redArg(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg(lean_object* v_e_10_, lean_object* v_k_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_){
_start:
{
lean_object* v___x_17_; lean_object* v_toApplicative_18_; lean_object* v_toFunctor_19_; lean_object* v_toSeq_20_; lean_object* v_toSeqLeft_21_; lean_object* v_toSeqRight_22_; lean_object* v___f_23_; lean_object* v___f_24_; lean_object* v___f_25_; lean_object* v___f_26_; lean_object* v___x_27_; lean_object* v___f_28_; lean_object* v___f_29_; lean_object* v___f_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v_toApplicative_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_92_; 
v___x_17_ = lean_obj_once(&l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__1, &l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__1_once, _init_l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__1);
v_toApplicative_18_ = lean_ctor_get(v___x_17_, 0);
v_toFunctor_19_ = lean_ctor_get(v_toApplicative_18_, 0);
v_toSeq_20_ = lean_ctor_get(v_toApplicative_18_, 2);
v_toSeqLeft_21_ = lean_ctor_get(v_toApplicative_18_, 3);
v_toSeqRight_22_ = lean_ctor_get(v_toApplicative_18_, 4);
v___f_23_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__2));
v___f_24_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_19_, 2);
v___f_25_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_25_, 0, v_toFunctor_19_);
v___f_26_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_26_, 0, v_toFunctor_19_);
v___x_27_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_27_, 0, v___f_25_);
lean_ctor_set(v___x_27_, 1, v___f_26_);
lean_inc(v_toSeqRight_22_);
v___f_28_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_28_, 0, v_toSeqRight_22_);
lean_inc(v_toSeqLeft_21_);
v___f_29_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_29_, 0, v_toSeqLeft_21_);
lean_inc(v_toSeq_20_);
v___f_30_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_30_, 0, v_toSeq_20_);
v___x_31_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_31_, 0, v___x_27_);
lean_ctor_set(v___x_31_, 1, v___f_23_);
lean_ctor_set(v___x_31_, 2, v___f_30_);
lean_ctor_set(v___x_31_, 3, v___f_29_);
lean_ctor_set(v___x_31_, 4, v___f_28_);
v___x_32_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_32_, 0, v___x_31_);
lean_ctor_set(v___x_32_, 1, v___f_24_);
v___x_33_ = l_StateRefT_x27_instMonad___redArg(v___x_32_);
v_toApplicative_34_ = lean_ctor_get(v___x_33_, 0);
v_isSharedCheck_92_ = !lean_is_exclusive(v___x_33_);
if (v_isSharedCheck_92_ == 0)
{
lean_object* v_unused_93_; 
v_unused_93_ = lean_ctor_get(v___x_33_, 1);
lean_dec(v_unused_93_);
v___x_36_ = v___x_33_;
v_isShared_37_ = v_isSharedCheck_92_;
goto v_resetjp_35_;
}
else
{
lean_inc(v_toApplicative_34_);
lean_dec(v___x_33_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_92_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
lean_object* v_toFunctor_38_; lean_object* v_toSeq_39_; lean_object* v_toSeqLeft_40_; lean_object* v_toSeqRight_41_; lean_object* v___x_43_; uint8_t v_isShared_44_; uint8_t v_isSharedCheck_90_; 
v_toFunctor_38_ = lean_ctor_get(v_toApplicative_34_, 0);
v_toSeq_39_ = lean_ctor_get(v_toApplicative_34_, 2);
v_toSeqLeft_40_ = lean_ctor_get(v_toApplicative_34_, 3);
v_toSeqRight_41_ = lean_ctor_get(v_toApplicative_34_, 4);
v_isSharedCheck_90_ = !lean_is_exclusive(v_toApplicative_34_);
if (v_isSharedCheck_90_ == 0)
{
lean_object* v_unused_91_; 
v_unused_91_ = lean_ctor_get(v_toApplicative_34_, 1);
lean_dec(v_unused_91_);
v___x_43_ = v_toApplicative_34_;
v_isShared_44_ = v_isSharedCheck_90_;
goto v_resetjp_42_;
}
else
{
lean_inc(v_toSeqRight_41_);
lean_inc(v_toSeqLeft_40_);
lean_inc(v_toSeq_39_);
lean_inc(v_toFunctor_38_);
lean_dec(v_toApplicative_34_);
v___x_43_ = lean_box(0);
v_isShared_44_ = v_isSharedCheck_90_;
goto v_resetjp_42_;
}
v_resetjp_42_:
{
lean_object* v___f_45_; lean_object* v___f_46_; lean_object* v___f_47_; lean_object* v___f_48_; lean_object* v___x_49_; lean_object* v___f_50_; lean_object* v___f_51_; lean_object* v___f_52_; lean_object* v___x_54_; 
v___f_45_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__4));
v___f_46_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__5));
lean_inc_ref(v_toFunctor_38_);
v___f_47_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_47_, 0, v_toFunctor_38_);
v___f_48_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_48_, 0, v_toFunctor_38_);
v___x_49_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_49_, 0, v___f_47_);
lean_ctor_set(v___x_49_, 1, v___f_48_);
v___f_50_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_50_, 0, v_toSeqRight_41_);
v___f_51_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_51_, 0, v_toSeqLeft_40_);
v___f_52_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_52_, 0, v_toSeq_39_);
if (v_isShared_44_ == 0)
{
lean_ctor_set(v___x_43_, 4, v___f_50_);
lean_ctor_set(v___x_43_, 3, v___f_51_);
lean_ctor_set(v___x_43_, 2, v___f_52_);
lean_ctor_set(v___x_43_, 1, v___f_45_);
lean_ctor_set(v___x_43_, 0, v___x_49_);
v___x_54_ = v___x_43_;
goto v_reusejp_53_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v___x_49_);
lean_ctor_set(v_reuseFailAlloc_89_, 1, v___f_45_);
lean_ctor_set(v_reuseFailAlloc_89_, 2, v___f_52_);
lean_ctor_set(v_reuseFailAlloc_89_, 3, v___f_51_);
lean_ctor_set(v_reuseFailAlloc_89_, 4, v___f_50_);
v___x_54_ = v_reuseFailAlloc_89_;
goto v_reusejp_53_;
}
v_reusejp_53_:
{
lean_object* v___x_56_; 
if (v_isShared_37_ == 0)
{
lean_ctor_set(v___x_36_, 1, v___f_46_);
lean_ctor_set(v___x_36_, 0, v___x_54_);
v___x_56_ = v___x_36_;
goto v_reusejp_55_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v___x_54_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v___f_46_);
v___x_56_ = v_reuseFailAlloc_88_;
goto v_reusejp_55_;
}
v_reusejp_55_:
{
lean_object* v___f_57_; lean_object* v___f_58_; lean_object* v___f_59_; lean_object* v___f_60_; lean_object* v___f_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v_getMCtx_68_; lean_object* v_modifyMCtx_69_; lean_object* v___x_70_; lean_object* v___f_71_; lean_object* v___f_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_229__overap_75_; lean_object* v___x_76_; 
lean_inc_ref_n(v___x_56_, 7);
v___f_57_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_57_, 0, v___x_56_);
v___f_58_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_58_, 0, v___x_56_);
v___f_59_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__6), 5, 1);
lean_closure_set(v___f_59_, 0, v___x_56_);
v___f_60_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_60_, 0, v___x_56_);
v___f_61_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__11), 5, 1);
lean_closure_set(v___f_61_, 0, v___x_56_);
v___x_62_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_62_, 0, v___f_57_);
lean_ctor_set(v___x_62_, 1, v___f_58_);
v___x_63_ = lean_alloc_closure((void*)(l_OptionT_pure), 4, 2);
lean_closure_set(v___x_63_, 0, lean_box(0));
lean_closure_set(v___x_63_, 1, v___x_56_);
v___x_64_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_64_, 0, v___x_62_);
lean_ctor_set(v___x_64_, 1, v___x_63_);
lean_ctor_set(v___x_64_, 2, v___f_59_);
lean_ctor_set(v___x_64_, 3, v___f_60_);
lean_ctor_set(v___x_64_, 4, v___f_61_);
v___x_65_ = lean_alloc_closure((void*)(l_OptionT_bind), 6, 2);
lean_closure_set(v___x_65_, 0, lean_box(0));
lean_closure_set(v___x_65_, 1, v___x_56_);
v___x_66_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_66_, 0, v___x_64_);
lean_ctor_set(v___x_66_, 1, v___x_65_);
v___x_67_ = l_Lean_Meta_instMonadMCtxMetaM;
v_getMCtx_68_ = lean_ctor_get(v___x_67_, 0);
v_modifyMCtx_69_ = lean_ctor_get(v___x_67_, 1);
v___x_70_ = lean_alloc_closure((void*)(l_OptionT_lift), 4, 2);
lean_closure_set(v___x_70_, 0, lean_box(0));
lean_closure_set(v___x_70_, 1, v___x_56_);
lean_inc(v_modifyMCtx_69_);
v___f_71_ = lean_alloc_closure((void*)(l_Lean_instMonadMCtxOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_71_, 0, v_modifyMCtx_69_);
lean_closure_set(v___f_71_, 1, v___x_70_);
v___f_72_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__6));
lean_inc(v_getMCtx_68_);
v___x_73_ = lean_alloc_closure((void*)(l_Lean_Meta_instMonadMetaM___lam__1___boxed), 9, 4);
lean_closure_set(v___x_73_, 0, lean_box(0));
lean_closure_set(v___x_73_, 1, lean_box(0));
lean_closure_set(v___x_73_, 2, v_getMCtx_68_);
lean_closure_set(v___x_73_, 3, v___f_72_);
v___x_74_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_74_, 0, v___x_73_);
lean_ctor_set(v___x_74_, 1, v___f_71_);
v___x_229__overap_75_ = l_Lean_instantiateMVars___redArg(v___x_66_, v___x_74_, v_e_10_);
lean_inc(v_a_15_);
lean_inc_ref(v_a_14_);
lean_inc(v_a_13_);
lean_inc_ref(v_a_12_);
v___x_76_ = lean_apply_5(v___x_229__overap_75_, v_a_12_, v_a_13_, v_a_14_, v_a_15_, lean_box(0));
if (lean_obj_tag(v___x_76_) == 0)
{
lean_object* v_a_77_; 
v_a_77_ = lean_ctor_get(v___x_76_, 0);
lean_inc(v_a_77_);
lean_dec_ref_known(v___x_76_, 1);
if (!lean_is_scalar(v_a_77_))
{
lean_object* v_val_80_; lean_object* v___x_81_; uint8_t v___x_82_; 
v_val_80_ = lean_ctor_get(v_a_77_, 0);
lean_inc(v_val_80_);
lean_dec_ref_known(v_a_77_, 1);
v___x_81_ = l_Lean_Expr_getAppFn(v_val_80_);
v___x_82_ = l_Lean_Expr_isMVar(v___x_81_);
lean_dec_ref(v___x_81_);
if (v___x_82_ == 0)
{
lean_object* v___x_83_; 
lean_inc(v_a_15_);
lean_inc_ref(v_a_14_);
lean_inc(v_a_13_);
lean_inc_ref(v_a_12_);
v___x_83_ = lean_apply_6(v_k_11_, v_val_80_, v_a_12_, v_a_13_, v_a_14_, v_a_15_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_83_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_83_);
lean_dec_ref(v___x_83_);
return _res;
}
else
{
lean_object* v___x_84_; uint8_t v_tag_85_; 
lean_dec(v_val_80_);
lean_dec_ref(v_k_11_);
v___x_84_ = lean_box(0);
v_tag_85_ = 0;
struct lean_results_1 _res = {v___x_84_, v_tag_85_};
return _res;
}
}
else
{
lean_object* v___x_78_; uint8_t v_tag_79_; 
lean_dec_ref(v_k_11_);
v___x_78_ = lean_box(0);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_79_};
return _res;
}
}
else
{
lean_object* v_a_86_; uint8_t v_tag_87_; 
lean_dec_ref(v_k_11_);
v_a_86_ = lean_ctor_get(v___x_76_, 0);
lean_inc(v_a_86_);
lean_dec_ref_known(v___x_76_, 1);
v_tag_87_ = 1;
struct lean_results_1 _res = {v_a_86_, v_tag_87_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___boxed(lean_object* v_e_94_, lean_object* v_k_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_){
_start:
{
lean_object* v_res_101_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg(v_e_94_, v_k_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_);
v_res_101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_101_, 0, _res.v0);
}
lean_dec(v_a_99_);
lean_dec_ref(v_a_98_);
lean_dec(v_a_97_);
lean_dec_ref(v_a_96_);
return v_res_101_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars(lean_object* v_00_u03b1_102_, lean_object* v_e_103_, lean_object* v_k_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_){
_start:
{
lean_object* v___x_110_; lean_object* v_toApplicative_111_; lean_object* v_toFunctor_112_; lean_object* v_toSeq_113_; lean_object* v_toSeqLeft_114_; lean_object* v_toSeqRight_115_; lean_object* v___f_116_; lean_object* v___f_117_; lean_object* v___f_118_; lean_object* v___f_119_; lean_object* v___x_120_; lean_object* v___f_121_; lean_object* v___f_122_; lean_object* v___f_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v_toApplicative_127_; lean_object* v___x_129_; uint8_t v_isShared_130_; uint8_t v_isSharedCheck_185_; 
v___x_110_ = lean_obj_once(&l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__1, &l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__1_once, _init_l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__1);
v_toApplicative_111_ = lean_ctor_get(v___x_110_, 0);
v_toFunctor_112_ = lean_ctor_get(v_toApplicative_111_, 0);
v_toSeq_113_ = lean_ctor_get(v_toApplicative_111_, 2);
v_toSeqLeft_114_ = lean_ctor_get(v_toApplicative_111_, 3);
v_toSeqRight_115_ = lean_ctor_get(v_toApplicative_111_, 4);
v___f_116_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__2));
v___f_117_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_112_, 2);
v___f_118_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_118_, 0, v_toFunctor_112_);
v___f_119_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_119_, 0, v_toFunctor_112_);
v___x_120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_120_, 0, v___f_118_);
lean_ctor_set(v___x_120_, 1, v___f_119_);
lean_inc(v_toSeqRight_115_);
v___f_121_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_121_, 0, v_toSeqRight_115_);
lean_inc(v_toSeqLeft_114_);
v___f_122_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_122_, 0, v_toSeqLeft_114_);
lean_inc(v_toSeq_113_);
v___f_123_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_123_, 0, v_toSeq_113_);
v___x_124_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_124_, 0, v___x_120_);
lean_ctor_set(v___x_124_, 1, v___f_116_);
lean_ctor_set(v___x_124_, 2, v___f_123_);
lean_ctor_set(v___x_124_, 3, v___f_122_);
lean_ctor_set(v___x_124_, 4, v___f_121_);
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v___f_117_);
v___x_126_ = l_StateRefT_x27_instMonad___redArg(v___x_125_);
v_toApplicative_127_ = lean_ctor_get(v___x_126_, 0);
v_isSharedCheck_185_ = !lean_is_exclusive(v___x_126_);
if (v_isSharedCheck_185_ == 0)
{
lean_object* v_unused_186_; 
v_unused_186_ = lean_ctor_get(v___x_126_, 1);
lean_dec(v_unused_186_);
v___x_129_ = v___x_126_;
v_isShared_130_ = v_isSharedCheck_185_;
goto v_resetjp_128_;
}
else
{
lean_inc(v_toApplicative_127_);
lean_dec(v___x_126_);
v___x_129_ = lean_box(0);
v_isShared_130_ = v_isSharedCheck_185_;
goto v_resetjp_128_;
}
v_resetjp_128_:
{
lean_object* v_toFunctor_131_; lean_object* v_toSeq_132_; lean_object* v_toSeqLeft_133_; lean_object* v_toSeqRight_134_; lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_183_; 
v_toFunctor_131_ = lean_ctor_get(v_toApplicative_127_, 0);
v_toSeq_132_ = lean_ctor_get(v_toApplicative_127_, 2);
v_toSeqLeft_133_ = lean_ctor_get(v_toApplicative_127_, 3);
v_toSeqRight_134_ = lean_ctor_get(v_toApplicative_127_, 4);
v_isSharedCheck_183_ = !lean_is_exclusive(v_toApplicative_127_);
if (v_isSharedCheck_183_ == 0)
{
lean_object* v_unused_184_; 
v_unused_184_ = lean_ctor_get(v_toApplicative_127_, 1);
lean_dec(v_unused_184_);
v___x_136_ = v_toApplicative_127_;
v_isShared_137_ = v_isSharedCheck_183_;
goto v_resetjp_135_;
}
else
{
lean_inc(v_toSeqRight_134_);
lean_inc(v_toSeqLeft_133_);
lean_inc(v_toSeq_132_);
lean_inc(v_toFunctor_131_);
lean_dec(v_toApplicative_127_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_183_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v___f_138_; lean_object* v___f_139_; lean_object* v___f_140_; lean_object* v___f_141_; lean_object* v___x_142_; lean_object* v___f_143_; lean_object* v___f_144_; lean_object* v___f_145_; lean_object* v___x_147_; 
v___f_138_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__4));
v___f_139_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__5));
lean_inc_ref(v_toFunctor_131_);
v___f_140_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_140_, 0, v_toFunctor_131_);
v___f_141_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_141_, 0, v_toFunctor_131_);
v___x_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_142_, 0, v___f_140_);
lean_ctor_set(v___x_142_, 1, v___f_141_);
v___f_143_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_143_, 0, v_toSeqRight_134_);
v___f_144_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_144_, 0, v_toSeqLeft_133_);
v___f_145_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_145_, 0, v_toSeq_132_);
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 4, v___f_143_);
lean_ctor_set(v___x_136_, 3, v___f_144_);
lean_ctor_set(v___x_136_, 2, v___f_145_);
lean_ctor_set(v___x_136_, 1, v___f_138_);
lean_ctor_set(v___x_136_, 0, v___x_142_);
v___x_147_ = v___x_136_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v___x_142_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v___f_138_);
lean_ctor_set(v_reuseFailAlloc_182_, 2, v___f_145_);
lean_ctor_set(v_reuseFailAlloc_182_, 3, v___f_144_);
lean_ctor_set(v_reuseFailAlloc_182_, 4, v___f_143_);
v___x_147_ = v_reuseFailAlloc_182_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
lean_object* v___x_149_; 
if (v_isShared_130_ == 0)
{
lean_ctor_set(v___x_129_, 1, v___f_139_);
lean_ctor_set(v___x_129_, 0, v___x_147_);
v___x_149_ = v___x_129_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v___x_147_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v___f_139_);
v___x_149_ = v_reuseFailAlloc_181_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
lean_object* v___f_150_; lean_object* v___f_151_; lean_object* v___f_152_; lean_object* v___f_153_; lean_object* v___f_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v_getMCtx_161_; lean_object* v_modifyMCtx_162_; lean_object* v___x_163_; lean_object* v___f_164_; lean_object* v___f_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_271__overap_168_; lean_object* v___x_169_; 
lean_inc_ref_n(v___x_149_, 7);
v___f_150_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_150_, 0, v___x_149_);
v___f_151_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_151_, 0, v___x_149_);
v___f_152_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__6), 5, 1);
lean_closure_set(v___f_152_, 0, v___x_149_);
v___f_153_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_153_, 0, v___x_149_);
v___f_154_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__11), 5, 1);
lean_closure_set(v___f_154_, 0, v___x_149_);
v___x_155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_155_, 0, v___f_150_);
lean_ctor_set(v___x_155_, 1, v___f_151_);
v___x_156_ = lean_alloc_closure((void*)(l_OptionT_pure), 4, 2);
lean_closure_set(v___x_156_, 0, lean_box(0));
lean_closure_set(v___x_156_, 1, v___x_149_);
v___x_157_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_157_, 0, v___x_155_);
lean_ctor_set(v___x_157_, 1, v___x_156_);
lean_ctor_set(v___x_157_, 2, v___f_152_);
lean_ctor_set(v___x_157_, 3, v___f_153_);
lean_ctor_set(v___x_157_, 4, v___f_154_);
v___x_158_ = lean_alloc_closure((void*)(l_OptionT_bind), 6, 2);
lean_closure_set(v___x_158_, 0, lean_box(0));
lean_closure_set(v___x_158_, 1, v___x_149_);
v___x_159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_159_, 0, v___x_157_);
lean_ctor_set(v___x_159_, 1, v___x_158_);
v___x_160_ = l_Lean_Meta_instMonadMCtxMetaM;
v_getMCtx_161_ = lean_ctor_get(v___x_160_, 0);
v_modifyMCtx_162_ = lean_ctor_get(v___x_160_, 1);
v___x_163_ = lean_alloc_closure((void*)(l_OptionT_lift), 4, 2);
lean_closure_set(v___x_163_, 0, lean_box(0));
lean_closure_set(v___x_163_, 1, v___x_149_);
lean_inc(v_modifyMCtx_162_);
v___f_164_ = lean_alloc_closure((void*)(l_Lean_instMonadMCtxOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_164_, 0, v_modifyMCtx_162_);
lean_closure_set(v___f_164_, 1, v___x_163_);
v___f_165_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___redArg___closed__6));
lean_inc(v_getMCtx_161_);
v___x_166_ = lean_alloc_closure((void*)(l_Lean_Meta_instMonadMetaM___lam__1___boxed), 9, 4);
lean_closure_set(v___x_166_, 0, lean_box(0));
lean_closure_set(v___x_166_, 1, lean_box(0));
lean_closure_set(v___x_166_, 2, v_getMCtx_161_);
lean_closure_set(v___x_166_, 3, v___f_165_);
v___x_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_167_, 0, v___x_166_);
lean_ctor_set(v___x_167_, 1, v___f_164_);
v___x_271__overap_168_ = l_Lean_instantiateMVars___redArg(v___x_159_, v___x_167_, v_e_103_);
lean_inc(v_a_108_);
lean_inc_ref(v_a_107_);
lean_inc(v_a_106_);
lean_inc_ref(v_a_105_);
v___x_169_ = lean_apply_5(v___x_271__overap_168_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, lean_box(0));
if (lean_obj_tag(v___x_169_) == 0)
{
lean_object* v_a_170_; 
v_a_170_ = lean_ctor_get(v___x_169_, 0);
lean_inc(v_a_170_);
lean_dec_ref_known(v___x_169_, 1);
if (!lean_is_scalar(v_a_170_))
{
lean_object* v_val_173_; lean_object* v___x_174_; uint8_t v___x_175_; 
v_val_173_ = lean_ctor_get(v_a_170_, 0);
lean_inc(v_val_173_);
lean_dec_ref_known(v_a_170_, 1);
v___x_174_ = l_Lean_Expr_getAppFn(v_val_173_);
v___x_175_ = l_Lean_Expr_isMVar(v___x_174_);
lean_dec_ref(v___x_174_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; 
lean_inc(v_a_108_);
lean_inc_ref(v_a_107_);
lean_inc(v_a_106_);
lean_inc_ref(v_a_105_);
v___x_176_ = lean_apply_6(v_k_104_, v_val_173_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_176_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_176_);
lean_dec_ref(v___x_176_);
return _res;
}
else
{
lean_object* v___x_177_; uint8_t v_tag_178_; 
lean_dec(v_val_173_);
lean_dec_ref(v_k_104_);
v___x_177_ = lean_box(0);
v_tag_178_ = 0;
struct lean_results_1 _res = {v___x_177_, v_tag_178_};
return _res;
}
}
else
{
lean_object* v___x_171_; uint8_t v_tag_172_; 
lean_dec_ref(v_k_104_);
v___x_171_ = lean_box(0);
v_tag_172_ = 0;
struct lean_results_1 _res = {v___x_171_, v_tag_172_};
return _res;
}
}
else
{
lean_object* v_a_179_; uint8_t v_tag_180_; 
lean_dec_ref(v_k_104_);
v_a_179_ = lean_ctor_get(v___x_169_, 0);
lean_inc(v_a_179_);
lean_dec_ref_known(v___x_169_, 1);
v_tag_180_ = 1;
struct lean_results_1 _res = {v_a_179_, v_tag_180_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars___boxed(lean_object* v_00_u03b1_187_, lean_object* v_e_188_, lean_object* v_k_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_){
_start:
{
lean_object* v_res_195_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Offset_0__Lean_Meta_withInstantiatedMVars(v_00_u03b1_187_, v_e_188_, v_k_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_);
v_res_195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_195_, 0, _res.v0);
}
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
lean_dec(v_a_191_);
lean_dec_ref(v_a_190_);
return v_res_195_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit(lean_object* v_e_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_){
_start:
{
lean_object* v___y_300_; uint8_t v___y_301_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_291_, v_a_293_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_302_ = l_Lean_Expr_cleanupAnnotations(v___y_300_);
lean_dec(v___y_300_);
v___x_303_ = l_Lean_Expr_isApp(v___x_302_);
if (v___x_303_ == 0)
{
lean_dec_ref(v___x_302_);
goto v___jp_297_;
}
else
{
lean_object* v_arg_304_; lean_object* v___x_305_; lean_object* v___x_306_; uint8_t v___x_307_; 
v_arg_304_ = lean_ctor_get(v___x_302_, 1);
lean_inc_ref(v_arg_304_);
v___x_305_ = l_Lean_Expr_appFnCleanup___redArg(v___x_302_);
lean_dec_ref(v___x_302_);
v___x_306_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__1));
v___x_307_ = l_Lean_Expr_isConstOf(v___x_305_, v___x_306_);
if (v___x_307_ == 0)
{
uint8_t v___x_308_; 
v___x_308_ = l_Lean_Expr_isApp(v___x_305_);
if (v___x_308_ == 0)
{
lean_dec_ref(v___x_305_);
lean_dec_ref(v_arg_304_);
goto v___jp_297_;
}
else
{
lean_object* v_arg_309_; lean_object* v___x_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v_arg_309_ = lean_ctor_get(v___x_305_, 1);
lean_inc_ref(v_arg_309_);
v___x_310_ = l_Lean_Expr_appFnCleanup___redArg(v___x_305_);
lean_dec_ref(v___x_305_);
v___x_311_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__3));
v___x_312_ = l_Lean_Expr_isConstOf(v___x_310_, v___x_311_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; uint8_t v___x_314_; 
v___x_313_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__5));
v___x_314_ = l_Lean_Expr_isConstOf(v___x_310_, v___x_313_);
if (v___x_314_ == 0)
{
lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_315_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__7));
v___x_316_ = l_Lean_Expr_isConstOf(v___x_310_, v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_317_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__9));
v___x_318_ = l_Lean_Expr_isConstOf(v___x_310_, v___x_317_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_319_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__11));
v___x_320_ = l_Lean_Expr_isConstOf(v___x_310_, v___x_319_);
if (v___x_320_ == 0)
{
lean_object* v___x_321_; uint8_t v___x_322_; 
v___x_321_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__13));
v___x_322_ = l_Lean_Expr_isConstOf(v___x_310_, v___x_321_);
if (v___x_322_ == 0)
{
uint8_t v___x_323_; 
v___x_323_ = l_Lean_Expr_isApp(v___x_310_);
if (v___x_323_ == 0)
{
lean_dec_ref(v___x_310_);
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
goto v___jp_297_;
}
else
{
lean_object* v___x_324_; lean_object* v___x_325_; uint8_t v___x_326_; 
v___x_324_ = l_Lean_Expr_appFnCleanup___redArg(v___x_310_);
v___x_325_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__16));
v___x_326_ = l_Lean_Expr_isConstOf(v___x_324_, v___x_325_);
if (v___x_326_ == 0)
{
uint8_t v___x_327_; 
v___x_327_ = l_Lean_Expr_isApp(v___x_324_);
if (v___x_327_ == 0)
{
lean_dec_ref(v___x_324_);
lean_dec_ref(v___x_310_);
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
goto v___jp_297_;
}
else
{
lean_object* v_arg_328_; lean_object* v___x_329_; lean_object* v___x_330_; uint8_t v___x_331_; 
v_arg_328_ = lean_ctor_get(v___x_310_, 1);
lean_inc_ref(v_arg_328_);
lean_dec_ref(v___x_310_);
v___x_329_ = l_Lean_Expr_appFnCleanup___redArg(v___x_324_);
lean_dec_ref(v___x_324_);
v___x_330_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__18));
v___x_331_ = l_Lean_Expr_isConstOf(v___x_329_, v___x_330_);
if (v___x_331_ == 0)
{
lean_object* v___x_332_; uint8_t v___x_333_; 
v___x_332_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__20));
v___x_333_ = l_Lean_Expr_isConstOf(v___x_329_, v___x_332_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; uint8_t v___x_335_; 
v___x_334_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__22));
v___x_335_ = l_Lean_Expr_isConstOf(v___x_329_, v___x_334_);
if (v___x_335_ == 0)
{
lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_336_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__24));
v___x_337_ = l_Lean_Expr_isConstOf(v___x_329_, v___x_336_);
if (v___x_337_ == 0)
{
lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_338_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__26));
v___x_339_ = l_Lean_Expr_isConstOf(v___x_329_, v___x_338_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; uint8_t v___x_341_; 
v___x_340_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__28));
v___x_341_ = l_Lean_Expr_isConstOf(v___x_329_, v___x_340_);
if (v___x_341_ == 0)
{
uint8_t v___x_342_; 
v___x_342_ = l_Lean_Expr_isApp(v___x_329_);
if (v___x_342_ == 0)
{
lean_dec_ref(v___x_329_);
lean_dec_ref(v_arg_328_);
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
goto v___jp_297_;
}
else
{
lean_object* v___x_343_; lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_343_ = l_Lean_Expr_appFnCleanup___redArg(v___x_329_);
lean_dec_ref(v___x_329_);
v___x_344_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__30));
v___x_345_ = l_Lean_Expr_isConstOf(v___x_343_, v___x_344_);
if (v___x_345_ == 0)
{
uint8_t v___x_346_; 
v___x_346_ = l_Lean_Expr_isApp(v___x_343_);
if (v___x_346_ == 0)
{
lean_dec_ref(v___x_343_);
lean_dec_ref(v_arg_328_);
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
goto v___jp_297_;
}
else
{
lean_object* v___x_347_; lean_object* v___x_348_; uint8_t v___x_349_; 
v___x_347_ = l_Lean_Expr_appFnCleanup___redArg(v___x_343_);
lean_dec_ref(v___x_343_);
v___x_348_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__33));
v___x_349_ = l_Lean_Expr_isConstOf(v___x_347_, v___x_348_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; uint8_t v___x_351_; 
v___x_350_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__36));
v___x_351_ = l_Lean_Expr_isConstOf(v___x_347_, v___x_350_);
if (v___x_351_ == 0)
{
lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_352_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__39));
v___x_353_ = l_Lean_Expr_isConstOf(v___x_347_, v___x_352_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; uint8_t v___x_355_; 
v___x_354_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__42));
v___x_355_ = l_Lean_Expr_isConstOf(v___x_347_, v___x_354_);
if (v___x_355_ == 0)
{
lean_object* v___x_356_; uint8_t v___x_357_; 
v___x_356_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__45));
v___x_357_ = l_Lean_Expr_isConstOf(v___x_347_, v___x_356_);
if (v___x_357_ == 0)
{
lean_object* v___x_358_; uint8_t v___x_359_; 
v___x_358_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__48));
v___x_359_ = l_Lean_Expr_isConstOf(v___x_347_, v___x_358_);
lean_dec_ref(v___x_347_);
if (v___x_359_ == 0)
{
lean_dec_ref(v_arg_328_);
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
goto v___jp_297_;
}
else
{
lean_object* v___y_360_; uint8_t v___y_361_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddNat___redArg(v_arg_328_, v_a_293_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
if (v___y_361_ == 0)
{
uint8_t v___x_362_; 
v___x_362_ = lean_unbox(v___y_360_);
lean_dec(v___y_360_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; uint8_t v_tag_364_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_363_ = lean_box(0);
v_tag_364_ = 0;
struct lean_results_1 _res = {v___x_363_, v_tag_364_};
return _res;
}
else
{
lean_object* v___y_365_; uint8_t v___y_366_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_365_ = _res.v0;
v___y_366_ = _res.v1;
}
if (v___y_366_ == 0)
{
if (!lean_is_scalar(v___y_365_))
{
lean_object* v_val_367_; lean_object* v___y_368_; uint8_t v___y_369_; 
v_val_367_ = lean_ctor_get(v___y_365_, 0);
lean_inc(v_val_367_);
lean_dec_ref_known(v___y_365_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_368_ = _res.v0;
v___y_369_ = _res.v1;
}
if (v___y_369_ == 0)
{
if (!lean_is_scalar(v___y_368_))
{
lean_object* v_val_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_379_; 
v_val_370_ = lean_ctor_get(v___y_368_, 0);
v_isSharedCheck_379_ = !lean_is_exclusive(v___y_368_);
if (v_isSharedCheck_379_ == 0)
{
v___x_372_ = v___y_368_;
v_isShared_373_ = v_isSharedCheck_379_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_val_370_);
lean_dec(v___y_368_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_379_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v___x_374_; lean_object* v___x_376_; 
v___x_374_ = lean_nat_add(v_val_367_, v_val_370_);
lean_dec(v_val_370_);
lean_dec(v_val_367_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 0, v___x_374_);
v___x_376_ = v___x_372_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v___x_374_);
v___x_376_ = v_reuseFailAlloc_378_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
uint8_t v_tag_377_; 
v_tag_377_ = 0;
struct lean_results_1 _res = {v___x_376_, v_tag_377_};
return _res;
}
}
}
else
{
lean_dec(v_val_367_);
struct lean_results_1 _res = {v___y_368_, v___y_369_};
return _res;
}
}
else
{
lean_dec(v_val_367_);
struct lean_results_1 _res = {v___y_368_, v___y_369_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_365_, v___y_366_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_365_, v___y_366_};
return _res;
}
}
}
else
{
uint8_t v_tag_380_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_380_ = 1;
struct lean_results_1 _res = {v___y_360_, v_tag_380_};
return _res;
}
}
}
else
{
lean_object* v___y_381_; uint8_t v___y_382_; 
lean_dec_ref(v___x_347_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHSubNat___redArg(v_arg_328_, v_a_293_);
v___y_381_ = _res.v0;
v___y_382_ = _res.v1;
}
if (v___y_382_ == 0)
{
uint8_t v___x_383_; 
v___x_383_ = lean_unbox(v___y_381_);
lean_dec(v___y_381_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; uint8_t v_tag_385_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_384_ = lean_box(0);
v_tag_385_ = 0;
struct lean_results_1 _res = {v___x_384_, v_tag_385_};
return _res;
}
else
{
lean_object* v___y_386_; uint8_t v___y_387_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_386_ = _res.v0;
v___y_387_ = _res.v1;
}
if (v___y_387_ == 0)
{
if (!lean_is_scalar(v___y_386_))
{
lean_object* v_val_388_; lean_object* v___y_389_; uint8_t v___y_390_; 
v_val_388_ = lean_ctor_get(v___y_386_, 0);
lean_inc(v_val_388_);
lean_dec_ref_known(v___y_386_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_389_ = _res.v0;
v___y_390_ = _res.v1;
}
if (v___y_390_ == 0)
{
if (!lean_is_scalar(v___y_389_))
{
lean_object* v_val_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_400_; 
v_val_391_ = lean_ctor_get(v___y_389_, 0);
v_isSharedCheck_400_ = !lean_is_exclusive(v___y_389_);
if (v_isSharedCheck_400_ == 0)
{
v___x_393_ = v___y_389_;
v_isShared_394_ = v_isSharedCheck_400_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_val_391_);
lean_dec(v___y_389_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_400_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v___x_395_; lean_object* v___x_397_; 
v___x_395_ = lean_nat_sub(v_val_388_, v_val_391_);
lean_dec(v_val_391_);
lean_dec(v_val_388_);
if (v_isShared_394_ == 0)
{
lean_ctor_set(v___x_393_, 0, v___x_395_);
v___x_397_ = v___x_393_;
goto v_reusejp_396_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v___x_395_);
v___x_397_ = v_reuseFailAlloc_399_;
goto v_reusejp_396_;
}
v_reusejp_396_:
{
uint8_t v_tag_398_; 
v_tag_398_ = 0;
struct lean_results_1 _res = {v___x_397_, v_tag_398_};
return _res;
}
}
}
else
{
lean_dec(v_val_388_);
struct lean_results_1 _res = {v___y_389_, v___y_390_};
return _res;
}
}
else
{
lean_dec(v_val_388_);
struct lean_results_1 _res = {v___y_389_, v___y_390_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_386_, v___y_387_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_386_, v___y_387_};
return _res;
}
}
}
else
{
uint8_t v_tag_401_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_401_ = 1;
struct lean_results_1 _res = {v___y_381_, v_tag_401_};
return _res;
}
}
}
else
{
lean_object* v___y_402_; uint8_t v___y_403_; 
lean_dec_ref(v___x_347_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulNat___redArg(v_arg_328_, v_a_293_);
v___y_402_ = _res.v0;
v___y_403_ = _res.v1;
}
if (v___y_403_ == 0)
{
uint8_t v___x_404_; 
v___x_404_ = lean_unbox(v___y_402_);
lean_dec(v___y_402_);
if (v___x_404_ == 0)
{
lean_object* v___x_405_; uint8_t v_tag_406_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_405_ = lean_box(0);
v_tag_406_ = 0;
struct lean_results_1 _res = {v___x_405_, v_tag_406_};
return _res;
}
else
{
lean_object* v___y_407_; uint8_t v___y_408_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_407_ = _res.v0;
v___y_408_ = _res.v1;
}
if (v___y_408_ == 0)
{
if (!lean_is_scalar(v___y_407_))
{
lean_object* v_val_409_; lean_object* v___y_410_; uint8_t v___y_411_; 
v_val_409_ = lean_ctor_get(v___y_407_, 0);
lean_inc(v_val_409_);
lean_dec_ref_known(v___y_407_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_410_ = _res.v0;
v___y_411_ = _res.v1;
}
if (v___y_411_ == 0)
{
if (!lean_is_scalar(v___y_410_))
{
lean_object* v_val_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_421_; 
v_val_412_ = lean_ctor_get(v___y_410_, 0);
v_isSharedCheck_421_ = !lean_is_exclusive(v___y_410_);
if (v_isSharedCheck_421_ == 0)
{
v___x_414_ = v___y_410_;
v_isShared_415_ = v_isSharedCheck_421_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_val_412_);
lean_dec(v___y_410_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_421_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v___x_416_; lean_object* v___x_418_; 
v___x_416_ = lean_nat_mul(v_val_409_, v_val_412_);
lean_dec(v_val_412_);
lean_dec(v_val_409_);
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 0, v___x_416_);
v___x_418_ = v___x_414_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v___x_416_);
v___x_418_ = v_reuseFailAlloc_420_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
uint8_t v_tag_419_; 
v_tag_419_ = 0;
struct lean_results_1 _res = {v___x_418_, v_tag_419_};
return _res;
}
}
}
else
{
lean_dec(v_val_409_);
struct lean_results_1 _res = {v___y_410_, v___y_411_};
return _res;
}
}
else
{
lean_dec(v_val_409_);
struct lean_results_1 _res = {v___y_410_, v___y_411_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_407_, v___y_408_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_407_, v___y_408_};
return _res;
}
}
}
else
{
uint8_t v_tag_422_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_422_ = 1;
struct lean_results_1 _res = {v___y_402_, v_tag_422_};
return _res;
}
}
}
else
{
lean_object* v___y_423_; uint8_t v___y_424_; 
lean_dec_ref(v___x_347_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHDivNat___redArg(v_arg_328_, v_a_293_);
v___y_423_ = _res.v0;
v___y_424_ = _res.v1;
}
if (v___y_424_ == 0)
{
uint8_t v___x_425_; 
v___x_425_ = lean_unbox(v___y_423_);
lean_dec(v___y_423_);
if (v___x_425_ == 0)
{
lean_object* v___x_426_; uint8_t v_tag_427_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_426_ = lean_box(0);
v_tag_427_ = 0;
struct lean_results_1 _res = {v___x_426_, v_tag_427_};
return _res;
}
else
{
lean_object* v___y_428_; uint8_t v___y_429_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_428_ = _res.v0;
v___y_429_ = _res.v1;
}
if (v___y_429_ == 0)
{
if (!lean_is_scalar(v___y_428_))
{
lean_object* v_val_430_; lean_object* v___y_431_; uint8_t v___y_432_; 
v_val_430_ = lean_ctor_get(v___y_428_, 0);
lean_inc(v_val_430_);
lean_dec_ref_known(v___y_428_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_431_ = _res.v0;
v___y_432_ = _res.v1;
}
if (v___y_432_ == 0)
{
if (!lean_is_scalar(v___y_431_))
{
lean_object* v_val_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_442_; 
v_val_433_ = lean_ctor_get(v___y_431_, 0);
v_isSharedCheck_442_ = !lean_is_exclusive(v___y_431_);
if (v_isSharedCheck_442_ == 0)
{
v___x_435_ = v___y_431_;
v_isShared_436_ = v_isSharedCheck_442_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_val_433_);
lean_dec(v___y_431_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_442_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___x_437_; lean_object* v___x_439_; 
v___x_437_ = lean_nat_div(v_val_430_, v_val_433_);
lean_dec(v_val_433_);
lean_dec(v_val_430_);
if (v_isShared_436_ == 0)
{
lean_ctor_set(v___x_435_, 0, v___x_437_);
v___x_439_ = v___x_435_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v___x_437_);
v___x_439_ = v_reuseFailAlloc_441_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
uint8_t v_tag_440_; 
v_tag_440_ = 0;
struct lean_results_1 _res = {v___x_439_, v_tag_440_};
return _res;
}
}
}
else
{
lean_dec(v_val_430_);
struct lean_results_1 _res = {v___y_431_, v___y_432_};
return _res;
}
}
else
{
lean_dec(v_val_430_);
struct lean_results_1 _res = {v___y_431_, v___y_432_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_428_, v___y_429_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_428_, v___y_429_};
return _res;
}
}
}
else
{
uint8_t v_tag_443_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_443_ = 1;
struct lean_results_1 _res = {v___y_423_, v_tag_443_};
return _res;
}
}
}
else
{
lean_object* v___y_444_; uint8_t v___y_445_; 
lean_dec_ref(v___x_347_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHModNat___redArg(v_arg_328_, v_a_293_);
v___y_444_ = _res.v0;
v___y_445_ = _res.v1;
}
if (v___y_445_ == 0)
{
uint8_t v___x_446_; 
v___x_446_ = lean_unbox(v___y_444_);
lean_dec(v___y_444_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; uint8_t v_tag_448_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_447_ = lean_box(0);
v_tag_448_ = 0;
struct lean_results_1 _res = {v___x_447_, v_tag_448_};
return _res;
}
else
{
lean_object* v___y_449_; uint8_t v___y_450_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_449_ = _res.v0;
v___y_450_ = _res.v1;
}
if (v___y_450_ == 0)
{
if (!lean_is_scalar(v___y_449_))
{
lean_object* v_val_451_; lean_object* v___y_452_; uint8_t v___y_453_; 
v_val_451_ = lean_ctor_get(v___y_449_, 0);
lean_inc(v_val_451_);
lean_dec_ref_known(v___y_449_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_452_ = _res.v0;
v___y_453_ = _res.v1;
}
if (v___y_453_ == 0)
{
if (!lean_is_scalar(v___y_452_))
{
lean_object* v_val_454_; lean_object* v___x_456_; uint8_t v_isShared_457_; uint8_t v_isSharedCheck_463_; 
v_val_454_ = lean_ctor_get(v___y_452_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v___y_452_);
if (v_isSharedCheck_463_ == 0)
{
v___x_456_ = v___y_452_;
v_isShared_457_ = v_isSharedCheck_463_;
goto v_resetjp_455_;
}
else
{
lean_inc(v_val_454_);
lean_dec(v___y_452_);
v___x_456_ = lean_box(0);
v_isShared_457_ = v_isSharedCheck_463_;
goto v_resetjp_455_;
}
v_resetjp_455_:
{
lean_object* v___x_458_; lean_object* v___x_460_; 
v___x_458_ = lean_nat_mod(v_val_451_, v_val_454_);
lean_dec(v_val_454_);
lean_dec(v_val_451_);
if (v_isShared_457_ == 0)
{
lean_ctor_set(v___x_456_, 0, v___x_458_);
v___x_460_ = v___x_456_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v___x_458_);
v___x_460_ = v_reuseFailAlloc_462_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
uint8_t v_tag_461_; 
v_tag_461_ = 0;
struct lean_results_1 _res = {v___x_460_, v_tag_461_};
return _res;
}
}
}
else
{
lean_dec(v_val_451_);
struct lean_results_1 _res = {v___y_452_, v___y_453_};
return _res;
}
}
else
{
lean_dec(v_val_451_);
struct lean_results_1 _res = {v___y_452_, v___y_453_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_449_, v___y_450_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_449_, v___y_450_};
return _res;
}
}
}
else
{
uint8_t v_tag_464_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_464_ = 1;
struct lean_results_1 _res = {v___y_444_, v_tag_464_};
return _res;
}
}
}
else
{
lean_object* v___y_465_; uint8_t v___y_466_; 
lean_dec_ref(v___x_347_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHPowNat___redArg(v_arg_328_, v_a_293_);
v___y_465_ = _res.v0;
v___y_466_ = _res.v1;
}
if (v___y_466_ == 0)
{
uint8_t v___x_467_; 
v___x_467_ = lean_unbox(v___y_465_);
lean_dec(v___y_465_);
if (v___x_467_ == 0)
{
lean_object* v___x_468_; uint8_t v_tag_469_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_468_ = lean_box(0);
v_tag_469_ = 0;
struct lean_results_1 _res = {v___x_468_, v_tag_469_};
return _res;
}
else
{
return l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_evalPow(v_arg_309_, v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
}
}
else
{
uint8_t v_tag_472_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_472_ = 1;
struct lean_results_1 _res = {v___y_465_, v_tag_472_};
return _res;
}
}
}
}
else
{
lean_object* v___y_473_; uint8_t v___y_474_; 
lean_dec_ref(v___x_343_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstPowNat___redArg(v_arg_328_, v_a_293_);
v___y_473_ = _res.v0;
v___y_474_ = _res.v1;
}
if (v___y_474_ == 0)
{
uint8_t v___x_475_; 
v___x_475_ = lean_unbox(v___y_473_);
lean_dec(v___y_473_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; uint8_t v_tag_477_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_476_ = lean_box(0);
v_tag_477_ = 0;
struct lean_results_1 _res = {v___x_476_, v_tag_477_};
return _res;
}
else
{
return l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_evalPow(v_arg_309_, v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
}
}
else
{
uint8_t v_tag_480_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_480_ = 1;
struct lean_results_1 _res = {v___y_473_, v_tag_480_};
return _res;
}
}
}
}
else
{
lean_object* v___y_481_; uint8_t v___y_482_; 
lean_dec_ref(v___x_329_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstAddNat___redArg(v_arg_328_, v_a_293_);
v___y_481_ = _res.v0;
v___y_482_ = _res.v1;
}
if (v___y_482_ == 0)
{
uint8_t v___x_483_; 
v___x_483_ = lean_unbox(v___y_481_);
lean_dec(v___y_481_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; uint8_t v_tag_485_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_484_ = lean_box(0);
v_tag_485_ = 0;
struct lean_results_1 _res = {v___x_484_, v_tag_485_};
return _res;
}
else
{
lean_object* v___y_486_; uint8_t v___y_487_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
if (v___y_487_ == 0)
{
if (!lean_is_scalar(v___y_486_))
{
lean_object* v_val_488_; lean_object* v___y_489_; uint8_t v___y_490_; 
v_val_488_ = lean_ctor_get(v___y_486_, 0);
lean_inc(v_val_488_);
lean_dec_ref_known(v___y_486_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_489_ = _res.v0;
v___y_490_ = _res.v1;
}
if (v___y_490_ == 0)
{
if (!lean_is_scalar(v___y_489_))
{
lean_object* v_val_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_500_; 
v_val_491_ = lean_ctor_get(v___y_489_, 0);
v_isSharedCheck_500_ = !lean_is_exclusive(v___y_489_);
if (v_isSharedCheck_500_ == 0)
{
v___x_493_ = v___y_489_;
v_isShared_494_ = v_isSharedCheck_500_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_val_491_);
lean_dec(v___y_489_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_500_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_495_; lean_object* v___x_497_; 
v___x_495_ = lean_nat_add(v_val_488_, v_val_491_);
lean_dec(v_val_491_);
lean_dec(v_val_488_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 0, v___x_495_);
v___x_497_ = v___x_493_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v___x_495_);
v___x_497_ = v_reuseFailAlloc_499_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
uint8_t v_tag_498_; 
v_tag_498_ = 0;
struct lean_results_1 _res = {v___x_497_, v_tag_498_};
return _res;
}
}
}
else
{
lean_dec(v_val_488_);
struct lean_results_1 _res = {v___y_489_, v___y_490_};
return _res;
}
}
else
{
lean_dec(v_val_488_);
struct lean_results_1 _res = {v___y_489_, v___y_490_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_486_, v___y_487_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_486_, v___y_487_};
return _res;
}
}
}
else
{
uint8_t v_tag_501_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_501_ = 1;
struct lean_results_1 _res = {v___y_481_, v_tag_501_};
return _res;
}
}
}
else
{
lean_object* v___y_502_; uint8_t v___y_503_; 
lean_dec_ref(v___x_329_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstSubNat___redArg(v_arg_328_, v_a_293_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
uint8_t v___x_504_; 
v___x_504_ = lean_unbox(v___y_502_);
lean_dec(v___y_502_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; uint8_t v_tag_506_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_505_ = lean_box(0);
v_tag_506_ = 0;
struct lean_results_1 _res = {v___x_505_, v_tag_506_};
return _res;
}
else
{
lean_object* v___y_507_; uint8_t v___y_508_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_507_ = _res.v0;
v___y_508_ = _res.v1;
}
if (v___y_508_ == 0)
{
if (!lean_is_scalar(v___y_507_))
{
lean_object* v_val_509_; lean_object* v___y_510_; uint8_t v___y_511_; 
v_val_509_ = lean_ctor_get(v___y_507_, 0);
lean_inc(v_val_509_);
lean_dec_ref_known(v___y_507_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_510_ = _res.v0;
v___y_511_ = _res.v1;
}
if (v___y_511_ == 0)
{
if (!lean_is_scalar(v___y_510_))
{
lean_object* v_val_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_521_; 
v_val_512_ = lean_ctor_get(v___y_510_, 0);
v_isSharedCheck_521_ = !lean_is_exclusive(v___y_510_);
if (v_isSharedCheck_521_ == 0)
{
v___x_514_ = v___y_510_;
v_isShared_515_ = v_isSharedCheck_521_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_val_512_);
lean_dec(v___y_510_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_521_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_516_; lean_object* v___x_518_; 
v___x_516_ = lean_nat_sub(v_val_509_, v_val_512_);
lean_dec(v_val_512_);
lean_dec(v_val_509_);
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 0, v___x_516_);
v___x_518_ = v___x_514_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v___x_516_);
v___x_518_ = v_reuseFailAlloc_520_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
uint8_t v_tag_519_; 
v_tag_519_ = 0;
struct lean_results_1 _res = {v___x_518_, v_tag_519_};
return _res;
}
}
}
else
{
lean_dec(v_val_509_);
struct lean_results_1 _res = {v___y_510_, v___y_511_};
return _res;
}
}
else
{
lean_dec(v_val_509_);
struct lean_results_1 _res = {v___y_510_, v___y_511_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_507_, v___y_508_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_507_, v___y_508_};
return _res;
}
}
}
else
{
uint8_t v_tag_522_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_522_ = 1;
struct lean_results_1 _res = {v___y_502_, v_tag_522_};
return _res;
}
}
}
else
{
lean_object* v___y_523_; uint8_t v___y_524_; 
lean_dec_ref(v___x_329_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstMulNat___redArg(v_arg_328_, v_a_293_);
v___y_523_ = _res.v0;
v___y_524_ = _res.v1;
}
if (v___y_524_ == 0)
{
uint8_t v___x_525_; 
v___x_525_ = lean_unbox(v___y_523_);
lean_dec(v___y_523_);
if (v___x_525_ == 0)
{
lean_object* v___x_526_; uint8_t v_tag_527_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_526_ = lean_box(0);
v_tag_527_ = 0;
struct lean_results_1 _res = {v___x_526_, v_tag_527_};
return _res;
}
else
{
lean_object* v___y_528_; uint8_t v___y_529_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_528_ = _res.v0;
v___y_529_ = _res.v1;
}
if (v___y_529_ == 0)
{
if (!lean_is_scalar(v___y_528_))
{
lean_object* v_val_530_; lean_object* v___y_531_; uint8_t v___y_532_; 
v_val_530_ = lean_ctor_get(v___y_528_, 0);
lean_inc(v_val_530_);
lean_dec_ref_known(v___y_528_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_531_ = _res.v0;
v___y_532_ = _res.v1;
}
if (v___y_532_ == 0)
{
if (!lean_is_scalar(v___y_531_))
{
lean_object* v_val_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_542_; 
v_val_533_ = lean_ctor_get(v___y_531_, 0);
v_isSharedCheck_542_ = !lean_is_exclusive(v___y_531_);
if (v_isSharedCheck_542_ == 0)
{
v___x_535_ = v___y_531_;
v_isShared_536_ = v_isSharedCheck_542_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_val_533_);
lean_dec(v___y_531_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_542_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___x_537_; lean_object* v___x_539_; 
v___x_537_ = lean_nat_mul(v_val_530_, v_val_533_);
lean_dec(v_val_533_);
lean_dec(v_val_530_);
if (v_isShared_536_ == 0)
{
lean_ctor_set(v___x_535_, 0, v___x_537_);
v___x_539_ = v___x_535_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v___x_537_);
v___x_539_ = v_reuseFailAlloc_541_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
uint8_t v_tag_540_; 
v_tag_540_ = 0;
struct lean_results_1 _res = {v___x_539_, v_tag_540_};
return _res;
}
}
}
else
{
lean_dec(v_val_530_);
struct lean_results_1 _res = {v___y_531_, v___y_532_};
return _res;
}
}
else
{
lean_dec(v_val_530_);
struct lean_results_1 _res = {v___y_531_, v___y_532_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_528_, v___y_529_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_528_, v___y_529_};
return _res;
}
}
}
else
{
uint8_t v_tag_543_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_543_ = 1;
struct lean_results_1 _res = {v___y_523_, v_tag_543_};
return _res;
}
}
}
else
{
lean_object* v___y_544_; uint8_t v___y_545_; 
lean_dec_ref(v___x_329_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDivNat___redArg(v_arg_328_, v_a_293_);
v___y_544_ = _res.v0;
v___y_545_ = _res.v1;
}
if (v___y_545_ == 0)
{
uint8_t v___x_546_; 
v___x_546_ = lean_unbox(v___y_544_);
lean_dec(v___y_544_);
if (v___x_546_ == 0)
{
lean_object* v___x_547_; uint8_t v_tag_548_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_547_ = lean_box(0);
v_tag_548_ = 0;
struct lean_results_1 _res = {v___x_547_, v_tag_548_};
return _res;
}
else
{
lean_object* v___y_549_; uint8_t v___y_550_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_549_ = _res.v0;
v___y_550_ = _res.v1;
}
if (v___y_550_ == 0)
{
if (!lean_is_scalar(v___y_549_))
{
lean_object* v_val_551_; lean_object* v___y_552_; uint8_t v___y_553_; 
v_val_551_ = lean_ctor_get(v___y_549_, 0);
lean_inc(v_val_551_);
lean_dec_ref_known(v___y_549_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_552_ = _res.v0;
v___y_553_ = _res.v1;
}
if (v___y_553_ == 0)
{
if (!lean_is_scalar(v___y_552_))
{
lean_object* v_val_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_563_; 
v_val_554_ = lean_ctor_get(v___y_552_, 0);
v_isSharedCheck_563_ = !lean_is_exclusive(v___y_552_);
if (v_isSharedCheck_563_ == 0)
{
v___x_556_ = v___y_552_;
v_isShared_557_ = v_isSharedCheck_563_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_val_554_);
lean_dec(v___y_552_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_563_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
lean_object* v___x_558_; lean_object* v___x_560_; 
v___x_558_ = lean_nat_div(v_val_551_, v_val_554_);
lean_dec(v_val_554_);
lean_dec(v_val_551_);
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 0, v___x_558_);
v___x_560_ = v___x_556_;
goto v_reusejp_559_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v___x_558_);
v___x_560_ = v_reuseFailAlloc_562_;
goto v_reusejp_559_;
}
v_reusejp_559_:
{
uint8_t v_tag_561_; 
v_tag_561_ = 0;
struct lean_results_1 _res = {v___x_560_, v_tag_561_};
return _res;
}
}
}
else
{
lean_dec(v_val_551_);
struct lean_results_1 _res = {v___y_552_, v___y_553_};
return _res;
}
}
else
{
lean_dec(v_val_551_);
struct lean_results_1 _res = {v___y_552_, v___y_553_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_549_, v___y_550_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_549_, v___y_550_};
return _res;
}
}
}
else
{
uint8_t v_tag_564_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_564_ = 1;
struct lean_results_1 _res = {v___y_544_, v_tag_564_};
return _res;
}
}
}
else
{
lean_object* v___y_565_; uint8_t v___y_566_; 
lean_dec_ref(v___x_329_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstModNat___redArg(v_arg_328_, v_a_293_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
uint8_t v___x_567_; 
v___x_567_ = lean_unbox(v___y_565_);
lean_dec(v___y_565_);
if (v___x_567_ == 0)
{
lean_object* v___x_568_; uint8_t v_tag_569_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_568_ = lean_box(0);
v_tag_569_ = 0;
struct lean_results_1 _res = {v___x_568_, v_tag_569_};
return _res;
}
else
{
lean_object* v___y_570_; uint8_t v___y_571_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_570_ = _res.v0;
v___y_571_ = _res.v1;
}
if (v___y_571_ == 0)
{
if (!lean_is_scalar(v___y_570_))
{
lean_object* v_val_572_; lean_object* v___y_573_; uint8_t v___y_574_; 
v_val_572_ = lean_ctor_get(v___y_570_, 0);
lean_inc(v_val_572_);
lean_dec_ref_known(v___y_570_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_573_ = _res.v0;
v___y_574_ = _res.v1;
}
if (v___y_574_ == 0)
{
if (!lean_is_scalar(v___y_573_))
{
lean_object* v_val_575_; lean_object* v___x_577_; uint8_t v_isShared_578_; uint8_t v_isSharedCheck_584_; 
v_val_575_ = lean_ctor_get(v___y_573_, 0);
v_isSharedCheck_584_ = !lean_is_exclusive(v___y_573_);
if (v_isSharedCheck_584_ == 0)
{
v___x_577_ = v___y_573_;
v_isShared_578_ = v_isSharedCheck_584_;
goto v_resetjp_576_;
}
else
{
lean_inc(v_val_575_);
lean_dec(v___y_573_);
v___x_577_ = lean_box(0);
v_isShared_578_ = v_isSharedCheck_584_;
goto v_resetjp_576_;
}
v_resetjp_576_:
{
lean_object* v___x_579_; lean_object* v___x_581_; 
v___x_579_ = lean_nat_mod(v_val_572_, v_val_575_);
lean_dec(v_val_575_);
lean_dec(v_val_572_);
if (v_isShared_578_ == 0)
{
lean_ctor_set(v___x_577_, 0, v___x_579_);
v___x_581_ = v___x_577_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v___x_579_);
v___x_581_ = v_reuseFailAlloc_583_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
uint8_t v_tag_582_; 
v_tag_582_ = 0;
struct lean_results_1 _res = {v___x_581_, v_tag_582_};
return _res;
}
}
}
else
{
lean_dec(v_val_572_);
struct lean_results_1 _res = {v___y_573_, v___y_574_};
return _res;
}
}
else
{
lean_dec(v_val_572_);
struct lean_results_1 _res = {v___y_573_, v___y_574_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_570_, v___y_571_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_570_, v___y_571_};
return _res;
}
}
}
else
{
uint8_t v_tag_585_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_585_ = 1;
struct lean_results_1 _res = {v___y_565_, v_tag_585_};
return _res;
}
}
}
else
{
lean_object* v___y_586_; uint8_t v___y_587_; 
lean_dec_ref(v___x_329_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstNatPowNat___redArg(v_arg_328_, v_a_293_);
v___y_586_ = _res.v0;
v___y_587_ = _res.v1;
}
if (v___y_587_ == 0)
{
uint8_t v___x_588_; 
v___x_588_ = lean_unbox(v___y_586_);
lean_dec(v___y_586_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; uint8_t v_tag_590_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v___x_589_ = lean_box(0);
v_tag_590_ = 0;
struct lean_results_1 _res = {v___x_589_, v_tag_590_};
return _res;
}
else
{
return l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_evalPow(v_arg_309_, v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
}
}
else
{
uint8_t v_tag_593_; 
lean_dec_ref(v_arg_309_);
lean_dec_ref(v_arg_304_);
v_tag_593_ = 1;
struct lean_results_1 _res = {v___y_586_, v_tag_593_};
return _res;
}
}
}
}
else
{
lean_object* v___y_594_; uint8_t v___y_595_; 
lean_dec_ref(v___x_324_);
lean_dec_ref(v___x_310_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstOfNatNat___redArg(v_arg_304_, v_a_293_);
v___y_594_ = _res.v0;
v___y_595_ = _res.v1;
}
if (v___y_595_ == 0)
{
uint8_t v___x_596_; 
v___x_596_ = lean_unbox(v___y_594_);
lean_dec(v___y_594_);
if (v___x_596_ == 0)
{
lean_object* v___x_597_; uint8_t v_tag_598_; 
lean_dec_ref(v_arg_309_);
v___x_597_ = lean_box(0);
v_tag_598_ = 0;
struct lean_results_1 _res = {v___x_597_, v_tag_598_};
return _res;
}
else
{
return l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
}
}
else
{
uint8_t v_tag_601_; 
lean_dec_ref(v_arg_309_);
v_tag_601_ = 1;
struct lean_results_1 _res = {v___y_594_, v_tag_601_};
return _res;
}
}
}
}
else
{
lean_object* v___y_602_; uint8_t v___y_603_; 
lean_dec_ref(v___x_310_);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_602_ = _res.v0;
v___y_603_ = _res.v1;
}
if (v___y_603_ == 0)
{
if (!lean_is_scalar(v___y_602_))
{
lean_object* v_val_604_; lean_object* v___y_605_; uint8_t v___y_606_; 
v_val_604_ = lean_ctor_get(v___y_602_, 0);
lean_inc(v_val_604_);
lean_dec_ref_known(v___y_602_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
if (!lean_is_scalar(v___y_605_))
{
lean_object* v_val_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_616_; 
v_val_607_ = lean_ctor_get(v___y_605_, 0);
v_isSharedCheck_616_ = !lean_is_exclusive(v___y_605_);
if (v_isSharedCheck_616_ == 0)
{
v___x_609_ = v___y_605_;
v_isShared_610_ = v_isSharedCheck_616_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_val_607_);
lean_dec(v___y_605_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_616_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v___x_611_; lean_object* v___x_613_; 
v___x_611_ = lean_nat_add(v_val_604_, v_val_607_);
lean_dec(v_val_607_);
lean_dec(v_val_604_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 0, v___x_611_);
v___x_613_ = v___x_609_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_615_; 
v_reuseFailAlloc_615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_615_, 0, v___x_611_);
v___x_613_ = v_reuseFailAlloc_615_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
uint8_t v_tag_614_; 
v_tag_614_ = 0;
struct lean_results_1 _res = {v___x_613_, v_tag_614_};
return _res;
}
}
}
else
{
lean_dec(v_val_604_);
struct lean_results_1 _res = {v___y_605_, v___y_606_};
return _res;
}
}
else
{
lean_dec(v_val_604_);
struct lean_results_1 _res = {v___y_605_, v___y_606_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_602_, v___y_603_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_602_, v___y_603_};
return _res;
}
}
}
else
{
lean_object* v___y_617_; uint8_t v___y_618_; 
lean_dec_ref(v___x_310_);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_617_ = _res.v0;
v___y_618_ = _res.v1;
}
if (v___y_618_ == 0)
{
if (!lean_is_scalar(v___y_617_))
{
lean_object* v_val_619_; lean_object* v___y_620_; uint8_t v___y_621_; 
v_val_619_ = lean_ctor_get(v___y_617_, 0);
lean_inc(v_val_619_);
lean_dec_ref_known(v___y_617_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_620_ = _res.v0;
v___y_621_ = _res.v1;
}
if (v___y_621_ == 0)
{
if (!lean_is_scalar(v___y_620_))
{
lean_object* v_val_622_; lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_631_; 
v_val_622_ = lean_ctor_get(v___y_620_, 0);
v_isSharedCheck_631_ = !lean_is_exclusive(v___y_620_);
if (v_isSharedCheck_631_ == 0)
{
v___x_624_ = v___y_620_;
v_isShared_625_ = v_isSharedCheck_631_;
goto v_resetjp_623_;
}
else
{
lean_inc(v_val_622_);
lean_dec(v___y_620_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_631_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v___x_626_; lean_object* v___x_628_; 
v___x_626_ = lean_nat_sub(v_val_619_, v_val_622_);
lean_dec(v_val_622_);
lean_dec(v_val_619_);
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 0, v___x_626_);
v___x_628_ = v___x_624_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v___x_626_);
v___x_628_ = v_reuseFailAlloc_630_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
uint8_t v_tag_629_; 
v_tag_629_ = 0;
struct lean_results_1 _res = {v___x_628_, v_tag_629_};
return _res;
}
}
}
else
{
lean_dec(v_val_619_);
struct lean_results_1 _res = {v___y_620_, v___y_621_};
return _res;
}
}
else
{
lean_dec(v_val_619_);
struct lean_results_1 _res = {v___y_620_, v___y_621_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_617_, v___y_618_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_617_, v___y_618_};
return _res;
}
}
}
else
{
lean_object* v___y_632_; uint8_t v___y_633_; 
lean_dec_ref(v___x_310_);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_632_ = _res.v0;
v___y_633_ = _res.v1;
}
if (v___y_633_ == 0)
{
if (!lean_is_scalar(v___y_632_))
{
lean_object* v_val_634_; lean_object* v___y_635_; uint8_t v___y_636_; 
v_val_634_ = lean_ctor_get(v___y_632_, 0);
lean_inc(v_val_634_);
lean_dec_ref_known(v___y_632_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_635_ = _res.v0;
v___y_636_ = _res.v1;
}
if (v___y_636_ == 0)
{
if (!lean_is_scalar(v___y_635_))
{
lean_object* v_val_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_646_; 
v_val_637_ = lean_ctor_get(v___y_635_, 0);
v_isSharedCheck_646_ = !lean_is_exclusive(v___y_635_);
if (v_isSharedCheck_646_ == 0)
{
v___x_639_ = v___y_635_;
v_isShared_640_ = v_isSharedCheck_646_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_val_637_);
lean_dec(v___y_635_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_646_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_641_; lean_object* v___x_643_; 
v___x_641_ = lean_nat_mul(v_val_634_, v_val_637_);
lean_dec(v_val_637_);
lean_dec(v_val_634_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 0, v___x_641_);
v___x_643_ = v___x_639_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v___x_641_);
v___x_643_ = v_reuseFailAlloc_645_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
uint8_t v_tag_644_; 
v_tag_644_ = 0;
struct lean_results_1 _res = {v___x_643_, v_tag_644_};
return _res;
}
}
}
else
{
lean_dec(v_val_634_);
struct lean_results_1 _res = {v___y_635_, v___y_636_};
return _res;
}
}
else
{
lean_dec(v_val_634_);
struct lean_results_1 _res = {v___y_635_, v___y_636_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_632_, v___y_633_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_632_, v___y_633_};
return _res;
}
}
}
else
{
lean_object* v___y_647_; uint8_t v___y_648_; 
lean_dec_ref(v___x_310_);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_647_ = _res.v0;
v___y_648_ = _res.v1;
}
if (v___y_648_ == 0)
{
if (!lean_is_scalar(v___y_647_))
{
lean_object* v_val_649_; lean_object* v___y_650_; uint8_t v___y_651_; 
v_val_649_ = lean_ctor_get(v___y_647_, 0);
lean_inc(v_val_649_);
lean_dec_ref_known(v___y_647_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_650_ = _res.v0;
v___y_651_ = _res.v1;
}
if (v___y_651_ == 0)
{
if (!lean_is_scalar(v___y_650_))
{
lean_object* v_val_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_661_; 
v_val_652_ = lean_ctor_get(v___y_650_, 0);
v_isSharedCheck_661_ = !lean_is_exclusive(v___y_650_);
if (v_isSharedCheck_661_ == 0)
{
v___x_654_ = v___y_650_;
v_isShared_655_ = v_isSharedCheck_661_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_val_652_);
lean_dec(v___y_650_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_661_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_656_; lean_object* v___x_658_; 
v___x_656_ = lean_nat_div(v_val_649_, v_val_652_);
lean_dec(v_val_652_);
lean_dec(v_val_649_);
if (v_isShared_655_ == 0)
{
lean_ctor_set(v___x_654_, 0, v___x_656_);
v___x_658_ = v___x_654_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_660_; 
v_reuseFailAlloc_660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_660_, 0, v___x_656_);
v___x_658_ = v_reuseFailAlloc_660_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
uint8_t v_tag_659_; 
v_tag_659_ = 0;
struct lean_results_1 _res = {v___x_658_, v_tag_659_};
return _res;
}
}
}
else
{
lean_dec(v_val_649_);
struct lean_results_1 _res = {v___y_650_, v___y_651_};
return _res;
}
}
else
{
lean_dec(v_val_649_);
struct lean_results_1 _res = {v___y_650_, v___y_651_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_647_, v___y_648_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_647_, v___y_648_};
return _res;
}
}
}
else
{
lean_object* v___y_662_; uint8_t v___y_663_; 
lean_dec_ref(v___x_310_);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_309_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_662_ = _res.v0;
v___y_663_ = _res.v1;
}
if (v___y_663_ == 0)
{
if (!lean_is_scalar(v___y_662_))
{
lean_object* v_val_664_; lean_object* v___y_665_; uint8_t v___y_666_; 
v_val_664_ = lean_ctor_get(v___y_662_, 0);
lean_inc(v_val_664_);
lean_dec_ref_known(v___y_662_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_665_ = _res.v0;
v___y_666_ = _res.v1;
}
if (v___y_666_ == 0)
{
if (!lean_is_scalar(v___y_665_))
{
lean_object* v_val_667_; lean_object* v___x_669_; uint8_t v_isShared_670_; uint8_t v_isSharedCheck_676_; 
v_val_667_ = lean_ctor_get(v___y_665_, 0);
v_isSharedCheck_676_ = !lean_is_exclusive(v___y_665_);
if (v_isSharedCheck_676_ == 0)
{
v___x_669_ = v___y_665_;
v_isShared_670_ = v_isSharedCheck_676_;
goto v_resetjp_668_;
}
else
{
lean_inc(v_val_667_);
lean_dec(v___y_665_);
v___x_669_ = lean_box(0);
v_isShared_670_ = v_isSharedCheck_676_;
goto v_resetjp_668_;
}
v_resetjp_668_:
{
lean_object* v___x_671_; lean_object* v___x_673_; 
v___x_671_ = lean_nat_mod(v_val_664_, v_val_667_);
lean_dec(v_val_667_);
lean_dec(v_val_664_);
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 0, v___x_671_);
v___x_673_ = v___x_669_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_671_);
v___x_673_ = v_reuseFailAlloc_675_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
uint8_t v_tag_674_; 
v_tag_674_ = 0;
struct lean_results_1 _res = {v___x_673_, v_tag_674_};
return _res;
}
}
}
else
{
lean_dec(v_val_664_);
struct lean_results_1 _res = {v___y_665_, v___y_666_};
return _res;
}
}
else
{
lean_dec(v_val_664_);
struct lean_results_1 _res = {v___y_665_, v___y_666_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_662_, v___y_663_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_304_);
struct lean_results_1 _res = {v___y_662_, v___y_663_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_310_);
return l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_evalPow(v_arg_309_, v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
}
}
}
else
{
lean_object* v___y_679_; uint8_t v___y_680_; 
lean_dec_ref(v___x_305_);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_arg_304_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v___y_679_ = _res.v0;
v___y_680_ = _res.v1;
}
if (v___y_680_ == 0)
{
if (!lean_is_scalar(v___y_679_))
{
lean_object* v_val_681_; lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_691_; 
v_val_681_ = lean_ctor_get(v___y_679_, 0);
v_isSharedCheck_691_ = !lean_is_exclusive(v___y_679_);
if (v_isSharedCheck_691_ == 0)
{
v___x_683_ = v___y_679_;
v_isShared_684_ = v_isSharedCheck_691_;
goto v_resetjp_682_;
}
else
{
lean_inc(v_val_681_);
lean_dec(v___y_679_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_691_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_688_; 
v___x_685_ = lean_unsigned_to_nat(1u);
v___x_686_ = lean_nat_add(v_val_681_, v___x_685_);
lean_dec(v_val_681_);
if (v_isShared_684_ == 0)
{
lean_ctor_set(v___x_683_, 0, v___x_686_);
v___x_688_ = v___x_683_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v___x_686_);
v___x_688_ = v_reuseFailAlloc_690_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
uint8_t v_tag_689_; 
v_tag_689_ = 0;
struct lean_results_1 _res = {v___x_688_, v_tag_689_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_679_, v___y_680_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_679_, v___y_680_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_692_; 
v_tag_692_ = 1;
struct lean_results_1 _res = {v___y_300_, v_tag_692_};
return _res;
}
v___jp_297_:
{
lean_object* v___x_298_; uint8_t v_tag_299_; 
v___x_298_ = lean_box(0);
v_tag_299_ = 0;
struct lean_results_1 _res = {v___x_298_, v_tag_299_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalNat(lean_object* v_e_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_){
_start:
{
switch(lean_ptr_tag(v_e_693_))
{
case 9:
{
lean_object* v_a_702_; 
v_a_702_ = lean_ctor_get(v_e_693_, 0);
lean_inc_ref(v_a_702_);
lean_dec_ref_known(v_e_693_, 1);
if (lean_ptr_tag(v_a_702_) == 0)
{
lean_object* v_val_703_; lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_711_; 
v_val_703_ = lean_ctor_get(v_a_702_, 0);
v_isSharedCheck_711_ = !lean_is_exclusive(v_a_702_);
if (v_isSharedCheck_711_ == 0)
{
v___x_705_ = v_a_702_;
v_isShared_706_ = v_isSharedCheck_711_;
goto v_resetjp_704_;
}
else
{
lean_inc(v_val_703_);
lean_dec(v_a_702_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_711_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
lean_object* v___x_708_; 
if (v_isShared_706_ == 0)
{
lean_ctor_set_tag(v___x_705_, 1);
v___x_708_ = v___x_705_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v_val_703_);
v___x_708_ = v_reuseFailAlloc_710_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
uint8_t v_tag_709_; 
v_tag_709_ = 0;
struct lean_results_1 _res = {v___x_708_, v_tag_709_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_702_);
goto v___jp_699_;
}
}
case 10:
{
lean_object* v_expr_712_; 
v_expr_712_ = lean_ctor_get(v_e_693_, 1);
lean_inc_ref(v_expr_712_);
lean_dec_ref_known(v_e_693_, 2);
v_e_693_ = v_expr_712_;
goto _start;
}
case 4:
{
lean_object* v_declName_715_; 
v_declName_715_ = lean_ctor_get(v_e_693_, 0);
lean_inc(v_declName_715_);
lean_dec_ref_known(v_e_693_, 2);
if (lean_obj_tag(v_declName_715_) == 1)
{
lean_object* v_pre_716_; 
v_pre_716_ = lean_ctor_get(v_declName_715_, 0);
lean_inc(v_pre_716_);
if (lean_obj_tag(v_pre_716_) == 1)
{
lean_object* v_pre_717_; 
v_pre_717_ = lean_ctor_get(v_pre_716_, 0);
if (lean_obj_tag(v_pre_717_) == 0)
{
lean_object* v_str_718_; lean_object* v_str_719_; lean_object* v___x_720_; uint8_t v___x_721_; 
v_str_718_ = lean_ctor_get(v_declName_715_, 1);
lean_inc_ref(v_str_718_);
lean_dec_ref_known(v_declName_715_, 2);
v_str_719_ = lean_ctor_get(v_pre_716_, 1);
lean_inc_ref(v_str_719_);
lean_dec_ref_known(v_pre_716_, 2);
v___x_720_ = ((lean_object*)(l_Lean_Meta_evalNat___closed__0));
v___x_721_ = lean_string_dec_eq(v_str_719_, v___x_720_);
lean_dec_ref(v_str_719_);
if (v___x_721_ == 0)
{
lean_dec_ref(v_str_718_);
goto v___jp_699_;
}
else
{
lean_object* v___x_722_; uint8_t v___x_723_; 
v___x_722_ = ((lean_object*)(l_Lean_Meta_evalNat___closed__1));
v___x_723_ = lean_string_dec_eq(v_str_718_, v___x_722_);
lean_dec_ref(v_str_718_);
if (v___x_723_ == 0)
{
goto v___jp_699_;
}
else
{
lean_object* v___x_724_; uint8_t v_tag_725_; 
v___x_724_ = ((lean_object*)(l_Lean_Meta_evalNat___closed__2));
v_tag_725_ = 0;
struct lean_results_1 _res = {v___x_724_, v_tag_725_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_pre_716_, 2);
lean_dec_ref_known(v_declName_715_, 2);
goto v___jp_699_;
}
}
else
{
lean_dec(v_pre_716_);
lean_dec_ref_known(v_declName_715_, 2);
goto v___jp_699_;
}
}
else
{
lean_dec(v_declName_715_);
goto v___jp_699_;
}
}
case 5:
{
return l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit(v_e_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_);
}
case 2:
{
return l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit(v_e_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_);
}
default: 
{
lean_dec_ref(v_e_693_);
goto v___jp_699_;
}
}
v___jp_699_:
{
lean_object* v___x_700_; uint8_t v_tag_701_; 
v___x_700_ = lean_box(0);
v_tag_701_ = 0;
struct lean_results_1 _res = {v___x_700_, v_tag_701_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_evalPow(lean_object* v_b_730_, lean_object* v_n_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_){
_start:
{
lean_object* v___y_737_; uint8_t v___y_738_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_n_731_, v_a_732_, v_a_733_, v_a_734_, v_a_735_);
v___y_737_ = _res.v0;
v___y_738_ = _res.v1;
}
if (v___y_738_ == 0)
{
if (!lean_is_scalar(v___y_737_))
{
lean_object* v_val_739_; uint8_t v___x_740_; lean_object* v___y_741_; uint8_t v___y_742_; 
v_val_739_ = lean_ctor_get(v___y_737_, 0);
lean_inc(v_val_739_);
lean_dec_ref_known(v___y_737_, 1);
v___x_740_ = 1;
{
struct lean_results_1 _res = l_Lean_checkExponent(v_val_739_, v___x_740_, v_a_734_, v_a_735_);
v___y_741_ = _res.v0;
v___y_742_ = _res.v1;
}
if (v___y_742_ == 0)
{
uint8_t v___x_743_; 
v___x_743_ = lean_unbox(v___y_741_);
lean_dec(v___y_741_);
if (v___x_743_ == 0)
{
lean_object* v___x_744_; uint8_t v_tag_745_; 
lean_dec(v_val_739_);
lean_dec_ref(v_b_730_);
v___x_744_ = lean_box(0);
v_tag_745_ = 0;
struct lean_results_1 _res = {v___x_744_, v_tag_745_};
return _res;
}
else
{
lean_object* v___y_746_; uint8_t v___y_747_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_b_730_, v_a_732_, v_a_733_, v_a_734_, v_a_735_);
v___y_746_ = _res.v0;
v___y_747_ = _res.v1;
}
if (v___y_747_ == 0)
{
if (!lean_is_scalar(v___y_746_))
{
lean_object* v_val_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_757_; 
v_val_748_ = lean_ctor_get(v___y_746_, 0);
v_isSharedCheck_757_ = !lean_is_exclusive(v___y_746_);
if (v_isSharedCheck_757_ == 0)
{
v___x_750_ = v___y_746_;
v_isShared_751_ = v_isSharedCheck_757_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_val_748_);
lean_dec(v___y_746_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_757_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v___x_752_; lean_object* v___x_754_; 
v___x_752_ = lean_nat_pow(v_val_748_, v_val_739_);
lean_dec(v_val_739_);
lean_dec(v_val_748_);
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 0, v___x_752_);
v___x_754_ = v___x_750_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v___x_752_);
v___x_754_ = v_reuseFailAlloc_756_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
uint8_t v_tag_755_; 
v_tag_755_ = 0;
struct lean_results_1 _res = {v___x_754_, v_tag_755_};
return _res;
}
}
}
else
{
lean_dec(v_val_739_);
struct lean_results_1 _res = {v___y_746_, v___y_747_};
return _res;
}
}
else
{
lean_dec(v_val_739_);
struct lean_results_1 _res = {v___y_746_, v___y_747_};
return _res;
}
}
}
else
{
uint8_t v_tag_758_; 
lean_dec(v_val_739_);
lean_dec_ref(v_b_730_);
v_tag_758_ = 1;
struct lean_results_1 _res = {v___y_741_, v_tag_758_};
return _res;
}
}
else
{
lean_dec_ref(v_b_730_);
struct lean_results_1 _res = {v___y_737_, v___y_738_};
return _res;
}
}
else
{
lean_dec_ref(v_b_730_);
struct lean_results_1 _res = {v___y_737_, v___y_738_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_evalPow___boxed(lean_object* v_b_759_, lean_object* v_n_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_){
_start:
{
lean_object* v_res_766_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_evalPow(v_b_759_, v_n_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
v_res_766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_766_, 0, _res.v0);
}
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
lean_dec(v_a_762_);
lean_dec_ref(v_a_761_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalNat___boxed(lean_object* v_e_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_){
_start:
{
lean_object* v_res_773_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_e_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v_res_773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_773_, 0, _res.v0);
}
lean_dec(v_a_771_);
lean_dec_ref(v_a_770_);
lean_dec(v_a_769_);
lean_dec_ref(v_a_768_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___boxed(lean_object* v_e_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_){
_start:
{
lean_object* v_res_780_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit(v_e_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
v_res_780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_780_, 0, _res.v0);
}
lean_dec(v_a_778_);
lean_dec_ref(v_a_777_);
lean_dec(v_a_776_);
lean_dec_ref(v_a_775_);
return v_res_780_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0___redArg(lean_object* v_k_781_, uint8_t v_allowLevelAssignments_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
lean_object* v___y_788_; uint8_t v___y_789_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_782_, v_k_781_, v___y_783_, v___y_784_, v___y_785_, v___y_786_);
v___y_788_ = _res.v0;
v___y_789_ = _res.v1;
}
if (v___y_789_ == 0)
{
uint8_t v_tag_790_; 
v_tag_790_ = 0;
struct lean_results_1 _res = {v___y_788_, v_tag_790_};
return _res;
}
else
{
uint8_t v_tag_791_; 
v_tag_791_ = 1;
struct lean_results_1 _res = {v___y_788_, v_tag_791_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0___redArg___boxed(lean_object* v_k_792_, lean_object* v_allowLevelAssignments_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_799_; lean_object* v_res_800_; 
v_allowLevelAssignments_boxed_799_ = lean_unbox(v_allowLevelAssignments_793_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0___redArg(v_k_792_, v_allowLevelAssignments_boxed_799_, v___y_794_, v___y_795_, v___y_796_, v___y_797_);
v_res_800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_800_, 0, _res.v0);
}
lean_dec(v___y_797_);
lean_dec_ref(v___y_796_);
lean_dec(v___y_795_);
lean_dec_ref(v___y_794_);
return v_res_800_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0(lean_object* v_00_u03b1_801_, lean_object* v_k_802_, uint8_t v_allowLevelAssignments_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0___redArg(v_k_802_, v_allowLevelAssignments_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0___boxed(lean_object* v_00_u03b1_811_, lean_object* v_k_812_, lean_object* v_allowLevelAssignments_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_819_; lean_object* v_res_820_; 
v_allowLevelAssignments_boxed_819_ = lean_unbox(v_allowLevelAssignments_813_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0(v_00_u03b1_811_, v_k_812_, v_allowLevelAssignments_boxed_819_, v___y_814_, v___y_815_, v___y_816_, v___y_817_);
v_res_820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_820_, 0, _res.v0);
}
lean_dec(v___y_817_);
lean_dec_ref(v___y_816_);
lean_dec(v___y_815_);
lean_dec_ref(v___y_814_);
return v_res_820_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchesInstance___lam__0(uint8_t v___x_821_, lean_object* v_e_822_, lean_object* v_inst_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_){
_start:
{
lean_object* v___y_830_; lean_object* v___x_835_; uint8_t v_transparency_836_; uint8_t v___x_837_; 
v___x_835_ = l_Lean_Meta_Context_config(v___y_824_);
v_transparency_836_ = lean_ctor_get_uint8(v___x_835_, 9);
lean_dec_ref(v___x_835_);
v___x_837_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_836_, v___x_821_);
if (v___x_837_ == 0)
{
lean_object* v_keyedConfig_838_; uint8_t v_trackZetaDelta_839_; lean_object* v_zetaDeltaSet_840_; lean_object* v_lctx_841_; lean_object* v_localInstances_842_; lean_object* v_defEqCtx_x3f_843_; lean_object* v_synthPendingDepth_844_; lean_object* v_customCanUnfoldPredicate_x3f_845_; uint8_t v_univApprox_846_; uint8_t v_inTypeClassResolution_847_; uint8_t v_cacheInferType_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_857_; 
v_keyedConfig_838_ = lean_ctor_get(v___y_824_, 0);
v_trackZetaDelta_839_ = lean_ctor_get_uint8(v___y_824_, sizeof(void*)*7);
v_zetaDeltaSet_840_ = lean_ctor_get(v___y_824_, 1);
v_lctx_841_ = lean_ctor_get(v___y_824_, 2);
v_localInstances_842_ = lean_ctor_get(v___y_824_, 3);
v_defEqCtx_x3f_843_ = lean_ctor_get(v___y_824_, 4);
v_synthPendingDepth_844_ = lean_ctor_get(v___y_824_, 5);
v_customCanUnfoldPredicate_x3f_845_ = lean_ctor_get(v___y_824_, 6);
v_univApprox_846_ = lean_ctor_get_uint8(v___y_824_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_847_ = lean_ctor_get_uint8(v___y_824_, sizeof(void*)*7 + 2);
v_cacheInferType_848_ = lean_ctor_get_uint8(v___y_824_, sizeof(void*)*7 + 3);
v_isSharedCheck_857_ = !lean_is_exclusive(v___y_824_);
if (v_isSharedCheck_857_ == 0)
{
v___x_850_ = v___y_824_;
v_isShared_851_ = v_isSharedCheck_857_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_845_);
lean_inc(v_synthPendingDepth_844_);
lean_inc(v_defEqCtx_x3f_843_);
lean_inc(v_localInstances_842_);
lean_inc(v_lctx_841_);
lean_inc(v_zetaDeltaSet_840_);
lean_inc(v_keyedConfig_838_);
lean_dec(v___y_824_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_857_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_852_; lean_object* v___x_854_; 
v___x_852_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_821_, v_keyedConfig_838_);
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 0, v___x_852_);
v___x_854_ = v___x_850_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___x_852_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v_zetaDeltaSet_840_);
lean_ctor_set(v_reuseFailAlloc_856_, 2, v_lctx_841_);
lean_ctor_set(v_reuseFailAlloc_856_, 3, v_localInstances_842_);
lean_ctor_set(v_reuseFailAlloc_856_, 4, v_defEqCtx_x3f_843_);
lean_ctor_set(v_reuseFailAlloc_856_, 5, v_synthPendingDepth_844_);
lean_ctor_set(v_reuseFailAlloc_856_, 6, v_customCanUnfoldPredicate_x3f_845_);
lean_ctor_set_uint8(v_reuseFailAlloc_856_, sizeof(void*)*7, v_trackZetaDelta_839_);
lean_ctor_set_uint8(v_reuseFailAlloc_856_, sizeof(void*)*7 + 1, v_univApprox_846_);
lean_ctor_set_uint8(v_reuseFailAlloc_856_, sizeof(void*)*7 + 2, v_inTypeClassResolution_847_);
lean_ctor_set_uint8(v_reuseFailAlloc_856_, sizeof(void*)*7 + 3, v_cacheInferType_848_);
v___x_854_ = v_reuseFailAlloc_856_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
lean_object* v___x_855_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e_822_, v_inst_823_, v___x_854_, v___y_825_, v___y_826_, v___y_827_);
v___x_855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_855_, 0, _res.v0);
}
lean_dec_ref(v___x_854_);
v___y_830_ = v___x_855_;
goto v___jp_829_;
}
}
}
else
{
lean_object* v___x_858_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e_822_, v_inst_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_);
v___x_858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_858_, 0, _res.v0);
}
lean_dec_ref(v___y_824_);
v___y_830_ = v___x_858_;
goto v___jp_829_;
}
v___jp_829_:
{
if (lean_ptr_tag(v___y_830_) == 0)
{
lean_object* v_a_831_; uint8_t v_tag_832_; 
v_a_831_ = lean_ctor_get(v___y_830_, 0);
lean_inc(v_a_831_);
lean_dec_ref_known(v___y_830_, 1);
v_tag_832_ = 0;
struct lean_results_1 _res = {v_a_831_, v_tag_832_};
return _res;
}
else
{
lean_object* v_a_833_; uint8_t v_tag_834_; 
v_a_833_ = lean_ctor_get(v___y_830_, 0);
lean_inc(v_a_833_);
lean_dec_ref_known(v___y_830_, 1);
v_tag_834_ = 1;
struct lean_results_1 _res = {v_a_833_, v_tag_834_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchesInstance___lam__0___boxed(lean_object* v___x_859_, lean_object* v_e_860_, lean_object* v_inst_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_){
_start:
{
uint8_t v___x_418__boxed_867_; lean_object* v_res_868_; 
v___x_418__boxed_867_ = lean_unbox(v___x_859_);
{
struct lean_results_1 _res = l_Lean_Meta_matchesInstance___lam__0(v___x_418__boxed_867_, v_e_860_, v_inst_861_, v___y_862_, v___y_863_, v___y_864_, v___y_865_);
v_res_868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_868_, 0, _res.v0);
}
lean_dec(v___y_865_);
lean_dec_ref(v___y_864_);
lean_dec(v___y_863_);
return v_res_868_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchesInstance(lean_object* v_e_869_, lean_object* v_inst_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
uint8_t v___x_876_; lean_object* v___x_877_; lean_object* v___f_878_; uint8_t v___x_879_; 
v___x_876_ = 3;
v___x_877_ = lean_box(v___x_876_);
v___f_878_ = lean_alloc_closure((void*)(l_Lean_Meta_matchesInstance___lam__0___boxed), 8, 3);
lean_closure_set(v___f_878_, 0, v___x_877_);
lean_closure_set(v___f_878_, 1, v_e_869_);
lean_closure_set(v___f_878_, 2, v_inst_870_);
v___x_879_ = 0;
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0___redArg(v___f_878_, v___x_879_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchesInstance___boxed(lean_object* v_e_882_, lean_object* v_inst_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_){
_start:
{
lean_object* v_res_889_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchesInstance(v_e_882_, v_inst_883_, v_a_884_, v_a_885_, v_a_886_, v_a_887_);
v_res_889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_889_, 0, _res.v0);
}
lean_dec(v_a_887_);
lean_dec_ref(v_a_886_);
lean_dec(v_a_885_);
lean_dec_ref(v_a_884_);
return v_res_889_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isOffset_x3f(lean_object* v_e_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_){
_start:
{
lean_object* v_a_897_; lean_object* v_b_898_; lean_object* v___y_899_; lean_object* v___y_900_; lean_object* v___y_901_; lean_object* v___y_902_; lean_object* v___y_933_; uint8_t v___y_934_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_890_, v_a_892_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
if (v___y_934_ == 0)
{
lean_object* v___x_935_; uint8_t v___x_936_; 
v___x_935_ = l_Lean_Expr_cleanupAnnotations(v___y_933_);
lean_dec(v___y_933_);
v___x_936_ = l_Lean_Expr_isApp(v___x_935_);
if (v___x_936_ == 0)
{
lean_dec_ref(v___x_935_);
goto v___jp_930_;
}
else
{
lean_object* v_arg_937_; lean_object* v___x_938_; lean_object* v___x_939_; uint8_t v___x_940_; 
v_arg_937_ = lean_ctor_get(v___x_935_, 1);
lean_inc_ref(v_arg_937_);
v___x_938_ = l_Lean_Expr_appFnCleanup___redArg(v___x_935_);
lean_dec_ref(v___x_935_);
v___x_939_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__1));
v___x_940_ = l_Lean_Expr_isConstOf(v___x_938_, v___x_939_);
if (v___x_940_ == 0)
{
uint8_t v___x_941_; 
v___x_941_ = l_Lean_Expr_isApp(v___x_938_);
if (v___x_941_ == 0)
{
lean_dec_ref(v___x_938_);
lean_dec_ref(v_arg_937_);
goto v___jp_930_;
}
else
{
lean_object* v_arg_942_; lean_object* v___x_943_; lean_object* v___x_944_; uint8_t v___x_945_; 
v_arg_942_ = lean_ctor_get(v___x_938_, 1);
lean_inc_ref(v_arg_942_);
v___x_943_ = l_Lean_Expr_appFnCleanup___redArg(v___x_938_);
lean_dec_ref(v___x_938_);
v___x_944_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__13));
v___x_945_ = l_Lean_Expr_isConstOf(v___x_943_, v___x_944_);
if (v___x_945_ == 0)
{
uint8_t v___x_946_; 
v___x_946_ = l_Lean_Expr_isApp(v___x_943_);
if (v___x_946_ == 0)
{
lean_dec_ref(v___x_943_);
lean_dec_ref(v_arg_942_);
lean_dec_ref(v_arg_937_);
goto v___jp_930_;
}
else
{
lean_object* v___x_947_; uint8_t v___x_948_; 
v___x_947_ = l_Lean_Expr_appFnCleanup___redArg(v___x_943_);
v___x_948_ = l_Lean_Expr_isApp(v___x_947_);
if (v___x_948_ == 0)
{
lean_dec_ref(v___x_947_);
lean_dec_ref(v___x_943_);
lean_dec_ref(v_arg_942_);
lean_dec_ref(v_arg_937_);
goto v___jp_930_;
}
else
{
lean_object* v_arg_949_; lean_object* v___x_950_; lean_object* v___x_951_; uint8_t v___x_952_; 
v_arg_949_ = lean_ctor_get(v___x_943_, 1);
lean_inc_ref(v_arg_949_);
lean_dec_ref(v___x_943_);
v___x_950_ = l_Lean_Expr_appFnCleanup___redArg(v___x_947_);
lean_dec_ref(v___x_947_);
v___x_951_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__28));
v___x_952_ = l_Lean_Expr_isConstOf(v___x_950_, v___x_951_);
if (v___x_952_ == 0)
{
uint8_t v___x_953_; 
v___x_953_ = l_Lean_Expr_isApp(v___x_950_);
if (v___x_953_ == 0)
{
lean_dec_ref(v___x_950_);
lean_dec_ref(v_arg_949_);
lean_dec_ref(v_arg_942_);
lean_dec_ref(v_arg_937_);
goto v___jp_930_;
}
else
{
lean_object* v___x_954_; uint8_t v___x_955_; 
v___x_954_ = l_Lean_Expr_appFnCleanup___redArg(v___x_950_);
lean_dec_ref(v___x_950_);
v___x_955_ = l_Lean_Expr_isApp(v___x_954_);
if (v___x_955_ == 0)
{
lean_dec_ref(v___x_954_);
lean_dec_ref(v_arg_949_);
lean_dec_ref(v_arg_942_);
lean_dec_ref(v_arg_937_);
goto v___jp_930_;
}
else
{
lean_object* v___x_956_; lean_object* v___x_957_; uint8_t v___x_958_; 
v___x_956_ = l_Lean_Expr_appFnCleanup___redArg(v___x_954_);
lean_dec_ref(v___x_954_);
v___x_957_ = ((lean_object*)(l___private_Lean_Meta_Offset_0__Lean_Meta_evalNat_visit___closed__48));
v___x_958_ = l_Lean_Expr_isConstOf(v___x_956_, v___x_957_);
lean_dec_ref(v___x_956_);
if (v___x_958_ == 0)
{
lean_dec_ref(v_arg_949_);
lean_dec_ref(v_arg_942_);
lean_dec_ref(v_arg_937_);
goto v___jp_930_;
}
else
{
lean_object* v___x_959_; lean_object* v___y_960_; uint8_t v___y_961_; 
v___x_959_ = l_Lean_Nat_mkInstHAdd;
{
struct lean_results_1 _res = l_Lean_Meta_matchesInstance(v_arg_949_, v___x_959_, v_a_891_, v_a_892_, v_a_893_, v_a_894_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
if (v___y_961_ == 0)
{
uint8_t v___x_962_; 
v___x_962_ = lean_unbox(v___y_960_);
lean_dec(v___y_960_);
if (v___x_962_ == 0)
{
lean_object* v___x_963_; uint8_t v_tag_964_; 
lean_dec_ref(v_arg_942_);
lean_dec_ref(v_arg_937_);
v___x_963_ = lean_box(0);
v_tag_964_ = 0;
struct lean_results_1 _res = {v___x_963_, v_tag_964_};
return _res;
}
else
{
v_a_897_ = v_arg_942_;
v_b_898_ = v_arg_937_;
v___y_899_ = v_a_891_;
v___y_900_ = v_a_892_;
v___y_901_ = v_a_893_;
v___y_902_ = v_a_894_;
goto v___jp_896_;
}
}
else
{
uint8_t v_tag_965_; 
lean_dec_ref(v_arg_942_);
lean_dec_ref(v_arg_937_);
v_tag_965_ = 1;
struct lean_results_1 _res = {v___y_960_, v_tag_965_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_966_; lean_object* v___y_967_; uint8_t v___y_968_; 
lean_dec_ref(v___x_950_);
v___x_966_ = l_Lean_Nat_mkInstAdd;
{
struct lean_results_1 _res = l_Lean_Meta_matchesInstance(v_arg_949_, v___x_966_, v_a_891_, v_a_892_, v_a_893_, v_a_894_);
v___y_967_ = _res.v0;
v___y_968_ = _res.v1;
}
if (v___y_968_ == 0)
{
uint8_t v___x_969_; 
v___x_969_ = lean_unbox(v___y_967_);
lean_dec(v___y_967_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; uint8_t v_tag_971_; 
lean_dec_ref(v_arg_942_);
lean_dec_ref(v_arg_937_);
v___x_970_ = lean_box(0);
v_tag_971_ = 0;
struct lean_results_1 _res = {v___x_970_, v_tag_971_};
return _res;
}
else
{
v_a_897_ = v_arg_942_;
v_b_898_ = v_arg_937_;
v___y_899_ = v_a_891_;
v___y_900_ = v_a_892_;
v___y_901_ = v_a_893_;
v___y_902_ = v_a_894_;
goto v___jp_896_;
}
}
else
{
uint8_t v_tag_972_; 
lean_dec_ref(v_arg_942_);
lean_dec_ref(v_arg_937_);
v_tag_972_ = 1;
struct lean_results_1 _res = {v___y_967_, v_tag_972_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_943_);
v_a_897_ = v_arg_942_;
v_b_898_ = v_arg_937_;
v___y_899_ = v_a_891_;
v___y_900_ = v_a_892_;
v___y_901_ = v_a_893_;
v___y_902_ = v_a_894_;
goto v___jp_896_;
}
}
}
else
{
lean_object* v___y_973_; uint8_t v___y_974_; 
lean_dec_ref(v___x_938_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Offset_0__Lean_Meta_getOffset(v_arg_937_, v_a_891_, v_a_892_, v_a_893_, v_a_894_);
v___y_973_ = _res.v0;
v___y_974_ = _res.v1;
}
if (v___y_974_ == 0)
{
lean_object* v_fst_975_; lean_object* v_snd_976_; lean_object* v___x_978_; uint8_t v_isShared_979_; uint8_t v_isSharedCheck_987_; 
v_fst_975_ = lean_ctor_get(v___y_973_, 0);
v_snd_976_ = lean_ctor_get(v___y_973_, 1);
v_isSharedCheck_987_ = !lean_is_exclusive(v___y_973_);
if (v_isSharedCheck_987_ == 0)
{
v___x_978_ = v___y_973_;
v_isShared_979_ = v_isSharedCheck_987_;
goto v_resetjp_977_;
}
else
{
lean_inc(v_snd_976_);
lean_inc(v_fst_975_);
lean_dec(v___y_973_);
v___x_978_ = lean_box(0);
v_isShared_979_ = v_isSharedCheck_987_;
goto v_resetjp_977_;
}
v_resetjp_977_:
{
lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_983_; 
v___x_980_ = lean_unsigned_to_nat(1u);
v___x_981_ = lean_nat_add(v_snd_976_, v___x_980_);
lean_dec(v_snd_976_);
if (v_isShared_979_ == 0)
{
lean_ctor_set(v___x_978_, 1, v___x_981_);
v___x_983_ = v___x_978_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v_fst_975_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v___x_981_);
v___x_983_ = v_reuseFailAlloc_986_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
lean_object* v___x_984_; uint8_t v_tag_985_; 
v___x_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_984_, 0, v___x_983_);
v_tag_985_ = 0;
struct lean_results_1 _res = {v___x_984_, v_tag_985_};
return _res;
}
}
}
else
{
uint8_t v_tag_988_; 
v_tag_988_ = 1;
struct lean_results_1 _res = {v___y_973_, v_tag_988_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_989_; 
v_tag_989_ = 1;
struct lean_results_1 _res = {v___y_933_, v_tag_989_};
return _res;
}
v___jp_896_:
{
lean_object* v___y_903_; uint8_t v___y_904_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_b_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_);
v___y_903_ = _res.v0;
v___y_904_ = _res.v1;
}
if (v___y_904_ == 0)
{
if (!lean_is_scalar(v___y_903_))
{
lean_object* v_val_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_928_; 
v_val_907_ = lean_ctor_get(v___y_903_, 0);
v_isSharedCheck_928_ = !lean_is_exclusive(v___y_903_);
if (v_isSharedCheck_928_ == 0)
{
v___x_909_ = v___y_903_;
v_isShared_910_ = v_isSharedCheck_928_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_val_907_);
lean_dec(v___y_903_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_928_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v___y_911_; uint8_t v___y_912_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Offset_0__Lean_Meta_getOffset(v_a_897_, v___y_899_, v___y_900_, v___y_901_, v___y_902_);
v___y_911_ = _res.v0;
v___y_912_ = _res.v1;
}
if (v___y_912_ == 0)
{
lean_object* v_fst_913_; lean_object* v_snd_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_926_; 
v_fst_913_ = lean_ctor_get(v___y_911_, 0);
v_snd_914_ = lean_ctor_get(v___y_911_, 1);
v_isSharedCheck_926_ = !lean_is_exclusive(v___y_911_);
if (v_isSharedCheck_926_ == 0)
{
v___x_916_ = v___y_911_;
v_isShared_917_ = v_isSharedCheck_926_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_snd_914_);
lean_inc(v_fst_913_);
lean_dec(v___y_911_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_926_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
lean_object* v___x_918_; lean_object* v___x_920_; 
v___x_918_ = lean_nat_add(v_snd_914_, v_val_907_);
lean_dec(v_val_907_);
lean_dec(v_snd_914_);
if (v_isShared_917_ == 0)
{
lean_ctor_set(v___x_916_, 1, v___x_918_);
v___x_920_ = v___x_916_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v_fst_913_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v___x_918_);
v___x_920_ = v_reuseFailAlloc_925_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
lean_object* v___x_922_; 
if (v_isShared_910_ == 0)
{
lean_ctor_set(v___x_909_, 0, v___x_920_);
v___x_922_ = v___x_909_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v___x_920_);
v___x_922_ = v_reuseFailAlloc_924_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
uint8_t v_tag_923_; 
v_tag_923_ = 0;
struct lean_results_1 _res = {v___x_922_, v_tag_923_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_927_; 
lean_del_object(v___x_909_);
lean_dec(v_val_907_);
v_tag_927_ = 1;
struct lean_results_1 _res = {v___y_911_, v_tag_927_};
return _res;
}
}
}
else
{
lean_object* v___x_905_; uint8_t v_tag_906_; 
lean_dec_ref(v_a_897_);
v___x_905_ = lean_box(0);
v_tag_906_ = 0;
struct lean_results_1 _res = {v___x_905_, v_tag_906_};
return _res;
}
}
else
{
uint8_t v_tag_929_; 
lean_dec_ref(v_a_897_);
v_tag_929_ = 1;
struct lean_results_1 _res = {v___y_903_, v_tag_929_};
return _res;
}
}
v___jp_930_:
{
lean_object* v___x_931_; uint8_t v_tag_932_; 
v___x_931_ = lean_box(0);
v_tag_932_ = 0;
struct lean_results_1 _res = {v___x_931_, v_tag_932_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_getOffset(lean_object* v_e_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_){
_start:
{
lean_object* v___y_996_; uint8_t v___y_997_; 
lean_inc_ref(v_e_990_);
{
struct lean_results_1 _res = l_Lean_Meta_isOffset_x3f(v_e_990_, v_a_991_, v_a_992_, v_a_993_, v_a_994_);
v___y_996_ = _res.v0;
v___y_997_ = _res.v1;
}
if (v___y_997_ == 0)
{
if (!lean_is_scalar(v___y_996_))
{
lean_object* v_val_1001_; uint8_t v_tag_1002_; 
lean_dec_ref(v_e_990_);
v_val_1001_ = lean_ctor_get(v___y_996_, 0);
lean_inc(v_val_1001_);
lean_dec_ref_known(v___y_996_, 1);
v_tag_1002_ = 0;
struct lean_results_1 _res = {v_val_1001_, v_tag_1002_};
return _res;
}
else
{
lean_object* v___x_998_; lean_object* v___x_999_; uint8_t v_tag_1000_; 
v___x_998_ = lean_unsigned_to_nat(0u);
v___x_999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_999_, 0, v_e_990_);
lean_ctor_set(v___x_999_, 1, v___x_998_);
v_tag_1000_ = 0;
struct lean_results_1 _res = {v___x_999_, v_tag_1000_};
return _res;
}
}
else
{
uint8_t v_tag_1003_; 
lean_dec_ref(v_e_990_);
v_tag_1003_ = 1;
struct lean_results_1 _res = {v___y_996_, v_tag_1003_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_getOffset___boxed(lean_object* v_e_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_){
_start:
{
lean_object* v_res_1010_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Offset_0__Lean_Meta_getOffset(v_e_1004_, v_a_1005_, v_a_1006_, v_a_1007_, v_a_1008_);
v_res_1010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1010_, 0, _res.v0);
}
lean_dec(v_a_1008_);
lean_dec_ref(v_a_1007_);
lean_dec(v_a_1006_);
lean_dec_ref(v_a_1005_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isOffset_x3f___boxed(lean_object* v_e_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_){
_start:
{
lean_object* v_res_1017_; 
{
struct lean_results_1 _res = l_Lean_Meta_isOffset_x3f(v_e_1011_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_);
v_res_1017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1017_, 0, _res.v0);
}
lean_dec(v_a_1015_);
lean_dec_ref(v_a_1014_);
lean_dec(v_a_1013_);
lean_dec_ref(v_a_1012_);
return v_res_1017_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Offset_0__Lean_Meta_isNatZero(lean_object* v_e_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_){
_start:
{
lean_object* v___y_1024_; uint8_t v___y_1025_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_e_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_);
v___y_1024_ = _res.v0;
v___y_1025_ = _res.v1;
}
if (v___y_1025_ == 0)
{
if (lean_obj_tag(v___y_1024_) == 1)
{
lean_object* v_val_1026_; lean_object* v___x_1027_; uint8_t v___x_1028_; uint8_t v_tag_1029_; lean_object* v___x_1030_; 
v_val_1026_ = lean_ctor_get(v___y_1024_, 0);
lean_inc(v_val_1026_);
lean_dec_ref_known(v___y_1024_, 1);
v___x_1027_ = lean_unsigned_to_nat(0u);
v___x_1028_ = lean_nat_dec_eq(v_val_1026_, v___x_1027_);
lean_dec(v_val_1026_);
v_tag_1029_ = 0;
v___x_1030_ = lean_box(v___x_1028_);
struct lean_results_1 _res = {v___x_1030_, v_tag_1029_};
return _res;
}
else
{
uint8_t v___x_1031_; uint8_t v_tag_1032_; lean_object* v___x_1033_; 
lean_dec(v___y_1024_);
v___x_1031_ = 0;
v_tag_1032_ = 0;
v___x_1033_ = lean_box(v___x_1031_);
struct lean_results_1 _res = {v___x_1033_, v_tag_1032_};
return _res;
}
}
else
{
uint8_t v_tag_1034_; 
v_tag_1034_ = 1;
struct lean_results_1 _res = {v___y_1024_, v_tag_1034_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Offset_0__Lean_Meta_isNatZero___boxed(lean_object* v_e_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_){
_start:
{
lean_object* v_res_1041_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Offset_0__Lean_Meta_isNatZero(v_e_1035_, v_a_1036_, v_a_1037_, v_a_1038_, v_a_1039_);
v_res_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1041_, 0, _res.v0);
}
lean_dec(v_a_1039_);
lean_dec_ref(v_a_1038_);
lean_dec(v_a_1037_);
lean_dec_ref(v_a_1036_);
return v_res_1041_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkOffset(lean_object* v_e_1042_, lean_object* v_offset_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_){
_start:
{
lean_object* v___x_1049_; uint8_t v___x_1050_; 
v___x_1049_ = lean_unsigned_to_nat(0u);
v___x_1050_ = lean_nat_dec_eq(v_offset_1043_, v___x_1049_);
if (v___x_1050_ == 0)
{
lean_object* v___y_1051_; uint8_t v___y_1052_; 
lean_inc_ref(v_e_1042_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Offset_0__Lean_Meta_isNatZero(v_e_1042_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_);
v___y_1051_ = _res.v0;
v___y_1052_ = _res.v1;
}
if (v___y_1052_ == 0)
{
uint8_t v___x_1053_; 
v___x_1053_ = lean_unbox(v___y_1051_);
lean_dec(v___y_1051_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; lean_object* v___x_1055_; uint8_t v_tag_1056_; 
v___x_1054_ = l_Lean_mkNatLit(v_offset_1043_);
v___x_1055_ = l_Lean_mkNatAdd(v_e_1042_, v___x_1054_);
v_tag_1056_ = 0;
struct lean_results_1 _res = {v___x_1055_, v_tag_1056_};
return _res;
}
else
{
lean_object* v___x_1057_; uint8_t v_tag_1058_; 
lean_dec_ref(v_e_1042_);
v___x_1057_ = l_Lean_mkNatLit(v_offset_1043_);
v_tag_1058_ = 0;
struct lean_results_1 _res = {v___x_1057_, v_tag_1058_};
return _res;
}
}
else
{
uint8_t v_tag_1059_; 
lean_dec(v_offset_1043_);
lean_dec_ref(v_e_1042_);
v_tag_1059_ = 1;
struct lean_results_1 _res = {v___y_1051_, v_tag_1059_};
return _res;
}
}
else
{
uint8_t v_tag_1060_; 
lean_dec(v_offset_1043_);
v_tag_1060_ = 0;
struct lean_results_1 _res = {v_e_1042_, v_tag_1060_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkOffset___boxed(lean_object* v_e_1061_, lean_object* v_offset_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_){
_start:
{
lean_object* v_res_1068_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkOffset(v_e_1061_, v_offset_1062_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
lean_dec(v_a_1066_);
lean_dec_ref(v_a_1065_);
lean_dec(v_a_1064_);
lean_dec_ref(v_a_1063_);
return v_res_1068_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isDefEqOffset___lam__0(lean_object* v_s_1069_, lean_object* v_t_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
lean_object* v___x_1076_; 
v___x_1076_ = lean_is_expr_def_eq(v_s_1069_, v_t_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_);
if (lean_ptr_tag(v___x_1076_) == 0)
{
lean_object* v_a_1077_; uint8_t v___x_1078_; uint8_t v___x_1079_; uint8_t v_tag_1080_; lean_object* v___x_1081_; 
v_a_1077_ = lean_ctor_get(v___x_1076_, 0);
lean_inc(v_a_1077_);
lean_dec_ref_known(v___x_1076_, 1);
v___x_1078_ = lean_unbox(v_a_1077_);
lean_dec(v_a_1077_);
v___x_1079_ = l_Lean_Bool_toLBool(v___x_1078_);
v_tag_1080_ = 0;
v___x_1081_ = lean_box(v___x_1079_);
struct lean_results_1 _res = {v___x_1081_, v_tag_1080_};
return _res;
}
else
{
lean_object* v_a_1082_; uint8_t v_tag_1083_; 
v_a_1082_ = lean_ctor_get(v___x_1076_, 0);
lean_inc(v_a_1082_);
lean_dec_ref_known(v___x_1076_, 1);
v_tag_1083_ = 1;
struct lean_results_1 _res = {v_a_1082_, v_tag_1083_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isDefEqOffset___lam__0___boxed(lean_object* v_s_1084_, lean_object* v_t_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_){
_start:
{
lean_object* v_res_1091_; 
{
struct lean_results_1 _res = l_Lean_Meta_isDefEqOffset___lam__0(v_s_1084_, v_t_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
v_res_1091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1091_, 0, _res.v0);
}
return v_res_1091_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isDefEqOffset___lam__1(uint8_t v___x_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_){
_start:
{
uint8_t v_tag_1098_; lean_object* v___x_1099_; 
v_tag_1098_ = 0;
v___x_1099_ = lean_box(v___x_1092_);
struct lean_results_1 _res = {v___x_1099_, v_tag_1098_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isDefEqOffset___lam__1___boxed(lean_object* v___x_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_){
_start:
{
uint8_t v___x_2520__boxed_1106_; lean_object* v_res_1107_; 
v___x_2520__boxed_1106_ = lean_unbox(v___x_1100_);
{
struct lean_results_1 _res = l_Lean_Meta_isDefEqOffset___lam__1(v___x_2520__boxed_1106_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_);
v_res_1107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1107_, 0, _res.v0);
}
lean_dec(v___y_1104_);
lean_dec_ref(v___y_1103_);
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
return v_res_1107_;
}
}
static lean_object* _init_l_Lean_Meta_isDefEqOffset___closed__1(void){
_start:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; 
v___x_1110_ = lean_box(0);
v___x_1111_ = ((lean_object*)(l_Lean_Meta_isDefEqOffset___closed__0));
v___x_1112_ = l_Lean_mkConst(v___x_1111_, v___x_1110_);
return v___x_1112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isDefEqOffset(lean_object* v_s_1116_, lean_object* v_t_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_){
_start:
{
lean_object* v_x_1124_; lean_object* v___y_1125_; lean_object* v___y_1126_; lean_object* v___y_1127_; lean_object* v___y_1128_; lean_object* v_s_1145_; lean_object* v_t_1146_; lean_object* v___y_1147_; lean_object* v___y_1148_; lean_object* v___y_1149_; lean_object* v___y_1150_; lean_object* v___x_1152_; uint8_t v_offsetCnstrs_1153_; 
v___x_1152_ = l_Lean_Meta_Context_config(v_a_1118_);
v_offsetCnstrs_1153_ = lean_ctor_get_uint8(v___x_1152_, 8);
lean_dec_ref(v___x_1152_);
if (v_offsetCnstrs_1153_ == 0)
{
uint8_t v___x_1154_; uint8_t v_tag_1155_; lean_object* v___x_1156_; 
lean_dec_ref(v_t_1117_);
lean_dec_ref(v_s_1116_);
v___x_1154_ = 2;
v_tag_1155_ = 0;
v___x_1156_ = lean_box(v___x_1154_);
struct lean_results_1 _res = {v___x_1156_, v_tag_1155_};
return _res;
}
else
{
lean_object* v___y_1157_; uint8_t v___y_1158_; 
lean_inc_ref(v_s_1116_);
{
struct lean_results_1 _res = l_Lean_Meta_isOffset_x3f(v_s_1116_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
v___y_1157_ = _res.v0;
v___y_1158_ = _res.v1;
}
if (v___y_1158_ == 0)
{
if (!lean_is_scalar(v___y_1157_))
{
lean_object* v_val_1187_; lean_object* v_fst_1188_; lean_object* v_snd_1189_; lean_object* v___y_1190_; uint8_t v___y_1191_; 
v_val_1187_ = lean_ctor_get(v___y_1157_, 0);
lean_inc(v_val_1187_);
lean_dec_ref_known(v___y_1157_, 1);
v_fst_1188_ = lean_ctor_get(v_val_1187_, 0);
lean_inc(v_fst_1188_);
v_snd_1189_ = lean_ctor_get(v_val_1187_, 1);
lean_inc(v_snd_1189_);
lean_dec(v_val_1187_);
lean_inc_ref(v_t_1117_);
{
struct lean_results_1 _res = l_Lean_Meta_isOffset_x3f(v_t_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
v___y_1190_ = _res.v0;
v___y_1191_ = _res.v1;
}
if (v___y_1191_ == 0)
{
if (!lean_is_scalar(v___y_1190_))
{
lean_object* v_val_1203_; lean_object* v_fst_1204_; lean_object* v_snd_1205_; uint8_t v___x_1206_; 
lean_dec_ref(v_t_1117_);
v_val_1203_ = lean_ctor_get(v___y_1190_, 0);
lean_inc(v_val_1203_);
lean_dec_ref_known(v___y_1190_, 1);
v_fst_1204_ = lean_ctor_get(v_val_1203_, 0);
lean_inc(v_fst_1204_);
v_snd_1205_ = lean_ctor_get(v_val_1203_, 1);
lean_inc(v_snd_1205_);
lean_dec(v_val_1203_);
v___x_1206_ = lean_nat_dec_eq(v_snd_1189_, v_snd_1205_);
if (v___x_1206_ == 0)
{
uint8_t v___x_1207_; 
v___x_1207_ = lean_nat_dec_lt(v_snd_1189_, v_snd_1205_);
if (v___x_1207_ == 0)
{
lean_object* v___x_1208_; lean_object* v___y_1209_; uint8_t v___y_1210_; 
v___x_1208_ = lean_nat_sub(v_snd_1189_, v_snd_1205_);
lean_dec(v_snd_1205_);
lean_dec(v_snd_1189_);
{
struct lean_results_1 _res = l_Lean_Meta_mkOffset(v_fst_1188_, v___x_1208_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
v___y_1209_ = _res.v0;
v___y_1210_ = _res.v1;
}
if (v___y_1210_ == 0)
{
v_s_1145_ = v___y_1209_;
v_t_1146_ = v_fst_1204_;
v___y_1147_ = v_a_1118_;
v___y_1148_ = v_a_1119_;
v___y_1149_ = v_a_1120_;
v___y_1150_ = v_a_1121_;
goto v___jp_1144_;
}
else
{
uint8_t v_tag_1211_; 
lean_dec(v_fst_1204_);
lean_dec_ref(v_s_1116_);
v_tag_1211_ = 1;
struct lean_results_1 _res = {v___y_1209_, v_tag_1211_};
return _res;
}
}
else
{
lean_object* v___x_1212_; lean_object* v___y_1213_; uint8_t v___y_1214_; 
v___x_1212_ = lean_nat_sub(v_snd_1205_, v_snd_1189_);
lean_dec(v_snd_1189_);
lean_dec(v_snd_1205_);
{
struct lean_results_1 _res = l_Lean_Meta_mkOffset(v_fst_1204_, v___x_1212_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
v___y_1213_ = _res.v0;
v___y_1214_ = _res.v1;
}
if (v___y_1214_ == 0)
{
v_s_1145_ = v_fst_1188_;
v_t_1146_ = v___y_1213_;
v___y_1147_ = v_a_1118_;
v___y_1148_ = v_a_1119_;
v___y_1149_ = v_a_1120_;
v___y_1150_ = v_a_1121_;
goto v___jp_1144_;
}
else
{
uint8_t v_tag_1215_; 
lean_dec(v_fst_1188_);
lean_dec_ref(v_s_1116_);
v_tag_1215_ = 1;
struct lean_results_1 _res = {v___y_1213_, v_tag_1215_};
return _res;
}
}
}
else
{
lean_dec(v_snd_1205_);
lean_dec(v_snd_1189_);
v_s_1145_ = v_fst_1188_;
v_t_1146_ = v_fst_1204_;
v___y_1147_ = v_a_1118_;
v___y_1148_ = v_a_1119_;
v___y_1149_ = v_a_1120_;
v___y_1150_ = v_a_1121_;
goto v___jp_1144_;
}
}
else
{
lean_object* v___y_1192_; uint8_t v___y_1193_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_t_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
v___y_1192_ = _res.v0;
v___y_1193_ = _res.v1;
}
if (v___y_1193_ == 0)
{
if (!lean_is_scalar(v___y_1192_))
{
lean_object* v_val_1197_; uint8_t v___x_1198_; 
v_val_1197_ = lean_ctor_get(v___y_1192_, 0);
lean_inc(v_val_1197_);
lean_dec_ref_known(v___y_1192_, 1);
v___x_1198_ = lean_nat_dec_le(v_snd_1189_, v_val_1197_);
if (v___x_1198_ == 0)
{
lean_object* v___f_1199_; 
lean_dec(v_val_1197_);
lean_dec(v_snd_1189_);
lean_dec(v_fst_1188_);
v___f_1199_ = ((lean_object*)(l_Lean_Meta_isDefEqOffset___closed__2));
v_x_1124_ = v___f_1199_;
v___y_1125_ = v_a_1118_;
v___y_1126_ = v_a_1119_;
v___y_1127_ = v_a_1120_;
v___y_1128_ = v_a_1121_;
goto v___jp_1123_;
}
else
{
lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___x_1200_ = lean_nat_sub(v_val_1197_, v_snd_1189_);
lean_dec(v_snd_1189_);
lean_dec(v_val_1197_);
v___x_1201_ = l_Lean_mkNatLit(v___x_1200_);
v_s_1145_ = v_fst_1188_;
v_t_1146_ = v___x_1201_;
v___y_1147_ = v_a_1118_;
v___y_1148_ = v_a_1119_;
v___y_1149_ = v_a_1120_;
v___y_1150_ = v_a_1121_;
goto v___jp_1144_;
}
}
else
{
uint8_t v___x_1194_; uint8_t v_tag_1195_; lean_object* v___x_1196_; 
lean_dec(v_snd_1189_);
lean_dec(v_fst_1188_);
lean_dec_ref(v_s_1116_);
v___x_1194_ = 2;
v_tag_1195_ = 0;
v___x_1196_ = lean_box(v___x_1194_);
struct lean_results_1 _res = {v___x_1196_, v_tag_1195_};
return _res;
}
}
else
{
uint8_t v_tag_1202_; 
lean_dec(v_snd_1189_);
lean_dec(v_fst_1188_);
lean_dec_ref(v_s_1116_);
v_tag_1202_ = 1;
struct lean_results_1 _res = {v___y_1192_, v_tag_1202_};
return _res;
}
}
}
else
{
uint8_t v_tag_1216_; 
lean_dec(v_snd_1189_);
lean_dec(v_fst_1188_);
lean_dec_ref(v_t_1117_);
lean_dec_ref(v_s_1116_);
v_tag_1216_ = 1;
struct lean_results_1 _res = {v___y_1190_, v_tag_1216_};
return _res;
}
}
else
{
lean_object* v___y_1159_; uint8_t v___y_1160_; 
lean_inc_ref(v_s_1116_);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_s_1116_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
v___y_1159_ = _res.v0;
v___y_1160_ = _res.v1;
}
if (v___y_1160_ == 0)
{
if (!lean_is_scalar(v___y_1159_))
{
lean_object* v_val_1164_; lean_object* v___y_1165_; uint8_t v___y_1166_; 
v_val_1164_ = lean_ctor_get(v___y_1159_, 0);
lean_inc(v_val_1164_);
lean_dec_ref_known(v___y_1159_, 1);
lean_inc_ref(v_t_1117_);
{
struct lean_results_1 _res = l_Lean_Meta_isOffset_x3f(v_t_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
v___y_1165_ = _res.v0;
v___y_1166_ = _res.v1;
}
if (v___y_1166_ == 0)
{
if (!lean_is_scalar(v___y_1165_))
{
lean_object* v_val_1178_; lean_object* v_fst_1179_; lean_object* v_snd_1180_; uint8_t v___x_1181_; 
lean_dec_ref(v_t_1117_);
v_val_1178_ = lean_ctor_get(v___y_1165_, 0);
lean_inc(v_val_1178_);
lean_dec_ref_known(v___y_1165_, 1);
v_fst_1179_ = lean_ctor_get(v_val_1178_, 0);
lean_inc(v_fst_1179_);
v_snd_1180_ = lean_ctor_get(v_val_1178_, 1);
lean_inc(v_snd_1180_);
lean_dec(v_val_1178_);
v___x_1181_ = lean_nat_dec_le(v_snd_1180_, v_val_1164_);
if (v___x_1181_ == 0)
{
lean_object* v___f_1182_; 
lean_dec(v_snd_1180_);
lean_dec(v_fst_1179_);
lean_dec(v_val_1164_);
v___f_1182_ = ((lean_object*)(l_Lean_Meta_isDefEqOffset___closed__2));
v_x_1124_ = v___f_1182_;
v___y_1125_ = v_a_1118_;
v___y_1126_ = v_a_1119_;
v___y_1127_ = v_a_1120_;
v___y_1128_ = v_a_1121_;
goto v___jp_1123_;
}
else
{
lean_object* v___x_1183_; lean_object* v___x_1184_; 
v___x_1183_ = lean_nat_sub(v_val_1164_, v_snd_1180_);
lean_dec(v_snd_1180_);
lean_dec(v_val_1164_);
v___x_1184_ = l_Lean_mkNatLit(v___x_1183_);
v_s_1145_ = v___x_1184_;
v_t_1146_ = v_fst_1179_;
v___y_1147_ = v_a_1118_;
v___y_1148_ = v_a_1119_;
v___y_1149_ = v_a_1120_;
v___y_1150_ = v_a_1121_;
goto v___jp_1144_;
}
}
else
{
lean_object* v___y_1167_; uint8_t v___y_1168_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_t_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
v___y_1167_ = _res.v0;
v___y_1168_ = _res.v1;
}
if (v___y_1168_ == 0)
{
if (!lean_is_scalar(v___y_1167_))
{
lean_object* v_val_1172_; uint8_t v___x_1173_; uint8_t v___x_1174_; lean_object* v___x_1175_; lean_object* v___f_1176_; 
v_val_1172_ = lean_ctor_get(v___y_1167_, 0);
lean_inc(v_val_1172_);
lean_dec_ref_known(v___y_1167_, 1);
v___x_1173_ = lean_nat_dec_eq(v_val_1164_, v_val_1172_);
lean_dec(v_val_1172_);
lean_dec(v_val_1164_);
v___x_1174_ = l_Lean_Bool_toLBool(v___x_1173_);
v___x_1175_ = lean_box(v___x_1174_);
v___f_1176_ = lean_alloc_closure((void*)(l_Lean_Meta_isDefEqOffset___lam__1___boxed), 6, 1);
lean_closure_set(v___f_1176_, 0, v___x_1175_);
v_x_1124_ = v___f_1176_;
v___y_1125_ = v_a_1118_;
v___y_1126_ = v_a_1119_;
v___y_1127_ = v_a_1120_;
v___y_1128_ = v_a_1121_;
goto v___jp_1123_;
}
else
{
uint8_t v___x_1169_; uint8_t v_tag_1170_; lean_object* v___x_1171_; 
lean_dec(v_val_1164_);
lean_dec_ref(v_s_1116_);
v___x_1169_ = 2;
v_tag_1170_ = 0;
v___x_1171_ = lean_box(v___x_1169_);
struct lean_results_1 _res = {v___x_1171_, v_tag_1170_};
return _res;
}
}
else
{
uint8_t v_tag_1177_; 
lean_dec(v_val_1164_);
lean_dec_ref(v_s_1116_);
v_tag_1177_ = 1;
struct lean_results_1 _res = {v___y_1167_, v_tag_1177_};
return _res;
}
}
}
else
{
uint8_t v_tag_1185_; 
lean_dec(v_val_1164_);
lean_dec_ref(v_t_1117_);
lean_dec_ref(v_s_1116_);
v_tag_1185_ = 1;
struct lean_results_1 _res = {v___y_1165_, v_tag_1185_};
return _res;
}
}
else
{
uint8_t v___x_1161_; uint8_t v_tag_1162_; lean_object* v___x_1163_; 
lean_dec_ref(v_t_1117_);
lean_dec_ref(v_s_1116_);
v___x_1161_ = 2;
v_tag_1162_ = 0;
v___x_1163_ = lean_box(v___x_1161_);
struct lean_results_1 _res = {v___x_1163_, v_tag_1162_};
return _res;
}
}
else
{
uint8_t v_tag_1186_; 
lean_dec_ref(v_t_1117_);
lean_dec_ref(v_s_1116_);
v_tag_1186_ = 1;
struct lean_results_1 _res = {v___y_1159_, v_tag_1186_};
return _res;
}
}
}
else
{
uint8_t v_tag_1217_; 
lean_dec_ref(v_t_1117_);
lean_dec_ref(v_s_1116_);
v_tag_1217_ = 1;
struct lean_results_1 _res = {v___y_1157_, v_tag_1217_};
return _res;
}
}
v___jp_1123_:
{
lean_object* v___x_1129_; 
v___x_1129_ = lean_infer_type(v_s_1116_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_);
if (lean_ptr_tag(v___x_1129_) == 0)
{
lean_object* v_a_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; uint8_t v___x_1133_; lean_object* v___y_1134_; uint8_t v___y_1135_; 
v_a_1130_ = lean_ctor_get(v___x_1129_, 0);
lean_inc(v_a_1130_);
lean_dec_ref_known(v___x_1129_, 1);
v___x_1131_ = lean_obj_once(&l_Lean_Meta_isDefEqOffset___closed__1, &l_Lean_Meta_isDefEqOffset___closed__1_once, _init_l_Lean_Meta_isDefEqOffset___closed__1);
v___x_1132_ = lean_alloc_closure((void*)(l_Lean_Meta_isExprDefEqAux___boxed), 7, 2);
lean_closure_set(v___x_1132_, 0, v_a_1130_);
lean_closure_set(v___x_1132_, 1, v___x_1131_);
v___x_1133_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_matchesInstance_spec__0___redArg(v___x_1132_, v___x_1133_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_);
v___y_1134_ = _res.v0;
v___y_1135_ = _res.v1;
}
if (v___y_1135_ == 0)
{
uint8_t v___x_1136_; 
v___x_1136_ = lean_unbox(v___y_1134_);
lean_dec(v___y_1134_);
if (v___x_1136_ == 0)
{
uint8_t v___x_1137_; uint8_t v_tag_1138_; lean_object* v___x_1139_; 
lean_dec_ref(v_x_1124_);
v___x_1137_ = 2;
v_tag_1138_ = 0;
v___x_1139_ = lean_box(v___x_1137_);
struct lean_results_1 _res = {v___x_1139_, v_tag_1138_};
return _res;
}
else
{
lean_object* v___x_1140_; 
lean_inc(v___y_1128_);
lean_inc_ref(v___y_1127_);
lean_inc(v___y_1126_);
lean_inc_ref(v___y_1125_);
v___x_1140_ = lean_apply_5(v_x_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1140_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1140_);
lean_dec_ref(v___x_1140_);
return _res;
}
}
else
{
uint8_t v_tag_1141_; 
lean_dec_ref(v_x_1124_);
v_tag_1141_ = 1;
struct lean_results_1 _res = {v___y_1134_, v_tag_1141_};
return _res;
}
}
else
{
lean_object* v_a_1142_; uint8_t v_tag_1143_; 
lean_dec_ref(v_x_1124_);
v_a_1142_ = lean_ctor_get(v___x_1129_, 0);
lean_inc(v_a_1142_);
lean_dec_ref_known(v___x_1129_, 1);
v_tag_1143_ = 1;
struct lean_results_1 _res = {v_a_1142_, v_tag_1143_};
return _res;
}
}
v___jp_1144_:
{
lean_object* v___f_1151_; 
v___f_1151_ = lean_alloc_closure((void*)(l_Lean_Meta_isDefEqOffset___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1151_, 0, v_s_1145_);
lean_closure_set(v___f_1151_, 1, v_t_1146_);
v_x_1124_ = v___f_1151_;
v___y_1125_ = v___y_1147_;
v___y_1126_ = v___y_1148_;
v___y_1127_ = v___y_1149_;
v___y_1128_ = v___y_1150_;
goto v___jp_1123_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isDefEqOffset___boxed(lean_object* v_s_1218_, lean_object* v_t_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_){
_start:
{
lean_object* v_res_1225_; 
{
struct lean_results_1 _res = l_Lean_Meta_isDefEqOffset(v_s_1218_, v_t_1219_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_);
v_res_1225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1225_, 0, _res.v0);
}
lean_dec(v_a_1223_);
lean_dec_ref(v_a_1222_);
lean_dec(v_a_1221_);
lean_dec_ref(v_a_1220_);
return v_res_1225_;
}
}
lean_object* runtime_initialize_Lean_Data_LBool(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_SafeExponentiation(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Offset(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_LBool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_SafeExponentiation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Offset(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_LBool(uint8_t builtin);
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* initialize_Lean_Util_SafeExponentiation(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Offset(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_LBool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_SafeExponentiation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Offset(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Offset(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Offset(builtin);
}
#ifdef __cplusplus
}
#endif
