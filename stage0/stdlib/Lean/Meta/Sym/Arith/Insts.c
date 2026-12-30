// Lean compiler output
// Module: Lean.Meta.Sym.Arith.Insts
// Imports: public import Lean.Meta.Sym.Arith.EvalNum import Lean.Meta.Sym.SynthInstance import Init.Grind.Ring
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
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Meta_Sym_sym_debug;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_evalNat_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "IsCharP"};
static const lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(193, 211, 245, 119, 67, 24, 212, 73)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getCharInfo___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getCharInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getCharInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_getCharInfo___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___closed__2;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_getCharInfo___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getCharInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getIsCharInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIsCharInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "PowIdentity"};
static const lean_object* l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "CommSemiring"};
static const lean_object* l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 110, 106, 77, 169, 45, 119, 219)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "NatModule"};
static const lean_object* l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(134, 252, 171, 186, 15, 174, 251, 179)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "NoNatZeroDivisors"};
static const lean_object* l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(78, 29, 6, 12, 7, 77, 98, 78)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LawfulOrderLT"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(125, 54, 67, 105, 183, 31, 31, 114)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "type has `LE` and `LT`, but the `LT` instance is not lawful, failed to synthesize"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "IsPreorder"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(184, 213, 76, 156, 147, 68, 250, 139)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "type has `LE`, but is not a preorder, failed to synthesize"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "IsPartialOrder"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 84, 36, 174, 137, 182, 135, 55)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "type has `LE`, but is not a partial order, failed to synthesize"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "IsLinearOrder"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 211, 224, 54, 22, 32, 255, 113)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "type has `LE`, but is not a linear order, failed to synthesize"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "IsLinearPreorder"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(149, 98, 195, 196, 59, 47, 77, 198)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "type has `LE`, but is not a linear preorder, failed to synthesize"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
uint8_t v_tag_5_; 
v_tag_5_ = 0;
struct lean_results_1 _res = {v_e_1_, v_tag_5_};
return _res;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1_, v_mctx_7_);
v_fst_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fst_9_);
v_snd_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_snd_10_);
lean_dec_ref(v___x_8_);
v___x_11_ = lean_st_ref_take(v___y_2_);
v_cache_12_ = lean_ctor_get(v___x_11_, 1);
v_zetaDeltaFVarIds_13_ = lean_ctor_get(v___x_11_, 2);
v_postponed_14_ = lean_ctor_get(v___x_11_, 3);
v_diag_15_ = lean_ctor_get(v___x_11_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_24_ == 0)
{
lean_object* v_unused_25_; 
v_unused_25_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_25_);
v___x_17_ = v___x_11_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_diag_15_);
lean_inc(v_postponed_14_);
lean_inc(v_zetaDeltaFVarIds_13_);
lean_inc(v_cache_12_);
lean_dec(v___x_11_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v_snd_10_);
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_snd_10_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_cache_12_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_zetaDeltaFVarIds_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v_postponed_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v_diag_15_);
v___x_20_ = v_reuseFailAlloc_23_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fst_9_, v_tag_22_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0___redArg(v_e_30_, v___y_34_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0___boxed(lean_object* v_e_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0(v_e_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_);
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
lean_dec(v___y_46_);
lean_dec_ref(v___y_45_);
lean_dec(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg___lam__0(lean_object* v_k_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v___x_57_; 
lean_inc(v___y_51_);
lean_inc_ref(v___y_50_);
v___x_57_ = lean_apply_7(v_k_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_57_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_57_);
lean_dec_ref(v___x_57_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg___lam__0___boxed(lean_object* v_k_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_){
_start:
{
lean_object* v_res_66_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg___lam__0(v_k_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_);
v_res_66_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_66_, 0, _res.v0);
}
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
return v_res_66_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg(lean_object* v_k_67_, uint8_t v_allowLevelAssignments_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_){
_start:
{
lean_object* v___f_76_; lean_object* v___y_77_; uint8_t v___y_78_; 
lean_inc(v___y_70_);
lean_inc_ref(v___y_69_);
v___f_76_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_76_, 0, v_k_67_);
lean_closure_set(v___f_76_, 1, v___y_69_);
lean_closure_set(v___f_76_, 2, v___y_70_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_68_, v___f_76_, v___y_71_, v___y_72_, v___y_73_, v___y_74_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
if (v___y_78_ == 0)
{
struct lean_results_1 _res = {v___y_77_, v___y_78_};
return _res;
}
else
{
uint8_t v_tag_79_; 
v_tag_79_ = 1;
struct lean_results_1 _res = {v___y_77_, v_tag_79_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg___boxed(lean_object* v_k_80_, lean_object* v_allowLevelAssignments_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_89_; lean_object* v_res_90_; 
v_allowLevelAssignments_boxed_89_ = lean_unbox(v_allowLevelAssignments_81_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg(v_k_80_, v_allowLevelAssignments_boxed_89_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
lean_dec(v___y_83_);
lean_dec_ref(v___y_82_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1(lean_object* v_00_u03b1_91_, lean_object* v_k_92_, uint8_t v_allowLevelAssignments_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg(v_k_92_, v_allowLevelAssignments_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___boxed(lean_object* v_00_u03b1_103_, lean_object* v_k_104_, lean_object* v_allowLevelAssignments_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_113_; lean_object* v_res_114_; 
v_allowLevelAssignments_boxed_113_ = lean_unbox(v_allowLevelAssignments_105_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1(v_00_u03b1_103_, v_k_104_, v_allowLevelAssignments_boxed_113_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_);
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
lean_dec(v___y_111_);
lean_dec_ref(v___y_110_);
lean_dec(v___y_109_);
lean_dec_ref(v___y_108_);
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
return v_res_114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getCharInfo___lam__0(lean_object* v___x_128_, uint8_t v___x_129_, lean_object* v___x_130_, lean_object* v_u_131_, lean_object* v___x_132_, lean_object* v_type_133_, lean_object* v_semiringInst_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
lean_object* v___y_142_; uint8_t v___y_143_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_128_, v___x_129_, v___x_130_, v___y_137_, v___y_138_, v___y_139_, v___y_140_);
v___y_142_ = _res.v0;
v___y_143_ = _res.v1;
}
if (v___y_143_ == 0)
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v_charType_147_; lean_object* v___y_148_; uint8_t v___y_149_; 
v___x_144_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__3));
v___x_145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_145_, 0, v_u_131_);
lean_ctor_set(v___x_145_, 1, v___x_132_);
v___x_146_ = l_Lean_mkConst(v___x_144_, v___x_145_);
lean_inc(v___y_142_);
v_charType_147_ = l_Lean_mkApp3(v___x_146_, v_type_133_, v_semiringInst_134_, v___y_142_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_charType_147_, v___y_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_);
v___y_148_ = _res.v0;
v___y_149_ = _res.v1;
}
if (v___y_149_ == 0)
{
if (lean_obj_tag(v___y_148_) == 1)
{
lean_object* v_val_150_; lean_object* v___y_151_; uint8_t v___y_152_; lean_object* v___y_153_; uint8_t v___y_154_; 
v_val_150_ = lean_ctor_get(v___y_148_, 0);
lean_inc(v_val_150_);
lean_dec_ref_known(v___y_148_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0___redArg(v___y_142_, v___y_138_);
v___y_151_ = _res.v0;
v___y_152_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_evalNat_x3f(v___y_151_, v___y_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_);
v___y_153_ = _res.v0;
v___y_154_ = _res.v1;
}
if (v___y_154_ == 0)
{
if (lean_obj_tag(v___y_153_) == 1)
{
lean_object* v_val_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_166_; 
v_val_155_ = lean_ctor_get(v___y_153_, 0);
v_isSharedCheck_166_ = !lean_is_exclusive(v___y_153_);
if (v_isSharedCheck_166_ == 0)
{
v___x_157_ = v___y_153_;
v_isShared_158_ = v_isSharedCheck_166_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_val_155_);
lean_dec(v___y_153_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_166_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
lean_object* v___x_159_; lean_object* v___x_161_; 
v___x_159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_159_, 0, v_val_150_);
lean_ctor_set(v___x_159_, 1, v_val_155_);
if (v_isShared_158_ == 0)
{
lean_ctor_set(v___x_157_, 0, v___x_159_);
v___x_161_ = v___x_157_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v___x_159_);
v___x_161_ = v_reuseFailAlloc_165_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
uint8_t v___x_162_; lean_object* v___x_163_; uint8_t v_tag_164_; 
v___x_162_ = 0;
v___x_163_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_163_, 0, v___x_161_);
lean_ctor_set_uint8(v___x_163_, sizeof(void*)*1, v___x_162_);
v_tag_164_ = 0;
struct lean_results_1 _res = {v___x_163_, v_tag_164_};
return _res;
}
}
}
else
{
lean_object* v___x_167_; uint8_t v_tag_168_; 
lean_dec(v___y_153_);
lean_dec(v_val_150_);
v___x_167_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__4));
v_tag_168_ = 0;
struct lean_results_1 _res = {v___x_167_, v_tag_168_};
return _res;
}
}
else
{
uint8_t v_tag_169_; 
lean_dec(v_val_150_);
v_tag_169_ = 1;
struct lean_results_1 _res = {v___y_153_, v_tag_169_};
return _res;
}
}
else
{
lean_object* v___x_170_; uint8_t v_tag_171_; 
lean_dec(v___y_148_);
lean_dec(v___y_142_);
v___x_170_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__5));
v_tag_171_ = 0;
struct lean_results_1 _res = {v___x_170_, v_tag_171_};
return _res;
}
}
else
{
uint8_t v_tag_172_; 
lean_dec(v___y_142_);
v_tag_172_ = 1;
struct lean_results_1 _res = {v___y_148_, v_tag_172_};
return _res;
}
}
else
{
uint8_t v_tag_173_; 
lean_dec_ref(v_semiringInst_134_);
lean_dec_ref(v_type_133_);
lean_dec(v___x_132_);
lean_dec(v_u_131_);
v_tag_173_ = 1;
struct lean_results_1 _res = {v___y_142_, v_tag_173_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___boxed(lean_object* v___x_174_, lean_object* v___x_175_, lean_object* v___x_176_, lean_object* v_u_177_, lean_object* v___x_178_, lean_object* v_type_179_, lean_object* v_semiringInst_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_){
_start:
{
uint8_t v___x_3259__boxed_188_; lean_object* v_res_189_; 
v___x_3259__boxed_188_ = lean_unbox(v___x_175_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getCharInfo___lam__0(v___x_174_, v___x_3259__boxed_188_, v___x_176_, v_u_177_, v___x_178_, v_type_179_, v_semiringInst_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
v_res_189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_189_, 0, _res.v0);
}
lean_dec(v___y_186_);
lean_dec_ref(v___y_185_);
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
return v_res_189_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_getCharInfo___closed__2(void){
_start:
{
lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
v___x_193_ = lean_box(0);
v___x_194_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getCharInfo___closed__1));
v___x_195_ = l_Lean_mkConst(v___x_194_, v___x_193_);
return v___x_195_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_getCharInfo___closed__3(void){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_196_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getCharInfo___closed__2, &l_Lean_Meta_Sym_Arith_getCharInfo___closed__2_once, _init_l_Lean_Meta_Sym_Arith_getCharInfo___closed__2);
v___x_197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
return v___x_197_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getCharInfo(lean_object* v_u_198_, lean_object* v_type_199_, lean_object* v_semiringInst_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_){
_start:
{
lean_object* v___x_208_; lean_object* v___x_209_; uint8_t v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___f_213_; uint8_t v___x_214_; 
v___x_208_ = lean_box(0);
v___x_209_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getCharInfo___closed__3, &l_Lean_Meta_Sym_Arith_getCharInfo___closed__3_once, _init_l_Lean_Meta_Sym_Arith_getCharInfo___closed__3);
v___x_210_ = 0;
v___x_211_ = lean_box(0);
v___x_212_ = lean_box(v___x_210_);
v___f_213_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___boxed), 14, 7);
lean_closure_set(v___f_213_, 0, v___x_209_);
lean_closure_set(v___f_213_, 1, v___x_212_);
lean_closure_set(v___f_213_, 2, v___x_211_);
lean_closure_set(v___f_213_, 3, v_u_198_);
lean_closure_set(v___f_213_, 4, v___x_208_);
lean_closure_set(v___f_213_, 5, v_type_199_);
lean_closure_set(v___f_213_, 6, v_semiringInst_200_);
v___x_214_ = 0;
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg(v___f_213_, v___x_214_, v_a_201_, v_a_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getCharInfo___boxed(lean_object* v_u_217_, lean_object* v_type_218_, lean_object* v_semiringInst_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_){
_start:
{
lean_object* v_res_227_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getCharInfo(v_u_217_, v_type_218_, v_semiringInst_219_, v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_);
v_res_227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_227_, 0, _res.v0);
}
lean_dec(v_a_225_);
lean_dec_ref(v_a_224_);
lean_dec(v_a_223_);
lean_dec_ref(v_a_222_);
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
return v_res_227_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getIsCharInst_x3f(lean_object* v_u_228_, lean_object* v_type_229_, lean_object* v_semiringInst_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_){
_start:
{
lean_object* v___y_238_; uint8_t v___y_239_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getCharInfo(v_u_228_, v_type_229_, v_semiringInst_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
lean_object* v_inst_x3f_240_; uint8_t v_tag_241_; 
v_inst_x3f_240_ = lean_ctor_get(v___y_238_, 0);
lean_inc(v_inst_x3f_240_);
lean_dec(v___y_238_);
v_tag_241_ = 0;
struct lean_results_1 _res = {v_inst_x3f_240_, v_tag_241_};
return _res;
}
else
{
uint8_t v_tag_242_; 
v_tag_242_ = 1;
struct lean_results_1 _res = {v___y_238_, v_tag_242_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIsCharInst_x3f___boxed(lean_object* v_u_243_, lean_object* v_type_244_, lean_object* v_semiringInst_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_){
_start:
{
lean_object* v_res_253_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getIsCharInst_x3f(v_u_243_, v_type_244_, v_semiringInst_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_);
v_res_253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_253_, 0, _res.v0);
}
lean_dec(v_a_251_);
lean_dec_ref(v_a_250_);
lean_dec(v_a_249_);
lean_dec_ref(v_a_248_);
lean_dec(v_a_247_);
lean_dec_ref(v_a_246_);
return v_res_253_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___lam__0(lean_object* v___x_255_, uint8_t v___x_256_, lean_object* v___x_257_, lean_object* v___x_258_, lean_object* v___x_259_, lean_object* v___x_260_, lean_object* v___x_261_, lean_object* v_type_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_){
_start:
{
lean_object* v___y_270_; uint8_t v___y_271_; 
lean_inc(v___x_257_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_255_, v___x_256_, v___x_257_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
v___y_270_ = _res.v0;
v___y_271_ = _res.v1;
}
if (v___y_271_ == 0)
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___y_275_; uint8_t v___y_276_; 
v___x_272_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getCharInfo___closed__1));
v___x_273_ = l_Lean_mkConst(v___x_272_, v___x_258_);
v___x_274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_274_, 0, v___x_273_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_274_, v___x_256_, v___x_257_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
v___y_275_ = _res.v0;
v___y_276_ = _res.v1;
}
if (v___y_276_ == 0)
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___y_281_; uint8_t v___y_282_; 
v___x_277_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___lam__0___closed__0));
v___x_278_ = l_Lean_Name_mkStr3(v___x_259_, v___x_260_, v___x_277_);
v___x_279_ = l_Lean_mkConst(v___x_278_, v___x_261_);
lean_inc(v___y_275_);
lean_inc(v___y_270_);
v___x_280_ = l_Lean_mkApp3(v___x_279_, v_type_262_, v___y_270_, v___y_275_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_280_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
v___y_281_ = _res.v0;
v___y_282_ = _res.v1;
}
if (v___y_282_ == 0)
{
if (lean_obj_tag(v___y_281_) == 1)
{
lean_object* v_val_283_; lean_object* v___y_284_; uint8_t v___y_285_; lean_object* v___y_286_; uint8_t v___y_287_; lean_object* v___y_288_; uint8_t v___y_289_; 
v_val_283_ = lean_ctor_get(v___y_281_, 0);
lean_inc(v_val_283_);
lean_dec_ref_known(v___y_281_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0___redArg(v___y_270_, v___y_266_);
v___y_284_ = _res.v0;
v___y_285_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__0___redArg(v___y_275_, v___y_266_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_evalNat_x3f(v___y_286_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
v___y_288_ = _res.v0;
v___y_289_ = _res.v1;
}
if (v___y_289_ == 0)
{
if (lean_obj_tag(v___y_288_) == 1)
{
lean_object* v_val_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_300_; 
v_val_290_ = lean_ctor_get(v___y_288_, 0);
v_isSharedCheck_300_ = !lean_is_exclusive(v___y_288_);
if (v_isSharedCheck_300_ == 0)
{
v___x_292_ = v___y_288_;
v_isShared_293_ = v_isSharedCheck_300_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_val_290_);
lean_dec(v___y_288_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_300_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_297_; 
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v___y_284_);
lean_ctor_set(v___x_294_, 1, v_val_290_);
v___x_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_295_, 0, v_val_283_);
lean_ctor_set(v___x_295_, 1, v___x_294_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 0, v___x_295_);
v___x_297_ = v___x_292_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v___x_295_);
v___x_297_ = v_reuseFailAlloc_299_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
uint8_t v_tag_298_; 
v_tag_298_ = 0;
struct lean_results_1 _res = {v___x_297_, v_tag_298_};
return _res;
}
}
}
else
{
lean_object* v___x_301_; uint8_t v_tag_302_; 
lean_dec(v___y_288_);
lean_dec(v___y_284_);
lean_dec(v_val_283_);
v___x_301_ = lean_box(0);
v_tag_302_ = 0;
struct lean_results_1 _res = {v___x_301_, v_tag_302_};
return _res;
}
}
else
{
uint8_t v_tag_303_; 
lean_dec(v___y_284_);
lean_dec(v_val_283_);
v_tag_303_ = 1;
struct lean_results_1 _res = {v___y_288_, v_tag_303_};
return _res;
}
}
else
{
lean_object* v___x_304_; uint8_t v_tag_305_; 
lean_dec(v___y_281_);
lean_dec(v___y_275_);
lean_dec(v___y_270_);
v___x_304_ = lean_box(0);
v_tag_305_ = 0;
struct lean_results_1 _res = {v___x_304_, v_tag_305_};
return _res;
}
}
else
{
uint8_t v_tag_306_; 
lean_dec(v___y_275_);
lean_dec(v___y_270_);
v_tag_306_ = 1;
struct lean_results_1 _res = {v___y_281_, v_tag_306_};
return _res;
}
}
else
{
uint8_t v_tag_307_; 
lean_dec(v___y_270_);
lean_dec_ref(v_type_262_);
lean_dec(v___x_261_);
lean_dec_ref(v___x_260_);
lean_dec_ref(v___x_259_);
v_tag_307_ = 1;
struct lean_results_1 _res = {v___y_275_, v_tag_307_};
return _res;
}
}
else
{
uint8_t v_tag_308_; 
lean_dec_ref(v_type_262_);
lean_dec(v___x_261_);
lean_dec_ref(v___x_260_);
lean_dec_ref(v___x_259_);
lean_dec(v___x_258_);
lean_dec(v___x_257_);
v_tag_308_ = 1;
struct lean_results_1 _res = {v___y_270_, v_tag_308_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___lam__0___boxed(lean_object* v___x_309_, lean_object* v___x_310_, lean_object* v___x_311_, lean_object* v___x_312_, lean_object* v___x_313_, lean_object* v___x_314_, lean_object* v___x_315_, lean_object* v_type_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_){
_start:
{
uint8_t v___x_2213__boxed_324_; lean_object* v_res_325_; 
v___x_2213__boxed_324_ = lean_unbox(v___x_310_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___lam__0(v___x_309_, v___x_2213__boxed_324_, v___x_311_, v___x_312_, v___x_313_, v___x_314_, v___x_315_, v_type_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v___y_322_);
lean_dec_ref(v___y_321_);
lean_dec(v___y_320_);
lean_dec_ref(v___y_319_);
lean_dec(v___y_318_);
lean_dec_ref(v___y_317_);
return v_res_325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f(lean_object* v_u_331_, lean_object* v_type_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; uint8_t v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___f_351_; uint8_t v___x_352_; 
v___x_340_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__0));
v___x_341_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getCharInfo___lam__0___closed__1));
v___x_342_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___closed__1));
v___x_343_ = lean_box(0);
v___x_344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_344_, 0, v_u_331_);
lean_ctor_set(v___x_344_, 1, v___x_343_);
lean_inc_ref(v___x_344_);
v___x_345_ = l_Lean_mkConst(v___x_342_, v___x_344_);
lean_inc_ref(v_type_332_);
v___x_346_ = l_Lean_Expr_app___override(v___x_345_, v_type_332_);
v___x_347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_347_, 0, v___x_346_);
v___x_348_ = 0;
v___x_349_ = lean_box(0);
v___x_350_ = lean_box(v___x_348_);
v___f_351_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___lam__0___boxed), 15, 8);
lean_closure_set(v___f_351_, 0, v___x_347_);
lean_closure_set(v___f_351_, 1, v___x_350_);
lean_closure_set(v___f_351_, 2, v___x_349_);
lean_closure_set(v___f_351_, 3, v___x_343_);
lean_closure_set(v___f_351_, 4, v___x_340_);
lean_closure_set(v___f_351_, 5, v___x_341_);
lean_closure_set(v___f_351_, 6, v___x_344_);
lean_closure_set(v___f_351_, 7, v_type_332_);
v___x_352_ = 0;
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Sym_Arith_getCharInfo_spec__1___redArg(v___f_351_, v___x_352_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f___boxed(lean_object* v_u_355_, lean_object* v_type_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v_res_364_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f(v_u_355_, v_type_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_);
v_res_364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_364_, 0, _res.v0);
}
lean_dec(v_a_362_);
lean_dec_ref(v_a_361_);
lean_dec(v_a_360_);
lean_dec_ref(v_a_359_);
lean_dec(v_a_358_);
lean_dec_ref(v_a_357_);
return v_res_364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg(lean_object* v_u_375_, lean_object* v_type_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v_natModuleType_387_; lean_object* v___y_388_; uint8_t v___y_389_; 
v___x_383_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__1));
v___x_384_ = lean_box(0);
v___x_385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_385_, 0, v_u_375_);
lean_ctor_set(v___x_385_, 1, v___x_384_);
lean_inc_ref(v___x_385_);
v___x_386_ = l_Lean_mkConst(v___x_383_, v___x_385_);
lean_inc_ref(v_type_376_);
v_natModuleType_387_ = l_Lean_Expr_app___override(v___x_386_, v_type_376_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_natModuleType_387_, v_a_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
v___y_388_ = _res.v0;
v___y_389_ = _res.v1;
}
if (v___y_389_ == 0)
{
if (lean_obj_tag(v___y_388_) == 1)
{
lean_object* v_val_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v_val_390_ = lean_ctor_get(v___y_388_, 0);
lean_inc(v_val_390_);
lean_dec_ref_known(v___y_388_, 1);
v___x_391_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___closed__3));
v___x_392_ = l_Lean_mkConst(v___x_391_, v___x_385_);
v___x_393_ = l_Lean_mkAppB(v___x_392_, v_type_376_, v_val_390_);
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_393_, v_a_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
}
else
{
lean_object* v___x_396_; uint8_t v_tag_397_; 
lean_dec(v___y_388_);
lean_dec_ref_known(v___x_385_, 2);
lean_dec_ref(v_type_376_);
v___x_396_ = lean_box(0);
v_tag_397_ = 0;
struct lean_results_1 _res = {v___x_396_, v_tag_397_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_385_, 2);
lean_dec_ref(v_type_376_);
struct lean_results_1 _res = {v___y_388_, v___y_389_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg___boxed(lean_object* v_u_398_, lean_object* v_type_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_){
_start:
{
lean_object* v_res_406_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg(v_u_398_, v_type_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
v_res_406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_406_, 0, _res.v0);
}
lean_dec(v_a_404_);
lean_dec_ref(v_a_403_);
lean_dec(v_a_402_);
lean_dec_ref(v_a_401_);
lean_dec(v_a_400_);
return v_res_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f(lean_object* v_u_407_, lean_object* v_type_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
return l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg(v_u_407_, v_type_408_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___boxed(lean_object* v_u_418_, lean_object* v_type_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_){
_start:
{
lean_object* v_res_427_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f(v_u_418_, v_type_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_, v_a_425_);
v_res_427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_427_, 0, _res.v0);
}
lean_dec(v_a_425_);
lean_dec_ref(v_a_424_);
lean_dec(v_a_423_);
lean_dec_ref(v_a_422_);
lean_dec(v_a_421_);
lean_dec_ref(v_a_420_);
return v_res_427_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f_spec__0(lean_object* v_opts_428_, lean_object* v_opt_429_){
_start:
{
lean_object* v_name_430_; lean_object* v_defValue_431_; lean_object* v_map_432_; lean_object* v___x_433_; 
v_name_430_ = lean_ctor_get(v_opt_429_, 0);
v_defValue_431_ = lean_ctor_get(v_opt_429_, 1);
v_map_432_ = lean_ctor_get(v_opts_428_, 0);
v___x_433_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_432_, v_name_430_);
if (!lean_is_scalar(v___x_433_))
{
lean_object* v_val_435_; 
v_val_435_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_val_435_);
lean_dec_ref_known(v___x_433_, 1);
if (lean_obj_tag(v_val_435_) == 1)
{
uint8_t v_v_436_; 
v_v_436_ = lean_ctor_get_uint8(v_val_435_, 0);
lean_dec_ref_known(v_val_435_, 0);
return v_v_436_;
}
else
{
uint8_t v___x_437_; 
lean_dec(v_val_435_);
v___x_437_ = lean_unbox(v_defValue_431_);
return v___x_437_;
}
}
else
{
uint8_t v___x_434_; 
v___x_434_ = lean_unbox(v_defValue_431_);
return v___x_434_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f_spec__0___boxed(lean_object* v_opts_438_, lean_object* v_opt_439_){
_start:
{
uint8_t v_res_440_; lean_object* v_r_441_; 
v_res_440_ = l_Lean_Option_get___at___00Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f_spec__0(v_opts_438_, v_opt_439_);
lean_dec_ref(v_opt_439_);
lean_dec_ref(v_opts_438_);
v_r_441_ = lean_box(v_res_440_);
return v_r_441_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__4(void){
_start:
{
lean_object* v___x_448_; lean_object* v___x_449_; 
v___x_448_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__3));
v___x_449_ = l_Lean_stringToMessageData(v___x_448_);
return v___x_449_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f(lean_object* v_u_450_, lean_object* v_type_451_, lean_object* v_ltInst_x3f_452_, lean_object* v_leInst_x3f_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_){
_start:
{
if (lean_obj_tag(v_ltInst_x3f_452_) == 1)
{
if (lean_obj_tag(v_leInst_x3f_453_) == 1)
{
lean_object* v_val_464_; lean_object* v_val_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v_lawfulOrderLTType_470_; lean_object* v___y_471_; uint8_t v___y_472_; 
v_val_464_ = lean_ctor_get(v_ltInst_x3f_452_, 0);
lean_inc(v_val_464_);
lean_dec_ref_known(v_ltInst_x3f_452_, 1);
v_val_465_ = lean_ctor_get(v_leInst_x3f_453_, 0);
lean_inc(v_val_465_);
lean_dec_ref_known(v_leInst_x3f_453_, 1);
v___x_466_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__2));
v___x_467_ = lean_box(0);
v___x_468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_468_, 0, v_u_450_);
lean_ctor_set(v___x_468_, 1, v___x_467_);
v___x_469_ = l_Lean_mkConst(v___x_466_, v___x_468_);
v_lawfulOrderLTType_470_ = l_Lean_mkApp3(v___x_469_, v_type_451_, v_val_464_, v_val_465_);
lean_inc_ref(v_lawfulOrderLTType_470_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_lawfulOrderLTType_470_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v___y_471_ = _res.v0;
v___y_472_ = _res.v1;
}
if (v___y_472_ == 0)
{
if (lean_obj_tag(v___y_471_) == 1)
{
lean_dec_ref(v_lawfulOrderLTType_470_);
struct lean_results_1 _res = {v___y_471_, v___y_472_};
return _res;
}
else
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___y_476_; uint8_t v___y_477_; 
lean_dec(v___y_471_);
v___x_473_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__4, &l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__4_once, _init_l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___closed__4);
v___x_474_ = l_Lean_indentExpr(v_lawfulOrderLTType_470_);
v___x_475_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_475_, 0, v___x_473_);
lean_ctor_set(v___x_475_, 1, v___x_474_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_454_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
uint8_t v_verbose_478_; 
v_verbose_478_ = lean_ctor_get_uint8(v___y_476_, 0);
lean_dec(v___y_476_);
if (v_verbose_478_ == 0)
{
lean_dec_ref_known(v___x_475_, 2);
goto v___jp_461_;
}
else
{
lean_object* v___x_479_; lean_object* v___x_480_; uint8_t v___x_481_; 
v___x_479_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_458_);
v___x_480_ = l_Lean_Meta_Sym_sym_debug;
v___x_481_ = l_Lean_Option_get___at___00Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f_spec__0(v___x_479_, v___x_480_);
lean_dec_ref(v___x_479_);
if (v___x_481_ == 0)
{
lean_dec_ref_known(v___x_475_, 2);
goto v___jp_461_;
}
else
{
lean_object* v___y_482_; uint8_t v___y_483_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_475_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v___y_482_ = _res.v0;
v___y_483_ = _res.v1;
}
if (v___y_483_ == 0)
{
lean_dec(v___y_482_);
goto v___jp_461_;
}
else
{
uint8_t v_tag_484_; 
v_tag_484_ = 1;
struct lean_results_1 _res = {v___y_482_, v_tag_484_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_485_; 
lean_dec_ref_known(v___x_475_, 2);
v_tag_485_ = 1;
struct lean_results_1 _res = {v___y_476_, v_tag_485_};
return _res;
}
}
}
else
{
lean_dec_ref(v_lawfulOrderLTType_470_);
struct lean_results_1 _res = {v___y_471_, v___y_472_};
return _res;
}
}
else
{
lean_object* v___x_486_; uint8_t v_tag_487_; 
lean_dec_ref_known(v_ltInst_x3f_452_, 1);
lean_dec(v_leInst_x3f_453_);
lean_dec_ref(v_type_451_);
lean_dec(v_u_450_);
v___x_486_ = lean_box(0);
v_tag_487_ = 0;
struct lean_results_1 _res = {v___x_486_, v_tag_487_};
return _res;
}
}
else
{
lean_object* v___x_488_; uint8_t v_tag_489_; 
lean_dec(v_leInst_x3f_453_);
lean_dec(v_ltInst_x3f_452_);
lean_dec_ref(v_type_451_);
lean_dec(v_u_450_);
v___x_488_ = lean_box(0);
v_tag_489_ = 0;
struct lean_results_1 _res = {v___x_488_, v_tag_489_};
return _res;
}
v___jp_461_:
{
lean_object* v___x_462_; uint8_t v_tag_463_; 
v___x_462_ = lean_box(0);
v_tag_463_ = 0;
struct lean_results_1 _res = {v___x_462_, v_tag_463_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f___boxed(lean_object* v_u_490_, lean_object* v_type_491_, lean_object* v_ltInst_x3f_492_, lean_object* v_leInst_x3f_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_){
_start:
{
lean_object* v_res_501_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f(v_u_490_, v_type_491_, v_ltInst_x3f_492_, v_leInst_x3f_493_, v_a_494_, v_a_495_, v_a_496_, v_a_497_, v_a_498_, v_a_499_);
v_res_501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_501_, 0, _res.v0);
}
lean_dec(v_a_499_);
lean_dec_ref(v_a_498_);
lean_dec(v_a_497_);
lean_dec_ref(v_a_496_);
lean_dec(v_a_495_);
lean_dec_ref(v_a_494_);
return v_res_501_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__3(void){
_start:
{
lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_507_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__2));
v___x_508_ = l_Lean_stringToMessageData(v___x_507_);
return v___x_508_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f(lean_object* v_u_509_, lean_object* v_type_510_, lean_object* v_leInst_x3f_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_){
_start:
{
if (lean_obj_tag(v_leInst_x3f_511_) == 1)
{
lean_object* v_val_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v_isPreorderType_527_; lean_object* v___y_528_; uint8_t v___y_529_; 
v_val_522_ = lean_ctor_get(v_leInst_x3f_511_, 0);
lean_inc(v_val_522_);
lean_dec_ref_known(v_leInst_x3f_511_, 1);
v___x_523_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__1));
v___x_524_ = lean_box(0);
v___x_525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_525_, 0, v_u_509_);
lean_ctor_set(v___x_525_, 1, v___x_524_);
v___x_526_ = l_Lean_mkConst(v___x_523_, v___x_525_);
v_isPreorderType_527_ = l_Lean_mkAppB(v___x_526_, v_type_510_, v_val_522_);
lean_inc_ref(v_isPreorderType_527_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_isPreorderType_527_, v_a_513_, v_a_514_, v_a_515_, v_a_516_, v_a_517_);
v___y_528_ = _res.v0;
v___y_529_ = _res.v1;
}
if (v___y_529_ == 0)
{
if (lean_obj_tag(v___y_528_) == 1)
{
lean_dec_ref(v_isPreorderType_527_);
struct lean_results_1 _res = {v___y_528_, v___y_529_};
return _res;
}
else
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___y_533_; uint8_t v___y_534_; 
lean_dec(v___y_528_);
v___x_530_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__3, &l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__3_once, _init_l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___closed__3);
v___x_531_ = l_Lean_indentExpr(v_isPreorderType_527_);
v___x_532_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_532_, 0, v___x_530_);
lean_ctor_set(v___x_532_, 1, v___x_531_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_512_);
v___y_533_ = _res.v0;
v___y_534_ = _res.v1;
}
if (v___y_534_ == 0)
{
uint8_t v_verbose_535_; 
v_verbose_535_ = lean_ctor_get_uint8(v___y_533_, 0);
lean_dec(v___y_533_);
if (v_verbose_535_ == 0)
{
lean_dec_ref_known(v___x_532_, 2);
goto v___jp_519_;
}
else
{
lean_object* v___x_536_; lean_object* v___x_537_; uint8_t v___x_538_; 
v___x_536_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_516_);
v___x_537_ = l_Lean_Meta_Sym_sym_debug;
v___x_538_ = l_Lean_Option_get___at___00Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f_spec__0(v___x_536_, v___x_537_);
lean_dec_ref(v___x_536_);
if (v___x_538_ == 0)
{
lean_dec_ref_known(v___x_532_, 2);
goto v___jp_519_;
}
else
{
lean_object* v___y_539_; uint8_t v___y_540_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_532_, v_a_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_, v_a_517_);
v___y_539_ = _res.v0;
v___y_540_ = _res.v1;
}
if (v___y_540_ == 0)
{
lean_dec(v___y_539_);
goto v___jp_519_;
}
else
{
uint8_t v_tag_541_; 
v_tag_541_ = 1;
struct lean_results_1 _res = {v___y_539_, v_tag_541_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_542_; 
lean_dec_ref_known(v___x_532_, 2);
v_tag_542_ = 1;
struct lean_results_1 _res = {v___y_533_, v_tag_542_};
return _res;
}
}
}
else
{
lean_dec_ref(v_isPreorderType_527_);
struct lean_results_1 _res = {v___y_528_, v___y_529_};
return _res;
}
}
else
{
lean_object* v___x_543_; uint8_t v_tag_544_; 
lean_dec(v_leInst_x3f_511_);
lean_dec_ref(v_type_510_);
lean_dec(v_u_509_);
v___x_543_ = lean_box(0);
v_tag_544_ = 0;
struct lean_results_1 _res = {v___x_543_, v_tag_544_};
return _res;
}
v___jp_519_:
{
lean_object* v___x_520_; uint8_t v_tag_521_; 
v___x_520_ = lean_box(0);
v_tag_521_ = 0;
struct lean_results_1 _res = {v___x_520_, v_tag_521_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f___boxed(lean_object* v_u_545_, lean_object* v_type_546_, lean_object* v_leInst_x3f_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_res_555_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f(v_u_545_, v_type_546_, v_leInst_x3f_547_, v_a_548_, v_a_549_, v_a_550_, v_a_551_, v_a_552_, v_a_553_);
v_res_555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_555_, 0, _res.v0);
}
lean_dec(v_a_553_);
lean_dec_ref(v_a_552_);
lean_dec(v_a_551_);
lean_dec_ref(v_a_550_);
lean_dec(v_a_549_);
lean_dec_ref(v_a_548_);
return v_res_555_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__3(void){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_561_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__2));
v___x_562_ = l_Lean_stringToMessageData(v___x_561_);
return v___x_562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f(lean_object* v_u_563_, lean_object* v_type_564_, lean_object* v_leInst_x3f_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_){
_start:
{
if (lean_obj_tag(v_leInst_x3f_565_) == 1)
{
lean_object* v_val_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v_isPartialOrderType_581_; lean_object* v___y_582_; uint8_t v___y_583_; 
v_val_576_ = lean_ctor_get(v_leInst_x3f_565_, 0);
lean_inc(v_val_576_);
lean_dec_ref_known(v_leInst_x3f_565_, 1);
v___x_577_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__1));
v___x_578_ = lean_box(0);
v___x_579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_579_, 0, v_u_563_);
lean_ctor_set(v___x_579_, 1, v___x_578_);
v___x_580_ = l_Lean_mkConst(v___x_577_, v___x_579_);
v_isPartialOrderType_581_ = l_Lean_mkAppB(v___x_580_, v_type_564_, v_val_576_);
lean_inc_ref(v_isPartialOrderType_581_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_isPartialOrderType_581_, v_a_567_, v_a_568_, v_a_569_, v_a_570_, v_a_571_);
v___y_582_ = _res.v0;
v___y_583_ = _res.v1;
}
if (v___y_583_ == 0)
{
if (lean_obj_tag(v___y_582_) == 1)
{
lean_dec_ref(v_isPartialOrderType_581_);
struct lean_results_1 _res = {v___y_582_, v___y_583_};
return _res;
}
else
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___y_587_; uint8_t v___y_588_; 
lean_dec(v___y_582_);
v___x_584_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__3, &l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__3_once, _init_l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___closed__3);
v___x_585_ = l_Lean_indentExpr(v_isPartialOrderType_581_);
v___x_586_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_586_, 0, v___x_584_);
lean_ctor_set(v___x_586_, 1, v___x_585_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_566_);
v___y_587_ = _res.v0;
v___y_588_ = _res.v1;
}
if (v___y_588_ == 0)
{
uint8_t v_verbose_589_; 
v_verbose_589_ = lean_ctor_get_uint8(v___y_587_, 0);
lean_dec(v___y_587_);
if (v_verbose_589_ == 0)
{
lean_dec_ref_known(v___x_586_, 2);
goto v___jp_573_;
}
else
{
lean_object* v___x_590_; lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_590_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_570_);
v___x_591_ = l_Lean_Meta_Sym_sym_debug;
v___x_592_ = l_Lean_Option_get___at___00Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f_spec__0(v___x_590_, v___x_591_);
lean_dec_ref(v___x_590_);
if (v___x_592_ == 0)
{
lean_dec_ref_known(v___x_586_, 2);
goto v___jp_573_;
}
else
{
lean_object* v___y_593_; uint8_t v___y_594_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_586_, v_a_566_, v_a_567_, v_a_568_, v_a_569_, v_a_570_, v_a_571_);
v___y_593_ = _res.v0;
v___y_594_ = _res.v1;
}
if (v___y_594_ == 0)
{
lean_dec(v___y_593_);
goto v___jp_573_;
}
else
{
uint8_t v_tag_595_; 
v_tag_595_ = 1;
struct lean_results_1 _res = {v___y_593_, v_tag_595_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_596_; 
lean_dec_ref_known(v___x_586_, 2);
v_tag_596_ = 1;
struct lean_results_1 _res = {v___y_587_, v_tag_596_};
return _res;
}
}
}
else
{
lean_dec_ref(v_isPartialOrderType_581_);
struct lean_results_1 _res = {v___y_582_, v___y_583_};
return _res;
}
}
else
{
lean_object* v___x_597_; uint8_t v_tag_598_; 
lean_dec(v_leInst_x3f_565_);
lean_dec_ref(v_type_564_);
lean_dec(v_u_563_);
v___x_597_ = lean_box(0);
v_tag_598_ = 0;
struct lean_results_1 _res = {v___x_597_, v_tag_598_};
return _res;
}
v___jp_573_:
{
lean_object* v___x_574_; uint8_t v_tag_575_; 
v___x_574_ = lean_box(0);
v_tag_575_ = 0;
struct lean_results_1 _res = {v___x_574_, v_tag_575_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f___boxed(lean_object* v_u_599_, lean_object* v_type_600_, lean_object* v_leInst_x3f_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_){
_start:
{
lean_object* v_res_609_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f(v_u_599_, v_type_600_, v_leInst_x3f_601_, v_a_602_, v_a_603_, v_a_604_, v_a_605_, v_a_606_, v_a_607_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec(v_a_607_);
lean_dec_ref(v_a_606_);
lean_dec(v_a_605_);
lean_dec_ref(v_a_604_);
lean_dec(v_a_603_);
lean_dec_ref(v_a_602_);
return v_res_609_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__3(void){
_start:
{
lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_615_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__2));
v___x_616_ = l_Lean_stringToMessageData(v___x_615_);
return v___x_616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f(lean_object* v_u_617_, lean_object* v_type_618_, lean_object* v_leInst_x3f_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_){
_start:
{
if (lean_obj_tag(v_leInst_x3f_619_) == 1)
{
lean_object* v_val_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v_isLinearOrderType_635_; lean_object* v___y_636_; uint8_t v___y_637_; 
v_val_630_ = lean_ctor_get(v_leInst_x3f_619_, 0);
lean_inc(v_val_630_);
lean_dec_ref_known(v_leInst_x3f_619_, 1);
v___x_631_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__1));
v___x_632_ = lean_box(0);
v___x_633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_633_, 0, v_u_617_);
lean_ctor_set(v___x_633_, 1, v___x_632_);
v___x_634_ = l_Lean_mkConst(v___x_631_, v___x_633_);
v_isLinearOrderType_635_ = l_Lean_mkAppB(v___x_634_, v_type_618_, v_val_630_);
lean_inc_ref(v_isLinearOrderType_635_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_isLinearOrderType_635_, v_a_621_, v_a_622_, v_a_623_, v_a_624_, v_a_625_);
v___y_636_ = _res.v0;
v___y_637_ = _res.v1;
}
if (v___y_637_ == 0)
{
if (lean_obj_tag(v___y_636_) == 1)
{
lean_dec_ref(v_isLinearOrderType_635_);
struct lean_results_1 _res = {v___y_636_, v___y_637_};
return _res;
}
else
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___y_641_; uint8_t v___y_642_; 
lean_dec(v___y_636_);
v___x_638_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__3, &l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__3_once, _init_l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___closed__3);
v___x_639_ = l_Lean_indentExpr(v_isLinearOrderType_635_);
v___x_640_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_640_, 0, v___x_638_);
lean_ctor_set(v___x_640_, 1, v___x_639_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_620_);
v___y_641_ = _res.v0;
v___y_642_ = _res.v1;
}
if (v___y_642_ == 0)
{
uint8_t v_verbose_643_; 
v_verbose_643_ = lean_ctor_get_uint8(v___y_641_, 0);
lean_dec(v___y_641_);
if (v_verbose_643_ == 0)
{
lean_dec_ref_known(v___x_640_, 2);
goto v___jp_627_;
}
else
{
lean_object* v___x_644_; lean_object* v___x_645_; uint8_t v___x_646_; 
v___x_644_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_624_);
v___x_645_ = l_Lean_Meta_Sym_sym_debug;
v___x_646_ = l_Lean_Option_get___at___00Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f_spec__0(v___x_644_, v___x_645_);
lean_dec_ref(v___x_644_);
if (v___x_646_ == 0)
{
lean_dec_ref_known(v___x_640_, 2);
goto v___jp_627_;
}
else
{
lean_object* v___y_647_; uint8_t v___y_648_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_640_, v_a_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_, v_a_625_);
v___y_647_ = _res.v0;
v___y_648_ = _res.v1;
}
if (v___y_648_ == 0)
{
lean_dec(v___y_647_);
goto v___jp_627_;
}
else
{
uint8_t v_tag_649_; 
v_tag_649_ = 1;
struct lean_results_1 _res = {v___y_647_, v_tag_649_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_650_; 
lean_dec_ref_known(v___x_640_, 2);
v_tag_650_ = 1;
struct lean_results_1 _res = {v___y_641_, v_tag_650_};
return _res;
}
}
}
else
{
lean_dec_ref(v_isLinearOrderType_635_);
struct lean_results_1 _res = {v___y_636_, v___y_637_};
return _res;
}
}
else
{
lean_object* v___x_651_; uint8_t v_tag_652_; 
lean_dec(v_leInst_x3f_619_);
lean_dec_ref(v_type_618_);
lean_dec(v_u_617_);
v___x_651_ = lean_box(0);
v_tag_652_ = 0;
struct lean_results_1 _res = {v___x_651_, v_tag_652_};
return _res;
}
v___jp_627_:
{
lean_object* v___x_628_; uint8_t v_tag_629_; 
v___x_628_ = lean_box(0);
v_tag_629_ = 0;
struct lean_results_1 _res = {v___x_628_, v_tag_629_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f___boxed(lean_object* v_u_653_, lean_object* v_type_654_, lean_object* v_leInst_x3f_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_){
_start:
{
lean_object* v_res_663_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f(v_u_653_, v_type_654_, v_leInst_x3f_655_, v_a_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_);
v_res_663_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_663_, 0, _res.v0);
}
lean_dec(v_a_661_);
lean_dec_ref(v_a_660_);
lean_dec(v_a_659_);
lean_dec_ref(v_a_658_);
lean_dec(v_a_657_);
lean_dec_ref(v_a_656_);
return v_res_663_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__3(void){
_start:
{
lean_object* v___x_669_; lean_object* v___x_670_; 
v___x_669_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__2));
v___x_670_ = l_Lean_stringToMessageData(v___x_669_);
return v___x_670_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f(lean_object* v_u_671_, lean_object* v_type_672_, lean_object* v_leInst_x3f_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_){
_start:
{
if (lean_obj_tag(v_leInst_x3f_673_) == 1)
{
lean_object* v_val_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v_isLinearOrderType_689_; lean_object* v___y_690_; uint8_t v___y_691_; 
v_val_684_ = lean_ctor_get(v_leInst_x3f_673_, 0);
lean_inc(v_val_684_);
lean_dec_ref_known(v_leInst_x3f_673_, 1);
v___x_685_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__1));
v___x_686_ = lean_box(0);
v___x_687_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_687_, 0, v_u_671_);
lean_ctor_set(v___x_687_, 1, v___x_686_);
v___x_688_ = l_Lean_mkConst(v___x_685_, v___x_687_);
v_isLinearOrderType_689_ = l_Lean_mkAppB(v___x_688_, v_type_672_, v_val_684_);
lean_inc_ref(v_isLinearOrderType_689_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_isLinearOrderType_689_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_);
v___y_690_ = _res.v0;
v___y_691_ = _res.v1;
}
if (v___y_691_ == 0)
{
if (lean_obj_tag(v___y_690_) == 1)
{
lean_dec_ref(v_isLinearOrderType_689_);
struct lean_results_1 _res = {v___y_690_, v___y_691_};
return _res;
}
else
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___y_695_; uint8_t v___y_696_; 
lean_dec(v___y_690_);
v___x_692_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__3, &l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__3_once, _init_l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___closed__3);
v___x_693_ = l_Lean_indentExpr(v_isLinearOrderType_689_);
v___x_694_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_694_, 0, v___x_692_);
lean_ctor_set(v___x_694_, 1, v___x_693_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_674_);
v___y_695_ = _res.v0;
v___y_696_ = _res.v1;
}
if (v___y_696_ == 0)
{
uint8_t v_verbose_697_; 
v_verbose_697_ = lean_ctor_get_uint8(v___y_695_, 0);
lean_dec(v___y_695_);
if (v_verbose_697_ == 0)
{
lean_dec_ref_known(v___x_694_, 2);
goto v___jp_681_;
}
else
{
lean_object* v___x_698_; lean_object* v___x_699_; uint8_t v___x_700_; 
v___x_698_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_678_);
v___x_699_ = l_Lean_Meta_Sym_sym_debug;
v___x_700_ = l_Lean_Option_get___at___00Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f_spec__0(v___x_698_, v___x_699_);
lean_dec_ref(v___x_698_);
if (v___x_700_ == 0)
{
lean_dec_ref_known(v___x_694_, 2);
goto v___jp_681_;
}
else
{
lean_object* v___y_701_; uint8_t v___y_702_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_694_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_);
v___y_701_ = _res.v0;
v___y_702_ = _res.v1;
}
if (v___y_702_ == 0)
{
lean_dec(v___y_701_);
goto v___jp_681_;
}
else
{
uint8_t v_tag_703_; 
v_tag_703_ = 1;
struct lean_results_1 _res = {v___y_701_, v_tag_703_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_704_; 
lean_dec_ref_known(v___x_694_, 2);
v_tag_704_ = 1;
struct lean_results_1 _res = {v___y_695_, v_tag_704_};
return _res;
}
}
}
else
{
lean_dec_ref(v_isLinearOrderType_689_);
struct lean_results_1 _res = {v___y_690_, v___y_691_};
return _res;
}
}
else
{
lean_object* v___x_705_; uint8_t v_tag_706_; 
lean_dec(v_leInst_x3f_673_);
lean_dec_ref(v_type_672_);
lean_dec(v_u_671_);
v___x_705_ = lean_box(0);
v_tag_706_ = 0;
struct lean_results_1 _res = {v___x_705_, v_tag_706_};
return _res;
}
v___jp_681_:
{
lean_object* v___x_682_; uint8_t v_tag_683_; 
v___x_682_ = lean_box(0);
v_tag_683_ = 0;
struct lean_results_1 _res = {v___x_682_, v_tag_683_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f___boxed(lean_object* v_u_707_, lean_object* v_type_708_, lean_object* v_leInst_x3f_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_){
_start:
{
lean_object* v_res_717_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f(v_u_707_, v_type_708_, v_leInst_x3f_709_, v_a_710_, v_a_711_, v_a_712_, v_a_713_, v_a_714_, v_a_715_);
v_res_717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_717_, 0, _res.v0);
}
lean_dec(v_a_715_);
lean_dec_ref(v_a_714_);
lean_dec(v_a_713_);
lean_dec_ref(v_a_712_);
lean_dec(v_a_711_);
lean_dec_ref(v_a_710_);
return v_res_717_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_EvalNum(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Ring(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Insts(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Arith_EvalNum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Arith_Insts(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Arith_EvalNum(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* initialize_Init_Grind_Ring(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Arith_Insts(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Arith_EvalNum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Insts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Arith_Insts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Arith_Insts(builtin);
}
#ifdef __cplusplus
}
#endif
