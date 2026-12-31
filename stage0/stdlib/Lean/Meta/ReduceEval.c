// Lean compiler output
// Module: Lean.Meta.ReduceEval
// Imports: public import Lean.Meta.Offset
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
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_TransparencyMode_lt(uint8_t, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_evalNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceEval___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceEval___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceEval(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceEval___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "reduceEval: failed to evaluate argument"};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalNat___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalNat___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalNat___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalNat___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReduceEvalNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReduceEvalNat___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReduceEvalNat___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReduceEvalNat = (const lean_object*)&l_Lean_Meta_instReduceEvalNat___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Option"};
static const lean_object* l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "some"};
static const lean_object* l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(89, 148, 40, 55, 221, 242, 231, 67)}};
static const lean_object* l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__2_value;
static const lean_string_object l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(149, 114, 34, 228, 75, 195, 143, 131)}};
static const lean_object* l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalOption___private__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalOption___private__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalOption___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalOption___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalOption___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalOption___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalOption(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalString___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalString___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalString___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalString___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReduceEvalString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReduceEvalString___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReduceEvalString___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReduceEvalString = (const lean_object*)&l_Lean_Meta_instReduceEvalString___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0_value;
static const lean_string_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Name"};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__1 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__1_value;
static const lean_string_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__2 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__1_value),LEAN_SCALAR_PTR_LITERAL(251, 222, 196, 1, 17, 104, 171, 184)}};
static const lean_ctor_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__2_value),LEAN_SCALAR_PTR_LITERAL(35, 98, 18, 79, 25, 208, 83, 100)}};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__3 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__3_value;
static const lean_string_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__4 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__1_value),LEAN_SCALAR_PTR_LITERAL(251, 222, 196, 1, 17, 104, 171, 184)}};
static const lean_ctor_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__4_value),LEAN_SCALAR_PTR_LITERAL(191, 63, 218, 129, 21, 133, 119, 116)}};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__5 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__5_value;
static const lean_string_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "anonymous"};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__6 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__1_value),LEAN_SCALAR_PTR_LITERAL(251, 222, 196, 1, 17, 104, 171, 184)}};
static const lean_ctor_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__6_value),LEAN_SCALAR_PTR_LITERAL(155, 163, 3, 148, 15, 163, 84, 121)}};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__7 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalName___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalName___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReduceEvalName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReduceEvalName___private__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReduceEvalName___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalName___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReduceEvalName = (const lean_object*)&l_Lean_Meta_instReduceEvalName___closed__0_value;
static const lean_string_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalList___private__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalList___private__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalList___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalList___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalList(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fin"};
static const lean_object* l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(30, 240, 210, 97, 67, 170, 216, 80)}};
static const lean_object* l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFinOfNeZeroNat___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFinOfNeZeroNat(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_instReduceEvalBitVec___private__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l_Lean_Meta_instReduceEvalBitVec___private__1___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalBitVec___private__1___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalBitVec___private__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofFin"};
static const lean_object* l_Lean_Meta_instReduceEvalBitVec___private__1___closed__1 = (const lean_object*)&l_Lean_Meta_instReduceEvalBitVec___private__1___closed__1_value;
static const lean_ctor_object l_Lean_Meta_instReduceEvalBitVec___private__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instReduceEvalBitVec___private__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalBitVec___private__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalBitVec___private__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_instReduceEvalBitVec___private__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(69, 167, 55, 152, 45, 146, 42, 51)}};
static const lean_object* l_Lean_Meta_instReduceEvalBitVec___private__1___closed__2 = (const lean_object*)&l_Lean_Meta_instReduceEvalBitVec___private__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalBitVec___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalBitVec___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalBitVec(lean_object*);
static const lean_string_object l_Lean_Meta_instReduceEvalBool___private__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_instReduceEvalBool___private__1___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalBool___private__1___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalBool___private__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Meta_instReduceEvalBool___private__1___closed__1 = (const lean_object*)&l_Lean_Meta_instReduceEvalBool___private__1___closed__1_value;
static const lean_ctor_object l_Lean_Meta_instReduceEvalBool___private__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instReduceEvalBool___private__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalBool___private__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalBool___private__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_instReduceEvalBool___private__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Meta_instReduceEvalBool___private__1___closed__2 = (const lean_object*)&l_Lean_Meta_instReduceEvalBool___private__1___closed__2_value;
static const lean_string_object l_Lean_Meta_instReduceEvalBool___private__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Meta_instReduceEvalBool___private__1___closed__3 = (const lean_object*)&l_Lean_Meta_instReduceEvalBool___private__1___closed__3_value;
static const lean_ctor_object l_Lean_Meta_instReduceEvalBool___private__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instReduceEvalBool___private__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalBool___private__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalBool___private__1___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_instReduceEvalBool___private__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_Meta_instReduceEvalBool___private__1___closed__4 = (const lean_object*)&l_Lean_Meta_instReduceEvalBool___private__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalBool___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalBool___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReduceEvalBool___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReduceEvalBool___private__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReduceEvalBool___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalBool___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReduceEvalBool = (const lean_object*)&l_Lean_Meta_instReduceEvalBool___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "BinderInfo"};
static const lean_object* l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "default"};
static const lean_object* l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__1 = (const lean_object*)&l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__1_value;
static const lean_string_object l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "implicit"};
static const lean_object* l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__2 = (const lean_object*)&l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__2_value;
static const lean_string_object l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "strictImplicit"};
static const lean_object* l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__3 = (const lean_object*)&l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__3_value;
static const lean_string_object l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "instImplicit"};
static const lean_object* l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__4 = (const lean_object*)&l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalBinderInfo___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalBinderInfo___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReduceEvalBinderInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReduceEvalBinderInfo___private__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReduceEvalBinderInfo___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalBinderInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReduceEvalBinderInfo = (const lean_object*)&l_Lean_Meta_instReduceEvalBinderInfo___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalLiteral___private__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Literal"};
static const lean_object* l_Lean_Meta_instReduceEvalLiteral___private__1___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalLiteral___private__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "natVal"};
static const lean_object* l_Lean_Meta_instReduceEvalLiteral___private__1___closed__1 = (const lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__1_value;
static const lean_ctor_object l_Lean_Meta_instReduceEvalLiteral___private__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalLiteral___private__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 22, 220, 12, 129, 114, 43, 97)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalLiteral___private__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(64, 199, 201, 37, 137, 51, 1, 129)}};
static const lean_object* l_Lean_Meta_instReduceEvalLiteral___private__1___closed__2 = (const lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__2_value;
static const lean_string_object l_Lean_Meta_instReduceEvalLiteral___private__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "strVal"};
static const lean_object* l_Lean_Meta_instReduceEvalLiteral___private__1___closed__3 = (const lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__3_value;
static const lean_ctor_object l_Lean_Meta_instReduceEvalLiteral___private__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalLiteral___private__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 22, 220, 12, 129, 114, 43, 97)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalLiteral___private__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(68, 214, 249, 146, 84, 160, 212, 27)}};
static const lean_object* l_Lean_Meta_instReduceEvalLiteral___private__1___closed__4 = (const lean_object*)&l_Lean_Meta_instReduceEvalLiteral___private__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalLiteral___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalLiteral___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReduceEvalLiteral___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReduceEvalLiteral___private__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReduceEvalLiteral___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalLiteral___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReduceEvalLiteral = (const lean_object*)&l_Lean_Meta_instReduceEvalLiteral___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalMVarId___private__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "MVarId"};
static const lean_object* l_Lean_Meta_instReduceEvalMVarId___private__1___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalMVarId___private__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instReduceEvalMVarId___private__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalMVarId___private__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalMVarId___private__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_instReduceEvalMVarId___private__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 186, 234, 138, 172, 166, 87, 74)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalMVarId___private__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalMVarId___private__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(93, 44, 60, 136, 72, 250, 230, 141)}};
static const lean_object* l_Lean_Meta_instReduceEvalMVarId___private__1___closed__1 = (const lean_object*)&l_Lean_Meta_instReduceEvalMVarId___private__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalMVarId___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalMVarId___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalMVarId___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalMVarId___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReduceEvalMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReduceEvalMVarId___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReduceEvalMVarId___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReduceEvalMVarId = (const lean_object*)&l_Lean_Meta_instReduceEvalMVarId___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "LevelMVarId"};
static const lean_object* l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 60, 85, 89, 175, 240, 129, 147)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(213, 157, 226, 48, 182, 72, 20, 234)}};
static const lean_object* l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__1 = (const lean_object*)&l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalLevelMVarId___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalLevelMVarId___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalLevelMVarId___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalLevelMVarId___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReduceEvalLevelMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReduceEvalLevelMVarId___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReduceEvalLevelMVarId___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalLevelMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReduceEvalLevelMVarId = (const lean_object*)&l_Lean_Meta_instReduceEvalLevelMVarId___closed__0_value;
static const lean_string_object l_Lean_Meta_instReduceEvalFVarId___private__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "FVarId"};
static const lean_object* l_Lean_Meta_instReduceEvalFVarId___private__1___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalFVarId___private__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instReduceEvalFVarId___private__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalFVarId___private__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalFVarId___private__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_instReduceEvalFVarId___private__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(134, 80, 170, 214, 218, 146, 55, 86)}};
static const lean_ctor_object l_Lean_Meta_instReduceEvalFVarId___private__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_instReduceEvalFVarId___private__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(246, 212, 153, 136, 172, 214, 179, 96)}};
static const lean_object* l_Lean_Meta_instReduceEvalFVarId___private__1___closed__1 = (const lean_object*)&l_Lean_Meta_instReduceEvalFVarId___private__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalFVarId___private__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFVarId___private__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalFVarId___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFVarId___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReduceEvalFVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReduceEvalFVarId___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReduceEvalFVarId___closed__0 = (const lean_object*)&l_Lean_Meta_instReduceEvalFVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReduceEvalFVarId = (const lean_object*)&l_Lean_Meta_instReduceEvalFVarId___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceEval___redArg(lean_object* v_inst_1_, lean_object* v_e_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___y_9_; lean_object* v___x_14_; uint8_t v_transparency_15_; uint8_t v___x_16_; uint8_t v___x_17_; 
v___x_14_ = l_Lean_Meta_Context_config(v_a_3_);
v_transparency_15_ = lean_ctor_get_uint8(v___x_14_, 9);
lean_dec_ref(v___x_14_);
v___x_16_ = 1;
v___x_17_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_15_, v___x_16_);
if (v___x_17_ == 0)
{
lean_object* v___x_18_; 
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc_ref(v_a_3_);
v___x_18_ = lean_apply_6(v_inst_1_, v_e_2_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, lean_box(0));
v___y_9_ = v___x_18_;
goto v___jp_8_;
}
else
{
lean_object* v_keyedConfig_19_; uint8_t v_trackZetaDelta_20_; lean_object* v_zetaDeltaSet_21_; lean_object* v_lctx_22_; lean_object* v_localInstances_23_; lean_object* v_defEqCtx_x3f_24_; lean_object* v_synthPendingDepth_25_; lean_object* v_customCanUnfoldPredicate_x3f_26_; uint8_t v_univApprox_27_; uint8_t v_inTypeClassResolution_28_; uint8_t v_cacheInferType_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v_keyedConfig_19_ = lean_ctor_get(v_a_3_, 0);
v_trackZetaDelta_20_ = lean_ctor_get_uint8(v_a_3_, sizeof(void*)*7);
v_zetaDeltaSet_21_ = lean_ctor_get(v_a_3_, 1);
v_lctx_22_ = lean_ctor_get(v_a_3_, 2);
v_localInstances_23_ = lean_ctor_get(v_a_3_, 3);
v_defEqCtx_x3f_24_ = lean_ctor_get(v_a_3_, 4);
v_synthPendingDepth_25_ = lean_ctor_get(v_a_3_, 5);
v_customCanUnfoldPredicate_x3f_26_ = lean_ctor_get(v_a_3_, 6);
v_univApprox_27_ = lean_ctor_get_uint8(v_a_3_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_28_ = lean_ctor_get_uint8(v_a_3_, sizeof(void*)*7 + 2);
v_cacheInferType_29_ = lean_ctor_get_uint8(v_a_3_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_19_);
v___x_30_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_16_, v_keyedConfig_19_);
lean_inc(v_customCanUnfoldPredicate_x3f_26_);
lean_inc(v_synthPendingDepth_25_);
lean_inc(v_defEqCtx_x3f_24_);
lean_inc_ref(v_localInstances_23_);
lean_inc_ref(v_lctx_22_);
lean_inc(v_zetaDeltaSet_21_);
v___x_31_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_31_, 0, v___x_30_);
lean_ctor_set(v___x_31_, 1, v_zetaDeltaSet_21_);
lean_ctor_set(v___x_31_, 2, v_lctx_22_);
lean_ctor_set(v___x_31_, 3, v_localInstances_23_);
lean_ctor_set(v___x_31_, 4, v_defEqCtx_x3f_24_);
lean_ctor_set(v___x_31_, 5, v_synthPendingDepth_25_);
lean_ctor_set(v___x_31_, 6, v_customCanUnfoldPredicate_x3f_26_);
lean_ctor_set_uint8(v___x_31_, sizeof(void*)*7, v_trackZetaDelta_20_);
lean_ctor_set_uint8(v___x_31_, sizeof(void*)*7 + 1, v_univApprox_27_);
lean_ctor_set_uint8(v___x_31_, sizeof(void*)*7 + 2, v_inTypeClassResolution_28_);
lean_ctor_set_uint8(v___x_31_, sizeof(void*)*7 + 3, v_cacheInferType_29_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
v___x_32_ = lean_apply_6(v_inst_1_, v_e_2_, v___x_31_, v_a_4_, v_a_5_, v_a_6_, lean_box(0));
v___y_9_ = v___x_32_;
goto v___jp_8_;
}
v___jp_8_:
{
if (lean_ptr_tag(v___y_9_) == 0)
{
lean_object* v_a_10_; uint8_t v_tag_11_; 
v_a_10_ = lean_ctor_get(v___y_9_, 0);
lean_inc(v_a_10_);
lean_dec_ref_known(v___y_9_, 1);
v_tag_11_ = 0;
struct lean_results_1 _res = {v_a_10_, v_tag_11_};
return _res;
}
else
{
lean_object* v_a_12_; uint8_t v_tag_13_; 
v_a_12_ = lean_ctor_get(v___y_9_, 0);
lean_inc(v_a_12_);
lean_dec_ref_known(v___y_9_, 1);
v_tag_13_ = 1;
struct lean_results_1 _res = {v_a_12_, v_tag_13_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceEval___redArg___boxed(lean_object* v_inst_33_, lean_object* v_e_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
lean_object* v_res_40_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v_inst_33_, v_e_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_);
v_res_40_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_40_, 0, _res.v0);
}
lean_dec(v_a_38_);
lean_dec_ref(v_a_37_);
lean_dec(v_a_36_);
lean_dec_ref(v_a_35_);
return v_res_40_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceEval(lean_object* v_00_u03b1_41_, lean_object* v_inst_42_, lean_object* v_e_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
return l_Lean_Meta_reduceEval___redArg(v_inst_42_, v_e_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceEval___boxed(lean_object* v_00_u03b1_51_, lean_object* v_inst_52_, lean_object* v_e_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v_res_59_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval(v_00_u03b1_51_, v_inst_52_, v_e_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_);
v_res_59_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_59_, 0, _res.v0);
}
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec(v_a_55_);
lean_dec_ref(v_a_54_);
return v_res_59_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0_spec__0(lean_object* v_msgData_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
uint32_t v_idx_66_; lean_object* v_env_67_; uint8_t v___x_68_; lean_object* v_env_69_; lean_object* v___x_70_; lean_object* v_toCold_71_; lean_object* v_mctx_72_; lean_object* v_lctx_73_; lean_object* v_options_74_; lean_object* v___x_75_; lean_object* v___x_76_; uint8_t v_tag_77_; 
v_idx_66_ = 0;
v_env_67_ = lean_st_ref_get_field(v___y_64_, v_idx_66_);
v___x_68_ = 0;
v_env_69_ = l_Lean_Environment_setRecordingDeps(v_env_67_, v___x_68_);
v___x_70_ = lean_st_ref_get(v___y_62_);
v_toCold_71_ = lean_ctor_get(v___y_63_, 0);
v_mctx_72_ = lean_ctor_get(v___x_70_, 0);
lean_inc_ref(v_mctx_72_);
lean_dec(v___x_70_);
v_lctx_73_ = lean_ctor_get(v___y_61_, 2);
v_options_74_ = lean_ctor_get(v_toCold_71_, 2);
lean_inc_ref(v_options_74_);
lean_inc_ref(v_lctx_73_);
v___x_75_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_75_, 0, v_env_69_);
lean_ctor_set(v___x_75_, 1, v_mctx_72_);
lean_ctor_set(v___x_75_, 2, v_lctx_73_);
lean_ctor_set(v___x_75_, 3, v_options_74_);
v___x_76_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
lean_ctor_set(v___x_76_, 1, v_msgData_60_);
v_tag_77_ = 0;
struct lean_results_1 _res = {v___x_76_, v_tag_77_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0_spec__0___boxed(lean_object* v_msgData_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_){
_start:
{
lean_object* v_res_84_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0_spec__0(v_msgData_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_);
v_res_84_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_84_, 0, _res.v0);
}
lean_dec(v___y_82_);
lean_dec_ref(v___y_81_);
lean_dec(v___y_80_);
lean_dec_ref(v___y_79_);
return v_res_84_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0___redArg(lean_object* v_msg_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_){
_start:
{
lean_object* v_ref_91_; lean_object* v___y_92_; uint8_t v___y_93_; lean_object* v___x_94_; uint8_t v_tag_95_; 
v_ref_91_ = lean_ctor_get(v___y_88_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0_spec__0(v_msg_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_);
v___y_92_ = _res.v0;
v___y_93_ = _res.v1;
}
lean_inc(v_ref_91_);
v___x_94_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_94_, 0, v_ref_91_);
lean_ctor_set(v___x_94_, 1, v___y_92_);
v_tag_95_ = 1;
struct lean_results_1 _res = {v___x_94_, v_tag_95_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0___redArg___boxed(lean_object* v_msg_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
lean_object* v_res_102_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0___redArg(v_msg_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_);
v_res_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_102_, 0, _res.v0);
}
lean_dec(v___y_100_);
lean_dec_ref(v___y_99_);
lean_dec(v___y_98_);
lean_dec_ref(v___y_97_);
return v_res_102_;
}
}
static lean_object* _init_l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___closed__1(void){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_104_ = ((lean_object*)(l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___closed__0));
v___x_105_ = l_Lean_stringToMessageData(v___x_104_);
return v___x_105_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(lean_object* v_e_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_112_ = lean_obj_once(&l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___closed__1, &l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___closed__1_once, _init_l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___closed__1);
v___x_113_ = l_Lean_indentExpr(v_e_106_);
v___x_114_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_114_, 0, v___x_112_);
lean_ctor_set(v___x_114_, 1, v___x_113_);
return l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0___redArg(v___x_114_, v_a_107_, v_a_108_, v_a_109_, v_a_110_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg___boxed(lean_object* v_e_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_){
_start:
{
lean_object* v_res_123_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_117_, v_a_118_, v_a_119_, v_a_120_, v_a_121_);
v_res_123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_123_, 0, _res.v0);
}
lean_dec(v_a_121_);
lean_dec_ref(v_a_120_);
lean_dec(v_a_119_);
lean_dec_ref(v_a_118_);
return v_res_123_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval(lean_object* v_00_u03b1_124_, lean_object* v_e_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_){
_start:
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_125_, v_a_126_, v_a_127_, v_a_128_, v_a_129_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___boxed(lean_object* v_00_u03b1_133_, lean_object* v_e_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_){
_start:
{
lean_object* v_res_140_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval(v_00_u03b1_133_, v_e_134_, v_a_135_, v_a_136_, v_a_137_, v_a_138_);
v_res_140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_140_, 0, _res.v0);
}
lean_dec(v_a_138_);
lean_dec_ref(v_a_137_);
lean_dec(v_a_136_);
lean_dec_ref(v_a_135_);
return v_res_140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0(lean_object* v_00_u03b1_141_, lean_object* v_msg_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0___redArg(v_msg_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0___boxed(lean_object* v_00_u03b1_150_, lean_object* v_msg_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_){
_start:
{
lean_object* v_res_157_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval_spec__0(v_00_u03b1_150_, v_msg_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_);
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
lean_dec(v___y_155_);
lean_dec_ref(v___y_154_);
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
return v_res_157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalNat___private__1(lean_object* v_e_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
lean_object* v___x_164_; 
v___x_164_ = lean_whnf(v_e_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
if (lean_ptr_tag(v___x_164_) == 0)
{
lean_object* v_a_165_; lean_object* v___y_166_; uint8_t v___y_167_; 
v_a_165_ = lean_ctor_get(v___x_164_, 0);
lean_inc_n(v_a_165_, 2);
lean_dec_ref_known(v___x_164_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_a_165_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v___y_166_ = _res.v0;
v___y_167_ = _res.v1;
}
if (v___y_167_ == 0)
{
if (lean_obj_tag(v___y_166_) == 1)
{
lean_object* v_val_168_; uint8_t v_tag_169_; 
lean_dec(v_a_165_);
v_val_168_ = lean_ctor_get(v___y_166_, 0);
lean_inc(v_val_168_);
lean_dec_ref_known(v___y_166_, 1);
v_tag_169_ = 0;
struct lean_results_1 _res = {v_val_168_, v_tag_169_};
return _res;
}
else
{
lean_dec(v___y_166_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_165_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
}
}
else
{
uint8_t v_tag_172_; 
lean_dec(v_a_165_);
v_tag_172_ = 1;
struct lean_results_1 _res = {v___y_166_, v_tag_172_};
return _res;
}
}
else
{
lean_object* v_a_173_; uint8_t v_tag_174_; 
v_a_173_ = lean_ctor_get(v___x_164_, 0);
lean_inc(v_a_173_);
lean_dec_ref_known(v___x_164_, 1);
v_tag_174_ = 1;
struct lean_results_1 _res = {v_a_173_, v_tag_174_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalNat___private__1___boxed(lean_object* v_e_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_){
_start:
{
lean_object* v_res_181_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalNat___private__1(v_e_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
v_res_181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_181_, 0, _res.v0);
}
lean_dec(v_a_179_);
lean_dec_ref(v_a_178_);
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
return v_res_181_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalNat___lam__0(lean_object* v_e_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = lean_whnf(v_e_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
if (lean_ptr_tag(v___x_188_) == 0)
{
lean_object* v_a_189_; lean_object* v___y_190_; uint8_t v___y_191_; 
v_a_189_ = lean_ctor_get(v___x_188_, 0);
lean_inc_n(v_a_189_, 2);
lean_dec_ref_known(v___x_188_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_a_189_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
v___y_190_ = _res.v0;
v___y_191_ = _res.v1;
}
if (v___y_191_ == 0)
{
if (lean_obj_tag(v___y_190_) == 1)
{
lean_object* v_val_192_; uint8_t v_tag_193_; 
lean_dec(v_a_189_);
v_val_192_ = lean_ctor_get(v___y_190_, 0);
lean_inc(v_val_192_);
lean_dec_ref_known(v___y_190_, 1);
v_tag_193_ = 0;
struct lean_results_1 _res = {v_val_192_, v_tag_193_};
return _res;
}
else
{
lean_dec(v___y_190_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_189_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
}
}
else
{
uint8_t v_tag_196_; 
lean_dec(v_a_189_);
v_tag_196_ = 1;
struct lean_results_1 _res = {v___y_190_, v_tag_196_};
return _res;
}
}
else
{
lean_object* v_a_197_; uint8_t v_tag_198_; 
v_a_197_ = lean_ctor_get(v___x_188_, 0);
lean_inc(v_a_197_);
lean_dec_ref_known(v___x_188_, 1);
v_tag_198_ = 1;
struct lean_results_1 _res = {v_a_197_, v_tag_198_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalNat___lam__0___boxed(lean_object* v_e_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_){
_start:
{
lean_object* v_res_205_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalNat___lam__0(v_e_199_, v___y_200_, v___y_201_, v___y_202_, v___y_203_);
v_res_205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_205_, 0, _res.v0);
}
lean_dec(v___y_203_);
lean_dec_ref(v___y_202_);
lean_dec(v___y_201_);
lean_dec_ref(v___y_200_);
return v_res_205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalOption___private__1___redArg(lean_object* v_inst_217_, lean_object* v_e_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v___x_224_; 
v___x_224_ = lean_whnf(v_e_218_, v_a_219_, v_a_220_, v_a_221_, v_a_222_);
if (lean_ptr_tag(v___x_224_) == 0)
{
lean_object* v_a_225_; lean_object* v___x_227_; uint8_t v_isShared_228_; uint8_t v_isSharedCheck_257_; 
v_a_225_ = lean_ctor_get(v___x_224_, 0);
v_isSharedCheck_257_ = !lean_is_exclusive(v___x_224_);
if (v_isSharedCheck_257_ == 0)
{
v___x_227_ = v___x_224_;
v_isShared_228_ = v_isSharedCheck_257_;
goto v_resetjp_226_;
}
else
{
lean_inc(v_a_225_);
lean_dec(v___x_224_);
v___x_227_ = lean_box(0);
v_isShared_228_ = v_isSharedCheck_257_;
goto v_resetjp_226_;
}
v_resetjp_226_:
{
lean_object* v___x_229_; 
v___x_229_ = l_Lean_Expr_getAppFn(v_a_225_);
if (lean_ptr_tag(v___x_229_) == 4)
{
lean_object* v_declName_230_; lean_object* v___x_231_; lean_object* v___x_249_; uint8_t v___x_250_; 
v_declName_230_ = lean_ctor_get(v___x_229_, 0);
lean_inc(v_declName_230_);
lean_dec_ref_known(v___x_229_, 2);
v___x_231_ = l_Lean_Expr_getAppNumArgs(v_a_225_);
v___x_249_ = ((lean_object*)(l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__4));
v___x_250_ = lean_name_eq(v_declName_230_, v___x_249_);
if (v___x_250_ == 0)
{
goto v___jp_232_;
}
else
{
lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_251_ = lean_unsigned_to_nat(0u);
v___x_252_ = lean_nat_dec_eq(v___x_231_, v___x_251_);
if (v___x_252_ == 0)
{
goto v___jp_232_;
}
else
{
lean_object* v___x_253_; uint8_t v_tag_254_; 
lean_dec(v___x_231_);
lean_dec(v_declName_230_);
lean_del_object(v___x_227_);
lean_dec(v_a_225_);
lean_dec_ref(v_inst_217_);
v___x_253_ = lean_box(0);
v_tag_254_ = 0;
struct lean_results_1 _res = {v___x_253_, v_tag_254_};
return _res;
}
}
v___jp_232_:
{
lean_object* v___x_233_; uint8_t v___x_234_; 
v___x_233_ = ((lean_object*)(l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__2));
v___x_234_ = lean_name_eq(v_declName_230_, v___x_233_);
lean_dec(v_declName_230_);
if (v___x_234_ == 0)
{
lean_dec(v___x_231_);
lean_del_object(v___x_227_);
lean_dec_ref(v_inst_217_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_225_, v_a_219_, v_a_220_, v_a_221_, v_a_222_);
}
else
{
lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_237_ = lean_unsigned_to_nat(1u);
v___x_238_ = lean_nat_dec_eq(v___x_231_, v___x_237_);
lean_dec(v___x_231_);
if (v___x_238_ == 0)
{
lean_del_object(v___x_227_);
lean_dec_ref(v_inst_217_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_225_, v_a_219_, v_a_220_, v_a_221_, v_a_222_);
}
else
{
lean_object* v___x_241_; lean_object* v___y_242_; uint8_t v___y_243_; 
v___x_241_ = l_Lean_Expr_appArg_x21(v_a_225_);
lean_dec(v_a_225_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v_inst_217_, v___x_241_, v_a_219_, v_a_220_, v_a_221_, v_a_222_);
v___y_242_ = _res.v0;
v___y_243_ = _res.v1;
}
if (v___y_243_ == 0)
{
lean_object* v___x_245_; 
if (v_isShared_228_ == 0)
{
lean_ctor_set_tag(v___x_227_, 1);
lean_ctor_set(v___x_227_, 0, v___y_242_);
v___x_245_ = v___x_227_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v___y_242_);
v___x_245_ = v_reuseFailAlloc_247_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
uint8_t v_tag_246_; 
v_tag_246_ = 0;
struct lean_results_1 _res = {v___x_245_, v_tag_246_};
return _res;
}
}
else
{
uint8_t v_tag_248_; 
lean_del_object(v___x_227_);
v_tag_248_ = 1;
struct lean_results_1 _res = {v___y_242_, v_tag_248_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_229_);
lean_del_object(v___x_227_);
lean_dec_ref(v_inst_217_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_225_, v_a_219_, v_a_220_, v_a_221_, v_a_222_);
}
}
}
else
{
lean_object* v_a_258_; uint8_t v_tag_259_; 
lean_dec_ref(v_inst_217_);
v_a_258_ = lean_ctor_get(v___x_224_, 0);
lean_inc(v_a_258_);
lean_dec_ref_known(v___x_224_, 1);
v_tag_259_ = 1;
struct lean_results_1 _res = {v_a_258_, v_tag_259_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalOption___private__1___redArg___boxed(lean_object* v_inst_260_, lean_object* v_e_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalOption___private__1___redArg(v_inst_260_, v_e_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v_a_265_);
lean_dec_ref(v_a_264_);
lean_dec(v_a_263_);
lean_dec_ref(v_a_262_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalOption___private__1(lean_object* v_00_u03b1_268_, lean_object* v_inst_269_, lean_object* v_e_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_){
_start:
{
lean_object* v___x_276_; 
v___x_276_ = lean_whnf(v_e_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_);
if (lean_ptr_tag(v___x_276_) == 0)
{
lean_object* v_a_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_309_; 
v_a_277_ = lean_ctor_get(v___x_276_, 0);
v_isSharedCheck_309_ = !lean_is_exclusive(v___x_276_);
if (v_isSharedCheck_309_ == 0)
{
v___x_279_ = v___x_276_;
v_isShared_280_ = v_isSharedCheck_309_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_a_277_);
lean_dec(v___x_276_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_309_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; 
v___x_281_ = l_Lean_Expr_getAppFn(v_a_277_);
if (lean_ptr_tag(v___x_281_) == 4)
{
lean_object* v_declName_282_; lean_object* v___x_283_; lean_object* v___x_301_; uint8_t v___x_302_; 
v_declName_282_ = lean_ctor_get(v___x_281_, 0);
lean_inc(v_declName_282_);
lean_dec_ref_known(v___x_281_, 2);
v___x_283_ = l_Lean_Expr_getAppNumArgs(v_a_277_);
v___x_301_ = ((lean_object*)(l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__4));
v___x_302_ = lean_name_eq(v_declName_282_, v___x_301_);
if (v___x_302_ == 0)
{
goto v___jp_284_;
}
else
{
lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_303_ = lean_unsigned_to_nat(0u);
v___x_304_ = lean_nat_dec_eq(v___x_283_, v___x_303_);
if (v___x_304_ == 0)
{
goto v___jp_284_;
}
else
{
lean_object* v___x_305_; uint8_t v_tag_306_; 
lean_dec(v___x_283_);
lean_dec(v_declName_282_);
lean_del_object(v___x_279_);
lean_dec(v_a_277_);
lean_dec_ref(v_inst_269_);
v___x_305_ = lean_box(0);
v_tag_306_ = 0;
struct lean_results_1 _res = {v___x_305_, v_tag_306_};
return _res;
}
}
v___jp_284_:
{
lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_285_ = ((lean_object*)(l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__2));
v___x_286_ = lean_name_eq(v_declName_282_, v___x_285_);
lean_dec(v_declName_282_);
if (v___x_286_ == 0)
{
lean_dec(v___x_283_);
lean_del_object(v___x_279_);
lean_dec_ref(v_inst_269_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_277_, v_a_271_, v_a_272_, v_a_273_, v_a_274_);
}
else
{
lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_289_ = lean_unsigned_to_nat(1u);
v___x_290_ = lean_nat_dec_eq(v___x_283_, v___x_289_);
lean_dec(v___x_283_);
if (v___x_290_ == 0)
{
lean_del_object(v___x_279_);
lean_dec_ref(v_inst_269_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_277_, v_a_271_, v_a_272_, v_a_273_, v_a_274_);
}
else
{
lean_object* v___x_293_; lean_object* v___y_294_; uint8_t v___y_295_; 
v___x_293_ = l_Lean_Expr_appArg_x21(v_a_277_);
lean_dec(v_a_277_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v_inst_269_, v___x_293_, v_a_271_, v_a_272_, v_a_273_, v_a_274_);
v___y_294_ = _res.v0;
v___y_295_ = _res.v1;
}
if (v___y_295_ == 0)
{
lean_object* v___x_297_; 
if (v_isShared_280_ == 0)
{
lean_ctor_set_tag(v___x_279_, 1);
lean_ctor_set(v___x_279_, 0, v___y_294_);
v___x_297_ = v___x_279_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v___y_294_);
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
else
{
uint8_t v_tag_300_; 
lean_del_object(v___x_279_);
v_tag_300_ = 1;
struct lean_results_1 _res = {v___y_294_, v_tag_300_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_281_);
lean_del_object(v___x_279_);
lean_dec_ref(v_inst_269_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_277_, v_a_271_, v_a_272_, v_a_273_, v_a_274_);
}
}
}
else
{
lean_object* v_a_310_; uint8_t v_tag_311_; 
lean_dec_ref(v_inst_269_);
v_a_310_ = lean_ctor_get(v___x_276_, 0);
lean_inc(v_a_310_);
lean_dec_ref_known(v___x_276_, 1);
v_tag_311_ = 1;
struct lean_results_1 _res = {v_a_310_, v_tag_311_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalOption___private__1___boxed(lean_object* v_00_u03b1_312_, lean_object* v_inst_313_, lean_object* v_e_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_){
_start:
{
lean_object* v_res_320_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalOption___private__1(v_00_u03b1_312_, v_inst_313_, v_e_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_);
v_res_320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_320_, 0, _res.v0);
}
lean_dec(v_a_318_);
lean_dec_ref(v_a_317_);
lean_dec(v_a_316_);
lean_dec_ref(v_a_315_);
return v_res_320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalOption___redArg___lam__0(lean_object* v_inst_321_, lean_object* v_e_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_){
_start:
{
lean_object* v___x_328_; 
v___x_328_ = lean_whnf(v_e_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
if (lean_ptr_tag(v___x_328_) == 0)
{
lean_object* v_a_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_361_; 
v_a_329_ = lean_ctor_get(v___x_328_, 0);
v_isSharedCheck_361_ = !lean_is_exclusive(v___x_328_);
if (v_isSharedCheck_361_ == 0)
{
v___x_331_ = v___x_328_;
v_isShared_332_ = v_isSharedCheck_361_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_a_329_);
lean_dec(v___x_328_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_361_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_333_; 
v___x_333_ = l_Lean_Expr_getAppFn(v_a_329_);
if (lean_ptr_tag(v___x_333_) == 4)
{
lean_object* v_declName_334_; lean_object* v___x_335_; lean_object* v___x_353_; uint8_t v___x_354_; 
v_declName_334_ = lean_ctor_get(v___x_333_, 0);
lean_inc(v_declName_334_);
lean_dec_ref_known(v___x_333_, 2);
v___x_335_ = l_Lean_Expr_getAppNumArgs(v_a_329_);
v___x_353_ = ((lean_object*)(l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__4));
v___x_354_ = lean_name_eq(v_declName_334_, v___x_353_);
if (v___x_354_ == 0)
{
goto v___jp_336_;
}
else
{
lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_355_ = lean_unsigned_to_nat(0u);
v___x_356_ = lean_nat_dec_eq(v___x_335_, v___x_355_);
if (v___x_356_ == 0)
{
goto v___jp_336_;
}
else
{
lean_object* v___x_357_; uint8_t v_tag_358_; 
lean_dec(v___x_335_);
lean_dec(v_declName_334_);
lean_del_object(v___x_331_);
lean_dec(v_a_329_);
lean_dec_ref(v_inst_321_);
v___x_357_ = lean_box(0);
v_tag_358_ = 0;
struct lean_results_1 _res = {v___x_357_, v_tag_358_};
return _res;
}
}
v___jp_336_:
{
lean_object* v___x_337_; uint8_t v___x_338_; 
v___x_337_ = ((lean_object*)(l_Lean_Meta_instReduceEvalOption___private__1___redArg___closed__2));
v___x_338_ = lean_name_eq(v_declName_334_, v___x_337_);
lean_dec(v_declName_334_);
if (v___x_338_ == 0)
{
lean_dec(v___x_335_);
lean_del_object(v___x_331_);
lean_dec_ref(v_inst_321_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_329_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
}
else
{
lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_341_ = lean_unsigned_to_nat(1u);
v___x_342_ = lean_nat_dec_eq(v___x_335_, v___x_341_);
lean_dec(v___x_335_);
if (v___x_342_ == 0)
{
lean_del_object(v___x_331_);
lean_dec_ref(v_inst_321_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_329_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
}
else
{
lean_object* v___x_345_; lean_object* v___y_346_; uint8_t v___y_347_; 
v___x_345_ = l_Lean_Expr_appArg_x21(v_a_329_);
lean_dec(v_a_329_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v_inst_321_, v___x_345_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
v___y_346_ = _res.v0;
v___y_347_ = _res.v1;
}
if (v___y_347_ == 0)
{
lean_object* v___x_349_; 
if (v_isShared_332_ == 0)
{
lean_ctor_set_tag(v___x_331_, 1);
lean_ctor_set(v___x_331_, 0, v___y_346_);
v___x_349_ = v___x_331_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v___y_346_);
v___x_349_ = v_reuseFailAlloc_351_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
uint8_t v_tag_350_; 
v_tag_350_ = 0;
struct lean_results_1 _res = {v___x_349_, v_tag_350_};
return _res;
}
}
else
{
uint8_t v_tag_352_; 
lean_del_object(v___x_331_);
v_tag_352_ = 1;
struct lean_results_1 _res = {v___y_346_, v_tag_352_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_333_);
lean_del_object(v___x_331_);
lean_dec_ref(v_inst_321_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_329_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
}
}
}
else
{
lean_object* v_a_362_; uint8_t v_tag_363_; 
lean_dec_ref(v_inst_321_);
v_a_362_ = lean_ctor_get(v___x_328_, 0);
lean_inc(v_a_362_);
lean_dec_ref_known(v___x_328_, 1);
v_tag_363_ = 1;
struct lean_results_1 _res = {v_a_362_, v_tag_363_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalOption___redArg___lam__0___boxed(lean_object* v_inst_364_, lean_object* v_e_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
lean_object* v_res_371_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalOption___redArg___lam__0(v_inst_364_, v_e_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_);
v_res_371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_371_, 0, _res.v0);
}
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalOption___redArg(lean_object* v_inst_372_){
_start:
{
lean_object* v___f_373_; 
v___f_373_ = lean_alloc_closure((void*)(l_Lean_Meta_instReduceEvalOption___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_373_, 0, v_inst_372_);
return v___f_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalOption(lean_object* v_00_u03b1_374_, lean_object* v_inst_375_){
_start:
{
lean_object* v___f_376_; 
v___f_376_ = lean_alloc_closure((void*)(l_Lean_Meta_instReduceEvalOption___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_376_, 0, v_inst_375_);
return v___f_376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalString___private__1(lean_object* v_e_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v___x_383_; 
lean_inc_ref(v_e_377_);
v___x_383_ = lean_whnf(v_e_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
if (lean_ptr_tag(v___x_383_) == 0)
{
lean_object* v_a_384_; 
v_a_384_ = lean_ctor_get(v___x_383_, 0);
lean_inc(v_a_384_);
lean_dec_ref_known(v___x_383_, 1);
if (lean_obj_tag(v_a_384_) == 9)
{
lean_object* v_a_385_; 
v_a_385_ = lean_ctor_get(v_a_384_, 0);
lean_inc_ref(v_a_385_);
lean_dec_ref_known(v_a_384_, 1);
if (lean_ptr_tag(v_a_385_) == 1)
{
lean_object* v_val_386_; uint8_t v_tag_387_; 
lean_dec_ref(v_e_377_);
v_val_386_ = lean_ctor_get(v_a_385_, 0);
lean_inc_ref(v_val_386_);
lean_dec_ref_known(v_a_385_, 1);
v_tag_387_ = 0;
struct lean_results_1 _res = {v_val_386_, v_tag_387_};
return _res;
}
else
{
lean_dec_ref(v_a_385_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
}
}
else
{
lean_dec(v_a_384_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
}
}
else
{
lean_object* v_a_392_; uint8_t v_tag_393_; 
lean_dec_ref(v_e_377_);
v_a_392_ = lean_ctor_get(v___x_383_, 0);
lean_inc(v_a_392_);
lean_dec_ref_known(v___x_383_, 1);
v_tag_393_ = 1;
struct lean_results_1 _res = {v_a_392_, v_tag_393_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalString___private__1___boxed(lean_object* v_e_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_){
_start:
{
lean_object* v_res_400_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalString___private__1(v_e_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_);
v_res_400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_400_, 0, _res.v0);
}
lean_dec(v_a_398_);
lean_dec_ref(v_a_397_);
lean_dec(v_a_396_);
lean_dec_ref(v_a_395_);
return v_res_400_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalString___lam__0(lean_object* v_e_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
lean_object* v___x_407_; 
lean_inc_ref(v_e_401_);
v___x_407_ = lean_whnf(v_e_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
if (lean_ptr_tag(v___x_407_) == 0)
{
lean_object* v_a_408_; 
v_a_408_ = lean_ctor_get(v___x_407_, 0);
lean_inc(v_a_408_);
lean_dec_ref_known(v___x_407_, 1);
if (lean_obj_tag(v_a_408_) == 9)
{
lean_object* v_a_409_; 
v_a_409_ = lean_ctor_get(v_a_408_, 0);
lean_inc_ref(v_a_409_);
lean_dec_ref_known(v_a_408_, 1);
if (lean_ptr_tag(v_a_409_) == 1)
{
lean_object* v_val_410_; uint8_t v_tag_411_; 
lean_dec_ref(v_e_401_);
v_val_410_ = lean_ctor_get(v_a_409_, 0);
lean_inc_ref(v_val_410_);
lean_dec_ref_known(v_a_409_, 1);
v_tag_411_ = 0;
struct lean_results_1 _res = {v_val_410_, v_tag_411_};
return _res;
}
else
{
lean_dec_ref(v_a_409_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
}
}
else
{
lean_dec(v_a_408_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
}
}
else
{
lean_object* v_a_416_; uint8_t v_tag_417_; 
lean_dec_ref(v_e_401_);
v_a_416_ = lean_ctor_get(v___x_407_, 0);
lean_inc(v_a_416_);
lean_dec_ref_known(v___x_407_, 1);
v_tag_417_ = 1;
struct lean_results_1 _res = {v_a_416_, v_tag_417_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalString___lam__0___boxed(lean_object* v_e_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_){
_start:
{
lean_object* v_res_424_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalString___lam__0(v_e_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
v_res_424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_424_, 0, _res.v0);
}
lean_dec(v___y_422_);
lean_dec_ref(v___y_421_);
lean_dec(v___y_420_);
lean_dec_ref(v___y_419_);
return v_res_424_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__0(lean_object* v_e_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_){
_start:
{
lean_object* v___y_434_; lean_object* v___x_437_; uint8_t v_transparency_438_; uint8_t v___x_439_; uint8_t v___x_440_; 
v___x_437_ = l_Lean_Meta_Context_config(v_a_428_);
v_transparency_438_ = lean_ctor_get_uint8(v___x_437_, 9);
lean_dec_ref(v___x_437_);
v___x_439_ = 1;
v___x_440_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_438_, v___x_439_);
if (v___x_440_ == 0)
{
lean_object* v___x_441_; 
v___x_441_ = lean_whnf(v_e_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_);
if (lean_ptr_tag(v___x_441_) == 0)
{
lean_object* v_a_442_; lean_object* v___y_443_; uint8_t v___y_444_; 
v_a_442_ = lean_ctor_get(v___x_441_, 0);
lean_inc_n(v_a_442_, 2);
lean_dec_ref_known(v___x_441_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_a_442_, v_a_428_, v_a_429_, v_a_430_, v_a_431_);
v___y_443_ = _res.v0;
v___y_444_ = _res.v1;
}
if (v___y_444_ == 0)
{
if (lean_obj_tag(v___y_443_) == 1)
{
lean_object* v_val_445_; uint8_t v_tag_446_; 
lean_dec(v_a_442_);
v_val_445_ = lean_ctor_get(v___y_443_, 0);
lean_inc(v_val_445_);
lean_dec_ref_known(v___y_443_, 1);
v_tag_446_ = 0;
struct lean_results_1 _res = {v_val_445_, v_tag_446_};
return _res;
}
else
{
lean_object* v___x_447_; 
lean_dec(v___y_443_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_442_, v_a_428_, v_a_429_, v_a_430_, v_a_431_);
v___x_447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_447_, 0, _res.v0);
}
v___y_434_ = v___x_447_;
goto v___jp_433_;
}
}
else
{
uint8_t v_tag_448_; 
lean_dec(v_a_442_);
v_tag_448_ = 1;
struct lean_results_1 _res = {v___y_443_, v_tag_448_};
return _res;
}
}
else
{
lean_object* v_a_449_; uint8_t v_tag_450_; 
v_a_449_ = lean_ctor_get(v___x_441_, 0);
lean_inc(v_a_449_);
lean_dec_ref_known(v___x_441_, 1);
v_tag_450_ = 1;
struct lean_results_1 _res = {v_a_449_, v_tag_450_};
return _res;
}
}
else
{
lean_object* v_keyedConfig_451_; uint8_t v_trackZetaDelta_452_; lean_object* v_zetaDeltaSet_453_; lean_object* v_lctx_454_; lean_object* v_localInstances_455_; lean_object* v_defEqCtx_x3f_456_; lean_object* v_synthPendingDepth_457_; lean_object* v_customCanUnfoldPredicate_x3f_458_; uint8_t v_univApprox_459_; uint8_t v_inTypeClassResolution_460_; uint8_t v_cacheInferType_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; 
v_keyedConfig_451_ = lean_ctor_get(v_a_428_, 0);
v_trackZetaDelta_452_ = lean_ctor_get_uint8(v_a_428_, sizeof(void*)*7);
v_zetaDeltaSet_453_ = lean_ctor_get(v_a_428_, 1);
v_lctx_454_ = lean_ctor_get(v_a_428_, 2);
v_localInstances_455_ = lean_ctor_get(v_a_428_, 3);
v_defEqCtx_x3f_456_ = lean_ctor_get(v_a_428_, 4);
v_synthPendingDepth_457_ = lean_ctor_get(v_a_428_, 5);
v_customCanUnfoldPredicate_x3f_458_ = lean_ctor_get(v_a_428_, 6);
v_univApprox_459_ = lean_ctor_get_uint8(v_a_428_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_460_ = lean_ctor_get_uint8(v_a_428_, sizeof(void*)*7 + 2);
v_cacheInferType_461_ = lean_ctor_get_uint8(v_a_428_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_451_);
v___x_462_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_439_, v_keyedConfig_451_);
lean_inc(v_customCanUnfoldPredicate_x3f_458_);
lean_inc(v_synthPendingDepth_457_);
lean_inc(v_defEqCtx_x3f_456_);
lean_inc_ref(v_localInstances_455_);
lean_inc_ref(v_lctx_454_);
lean_inc(v_zetaDeltaSet_453_);
v___x_463_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_463_, 0, v___x_462_);
lean_ctor_set(v___x_463_, 1, v_zetaDeltaSet_453_);
lean_ctor_set(v___x_463_, 2, v_lctx_454_);
lean_ctor_set(v___x_463_, 3, v_localInstances_455_);
lean_ctor_set(v___x_463_, 4, v_defEqCtx_x3f_456_);
lean_ctor_set(v___x_463_, 5, v_synthPendingDepth_457_);
lean_ctor_set(v___x_463_, 6, v_customCanUnfoldPredicate_x3f_458_);
lean_ctor_set_uint8(v___x_463_, sizeof(void*)*7, v_trackZetaDelta_452_);
lean_ctor_set_uint8(v___x_463_, sizeof(void*)*7 + 1, v_univApprox_459_);
lean_ctor_set_uint8(v___x_463_, sizeof(void*)*7 + 2, v_inTypeClassResolution_460_);
lean_ctor_set_uint8(v___x_463_, sizeof(void*)*7 + 3, v_cacheInferType_461_);
v___x_464_ = lean_whnf(v_e_427_, v___x_463_, v_a_429_, v_a_430_, v_a_431_);
if (lean_ptr_tag(v___x_464_) == 0)
{
lean_object* v_a_465_; lean_object* v___y_466_; uint8_t v___y_467_; 
v_a_465_ = lean_ctor_get(v___x_464_, 0);
lean_inc_n(v_a_465_, 2);
lean_dec_ref_known(v___x_464_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_a_465_, v___x_463_, v_a_429_, v_a_430_, v_a_431_);
v___y_466_ = _res.v0;
v___y_467_ = _res.v1;
}
if (v___y_467_ == 0)
{
if (lean_obj_tag(v___y_466_) == 1)
{
lean_object* v_val_468_; uint8_t v_tag_469_; 
lean_dec(v_a_465_);
lean_dec_ref_known(v___x_463_, 7);
v_val_468_ = lean_ctor_get(v___y_466_, 0);
lean_inc(v_val_468_);
lean_dec_ref_known(v___y_466_, 1);
v_tag_469_ = 0;
struct lean_results_1 _res = {v_val_468_, v_tag_469_};
return _res;
}
else
{
lean_object* v___x_470_; 
lean_dec(v___y_466_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_465_, v___x_463_, v_a_429_, v_a_430_, v_a_431_);
v___x_470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_470_, 0, _res.v0);
}
lean_dec_ref_known(v___x_463_, 7);
v___y_434_ = v___x_470_;
goto v___jp_433_;
}
}
else
{
uint8_t v_tag_471_; 
lean_dec(v_a_465_);
lean_dec_ref_known(v___x_463_, 7);
v_tag_471_ = 1;
struct lean_results_1 _res = {v___y_466_, v_tag_471_};
return _res;
}
}
else
{
lean_object* v_a_472_; uint8_t v_tag_473_; 
lean_dec_ref_known(v___x_463_, 7);
v_a_472_ = lean_ctor_get(v___x_464_, 0);
lean_inc(v_a_472_);
lean_dec_ref_known(v___x_464_, 1);
v_tag_473_ = 1;
struct lean_results_1 _res = {v_a_472_, v_tag_473_};
return _res;
}
}
v___jp_433_:
{
lean_object* v_a_435_; uint8_t v_tag_436_; 
v_a_435_ = lean_ctor_get(v___y_434_, 0);
lean_inc(v_a_435_);
lean_dec_ref(v___y_434_);
v_tag_436_ = 1;
struct lean_results_1 _res = {v_a_435_, v_tag_436_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__0___boxed(lean_object* v_e_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
lean_object* v_res_480_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__0(v_e_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_);
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
lean_dec(v_a_478_);
lean_dec_ref(v_a_477_);
lean_dec(v_a_476_);
lean_dec_ref(v_a_475_);
return v_res_480_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__1(lean_object* v_e_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_){
_start:
{
lean_object* v___y_488_; lean_object* v___x_491_; uint8_t v_transparency_492_; uint8_t v___x_493_; uint8_t v___x_494_; 
v___x_491_ = l_Lean_Meta_Context_config(v_a_482_);
v_transparency_492_ = lean_ctor_get_uint8(v___x_491_, 9);
lean_dec_ref(v___x_491_);
v___x_493_ = 1;
v___x_494_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_492_, v___x_493_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; 
lean_inc_ref(v_e_481_);
v___x_495_ = lean_whnf(v_e_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_);
if (lean_ptr_tag(v___x_495_) == 0)
{
lean_object* v_a_496_; 
v_a_496_ = lean_ctor_get(v___x_495_, 0);
lean_inc(v_a_496_);
lean_dec_ref_known(v___x_495_, 1);
if (lean_obj_tag(v_a_496_) == 9)
{
lean_object* v_a_497_; 
v_a_497_ = lean_ctor_get(v_a_496_, 0);
lean_inc_ref(v_a_497_);
lean_dec_ref_known(v_a_496_, 1);
if (lean_ptr_tag(v_a_497_) == 1)
{
lean_object* v_val_498_; uint8_t v_tag_499_; 
lean_dec_ref(v_e_481_);
v_val_498_ = lean_ctor_get(v_a_497_, 0);
lean_inc_ref(v_val_498_);
lean_dec_ref_known(v_a_497_, 1);
v_tag_499_ = 0;
struct lean_results_1 _res = {v_val_498_, v_tag_499_};
return _res;
}
else
{
lean_object* v___x_500_; 
lean_dec_ref(v_a_497_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_);
v___x_500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_500_, 0, _res.v0);
}
v___y_488_ = v___x_500_;
goto v___jp_487_;
}
}
else
{
lean_object* v___x_501_; 
lean_dec(v_a_496_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_);
v___x_501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_501_, 0, _res.v0);
}
v___y_488_ = v___x_501_;
goto v___jp_487_;
}
}
else
{
lean_object* v_a_502_; uint8_t v_tag_503_; 
lean_dec_ref(v_e_481_);
v_a_502_ = lean_ctor_get(v___x_495_, 0);
lean_inc(v_a_502_);
lean_dec_ref_known(v___x_495_, 1);
v_tag_503_ = 1;
struct lean_results_1 _res = {v_a_502_, v_tag_503_};
return _res;
}
}
else
{
lean_object* v_keyedConfig_504_; uint8_t v_trackZetaDelta_505_; lean_object* v_zetaDeltaSet_506_; lean_object* v_lctx_507_; lean_object* v_localInstances_508_; lean_object* v_defEqCtx_x3f_509_; lean_object* v_synthPendingDepth_510_; lean_object* v_customCanUnfoldPredicate_x3f_511_; uint8_t v_univApprox_512_; uint8_t v_inTypeClassResolution_513_; uint8_t v_cacheInferType_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v_keyedConfig_504_ = lean_ctor_get(v_a_482_, 0);
v_trackZetaDelta_505_ = lean_ctor_get_uint8(v_a_482_, sizeof(void*)*7);
v_zetaDeltaSet_506_ = lean_ctor_get(v_a_482_, 1);
v_lctx_507_ = lean_ctor_get(v_a_482_, 2);
v_localInstances_508_ = lean_ctor_get(v_a_482_, 3);
v_defEqCtx_x3f_509_ = lean_ctor_get(v_a_482_, 4);
v_synthPendingDepth_510_ = lean_ctor_get(v_a_482_, 5);
v_customCanUnfoldPredicate_x3f_511_ = lean_ctor_get(v_a_482_, 6);
v_univApprox_512_ = lean_ctor_get_uint8(v_a_482_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_513_ = lean_ctor_get_uint8(v_a_482_, sizeof(void*)*7 + 2);
v_cacheInferType_514_ = lean_ctor_get_uint8(v_a_482_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_504_);
v___x_515_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_493_, v_keyedConfig_504_);
lean_inc(v_customCanUnfoldPredicate_x3f_511_);
lean_inc(v_synthPendingDepth_510_);
lean_inc(v_defEqCtx_x3f_509_);
lean_inc_ref(v_localInstances_508_);
lean_inc_ref(v_lctx_507_);
lean_inc(v_zetaDeltaSet_506_);
v___x_516_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_516_, 0, v___x_515_);
lean_ctor_set(v___x_516_, 1, v_zetaDeltaSet_506_);
lean_ctor_set(v___x_516_, 2, v_lctx_507_);
lean_ctor_set(v___x_516_, 3, v_localInstances_508_);
lean_ctor_set(v___x_516_, 4, v_defEqCtx_x3f_509_);
lean_ctor_set(v___x_516_, 5, v_synthPendingDepth_510_);
lean_ctor_set(v___x_516_, 6, v_customCanUnfoldPredicate_x3f_511_);
lean_ctor_set_uint8(v___x_516_, sizeof(void*)*7, v_trackZetaDelta_505_);
lean_ctor_set_uint8(v___x_516_, sizeof(void*)*7 + 1, v_univApprox_512_);
lean_ctor_set_uint8(v___x_516_, sizeof(void*)*7 + 2, v_inTypeClassResolution_513_);
lean_ctor_set_uint8(v___x_516_, sizeof(void*)*7 + 3, v_cacheInferType_514_);
lean_inc_ref(v_e_481_);
v___x_517_ = lean_whnf(v_e_481_, v___x_516_, v_a_483_, v_a_484_, v_a_485_);
if (lean_ptr_tag(v___x_517_) == 0)
{
lean_object* v_a_518_; 
v_a_518_ = lean_ctor_get(v___x_517_, 0);
lean_inc(v_a_518_);
lean_dec_ref_known(v___x_517_, 1);
if (lean_obj_tag(v_a_518_) == 9)
{
lean_object* v_a_519_; 
v_a_519_ = lean_ctor_get(v_a_518_, 0);
lean_inc_ref(v_a_519_);
lean_dec_ref_known(v_a_518_, 1);
if (lean_ptr_tag(v_a_519_) == 1)
{
lean_object* v_val_520_; uint8_t v_tag_521_; 
lean_dec_ref_known(v___x_516_, 7);
lean_dec_ref(v_e_481_);
v_val_520_ = lean_ctor_get(v_a_519_, 0);
lean_inc_ref(v_val_520_);
lean_dec_ref_known(v_a_519_, 1);
v_tag_521_ = 0;
struct lean_results_1 _res = {v_val_520_, v_tag_521_};
return _res;
}
else
{
lean_object* v___x_522_; 
lean_dec_ref(v_a_519_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_481_, v___x_516_, v_a_483_, v_a_484_, v_a_485_);
v___x_522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_522_, 0, _res.v0);
}
lean_dec_ref_known(v___x_516_, 7);
v___y_488_ = v___x_522_;
goto v___jp_487_;
}
}
else
{
lean_object* v___x_523_; 
lean_dec(v_a_518_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_481_, v___x_516_, v_a_483_, v_a_484_, v_a_485_);
v___x_523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_523_, 0, _res.v0);
}
lean_dec_ref_known(v___x_516_, 7);
v___y_488_ = v___x_523_;
goto v___jp_487_;
}
}
else
{
lean_object* v_a_524_; uint8_t v_tag_525_; 
lean_dec_ref_known(v___x_516_, 7);
lean_dec_ref(v_e_481_);
v_a_524_ = lean_ctor_get(v___x_517_, 0);
lean_inc(v_a_524_);
lean_dec_ref_known(v___x_517_, 1);
v_tag_525_ = 1;
struct lean_results_1 _res = {v_a_524_, v_tag_525_};
return _res;
}
}
v___jp_487_:
{
lean_object* v_a_489_; uint8_t v_tag_490_; 
v_a_489_ = lean_ctor_get(v___y_488_, 0);
lean_inc(v_a_489_);
lean_dec_ref(v___y_488_);
v_tag_490_ = 1;
struct lean_results_1 _res = {v_a_489_, v_tag_490_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__1___boxed(lean_object* v_e_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_){
_start:
{
lean_object* v_res_532_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__1(v_e_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_);
v_res_532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_532_, 0, _res.v0);
}
lean_dec(v_a_530_);
lean_dec_ref(v_a_529_);
lean_dec(v_a_528_);
lean_dec_ref(v_a_527_);
return v_res_532_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___lam__0(lean_object* v___x_533_, lean_object* v_00___534_){
_start:
{
lean_object* v___x_535_; uint8_t v___x_536_; 
v___x_535_ = lean_unsigned_to_nat(2u);
v___x_536_ = lean_nat_dec_eq(v___x_533_, v___x_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___lam__0___boxed(lean_object* v___x_537_, lean_object* v_00___538_){
_start:
{
uint8_t v_res_539_; lean_object* v_r_540_; 
v_res_539_ = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___lam__0(v___x_537_, v_00___538_);
lean_dec(v___x_537_);
v_r_540_ = lean_box(v_res_539_);
return v_r_540_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName(lean_object* v_e_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_){
_start:
{
lean_object* v___x_564_; 
v___x_564_ = lean_whnf(v_e_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_);
if (lean_ptr_tag(v___x_564_) == 0)
{
lean_object* v_a_565_; lean_object* v___x_566_; 
v_a_565_ = lean_ctor_get(v___x_564_, 0);
lean_inc(v_a_565_);
lean_dec_ref_known(v___x_564_, 1);
v___x_566_ = l_Lean_Expr_getAppFn(v_a_565_);
if (lean_ptr_tag(v___x_566_) == 4)
{
lean_object* v_declName_567_; lean_object* v___x_568_; lean_object* v___x_607_; uint8_t v___x_608_; 
v_declName_567_ = lean_ctor_get(v___x_566_, 0);
lean_inc(v_declName_567_);
lean_dec_ref_known(v___x_566_, 2);
v___x_568_ = l_Lean_Expr_getAppNumArgs(v_a_565_);
v___x_607_ = ((lean_object*)(l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__7));
v___x_608_ = lean_name_eq(v_declName_567_, v___x_607_);
if (v___x_608_ == 0)
{
goto v___jp_590_;
}
else
{
lean_object* v___x_609_; uint8_t v___x_610_; 
v___x_609_ = lean_unsigned_to_nat(0u);
v___x_610_ = lean_nat_dec_eq(v___x_568_, v___x_609_);
if (v___x_610_ == 0)
{
goto v___jp_590_;
}
else
{
lean_object* v___x_611_; uint8_t v_tag_612_; 
lean_dec(v___x_568_);
lean_dec(v_declName_567_);
lean_dec(v_a_565_);
v___x_611_ = lean_box(0);
v_tag_612_ = 0;
struct lean_results_1 _res = {v___x_611_, v_tag_612_};
return _res;
}
}
v___jp_569_:
{
lean_object* v___x_570_; uint8_t v___x_571_; 
v___x_570_ = ((lean_object*)(l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__3));
v___x_571_ = lean_name_eq(v_declName_567_, v___x_570_);
lean_dec(v_declName_567_);
if (v___x_571_ == 0)
{
lean_dec(v___x_568_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_565_, v_a_559_, v_a_560_, v_a_561_, v_a_562_);
}
else
{
lean_object* v___x_574_; uint8_t v___x_575_; 
v___x_574_ = lean_box(0);
v___x_575_ = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___lam__0(v___x_568_, v___x_574_);
if (v___x_575_ == 0)
{
lean_dec(v___x_568_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_565_, v_a_559_, v_a_560_, v_a_561_, v_a_562_);
}
else
{
lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___y_581_; uint8_t v___y_582_; 
v___x_578_ = lean_unsigned_to_nat(1u);
v___x_579_ = lean_nat_sub(v___x_568_, v___x_578_);
lean_dec(v___x_568_);
lean_inc(v___x_579_);
v___x_580_ = l_Lean_Expr_getRevArg_x21(v_a_565_, v___x_579_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName(v___x_580_, v_a_559_, v_a_560_, v_a_561_, v_a_562_);
v___y_581_ = _res.v0;
v___y_582_ = _res.v1;
}
if (v___y_582_ == 0)
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___y_585_; uint8_t v___y_586_; 
v___x_583_ = lean_nat_sub(v___x_579_, v___x_578_);
lean_dec(v___x_579_);
v___x_584_ = l_Lean_Expr_getRevArg_x21(v_a_565_, v___x_583_);
lean_dec(v_a_565_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__0(v___x_584_, v_a_559_, v_a_560_, v_a_561_, v_a_562_);
v___y_585_ = _res.v0;
v___y_586_ = _res.v1;
}
if (v___y_586_ == 0)
{
lean_object* v___x_587_; uint8_t v_tag_588_; 
v___x_587_ = l_Lean_Name_num___override(v___y_581_, v___y_585_);
v_tag_588_ = 0;
struct lean_results_1 _res = {v___x_587_, v_tag_588_};
return _res;
}
else
{
uint8_t v_tag_589_; 
lean_dec(v___y_581_);
v_tag_589_ = 1;
struct lean_results_1 _res = {v___y_585_, v_tag_589_};
return _res;
}
}
else
{
lean_dec(v___x_579_);
lean_dec(v_a_565_);
struct lean_results_1 _res = {v___y_581_, v___y_582_};
return _res;
}
}
}
}
v___jp_590_:
{
lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_591_ = ((lean_object*)(l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__5));
v___x_592_ = lean_name_eq(v_declName_567_, v___x_591_);
if (v___x_592_ == 0)
{
goto v___jp_569_;
}
else
{
lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_593_ = lean_box(0);
v___x_594_ = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___lam__0(v___x_568_, v___x_593_);
if (v___x_594_ == 0)
{
goto v___jp_569_;
}
else
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___y_598_; uint8_t v___y_599_; 
lean_dec(v_declName_567_);
v___x_595_ = lean_unsigned_to_nat(1u);
v___x_596_ = lean_nat_sub(v___x_568_, v___x_595_);
lean_dec(v___x_568_);
lean_inc(v___x_596_);
v___x_597_ = l_Lean_Expr_getRevArg_x21(v_a_565_, v___x_596_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName(v___x_597_, v_a_559_, v_a_560_, v_a_561_, v_a_562_);
v___y_598_ = _res.v0;
v___y_599_ = _res.v1;
}
if (v___y_599_ == 0)
{
lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___y_602_; uint8_t v___y_603_; 
v___x_600_ = lean_nat_sub(v___x_596_, v___x_595_);
lean_dec(v___x_596_);
v___x_601_ = l_Lean_Expr_getRevArg_x21(v_a_565_, v___x_600_);
lean_dec(v_a_565_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___at___00__private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName_spec__1(v___x_601_, v_a_559_, v_a_560_, v_a_561_, v_a_562_);
v___y_602_ = _res.v0;
v___y_603_ = _res.v1;
}
if (v___y_603_ == 0)
{
lean_object* v___x_604_; uint8_t v_tag_605_; 
v___x_604_ = l_Lean_Name_str___override(v___y_598_, v___y_602_);
v_tag_605_ = 0;
struct lean_results_1 _res = {v___x_604_, v_tag_605_};
return _res;
}
else
{
uint8_t v_tag_606_; 
lean_dec(v___y_598_);
v_tag_606_ = 1;
struct lean_results_1 _res = {v___y_602_, v_tag_606_};
return _res;
}
}
else
{
lean_dec(v___x_596_);
lean_dec(v_a_565_);
struct lean_results_1 _res = {v___y_598_, v___y_599_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_566_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_565_, v_a_559_, v_a_560_, v_a_561_, v_a_562_);
}
}
else
{
lean_object* v_a_615_; uint8_t v_tag_616_; 
v_a_615_ = lean_ctor_get(v___x_564_, 0);
lean_inc(v_a_615_);
lean_dec_ref_known(v___x_564_, 1);
v_tag_616_ = 1;
struct lean_results_1 _res = {v_a_615_, v_tag_616_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___boxed(lean_object* v_e_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_){
_start:
{
lean_object* v_res_623_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName(v_e_617_, v_a_618_, v_a_619_, v_a_620_, v_a_621_);
v_res_623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_623_, 0, _res.v0);
}
lean_dec(v_a_621_);
lean_dec_ref(v_a_620_);
lean_dec(v_a_619_);
lean_dec_ref(v_a_618_);
return v_res_623_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalName___private__1(lean_object* v_e_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_){
_start:
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName(v_e_624_, v_a_625_, v_a_626_, v_a_627_, v_a_628_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalName___private__1___boxed(lean_object* v_e_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_){
_start:
{
lean_object* v_res_638_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalName___private__1(v_e_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_);
v_res_638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_638_, 0, _res.v0);
}
lean_dec(v_a_636_);
lean_dec_ref(v_a_635_);
lean_dec(v_a_634_);
lean_dec_ref(v_a_633_);
return v_res_638_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg(lean_object* v_inst_644_, lean_object* v_e_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
lean_object* v___x_651_; 
v___x_651_ = lean_whnf(v_e_645_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
if (lean_ptr_tag(v___x_651_) == 0)
{
lean_object* v_a_652_; lean_object* v___x_653_; 
v_a_652_ = lean_ctor_get(v___x_651_, 0);
lean_inc(v_a_652_);
lean_dec_ref_known(v___x_651_, 1);
v___x_653_ = l_Lean_Expr_getAppFn(v_a_652_);
if (lean_ptr_tag(v___x_653_) == 4)
{
lean_object* v_declName_654_; 
v_declName_654_ = lean_ctor_get(v___x_653_, 0);
lean_inc(v_declName_654_);
lean_dec_ref_known(v___x_653_, 2);
if (lean_obj_tag(v_declName_654_) == 1)
{
lean_object* v_pre_655_; 
v_pre_655_ = lean_ctor_get(v_declName_654_, 0);
lean_inc(v_pre_655_);
if (lean_obj_tag(v_pre_655_) == 1)
{
lean_object* v_pre_656_; 
v_pre_656_ = lean_ctor_get(v_pre_655_, 0);
if (lean_obj_tag(v_pre_656_) == 0)
{
lean_object* v_str_657_; lean_object* v_str_658_; lean_object* v___x_659_; uint8_t v___x_660_; 
v_str_657_ = lean_ctor_get(v_declName_654_, 1);
lean_inc_ref(v_str_657_);
lean_dec_ref_known(v_declName_654_, 2);
v_str_658_ = lean_ctor_get(v_pre_655_, 1);
lean_inc_ref(v_str_658_);
lean_dec_ref_known(v_pre_655_, 2);
v___x_659_ = ((lean_object*)(l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__0));
v___x_660_ = lean_string_dec_eq(v_str_658_, v___x_659_);
lean_dec_ref(v_str_658_);
if (v___x_660_ == 0)
{
lean_dec_ref(v_str_657_);
lean_dec_ref(v_inst_644_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_652_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
}
else
{
lean_object* v___x_663_; lean_object* v___x_664_; uint8_t v___x_665_; 
v___x_663_ = l_Lean_Expr_getAppNumArgs(v_a_652_);
v___x_664_ = ((lean_object*)(l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__1));
v___x_665_ = lean_string_dec_eq(v_str_657_, v___x_664_);
if (v___x_665_ == 0)
{
lean_object* v___x_666_; uint8_t v___x_667_; 
v___x_666_ = ((lean_object*)(l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___closed__2));
v___x_667_ = lean_string_dec_eq(v_str_657_, v___x_666_);
lean_dec_ref(v_str_657_);
if (v___x_667_ == 0)
{
lean_dec(v___x_663_);
lean_dec_ref(v_inst_644_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_652_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
}
else
{
lean_object* v___x_670_; uint8_t v___x_671_; 
v___x_670_ = lean_unsigned_to_nat(3u);
v___x_671_ = lean_nat_dec_eq(v___x_663_, v___x_670_);
if (v___x_671_ == 0)
{
lean_dec(v___x_663_);
lean_dec_ref(v_inst_644_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_652_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
}
else
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___y_678_; uint8_t v___y_679_; 
v___x_674_ = lean_unsigned_to_nat(1u);
v___x_675_ = lean_nat_sub(v___x_663_, v___x_674_);
v___x_676_ = lean_nat_sub(v___x_675_, v___x_674_);
lean_dec(v___x_675_);
v___x_677_ = l_Lean_Expr_getRevArg_x21(v_a_652_, v___x_676_);
lean_inc_ref(v_inst_644_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v_inst_644_, v___x_677_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
v___y_678_ = _res.v0;
v___y_679_ = _res.v1;
}
if (v___y_679_ == 0)
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___y_684_; uint8_t v___y_685_; 
v___x_680_ = lean_unsigned_to_nat(2u);
v___x_681_ = lean_nat_sub(v___x_663_, v___x_680_);
lean_dec(v___x_663_);
v___x_682_ = lean_nat_sub(v___x_681_, v___x_674_);
lean_dec(v___x_681_);
v___x_683_ = l_Lean_Expr_getRevArg_x21(v_a_652_, v___x_682_);
lean_dec(v_a_652_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg(v_inst_644_, v___x_683_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
v___y_684_ = _res.v0;
v___y_685_ = _res.v1;
}
if (v___y_685_ == 0)
{
lean_object* v___x_686_; uint8_t v_tag_687_; 
v___x_686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_686_, 0, v___y_678_);
lean_ctor_set(v___x_686_, 1, v___y_684_);
v_tag_687_ = 0;
struct lean_results_1 _res = {v___x_686_, v_tag_687_};
return _res;
}
else
{
lean_dec(v___y_678_);
struct lean_results_1 _res = {v___y_684_, v___y_685_};
return _res;
}
}
else
{
uint8_t v_tag_688_; 
lean_dec(v___x_663_);
lean_dec(v_a_652_);
lean_dec_ref(v_inst_644_);
v_tag_688_ = 1;
struct lean_results_1 _res = {v___y_678_, v_tag_688_};
return _res;
}
}
}
}
else
{
lean_object* v___x_689_; uint8_t v___x_690_; 
lean_dec_ref(v_str_657_);
lean_dec_ref(v_inst_644_);
v___x_689_ = lean_unsigned_to_nat(1u);
v___x_690_ = lean_nat_dec_eq(v___x_663_, v___x_689_);
lean_dec(v___x_663_);
if (v___x_690_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_652_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
}
else
{
lean_object* v___x_693_; uint8_t v_tag_694_; 
lean_dec(v_a_652_);
v___x_693_ = lean_box(0);
v_tag_694_ = 0;
struct lean_results_1 _res = {v___x_693_, v_tag_694_};
return _res;
}
}
}
}
else
{
lean_dec_ref_known(v_pre_655_, 2);
lean_dec_ref_known(v_declName_654_, 2);
lean_dec_ref(v_inst_644_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_652_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
}
}
else
{
lean_dec_ref_known(v_declName_654_, 2);
lean_dec(v_pre_655_);
lean_dec_ref(v_inst_644_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_652_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
}
}
else
{
lean_dec(v_declName_654_);
lean_dec_ref(v_inst_644_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_652_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
}
}
else
{
lean_dec_ref(v___x_653_);
lean_dec_ref(v_inst_644_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_652_, v_a_646_, v_a_647_, v_a_648_, v_a_649_);
}
}
else
{
lean_object* v_a_703_; uint8_t v_tag_704_; 
lean_dec_ref(v_inst_644_);
v_a_703_ = lean_ctor_get(v___x_651_, 0);
lean_inc(v_a_703_);
lean_dec_ref_known(v___x_651_, 1);
v_tag_704_ = 1;
struct lean_results_1 _res = {v_a_703_, v_tag_704_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg___boxed(lean_object* v_inst_705_, lean_object* v_e_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_){
_start:
{
lean_object* v_res_712_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg(v_inst_705_, v_e_706_, v_a_707_, v_a_708_, v_a_709_, v_a_710_);
v_res_712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_712_, 0, _res.v0);
}
lean_dec(v_a_710_);
lean_dec_ref(v_a_709_);
lean_dec(v_a_708_);
lean_dec_ref(v_a_707_);
return v_res_712_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList(lean_object* v_00_u03b1_713_, lean_object* v_inst_714_, lean_object* v_e_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg(v_inst_714_, v_e_715_, v_a_716_, v_a_717_, v_a_718_, v_a_719_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___boxed(lean_object* v_00_u03b1_723_, lean_object* v_inst_724_, lean_object* v_e_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_){
_start:
{
lean_object* v_res_731_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList(v_00_u03b1_723_, v_inst_724_, v_e_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_);
v_res_731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_731_, 0, _res.v0);
}
lean_dec(v_a_729_);
lean_dec_ref(v_a_728_);
lean_dec(v_a_727_);
lean_dec_ref(v_a_726_);
return v_res_731_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalList___private__1___redArg(lean_object* v_inst_732_, lean_object* v_e_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_){
_start:
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg(v_inst_732_, v_e_733_, v_a_734_, v_a_735_, v_a_736_, v_a_737_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalList___private__1___redArg___boxed(lean_object* v_inst_741_, lean_object* v_e_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_){
_start:
{
lean_object* v_res_748_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalList___private__1___redArg(v_inst_741_, v_e_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_);
v_res_748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_748_, 0, _res.v0);
}
lean_dec(v_a_746_);
lean_dec_ref(v_a_745_);
lean_dec(v_a_744_);
lean_dec_ref(v_a_743_);
return v_res_748_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalList___private__1(lean_object* v_00_u03b1_749_, lean_object* v_inst_750_, lean_object* v_e_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_){
_start:
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalList___redArg(v_inst_750_, v_e_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalList___private__1___boxed(lean_object* v_00_u03b1_759_, lean_object* v_inst_760_, lean_object* v_e_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_){
_start:
{
lean_object* v_res_767_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalList___private__1(v_00_u03b1_759_, v_inst_760_, v_e_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_);
v_res_767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_767_, 0, _res.v0);
}
lean_dec(v_a_765_);
lean_dec_ref(v_a_764_);
lean_dec(v_a_763_);
lean_dec_ref(v_a_762_);
return v_res_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalList___redArg(lean_object* v_inst_768_){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = lean_alloc_closure((void*)(l_Lean_Meta_instReduceEvalList___private__1___boxed), 8, 2);
lean_closure_set(v___x_769_, 0, lean_box(0));
lean_closure_set(v___x_769_, 1, v_inst_768_);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalList(lean_object* v_00_u03b1_770_, lean_object* v_inst_771_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = lean_alloc_closure((void*)(l_Lean_Meta_instReduceEvalList___private__1___boxed), 8, 2);
lean_closure_set(v___x_772_, 0, lean_box(0));
lean_closure_set(v___x_772_, 1, v_inst_771_);
return v___x_772_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg(lean_object* v_n_778_, lean_object* v_e_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_){
_start:
{
lean_object* v___f_785_; lean_object* v___x_786_; 
v___f_785_ = ((lean_object*)(l_Lean_Meta_instReduceEvalNat___closed__0));
v___x_786_ = lean_whnf(v_e_779_, v_a_780_, v_a_781_, v_a_782_, v_a_783_);
if (lean_ptr_tag(v___x_786_) == 0)
{
lean_object* v_a_787_; lean_object* v___x_788_; lean_object* v___x_789_; uint8_t v___x_790_; 
v_a_787_ = lean_ctor_get(v___x_786_, 0);
lean_inc(v_a_787_);
lean_dec_ref_known(v___x_786_, 1);
v___x_788_ = ((lean_object*)(l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__2));
v___x_789_ = lean_unsigned_to_nat(3u);
v___x_790_ = l_Lean_Expr_isAppOfArity(v_a_787_, v___x_788_, v___x_789_);
if (v___x_790_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_787_, v_a_780_, v_a_781_, v_a_782_, v_a_783_);
}
else
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___y_798_; uint8_t v___y_799_; 
v___x_793_ = lean_unsigned_to_nat(1u);
v___x_794_ = l_Lean_Expr_getAppNumArgs(v_a_787_);
v___x_795_ = lean_nat_sub(v___x_794_, v___x_793_);
lean_dec(v___x_794_);
v___x_796_ = lean_nat_sub(v___x_795_, v___x_793_);
lean_dec(v___x_795_);
v___x_797_ = l_Lean_Expr_getRevArg_x21(v_a_787_, v___x_796_);
lean_dec(v_a_787_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v___f_785_, v___x_797_, v_a_780_, v_a_781_, v_a_782_, v_a_783_);
v___y_798_ = _res.v0;
v___y_799_ = _res.v1;
}
if (v___y_799_ == 0)
{
lean_object* v___x_800_; uint8_t v_tag_801_; 
v___x_800_ = lean_nat_mod(v___y_798_, v_n_778_);
lean_dec(v___y_798_);
v_tag_801_ = 0;
struct lean_results_1 _res = {v___x_800_, v_tag_801_};
return _res;
}
else
{
uint8_t v_tag_802_; 
v_tag_802_ = 1;
struct lean_results_1 _res = {v___y_798_, v_tag_802_};
return _res;
}
}
}
else
{
lean_object* v_a_803_; uint8_t v_tag_804_; 
v_a_803_ = lean_ctor_get(v___x_786_, 0);
lean_inc(v_a_803_);
lean_dec_ref_known(v___x_786_, 1);
v_tag_804_ = 1;
struct lean_results_1 _res = {v_a_803_, v_tag_804_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___boxed(lean_object* v_n_805_, lean_object* v_e_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_){
_start:
{
lean_object* v_res_812_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg(v_n_805_, v_e_806_, v_a_807_, v_a_808_, v_a_809_, v_a_810_);
v_res_812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_812_, 0, _res.v0);
}
lean_dec(v_a_810_);
lean_dec_ref(v_a_809_);
lean_dec(v_a_808_);
lean_dec_ref(v_a_807_);
lean_dec(v_n_805_);
return v_res_812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1(lean_object* v_n_813_, lean_object* v_inst_814_, lean_object* v_e_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_){
_start:
{
lean_object* v___f_821_; lean_object* v___x_822_; 
v___f_821_ = ((lean_object*)(l_Lean_Meta_instReduceEvalNat___closed__0));
v___x_822_ = lean_whnf(v_e_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_);
if (lean_ptr_tag(v___x_822_) == 0)
{
lean_object* v_a_823_; lean_object* v___x_824_; lean_object* v___x_825_; uint8_t v___x_826_; 
v_a_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc(v_a_823_);
lean_dec_ref_known(v___x_822_, 1);
v___x_824_ = ((lean_object*)(l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___redArg___closed__2));
v___x_825_ = lean_unsigned_to_nat(3u);
v___x_826_ = l_Lean_Expr_isAppOfArity(v_a_823_, v___x_824_, v___x_825_);
if (v___x_826_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_823_, v_a_816_, v_a_817_, v_a_818_, v_a_819_);
}
else
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___y_834_; uint8_t v___y_835_; 
v___x_829_ = lean_unsigned_to_nat(1u);
v___x_830_ = l_Lean_Expr_getAppNumArgs(v_a_823_);
v___x_831_ = lean_nat_sub(v___x_830_, v___x_829_);
lean_dec(v___x_830_);
v___x_832_ = lean_nat_sub(v___x_831_, v___x_829_);
lean_dec(v___x_831_);
v___x_833_ = l_Lean_Expr_getRevArg_x21(v_a_823_, v___x_832_);
lean_dec(v_a_823_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v___f_821_, v___x_833_, v_a_816_, v_a_817_, v_a_818_, v_a_819_);
v___y_834_ = _res.v0;
v___y_835_ = _res.v1;
}
if (v___y_835_ == 0)
{
lean_object* v___x_836_; uint8_t v_tag_837_; 
v___x_836_ = lean_nat_mod(v___y_834_, v_n_813_);
lean_dec(v___y_834_);
v_tag_837_ = 0;
struct lean_results_1 _res = {v___x_836_, v_tag_837_};
return _res;
}
else
{
uint8_t v_tag_838_; 
v_tag_838_ = 1;
struct lean_results_1 _res = {v___y_834_, v_tag_838_};
return _res;
}
}
}
else
{
lean_object* v_a_839_; uint8_t v_tag_840_; 
v_a_839_ = lean_ctor_get(v___x_822_, 0);
lean_inc(v_a_839_);
lean_dec_ref_known(v___x_822_, 1);
v_tag_840_ = 1;
struct lean_results_1 _res = {v_a_839_, v_tag_840_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___boxed(lean_object* v_n_841_, lean_object* v_inst_842_, lean_object* v_e_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_){
_start:
{
lean_object* v_res_849_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1(v_n_841_, v_inst_842_, v_e_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_);
v_res_849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_849_, 0, _res.v0);
}
lean_dec(v_a_847_);
lean_dec_ref(v_a_846_);
lean_dec(v_a_845_);
lean_dec_ref(v_a_844_);
lean_dec(v_n_841_);
return v_res_849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFinOfNeZeroNat___redArg(lean_object* v_n_850_){
_start:
{
lean_object* v___x_851_; 
v___x_851_ = lean_alloc_closure((void*)(l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___boxed), 8, 2);
lean_closure_set(v___x_851_, 0, v_n_850_);
lean_closure_set(v___x_851_, 1, lean_box(0));
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFinOfNeZeroNat(lean_object* v_n_852_, lean_object* v_inst_853_){
_start:
{
lean_object* v___x_854_; 
v___x_854_ = lean_alloc_closure((void*)(l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___boxed), 8, 2);
lean_closure_set(v___x_854_, 0, v_n_852_);
lean_closure_set(v___x_854_, 1, lean_box(0));
return v___x_854_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalBitVec___private__1(lean_object* v_n_860_, lean_object* v_e_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_){
_start:
{
lean_object* v___x_867_; 
v___x_867_ = lean_whnf(v_e_861_, v_a_862_, v_a_863_, v_a_864_, v_a_865_);
if (lean_ptr_tag(v___x_867_) == 0)
{
lean_object* v_a_868_; lean_object* v___x_869_; lean_object* v___x_870_; uint8_t v___x_871_; 
v_a_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_a_868_);
lean_dec_ref_known(v___x_867_, 1);
v___x_869_ = ((lean_object*)(l_Lean_Meta_instReduceEvalBitVec___private__1___closed__2));
v___x_870_ = lean_unsigned_to_nat(2u);
v___x_871_ = l_Lean_Expr_isAppOfArity(v_a_868_, v___x_869_, v___x_870_);
if (v___x_871_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_868_, v_a_862_, v_a_863_, v_a_864_, v_a_865_);
}
else
{
lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___y_883_; uint8_t v___y_884_; 
v___x_874_ = lean_nat_pow(v___x_870_, v_n_860_);
v___x_875_ = lean_unsigned_to_nat(1u);
v___x_876_ = lean_nat_sub(v___x_874_, v___x_875_);
lean_dec(v___x_874_);
v___x_877_ = lean_nat_add(v___x_876_, v___x_875_);
lean_dec(v___x_876_);
v___x_878_ = lean_alloc_closure((void*)(l_Lean_Meta_instReduceEvalFinOfNeZeroNat___private__1___boxed), 8, 2);
lean_closure_set(v___x_878_, 0, v___x_877_);
lean_closure_set(v___x_878_, 1, lean_box(0));
v___x_879_ = l_Lean_Expr_getAppNumArgs(v_a_868_);
v___x_880_ = lean_nat_sub(v___x_879_, v___x_875_);
lean_dec(v___x_879_);
v___x_881_ = lean_nat_sub(v___x_880_, v___x_875_);
lean_dec(v___x_880_);
v___x_882_ = l_Lean_Expr_getRevArg_x21(v_a_868_, v___x_881_);
lean_dec(v_a_868_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v___x_878_, v___x_882_, v_a_862_, v_a_863_, v_a_864_, v_a_865_);
v___y_883_ = _res.v0;
v___y_884_ = _res.v1;
}
if (v___y_884_ == 0)
{
uint8_t v_tag_885_; 
v_tag_885_ = 0;
struct lean_results_1 _res = {v___y_883_, v_tag_885_};
return _res;
}
else
{
uint8_t v_tag_886_; 
v_tag_886_ = 1;
struct lean_results_1 _res = {v___y_883_, v_tag_886_};
return _res;
}
}
}
else
{
lean_object* v_a_887_; uint8_t v_tag_888_; 
v_a_887_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_a_887_);
lean_dec_ref_known(v___x_867_, 1);
v_tag_888_ = 1;
struct lean_results_1 _res = {v_a_887_, v_tag_888_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalBitVec___private__1___boxed(lean_object* v_n_889_, lean_object* v_e_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_){
_start:
{
lean_object* v_res_896_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalBitVec___private__1(v_n_889_, v_e_890_, v_a_891_, v_a_892_, v_a_893_, v_a_894_);
v_res_896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_896_, 0, _res.v0);
}
lean_dec(v_a_894_);
lean_dec_ref(v_a_893_);
lean_dec(v_a_892_);
lean_dec_ref(v_a_891_);
lean_dec(v_n_889_);
return v_res_896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalBitVec(lean_object* v_n_897_){
_start:
{
lean_object* v___x_898_; 
v___x_898_ = lean_alloc_closure((void*)(l_Lean_Meta_instReduceEvalBitVec___private__1___boxed), 7, 1);
lean_closure_set(v___x_898_, 0, v_n_897_);
return v___x_898_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalBool___private__1(lean_object* v_e_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_){
_start:
{
lean_object* v___x_914_; 
v___x_914_ = lean_whnf(v_e_908_, v_a_909_, v_a_910_, v_a_911_, v_a_912_);
if (lean_ptr_tag(v___x_914_) == 0)
{
lean_object* v_a_915_; lean_object* v___x_916_; uint8_t v___x_917_; 
v_a_915_ = lean_ctor_get(v___x_914_, 0);
lean_inc(v_a_915_);
lean_dec_ref_known(v___x_914_, 1);
v___x_916_ = ((lean_object*)(l_Lean_Meta_instReduceEvalBool___private__1___closed__2));
v___x_917_ = l_Lean_Expr_isAppOf(v_a_915_, v___x_916_);
if (v___x_917_ == 0)
{
lean_object* v___x_918_; uint8_t v___x_919_; 
v___x_918_ = ((lean_object*)(l_Lean_Meta_instReduceEvalBool___private__1___closed__4));
v___x_919_ = l_Lean_Expr_isAppOf(v_a_915_, v___x_918_);
if (v___x_919_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_915_, v_a_909_, v_a_910_, v_a_911_, v_a_912_);
}
else
{
uint8_t v_tag_922_; lean_object* v___x_923_; 
lean_dec(v_a_915_);
v_tag_922_ = 0;
v___x_923_ = lean_box(v___x_917_);
struct lean_results_1 _res = {v___x_923_, v_tag_922_};
return _res;
}
}
else
{
uint8_t v_tag_924_; lean_object* v___x_925_; 
lean_dec(v_a_915_);
v_tag_924_ = 0;
v___x_925_ = lean_box(v___x_917_);
struct lean_results_1 _res = {v___x_925_, v_tag_924_};
return _res;
}
}
else
{
lean_object* v_a_926_; uint8_t v_tag_927_; 
v_a_926_ = lean_ctor_get(v___x_914_, 0);
lean_inc(v_a_926_);
lean_dec_ref_known(v___x_914_, 1);
v_tag_927_ = 1;
struct lean_results_1 _res = {v_a_926_, v_tag_927_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalBool___private__1___boxed(lean_object* v_e_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_){
_start:
{
lean_object* v_res_934_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalBool___private__1(v_e_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_);
v_res_934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_934_, 0, _res.v0);
}
lean_dec(v_a_932_);
lean_dec_ref(v_a_931_);
lean_dec(v_a_930_);
lean_dec_ref(v_a_929_);
return v_res_934_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalBinderInfo___private__1(lean_object* v_e_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_){
_start:
{
lean_object* v___x_948_; 
lean_inc_ref(v_e_942_);
v___x_948_ = lean_whnf(v_e_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
if (lean_ptr_tag(v___x_948_) == 0)
{
lean_object* v_a_949_; lean_object* v___x_950_; 
v_a_949_ = lean_ctor_get(v___x_948_, 0);
lean_inc(v_a_949_);
lean_dec_ref_known(v___x_948_, 1);
v___x_950_ = l_Lean_Expr_constName_x3f(v_a_949_);
lean_dec(v_a_949_);
if (lean_obj_tag(v___x_950_) == 1)
{
lean_object* v_val_951_; 
v_val_951_ = lean_ctor_get(v___x_950_, 0);
lean_inc(v_val_951_);
lean_dec_ref_known(v___x_950_, 1);
if (lean_obj_tag(v_val_951_) == 1)
{
lean_object* v_pre_952_; 
v_pre_952_ = lean_ctor_get(v_val_951_, 0);
lean_inc(v_pre_952_);
if (lean_obj_tag(v_pre_952_) == 1)
{
lean_object* v_pre_953_; 
v_pre_953_ = lean_ctor_get(v_pre_952_, 0);
lean_inc(v_pre_953_);
if (lean_obj_tag(v_pre_953_) == 1)
{
lean_object* v_pre_954_; 
v_pre_954_ = lean_ctor_get(v_pre_953_, 0);
if (lean_obj_tag(v_pre_954_) == 0)
{
lean_object* v_str_955_; lean_object* v_str_956_; lean_object* v_str_957_; lean_object* v___x_958_; uint8_t v___x_959_; 
v_str_955_ = lean_ctor_get(v_val_951_, 1);
lean_inc_ref(v_str_955_);
lean_dec_ref_known(v_val_951_, 2);
v_str_956_ = lean_ctor_get(v_pre_952_, 1);
lean_inc_ref(v_str_956_);
lean_dec_ref_known(v_pre_952_, 2);
v_str_957_ = lean_ctor_get(v_pre_953_, 1);
lean_inc_ref(v_str_957_);
lean_dec_ref_known(v_pre_953_, 2);
v___x_958_ = ((lean_object*)(l___private_Lean_Meta_ReduceEval_0__Lean_Meta_evalName___closed__0));
v___x_959_ = lean_string_dec_eq(v_str_957_, v___x_958_);
lean_dec_ref(v_str_957_);
if (v___x_959_ == 0)
{
lean_dec_ref(v_str_956_);
lean_dec_ref(v_str_955_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
}
else
{
lean_object* v___x_962_; uint8_t v___x_963_; 
v___x_962_ = ((lean_object*)(l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__0));
v___x_963_ = lean_string_dec_eq(v_str_956_, v___x_962_);
lean_dec_ref(v_str_956_);
if (v___x_963_ == 0)
{
lean_dec_ref(v_str_955_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
}
else
{
lean_object* v___x_966_; uint8_t v___x_967_; 
v___x_966_ = ((lean_object*)(l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__1));
v___x_967_ = lean_string_dec_eq(v_str_955_, v___x_966_);
if (v___x_967_ == 0)
{
lean_object* v___x_968_; uint8_t v___x_969_; 
v___x_968_ = ((lean_object*)(l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__2));
v___x_969_ = lean_string_dec_eq(v_str_955_, v___x_968_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; uint8_t v___x_971_; 
v___x_970_ = ((lean_object*)(l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__3));
v___x_971_ = lean_string_dec_eq(v_str_955_, v___x_970_);
if (v___x_971_ == 0)
{
lean_object* v___x_972_; uint8_t v___x_973_; 
v___x_972_ = ((lean_object*)(l_Lean_Meta_instReduceEvalBinderInfo___private__1___closed__4));
v___x_973_ = lean_string_dec_eq(v_str_955_, v___x_972_);
lean_dec_ref(v_str_955_);
if (v___x_973_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
}
else
{
uint8_t v___x_976_; uint8_t v_tag_977_; lean_object* v___x_978_; 
lean_dec_ref(v_e_942_);
v___x_976_ = 3;
v_tag_977_ = 0;
v___x_978_ = lean_box(v___x_976_);
struct lean_results_1 _res = {v___x_978_, v_tag_977_};
return _res;
}
}
else
{
uint8_t v___x_979_; uint8_t v_tag_980_; lean_object* v___x_981_; 
lean_dec_ref(v_str_955_);
lean_dec_ref(v_e_942_);
v___x_979_ = 2;
v_tag_980_ = 0;
v___x_981_ = lean_box(v___x_979_);
struct lean_results_1 _res = {v___x_981_, v_tag_980_};
return _res;
}
}
else
{
uint8_t v___x_982_; uint8_t v_tag_983_; lean_object* v___x_984_; 
lean_dec_ref(v_str_955_);
lean_dec_ref(v_e_942_);
v___x_982_ = 1;
v_tag_983_ = 0;
v___x_984_ = lean_box(v___x_982_);
struct lean_results_1 _res = {v___x_984_, v_tag_983_};
return _res;
}
}
else
{
uint8_t v___x_985_; uint8_t v_tag_986_; lean_object* v___x_987_; 
lean_dec_ref(v_str_955_);
lean_dec_ref(v_e_942_);
v___x_985_ = 0;
v_tag_986_ = 0;
v___x_987_ = lean_box(v___x_985_);
struct lean_results_1 _res = {v___x_987_, v_tag_986_};
return _res;
}
}
}
}
else
{
lean_dec_ref_known(v_pre_953_, 2);
lean_dec_ref_known(v_pre_952_, 2);
lean_dec_ref_known(v_val_951_, 2);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
}
}
else
{
lean_dec(v_pre_953_);
lean_dec_ref_known(v_pre_952_, 2);
lean_dec_ref_known(v_val_951_, 2);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
}
}
else
{
lean_dec_ref_known(v_val_951_, 2);
lean_dec(v_pre_952_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
}
}
else
{
lean_dec(v_val_951_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
}
}
else
{
lean_dec(v___x_950_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_e_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
}
}
else
{
lean_object* v_a_998_; uint8_t v_tag_999_; 
lean_dec_ref(v_e_942_);
v_a_998_ = lean_ctor_get(v___x_948_, 0);
lean_inc(v_a_998_);
lean_dec_ref_known(v___x_948_, 1);
v_tag_999_ = 1;
struct lean_results_1 _res = {v_a_998_, v_tag_999_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalBinderInfo___private__1___boxed(lean_object* v_e_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_){
_start:
{
lean_object* v_res_1006_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalBinderInfo___private__1(v_e_1000_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_);
v_res_1006_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1006_, 0, _res.v0);
}
lean_dec(v_a_1004_);
lean_dec_ref(v_a_1003_);
lean_dec(v_a_1002_);
lean_dec_ref(v_a_1001_);
return v_res_1006_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalLiteral___private__1(lean_object* v_e_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_){
_start:
{
lean_object* v___f_1026_; lean_object* v___f_1027_; lean_object* v___x_1028_; 
v___f_1026_ = ((lean_object*)(l_Lean_Meta_instReduceEvalString___closed__0));
v___f_1027_ = ((lean_object*)(l_Lean_Meta_instReduceEvalNat___closed__0));
v___x_1028_ = lean_whnf(v_e_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_);
if (lean_ptr_tag(v___x_1028_) == 0)
{
lean_object* v_a_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1060_; 
v_a_1029_ = lean_ctor_get(v___x_1028_, 0);
v_isSharedCheck_1060_ = !lean_is_exclusive(v___x_1028_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1031_ = v___x_1028_;
v_isShared_1032_ = v_isSharedCheck_1060_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_a_1029_);
lean_dec(v___x_1028_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1060_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; 
v___x_1033_ = ((lean_object*)(l_Lean_Meta_instReduceEvalLiteral___private__1___closed__2));
v___x_1034_ = lean_unsigned_to_nat(1u);
v___x_1035_ = l_Lean_Expr_isAppOfArity(v_a_1029_, v___x_1033_, v___x_1034_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; uint8_t v___x_1037_; 
v___x_1036_ = ((lean_object*)(l_Lean_Meta_instReduceEvalLiteral___private__1___closed__4));
v___x_1037_ = l_Lean_Expr_isAppOfArity(v_a_1029_, v___x_1036_, v___x_1034_);
if (v___x_1037_ == 0)
{
lean_del_object(v___x_1031_);
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_1029_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_);
}
else
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___y_1043_; uint8_t v___y_1044_; 
v___x_1040_ = l_Lean_Expr_getAppNumArgs(v_a_1029_);
v___x_1041_ = lean_nat_sub(v___x_1040_, v___x_1034_);
lean_dec(v___x_1040_);
v___x_1042_ = l_Lean_Expr_getRevArg_x21(v_a_1029_, v___x_1041_);
lean_dec(v_a_1029_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v___f_1026_, v___x_1042_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_);
v___y_1043_ = _res.v0;
v___y_1044_ = _res.v1;
}
if (v___y_1044_ == 0)
{
lean_object* v___x_1046_; 
if (v_isShared_1032_ == 0)
{
lean_ctor_set_tag(v___x_1031_, 1);
lean_ctor_set(v___x_1031_, 0, v___y_1043_);
v___x_1046_ = v___x_1031_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___y_1043_);
v___x_1046_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
uint8_t v_tag_1047_; 
v_tag_1047_ = 0;
struct lean_results_1 _res = {v___x_1046_, v_tag_1047_};
return _res;
}
}
else
{
uint8_t v_tag_1049_; 
lean_del_object(v___x_1031_);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___y_1043_, v_tag_1049_};
return _res;
}
}
}
else
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___y_1053_; uint8_t v___y_1054_; 
v___x_1050_ = l_Lean_Expr_getAppNumArgs(v_a_1029_);
v___x_1051_ = lean_nat_sub(v___x_1050_, v___x_1034_);
lean_dec(v___x_1050_);
v___x_1052_ = l_Lean_Expr_getRevArg_x21(v_a_1029_, v___x_1051_);
lean_dec(v_a_1029_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v___f_1027_, v___x_1052_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
if (v___y_1054_ == 0)
{
lean_object* v___x_1056_; 
if (v_isShared_1032_ == 0)
{
lean_ctor_set(v___x_1031_, 0, v___y_1053_);
v___x_1056_ = v___x_1031_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v___y_1053_);
v___x_1056_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
uint8_t v_tag_1057_; 
v_tag_1057_ = 0;
struct lean_results_1 _res = {v___x_1056_, v_tag_1057_};
return _res;
}
}
else
{
uint8_t v_tag_1059_; 
lean_del_object(v___x_1031_);
v_tag_1059_ = 1;
struct lean_results_1 _res = {v___y_1053_, v_tag_1059_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1061_; uint8_t v_tag_1062_; 
v_a_1061_ = lean_ctor_get(v___x_1028_, 0);
lean_inc(v_a_1061_);
lean_dec_ref_known(v___x_1028_, 1);
v_tag_1062_ = 1;
struct lean_results_1 _res = {v_a_1061_, v_tag_1062_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalLiteral___private__1___boxed(lean_object* v_e_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_){
_start:
{
lean_object* v_res_1069_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalLiteral___private__1(v_e_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_);
v_res_1069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1069_, 0, _res.v0);
}
lean_dec(v_a_1067_);
lean_dec_ref(v_a_1066_);
lean_dec(v_a_1065_);
lean_dec_ref(v_a_1064_);
return v_res_1069_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalMVarId___private__1(lean_object* v_e_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_){
_start:
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1083_ = ((lean_object*)(l_Lean_Meta_instReduceEvalName___closed__0));
v___x_1084_ = lean_whnf(v_e_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
if (lean_ptr_tag(v___x_1084_) == 0)
{
lean_object* v_a_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; uint8_t v___x_1088_; 
v_a_1085_ = lean_ctor_get(v___x_1084_, 0);
lean_inc(v_a_1085_);
lean_dec_ref_known(v___x_1084_, 1);
v___x_1086_ = ((lean_object*)(l_Lean_Meta_instReduceEvalMVarId___private__1___closed__1));
v___x_1087_ = lean_unsigned_to_nat(1u);
v___x_1088_ = l_Lean_Expr_isAppOfArity(v_a_1085_, v___x_1086_, v___x_1087_);
if (v___x_1088_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_1085_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
}
else
{
lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___y_1094_; uint8_t v___y_1095_; 
v___x_1091_ = l_Lean_Expr_getAppNumArgs(v_a_1085_);
v___x_1092_ = lean_nat_sub(v___x_1091_, v___x_1087_);
lean_dec(v___x_1091_);
v___x_1093_ = l_Lean_Expr_getRevArg_x21(v_a_1085_, v___x_1092_);
lean_dec(v_a_1085_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v___x_1083_, v___x_1093_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
v___y_1094_ = _res.v0;
v___y_1095_ = _res.v1;
}
if (v___y_1095_ == 0)
{
uint8_t v_tag_1096_; 
v_tag_1096_ = 0;
struct lean_results_1 _res = {v___y_1094_, v_tag_1096_};
return _res;
}
else
{
uint8_t v_tag_1097_; 
v_tag_1097_ = 1;
struct lean_results_1 _res = {v___y_1094_, v_tag_1097_};
return _res;
}
}
}
else
{
lean_object* v_a_1098_; uint8_t v_tag_1099_; 
v_a_1098_ = lean_ctor_get(v___x_1084_, 0);
lean_inc(v_a_1098_);
lean_dec_ref_known(v___x_1084_, 1);
v_tag_1099_ = 1;
struct lean_results_1 _res = {v_a_1098_, v_tag_1099_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalMVarId___private__1___boxed(lean_object* v_e_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v_res_1106_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalMVarId___private__1(v_e_1100_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_);
v_res_1106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1106_, 0, _res.v0);
}
lean_dec(v_a_1104_);
lean_dec_ref(v_a_1103_);
lean_dec(v_a_1102_);
lean_dec_ref(v_a_1101_);
return v_res_1106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalMVarId___lam__0(lean_object* v_e_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = ((lean_object*)(l_Lean_Meta_instReduceEvalName___closed__0));
v___x_1114_ = lean_whnf(v_e_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_);
if (lean_ptr_tag(v___x_1114_) == 0)
{
lean_object* v_a_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; uint8_t v___x_1118_; 
v_a_1115_ = lean_ctor_get(v___x_1114_, 0);
lean_inc(v_a_1115_);
lean_dec_ref_known(v___x_1114_, 1);
v___x_1116_ = ((lean_object*)(l_Lean_Meta_instReduceEvalMVarId___private__1___closed__1));
v___x_1117_ = lean_unsigned_to_nat(1u);
v___x_1118_ = l_Lean_Expr_isAppOfArity(v_a_1115_, v___x_1116_, v___x_1117_);
if (v___x_1118_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_1115_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_);
}
else
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___y_1124_; uint8_t v___y_1125_; 
v___x_1121_ = l_Lean_Expr_getAppNumArgs(v_a_1115_);
v___x_1122_ = lean_nat_sub(v___x_1121_, v___x_1117_);
lean_dec(v___x_1121_);
v___x_1123_ = l_Lean_Expr_getRevArg_x21(v_a_1115_, v___x_1122_);
lean_dec(v_a_1115_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v___x_1113_, v___x_1123_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_);
v___y_1124_ = _res.v0;
v___y_1125_ = _res.v1;
}
if (v___y_1125_ == 0)
{
uint8_t v_tag_1126_; 
v_tag_1126_ = 0;
struct lean_results_1 _res = {v___y_1124_, v_tag_1126_};
return _res;
}
else
{
uint8_t v_tag_1127_; 
v_tag_1127_ = 1;
struct lean_results_1 _res = {v___y_1124_, v_tag_1127_};
return _res;
}
}
}
else
{
lean_object* v_a_1128_; uint8_t v_tag_1129_; 
v_a_1128_ = lean_ctor_get(v___x_1114_, 0);
lean_inc(v_a_1128_);
lean_dec_ref_known(v___x_1114_, 1);
v_tag_1129_ = 1;
struct lean_results_1 _res = {v_a_1128_, v_tag_1129_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalMVarId___lam__0___boxed(lean_object* v_e_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
lean_object* v_res_1136_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalMVarId___lam__0(v_e_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_);
v_res_1136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1136_, 0, _res.v0);
}
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
return v_res_1136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalLevelMVarId___private__1(lean_object* v_e_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_){
_start:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = ((lean_object*)(l_Lean_Meta_instReduceEvalName___closed__0));
v___x_1151_ = lean_whnf(v_e_1144_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_);
if (lean_ptr_tag(v___x_1151_) == 0)
{
lean_object* v_a_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; uint8_t v___x_1155_; 
v_a_1152_ = lean_ctor_get(v___x_1151_, 0);
lean_inc(v_a_1152_);
lean_dec_ref_known(v___x_1151_, 1);
v___x_1153_ = ((lean_object*)(l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__1));
v___x_1154_ = lean_unsigned_to_nat(1u);
v___x_1155_ = l_Lean_Expr_isAppOfArity(v_a_1152_, v___x_1153_, v___x_1154_);
if (v___x_1155_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_1152_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_);
}
else
{
lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___y_1161_; uint8_t v___y_1162_; 
v___x_1158_ = l_Lean_Expr_getAppNumArgs(v_a_1152_);
v___x_1159_ = lean_nat_sub(v___x_1158_, v___x_1154_);
lean_dec(v___x_1158_);
v___x_1160_ = l_Lean_Expr_getRevArg_x21(v_a_1152_, v___x_1159_);
lean_dec(v_a_1152_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v___x_1150_, v___x_1160_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_);
v___y_1161_ = _res.v0;
v___y_1162_ = _res.v1;
}
if (v___y_1162_ == 0)
{
uint8_t v_tag_1163_; 
v_tag_1163_ = 0;
struct lean_results_1 _res = {v___y_1161_, v_tag_1163_};
return _res;
}
else
{
uint8_t v_tag_1164_; 
v_tag_1164_ = 1;
struct lean_results_1 _res = {v___y_1161_, v_tag_1164_};
return _res;
}
}
}
else
{
lean_object* v_a_1165_; uint8_t v_tag_1166_; 
v_a_1165_ = lean_ctor_get(v___x_1151_, 0);
lean_inc(v_a_1165_);
lean_dec_ref_known(v___x_1151_, 1);
v_tag_1166_ = 1;
struct lean_results_1 _res = {v_a_1165_, v_tag_1166_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalLevelMVarId___private__1___boxed(lean_object* v_e_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_){
_start:
{
lean_object* v_res_1173_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalLevelMVarId___private__1(v_e_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v_res_1173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1173_, 0, _res.v0);
}
lean_dec(v_a_1171_);
lean_dec_ref(v_a_1170_);
lean_dec(v_a_1169_);
lean_dec_ref(v_a_1168_);
return v_res_1173_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalLevelMVarId___lam__0(lean_object* v_e_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = ((lean_object*)(l_Lean_Meta_instReduceEvalName___closed__0));
v___x_1181_ = lean_whnf(v_e_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_);
if (lean_ptr_tag(v___x_1181_) == 0)
{
lean_object* v_a_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; uint8_t v___x_1185_; 
v_a_1182_ = lean_ctor_get(v___x_1181_, 0);
lean_inc(v_a_1182_);
lean_dec_ref_known(v___x_1181_, 1);
v___x_1183_ = ((lean_object*)(l_Lean_Meta_instReduceEvalLevelMVarId___private__1___closed__1));
v___x_1184_ = lean_unsigned_to_nat(1u);
v___x_1185_ = l_Lean_Expr_isAppOfArity(v_a_1182_, v___x_1183_, v___x_1184_);
if (v___x_1185_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_1182_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_);
}
else
{
lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___y_1191_; uint8_t v___y_1192_; 
v___x_1188_ = l_Lean_Expr_getAppNumArgs(v_a_1182_);
v___x_1189_ = lean_nat_sub(v___x_1188_, v___x_1184_);
lean_dec(v___x_1188_);
v___x_1190_ = l_Lean_Expr_getRevArg_x21(v_a_1182_, v___x_1189_);
lean_dec(v_a_1182_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v___x_1180_, v___x_1190_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_);
v___y_1191_ = _res.v0;
v___y_1192_ = _res.v1;
}
if (v___y_1192_ == 0)
{
uint8_t v_tag_1193_; 
v_tag_1193_ = 0;
struct lean_results_1 _res = {v___y_1191_, v_tag_1193_};
return _res;
}
else
{
uint8_t v_tag_1194_; 
v_tag_1194_ = 1;
struct lean_results_1 _res = {v___y_1191_, v_tag_1194_};
return _res;
}
}
}
else
{
lean_object* v_a_1195_; uint8_t v_tag_1196_; 
v_a_1195_ = lean_ctor_get(v___x_1181_, 0);
lean_inc(v_a_1195_);
lean_dec_ref_known(v___x_1181_, 1);
v_tag_1196_ = 1;
struct lean_results_1 _res = {v_a_1195_, v_tag_1196_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalLevelMVarId___lam__0___boxed(lean_object* v_e_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
lean_object* v_res_1203_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalLevelMVarId___lam__0(v_e_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_);
v_res_1203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1203_, 0, _res.v0);
}
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
lean_dec(v___y_1199_);
lean_dec_ref(v___y_1198_);
return v_res_1203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalFVarId___private__1(lean_object* v_e_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_){
_start:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1217_ = ((lean_object*)(l_Lean_Meta_instReduceEvalName___closed__0));
v___x_1218_ = lean_whnf(v_e_1211_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_);
if (lean_ptr_tag(v___x_1218_) == 0)
{
lean_object* v_a_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
v_a_1219_ = lean_ctor_get(v___x_1218_, 0);
lean_inc(v_a_1219_);
lean_dec_ref_known(v___x_1218_, 1);
v___x_1220_ = ((lean_object*)(l_Lean_Meta_instReduceEvalFVarId___private__1___closed__1));
v___x_1221_ = lean_unsigned_to_nat(1u);
v___x_1222_ = l_Lean_Expr_isAppOfArity(v_a_1219_, v___x_1220_, v___x_1221_);
if (v___x_1222_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_1219_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_);
}
else
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___y_1228_; uint8_t v___y_1229_; 
v___x_1225_ = l_Lean_Expr_getAppNumArgs(v_a_1219_);
v___x_1226_ = lean_nat_sub(v___x_1225_, v___x_1221_);
lean_dec(v___x_1225_);
v___x_1227_ = l_Lean_Expr_getRevArg_x21(v_a_1219_, v___x_1226_);
lean_dec(v_a_1219_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v___x_1217_, v___x_1227_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_);
v___y_1228_ = _res.v0;
v___y_1229_ = _res.v1;
}
if (v___y_1229_ == 0)
{
uint8_t v_tag_1230_; 
v_tag_1230_ = 0;
struct lean_results_1 _res = {v___y_1228_, v_tag_1230_};
return _res;
}
else
{
uint8_t v_tag_1231_; 
v_tag_1231_ = 1;
struct lean_results_1 _res = {v___y_1228_, v_tag_1231_};
return _res;
}
}
}
else
{
lean_object* v_a_1232_; uint8_t v_tag_1233_; 
v_a_1232_ = lean_ctor_get(v___x_1218_, 0);
lean_inc(v_a_1232_);
lean_dec_ref_known(v___x_1218_, 1);
v_tag_1233_ = 1;
struct lean_results_1 _res = {v_a_1232_, v_tag_1233_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFVarId___private__1___boxed(lean_object* v_e_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_){
_start:
{
lean_object* v_res_1240_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalFVarId___private__1(v_e_1234_, v_a_1235_, v_a_1236_, v_a_1237_, v_a_1238_);
v_res_1240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1240_, 0, _res.v0);
}
lean_dec(v_a_1238_);
lean_dec_ref(v_a_1237_);
lean_dec(v_a_1236_);
lean_dec_ref(v_a_1235_);
return v_res_1240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_instReduceEvalFVarId___lam__0(lean_object* v_e_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_){
_start:
{
lean_object* v___x_1247_; lean_object* v___x_1248_; 
v___x_1247_ = ((lean_object*)(l_Lean_Meta_instReduceEvalName___closed__0));
v___x_1248_ = lean_whnf(v_e_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_);
if (lean_ptr_tag(v___x_1248_) == 0)
{
lean_object* v_a_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; 
v_a_1249_ = lean_ctor_get(v___x_1248_, 0);
lean_inc(v_a_1249_);
lean_dec_ref_known(v___x_1248_, 1);
v___x_1250_ = ((lean_object*)(l_Lean_Meta_instReduceEvalFVarId___private__1___closed__1));
v___x_1251_ = lean_unsigned_to_nat(1u);
v___x_1252_ = l_Lean_Expr_isAppOfArity(v_a_1249_, v___x_1250_, v___x_1251_);
if (v___x_1252_ == 0)
{
return l___private_Lean_Meta_ReduceEval_0__Lean_Meta_throwFailedToEval___redArg(v_a_1249_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_);
}
else
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___y_1258_; uint8_t v___y_1259_; 
v___x_1255_ = l_Lean_Expr_getAppNumArgs(v_a_1249_);
v___x_1256_ = lean_nat_sub(v___x_1255_, v___x_1251_);
lean_dec(v___x_1255_);
v___x_1257_ = l_Lean_Expr_getRevArg_x21(v_a_1249_, v___x_1256_);
lean_dec(v_a_1249_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceEval___redArg(v___x_1247_, v___x_1257_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_);
v___y_1258_ = _res.v0;
v___y_1259_ = _res.v1;
}
if (v___y_1259_ == 0)
{
uint8_t v_tag_1260_; 
v_tag_1260_ = 0;
struct lean_results_1 _res = {v___y_1258_, v_tag_1260_};
return _res;
}
else
{
uint8_t v_tag_1261_; 
v_tag_1261_ = 1;
struct lean_results_1 _res = {v___y_1258_, v_tag_1261_};
return _res;
}
}
}
else
{
lean_object* v_a_1262_; uint8_t v_tag_1263_; 
v_a_1262_ = lean_ctor_get(v___x_1248_, 0);
lean_inc(v_a_1262_);
lean_dec_ref_known(v___x_1248_, 1);
v_tag_1263_ = 1;
struct lean_results_1 _res = {v_a_1262_, v_tag_1263_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReduceEvalFVarId___lam__0___boxed(lean_object* v_e_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_){
_start:
{
lean_object* v_res_1270_; 
{
struct lean_results_1 _res = l_Lean_Meta_instReduceEvalFVarId___lam__0(v_e_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_);
v_res_1270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1270_, 0, _res.v0);
}
lean_dec(v___y_1268_);
lean_dec_ref(v___y_1267_);
lean_dec(v___y_1266_);
lean_dec_ref(v___y_1265_);
return v_res_1270_;
}
}
lean_object* runtime_initialize_Lean_Meta_Offset(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_ReduceEval(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Offset(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_ReduceEval(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Offset(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_ReduceEval(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Offset(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ReduceEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_ReduceEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_ReduceEval(builtin);
}
#ifdef __cplusplus
}
#endif
