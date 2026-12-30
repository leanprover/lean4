// Lean compiler output
// Module: Lean.Meta.Tactic.Simp.BuiltinSimprocs.ByteArray
// Imports: public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char import Lean.Meta.StringLitProof import Lean.Meta.LitValues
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Meta_getStringValue_x3f(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* l_Lean_Expr_lit___override(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Simp_addSimprocBuiltinAttr(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Meta_getByteArrayValue_x3f(lean_object*);
lean_object* l_Lean_Meta_mkByteArrayLitNeProof(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_evalNePropStep(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_registerBuiltinDSimproc(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_evalEqPropStep(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_registerBuiltinSimproc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_ByteArray_reduceEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_reduceEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_ByteArray_reduceEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_ByteArray_reduceEq___closed__0 = (const lean_object*)&l_ByteArray_reduceEq___closed__0_value;
static const lean_ctor_object l_ByteArray_reduceEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_reduceEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_ByteArray_reduceEq___closed__1 = (const lean_object*)&l_ByteArray_reduceEq___closed__1_value;
static const lean_ctor_object l_ByteArray_reduceEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_ByteArray_reduceEq___closed__2 = (const lean_object*)&l_ByteArray_reduceEq___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_ByteArray_reduceEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_reduceEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ByteArray"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "reduceEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(188, 232, 219, 182, 27, 74, 100, 222)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_ByteArray_reduceEq___closed__1_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_ByteArray_reduceNe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Ne"};
static const lean_object* l_ByteArray_reduceNe___closed__0 = (const lean_object*)&l_ByteArray_reduceNe___closed__0_value;
static const lean_ctor_object l_ByteArray_reduceNe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_reduceNe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 247, 70, 70, 118, 145, 235, 92)}};
static const lean_object* l_ByteArray_reduceNe___closed__1 = (const lean_object*)&l_ByteArray_reduceNe___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_ByteArray_reduceNe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_reduceNe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "reduceNe"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(183, 194, 115, 131, 99, 0, 69, 124)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 246}, .m_size = 5, .m_capacity = 5, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_ByteArray_reduceSize___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "size"};
static const lean_object* l_ByteArray_reduceSize___redArg___closed__0 = (const lean_object*)&l_ByteArray_reduceSize___redArg___closed__0_value;
static const lean_ctor_object l_ByteArray_reduceSize___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_ctor_object l_ByteArray_reduceSize___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_reduceSize___redArg___closed__1_value_aux_0),((lean_object*)&l_ByteArray_reduceSize___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(129, 200, 155, 24, 224, 213, 9, 243)}};
static const lean_object* l_ByteArray_reduceSize___redArg___closed__1 = (const lean_object*)&l_ByteArray_reduceSize___redArg___closed__1_value;
static const lean_ctor_object l_ByteArray_reduceSize___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_ByteArray_reduceSize___redArg___closed__2 = (const lean_object*)&l_ByteArray_reduceSize___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_ByteArray_reduceSize___redArg(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_reduceSize___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_ByteArray_reduceSize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_reduceSize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "reduceSize"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value),LEAN_SCALAR_PTR_LITERAL(60, 239, 240, 168, 113, 31, 92, 174)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 4}, .m_objs = {((lean_object*)&l_ByteArray_reduceSize___redArg___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_24____boxed(lean_object*);
static const lean_string_object l_String_reduceToByteArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l_String_reduceToByteArray___redArg___closed__0 = (const lean_object*)&l_String_reduceToByteArray___redArg___closed__0_value;
static const lean_string_object l_String_reduceToByteArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "toByteArray"};
static const lean_object* l_String_reduceToByteArray___redArg___closed__1 = (const lean_object*)&l_String_reduceToByteArray___redArg___closed__1_value;
static const lean_ctor_object l_String_reduceToByteArray___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_String_reduceToByteArray___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_ctor_object l_String_reduceToByteArray___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_String_reduceToByteArray___redArg___closed__2_value_aux_0),((lean_object*)&l_String_reduceToByteArray___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 189, 23, 98, 222, 233, 190, 57)}};
static const lean_object* l_String_reduceToByteArray___redArg___closed__2 = (const lean_object*)&l_String_reduceToByteArray___redArg___closed__2_value;
static const lean_string_object l_String_reduceToByteArray___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "empty"};
static const lean_object* l_String_reduceToByteArray___redArg___closed__3 = (const lean_object*)&l_String_reduceToByteArray___redArg___closed__3_value;
static const lean_ctor_object l_String_reduceToByteArray___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_ctor_object l_String_reduceToByteArray___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_String_reduceToByteArray___redArg___closed__4_value_aux_0),((lean_object*)&l_String_reduceToByteArray___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(32, 238, 42, 142, 37, 49, 77, 93)}};
static const lean_object* l_String_reduceToByteArray___redArg___closed__4 = (const lean_object*)&l_String_reduceToByteArray___redArg___closed__4_value;
static lean_once_cell_t l_String_reduceToByteArray___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_reduceToByteArray___redArg___closed__5;
static lean_once_cell_t l_String_reduceToByteArray___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_reduceToByteArray___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_String_reduceToByteArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_reduceToByteArray___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_String_reduceToByteArray(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_reduceToByteArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "reduceToByteArray"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_String_reduceToByteArray___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value),LEAN_SCALAR_PTR_LITERAL(128, 86, 23, 218, 128, 141, 170, 19)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_String_reduceToByteArray___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 6}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value;
static const lean_array_object l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_ByteArray_reduceEq___lam__0(lean_object* v___x_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
uint8_t v_tag_10_; 
v_tag_10_ = 0;
struct lean_results_1 _res = {v___x_1_, v_tag_10_};
return _res;
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceEq___lam__0___boxed(lean_object* v___x_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_ByteArray_reduceEq___lam__0(v___x_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_, v___y_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec(v___y_18_);
lean_dec_ref(v___y_17_);
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
lean_dec(v___y_12_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l_ByteArray_reduceEq(lean_object* v_e_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; uint8_t v___x_37_; 
v___x_35_ = ((lean_object*)(l_ByteArray_reduceEq___closed__1));
v___x_36_ = lean_unsigned_to_nat(3u);
v___x_37_ = l_Lean_Expr_isAppOfArity(v_e_26_, v___x_35_, v___x_36_);
if (v___x_37_ == 0)
{
lean_object* v___x_38_; uint8_t v_tag_39_; 
lean_dec_ref(v_e_26_);
v___x_38_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
v_tag_39_ = 0;
struct lean_results_1 _res = {v___x_38_, v_tag_39_};
return _res;
}
else
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_40_ = l_Lean_Expr_appFn_x21(v_e_26_);
v___x_41_ = l_Lean_Expr_appArg_x21(v___x_40_);
lean_dec_ref(v___x_40_);
v___x_42_ = l_Lean_Meta_getByteArrayValue_x3f(v___x_41_);
if (lean_obj_tag(v___x_42_) == 1)
{
lean_object* v_val_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v_val_43_ = lean_ctor_get(v___x_42_, 0);
lean_inc(v_val_43_);
lean_dec_ref_known(v___x_42_, 1);
v___x_44_ = l_Lean_Expr_appArg_x21(v_e_26_);
v___x_45_ = l_Lean_Meta_getByteArrayValue_x3f(v___x_44_);
if (lean_obj_tag(v___x_45_) == 1)
{
lean_object* v_val_46_; uint8_t v___x_47_; lean_object* v___x_48_; lean_object* v___f_49_; 
v_val_46_ = lean_ctor_get(v___x_45_, 0);
lean_inc(v_val_46_);
lean_dec_ref_known(v___x_45_, 1);
v___x_47_ = lean_sarray_dec_eq(v_val_43_, v_val_46_);
v___x_48_ = l_Lean_Meta_mkByteArrayLitNeProof(v_val_43_, v_val_46_);
v___f_49_ = lean_alloc_closure((void*)(l_ByteArray_reduceEq___lam__0___boxed), 9, 1);
lean_closure_set(v___f_49_, 0, v___x_48_);
return l_Lean_Meta_Simp_evalEqPropStep(v_e_26_, v___x_47_, v___f_49_, v_a_27_, v_a_28_, v_a_29_, v_a_30_, v_a_31_, v_a_32_, v_a_33_);
}
else
{
lean_object* v___x_52_; uint8_t v_tag_53_; 
lean_dec(v___x_45_);
lean_dec(v_val_43_);
lean_dec_ref(v_e_26_);
v___x_52_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
v_tag_53_ = 0;
struct lean_results_1 _res = {v___x_52_, v_tag_53_};
return _res;
}
}
else
{
lean_object* v___x_54_; uint8_t v_tag_55_; 
lean_dec(v___x_42_);
lean_dec_ref(v_e_26_);
v___x_54_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
v_tag_55_ = 0;
struct lean_results_1 _res = {v___x_54_, v_tag_55_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceEq___boxed(lean_object* v_e_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l_ByteArray_reduceEq(v_e_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
lean_dec(v_a_57_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_89_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_));
v___x_90_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_));
v___x_91_ = lean_alloc_closure((void*)(l_ByteArray_reduceEq___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_89_, v___x_90_, v___x_91_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27____boxed(lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_();
v_res_95_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_95_, 0, _res.v0);
}
return v_res_95_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_96_ = lean_alloc_closure((void*)(l_ByteArray_reduceEq___boxed), 9, 0);
v___x_97_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
return v___x_97_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_99_; uint8_t v___x_100_; lean_object* v___x_101_; 
v___x_99_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_));
v___x_100_ = 1;
v___x_101_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_99_, v___x_100_, v___x_101_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29____boxed(lean_object* v_a_104_){
_start:
{
lean_object* v_res_105_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_();
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
return v_res_105_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_107_; uint8_t v___x_108_; lean_object* v___x_109_; 
v___x_107_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_));
v___x_108_ = 1;
v___x_109_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_107_, v___x_108_, v___x_109_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31____boxed(lean_object* v_a_112_){
_start:
{
lean_object* v_res_113_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31_();
v_res_113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_113_, 0, _res.v0);
}
return v_res_113_;
}
}
LEAN_EXPORT struct lean_results_1 l_ByteArray_reduceNe(lean_object* v_e_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; uint8_t v___x_128_; 
v___x_126_ = ((lean_object*)(l_ByteArray_reduceNe___closed__1));
v___x_127_ = lean_unsigned_to_nat(3u);
v___x_128_ = l_Lean_Expr_isAppOfArity(v_e_117_, v___x_126_, v___x_127_);
if (v___x_128_ == 0)
{
lean_object* v___x_129_; uint8_t v_tag_130_; 
lean_dec_ref(v_e_117_);
v___x_129_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
v_tag_130_ = 0;
struct lean_results_1 _res = {v___x_129_, v_tag_130_};
return _res;
}
else
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_131_ = l_Lean_Expr_appFn_x21(v_e_117_);
v___x_132_ = l_Lean_Expr_appArg_x21(v___x_131_);
lean_dec_ref(v___x_131_);
v___x_133_ = l_Lean_Meta_getByteArrayValue_x3f(v___x_132_);
if (lean_obj_tag(v___x_133_) == 1)
{
lean_object* v_val_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v_val_134_ = lean_ctor_get(v___x_133_, 0);
lean_inc(v_val_134_);
lean_dec_ref_known(v___x_133_, 1);
v___x_135_ = l_Lean_Expr_appArg_x21(v_e_117_);
v___x_136_ = l_Lean_Meta_getByteArrayValue_x3f(v___x_135_);
if (lean_obj_tag(v___x_136_) == 1)
{
lean_object* v_val_137_; uint8_t v___y_139_; uint8_t v___x_144_; 
v_val_137_ = lean_ctor_get(v___x_136_, 0);
lean_inc(v_val_137_);
lean_dec_ref_known(v___x_136_, 1);
v___x_144_ = lean_sarray_dec_eq(v_val_134_, v_val_137_);
if (v___x_144_ == 0)
{
v___y_139_ = v___x_128_;
goto v___jp_138_;
}
else
{
uint8_t v___x_145_; 
v___x_145_ = 0;
v___y_139_ = v___x_145_;
goto v___jp_138_;
}
v___jp_138_:
{
lean_object* v___x_140_; lean_object* v___f_141_; 
v___x_140_ = l_Lean_Meta_mkByteArrayLitNeProof(v_val_134_, v_val_137_);
v___f_141_ = lean_alloc_closure((void*)(l_ByteArray_reduceEq___lam__0___boxed), 9, 1);
lean_closure_set(v___f_141_, 0, v___x_140_);
return l_Lean_Meta_Simp_evalNePropStep(v_e_117_, v___y_139_, v___f_141_, v_a_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_);
}
}
else
{
lean_object* v___x_146_; uint8_t v_tag_147_; 
lean_dec(v___x_136_);
lean_dec(v_val_134_);
lean_dec_ref(v_e_117_);
v___x_146_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
v_tag_147_ = 0;
struct lean_results_1 _res = {v___x_146_, v_tag_147_};
return _res;
}
}
else
{
lean_object* v___x_148_; uint8_t v_tag_149_; 
lean_dec(v___x_133_);
lean_dec_ref(v_e_117_);
v___x_148_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
v_tag_149_ = 0;
struct lean_results_1 _res = {v___x_148_, v_tag_149_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceNe___boxed(lean_object* v_e_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_){
_start:
{
lean_object* v_res_159_; 
{
struct lean_results_1 _res = l_ByteArray_reduceNe(v_e_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_);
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
return v_res_159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_182_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_));
v___x_183_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_));
v___x_184_ = lean_alloc_closure((void*)(l_ByteArray_reduceNe___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_182_, v___x_183_, v___x_184_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27____boxed(lean_object* v_a_187_){
_start:
{
lean_object* v_res_188_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_();
v_res_188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_188_, 0, _res.v0);
}
return v_res_188_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = lean_alloc_closure((void*)(l_ByteArray_reduceNe___boxed), 9, 0);
v___x_190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_190_, 0, v___x_189_);
return v___x_190_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_192_; uint8_t v___x_193_; lean_object* v___x_194_; 
v___x_192_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_));
v___x_193_ = 1;
v___x_194_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_192_, v___x_193_, v___x_194_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29____boxed(lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_();
v_res_198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_198_, 0, _res.v0);
}
return v_res_198_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_200_; uint8_t v___x_201_; lean_object* v___x_202_; 
v___x_200_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_));
v___x_201_ = 1;
v___x_202_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_200_, v___x_201_, v___x_202_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31____boxed(lean_object* v_a_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31_();
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
return v_res_206_;
}
}
LEAN_EXPORT struct lean_results_1 l_ByteArray_reduceSize___redArg(lean_object* v_e_213_){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; uint8_t v___x_217_; 
v___x_215_ = ((lean_object*)(l_ByteArray_reduceSize___redArg___closed__1));
v___x_216_ = lean_unsigned_to_nat(1u);
v___x_217_ = l_Lean_Expr_isAppOfArity(v_e_213_, v___x_215_, v___x_216_);
if (v___x_217_ == 0)
{
lean_object* v___x_218_; uint8_t v_tag_219_; 
v___x_218_ = ((lean_object*)(l_ByteArray_reduceSize___redArg___closed__2));
v_tag_219_ = 0;
struct lean_results_1 _res = {v___x_218_, v_tag_219_};
return _res;
}
else
{
lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_220_ = l_Lean_Expr_appArg_x21(v_e_213_);
v___x_221_ = l_Lean_Meta_getByteArrayValue_x3f(v___x_220_);
if (lean_obj_tag(v___x_221_) == 1)
{
lean_object* v_val_222_; lean_object* v___x_224_; uint8_t v_isShared_225_; uint8_t v_isSharedCheck_232_; 
v_val_222_ = lean_ctor_get(v___x_221_, 0);
v_isSharedCheck_232_ = !lean_is_exclusive(v___x_221_);
if (v_isSharedCheck_232_ == 0)
{
v___x_224_ = v___x_221_;
v_isShared_225_ = v_isSharedCheck_232_;
goto v_resetjp_223_;
}
else
{
lean_inc(v_val_222_);
lean_dec(v___x_221_);
v___x_224_ = lean_box(0);
v_isShared_225_ = v_isSharedCheck_232_;
goto v_resetjp_223_;
}
v_resetjp_223_:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_229_; 
v___x_226_ = lean_byte_array_size(v_val_222_);
lean_dec(v_val_222_);
v___x_227_ = l_Lean_mkNatLit(v___x_226_);
if (v_isShared_225_ == 0)
{
lean_ctor_set_tag(v___x_224_, 0);
lean_ctor_set(v___x_224_, 0, v___x_227_);
v___x_229_ = v___x_224_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v___x_227_);
v___x_229_ = v_reuseFailAlloc_231_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
uint8_t v_tag_230_; 
v_tag_230_ = 0;
struct lean_results_1 _res = {v___x_229_, v_tag_230_};
return _res;
}
}
}
else
{
lean_object* v___x_233_; uint8_t v_tag_234_; 
lean_dec(v___x_221_);
v___x_233_ = ((lean_object*)(l_ByteArray_reduceSize___redArg___closed__2));
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_233_, v_tag_234_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceSize___redArg___boxed(lean_object* v_e_235_, lean_object* v_a_236_){
_start:
{
lean_object* v_res_237_; 
{
struct lean_results_1 _res = l_ByteArray_reduceSize___redArg(v_e_235_);
v_res_237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_237_, 0, _res.v0);
}
lean_dec_ref(v_e_235_);
return v_res_237_;
}
}
LEAN_EXPORT struct lean_results_1 l_ByteArray_reduceSize(lean_object* v_e_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_){
_start:
{
return l_ByteArray_reduceSize___redArg(v_e_238_);
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceSize___boxed(lean_object* v_e_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_){
_start:
{
lean_object* v_res_258_; 
{
struct lean_results_1 _res = l_ByteArray_reduceSize(v_e_249_, v_a_250_, v_a_251_, v_a_252_, v_a_253_, v_a_254_, v_a_255_, v_a_256_);
v_res_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_258_, 0, _res.v0);
}
lean_dec(v_a_256_);
lean_dec_ref(v_a_255_);
lean_dec(v_a_254_);
lean_dec_ref(v_a_253_);
lean_dec(v_a_252_);
lean_dec_ref(v_a_251_);
lean_dec(v_a_250_);
lean_dec_ref(v_e_249_);
return v_res_258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_(){
_start:
{
lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_273_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_));
v___x_274_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_));
v___x_275_ = lean_alloc_closure((void*)(l_ByteArray_reduceSize___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_273_, v___x_274_, v___x_275_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20____boxed(lean_object* v_a_278_){
_start:
{
lean_object* v_res_279_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_();
v_res_279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_279_, 0, _res.v0);
}
return v_res_279_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_(void){
_start:
{
lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_280_ = lean_alloc_closure((void*)(l_ByteArray_reduceSize___boxed), 9, 0);
v___x_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
return v___x_281_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_283_; uint8_t v___x_284_; lean_object* v___x_285_; 
v___x_283_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_));
v___x_284_ = 1;
v___x_285_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_283_, v___x_284_, v___x_285_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22____boxed(lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_();
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
return v_res_289_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_291_; uint8_t v___x_292_; lean_object* v___x_293_; 
v___x_291_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_));
v___x_292_ = 1;
v___x_293_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_291_, v___x_292_, v___x_293_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_24____boxed(lean_object* v_a_296_){
_start:
{
lean_object* v_res_297_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_24_();
v_res_297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_297_, 0, _res.v0);
}
return v_res_297_;
}
}
static lean_object* _init_l_String_reduceToByteArray___redArg___closed__5(void){
_start:
{
lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_307_ = lean_box(0);
v___x_308_ = ((lean_object*)(l_String_reduceToByteArray___redArg___closed__4));
v___x_309_ = l_Lean_mkConst(v___x_308_, v___x_307_);
return v___x_309_;
}
}
static lean_object* _init_l_String_reduceToByteArray___redArg___closed__6(void){
_start:
{
lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_310_ = lean_obj_once(&l_String_reduceToByteArray___redArg___closed__5, &l_String_reduceToByteArray___redArg___closed__5_once, _init_l_String_reduceToByteArray___redArg___closed__5);
v___x_311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_311_, 0, v___x_310_);
return v___x_311_;
}
}
LEAN_EXPORT struct lean_results_1 l_String_reduceToByteArray___redArg(lean_object* v_e_312_){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_314_ = ((lean_object*)(l_String_reduceToByteArray___redArg___closed__2));
v___x_315_ = lean_unsigned_to_nat(1u);
v___x_316_ = l_Lean_Expr_isAppOfArity(v_e_312_, v___x_314_, v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; uint8_t v_tag_318_; 
v___x_317_ = ((lean_object*)(l_ByteArray_reduceSize___redArg___closed__2));
v_tag_318_ = 0;
struct lean_results_1 _res = {v___x_317_, v_tag_318_};
return _res;
}
else
{
lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_319_ = l_Lean_Expr_appArg_x21(v_e_312_);
v___x_320_ = l_Lean_Meta_getStringValue_x3f(v___x_319_);
if (lean_obj_tag(v___x_320_) == 1)
{
lean_object* v_val_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_337_; 
v_val_321_ = lean_ctor_get(v___x_320_, 0);
v_isSharedCheck_337_ = !lean_is_exclusive(v___x_320_);
if (v_isSharedCheck_337_ == 0)
{
v___x_323_ = v___x_320_;
v_isShared_324_ = v_isSharedCheck_337_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_val_321_);
lean_dec(v___x_320_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_337_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_325_ = lean_string_utf8_byte_size(v_val_321_);
v___x_326_ = lean_unsigned_to_nat(0u);
v___x_327_ = lean_nat_dec_eq(v___x_325_, v___x_326_);
if (v___x_327_ == 0)
{
lean_object* v___x_328_; lean_object* v___x_330_; 
v___x_328_ = lean_string_to_utf8(v_val_321_);
if (v_isShared_324_ == 0)
{
lean_ctor_set_tag(v___x_323_, 2);
lean_ctor_set(v___x_323_, 0, v___x_328_);
v___x_330_ = v___x_323_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v___x_328_);
v___x_330_ = v_reuseFailAlloc_334_;
goto v_reusejp_329_;
}
v_reusejp_329_:
{
lean_object* v___x_331_; lean_object* v___x_332_; uint8_t v_tag_333_; 
v___x_331_ = l_Lean_Expr_lit___override(v___x_330_);
v___x_332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_332_, 0, v___x_331_);
v_tag_333_ = 0;
struct lean_results_1 _res = {v___x_332_, v_tag_333_};
return _res;
}
}
else
{
lean_object* v___x_335_; uint8_t v_tag_336_; 
lean_del_object(v___x_323_);
lean_dec(v_val_321_);
v___x_335_ = lean_obj_once(&l_String_reduceToByteArray___redArg___closed__6, &l_String_reduceToByteArray___redArg___closed__6_once, _init_l_String_reduceToByteArray___redArg___closed__6);
v_tag_336_ = 0;
struct lean_results_1 _res = {v___x_335_, v_tag_336_};
return _res;
}
}
}
else
{
lean_object* v___x_338_; uint8_t v_tag_339_; 
lean_dec(v___x_320_);
v___x_338_ = ((lean_object*)(l_ByteArray_reduceSize___redArg___closed__2));
v_tag_339_ = 0;
struct lean_results_1 _res = {v___x_338_, v_tag_339_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_String_reduceToByteArray___redArg___boxed(lean_object* v_e_340_, lean_object* v_a_341_){
_start:
{
lean_object* v_res_342_; 
{
struct lean_results_1 _res = l_String_reduceToByteArray___redArg(v_e_340_);
v_res_342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_342_, 0, _res.v0);
}
lean_dec_ref(v_e_340_);
return v_res_342_;
}
}
LEAN_EXPORT struct lean_results_1 l_String_reduceToByteArray(lean_object* v_e_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_){
_start:
{
return l_String_reduceToByteArray___redArg(v_e_343_);
}
}
LEAN_EXPORT lean_object* l_String_reduceToByteArray___boxed(lean_object* v_e_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_){
_start:
{
lean_object* v_res_363_; 
{
struct lean_results_1 _res = l_String_reduceToByteArray(v_e_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_);
v_res_363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_363_, 0, _res.v0);
}
lean_dec(v_a_361_);
lean_dec_ref(v_a_360_);
lean_dec(v_a_359_);
lean_dec_ref(v_a_358_);
lean_dec(v_a_357_);
lean_dec_ref(v_a_356_);
lean_dec(v_a_355_);
lean_dec_ref(v_e_354_);
return v_res_363_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_(){
_start:
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_380_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_));
v___x_381_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_));
v___x_382_ = lean_alloc_closure((void*)(l_String_reduceToByteArray___boxed), 9, 0);
return l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_380_, v___x_381_, v___x_382_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20____boxed(lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_();
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
return v_res_386_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_(void){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = lean_alloc_closure((void*)(l_String_reduceToByteArray___boxed), 9, 0);
v___x_388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
return v___x_388_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_390_; uint8_t v___x_391_; lean_object* v___x_392_; 
v___x_390_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_));
v___x_391_ = 0;
v___x_392_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_390_, v___x_391_, v___x_392_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22____boxed(lean_object* v_a_395_){
_start:
{
lean_object* v_res_396_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_();
v_res_396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_396_, 0, _res.v0);
}
return v_res_396_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_398_; uint8_t v___x_399_; lean_object* v___x_400_; 
v___x_398_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_));
v___x_399_ = 0;
v___x_400_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_);
return l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_398_, v___x_399_, v___x_400_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24____boxed(lean_object* v_a_403_){
_start:
{
lean_object* v_res_404_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24_();
v_res_404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_404_, 0, _res.v0);
}
return v_res_404_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Char(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_StringLitProof(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_LitValues(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_StringLitProof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Char(uint8_t builtin);
lean_object* initialize_Lean_Meta_StringLitProof(uint8_t builtin);
lean_object* initialize_Lean_Meta_LitValues(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_StringLitProof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray(builtin);
}
#ifdef __cplusplus
}
#endif
