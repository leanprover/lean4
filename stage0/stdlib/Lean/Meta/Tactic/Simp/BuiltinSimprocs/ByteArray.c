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
lean_object* l_Lean_Meta_Simp_addSimprocBuiltinAttr(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Meta_getByteArrayValue_x3f(lean_object*);
lean_object* l_Lean_Meta_mkByteArrayLitNeProof(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_evalNePropStep(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_registerBuiltinDSimproc(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Meta_Simp_evalEqPropStep(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Meta_Simp_registerBuiltinSimproc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_reduceEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_reduceEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_ByteArray_reduceEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_ByteArray_reduceEq___closed__0 = (const lean_object*)&l_ByteArray_reduceEq___closed__0_value;
static const lean_ctor_object l_ByteArray_reduceEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_reduceEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_ByteArray_reduceEq___closed__1 = (const lean_object*)&l_ByteArray_reduceEq___closed__1_value;
static const lean_ctor_object l_ByteArray_reduceEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_ByteArray_reduceEq___closed__2 = (const lean_object*)&l_ByteArray_reduceEq___closed__2_value;
LEAN_EXPORT lean_object* l_ByteArray_reduceEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_ByteArray_reduceNe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Ne"};
static const lean_object* l_ByteArray_reduceNe___closed__0 = (const lean_object*)&l_ByteArray_reduceNe___closed__0_value;
static const lean_ctor_object l_ByteArray_reduceNe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_ByteArray_reduceNe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 247, 70, 70, 118, 145, 235, 92)}};
static const lean_object* l_ByteArray_reduceNe___closed__1 = (const lean_object*)&l_ByteArray_reduceNe___closed__1_value;
LEAN_EXPORT lean_object* l_ByteArray_reduceNe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31____boxed(lean_object*);
static const lean_string_object l_ByteArray_reduceSize___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "size"};
static const lean_object* l_ByteArray_reduceSize___redArg___closed__0 = (const lean_object*)&l_ByteArray_reduceSize___redArg___closed__0_value;
static const lean_ctor_object l_ByteArray_reduceSize___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27__value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_ctor_object l_ByteArray_reduceSize___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_ByteArray_reduceSize___redArg___closed__1_value_aux_0),((lean_object*)&l_ByteArray_reduceSize___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(129, 200, 155, 24, 224, 213, 9, 243)}};
static const lean_object* l_ByteArray_reduceSize___redArg___closed__1 = (const lean_object*)&l_ByteArray_reduceSize___redArg___closed__1_value;
static const lean_ctor_object l_ByteArray_reduceSize___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_ByteArray_reduceSize___redArg___closed__2 = (const lean_object*)&l_ByteArray_reduceSize___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_ByteArray_reduceSize___redArg(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_reduceSize___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_reduceSize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_24_();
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
LEAN_EXPORT lean_object* l_String_reduceToByteArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_reduceToByteArray___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_reduceToByteArray(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24____boxed(lean_object*);
LEAN_EXPORT lean_object* l_ByteArray_reduceEq___lam__0(lean_object* v___x_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_10_, 0, v___x_1_);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceEq___lam__0___boxed(lean_object* v___x_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_ByteArray_reduceEq___lam__0(v___x_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_, v___y_18_);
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
LEAN_EXPORT lean_object* l_ByteArray_reduceEq(lean_object* v_e_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; uint8_t v___x_37_; 
v___x_35_ = ((lean_object*)(l_ByteArray_reduceEq___closed__1));
v___x_36_ = lean_unsigned_to_nat(3u);
v___x_37_ = l_Lean_Expr_isAppOfArity(v_e_26_, v___x_35_, v___x_36_);
if (v___x_37_ == 0)
{
lean_object* v___x_38_; lean_object* v___x_39_; 
lean_dec_ref(v_e_26_);
v___x_38_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
v___x_39_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
return v___x_39_;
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
lean_object* v_val_43_; lean_object* v___x_45_; uint8_t v_isShared_46_; uint8_t v_isSharedCheck_58_; 
v_val_43_ = lean_ctor_get(v___x_42_, 0);
v_isSharedCheck_58_ = !lean_is_exclusive(v___x_42_);
if (v_isSharedCheck_58_ == 0)
{
v___x_45_ = v___x_42_;
v_isShared_46_ = v_isSharedCheck_58_;
goto v_resetjp_44_;
}
else
{
lean_inc(v_val_43_);
lean_dec(v___x_42_);
v___x_45_ = lean_box(0);
v_isShared_46_ = v_isSharedCheck_58_;
goto v_resetjp_44_;
}
v_resetjp_44_:
{
lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_47_ = l_Lean_Expr_appArg_x21(v_e_26_);
v___x_48_ = l_Lean_Meta_getByteArrayValue_x3f(v___x_47_);
if (lean_obj_tag(v___x_48_) == 1)
{
lean_object* v_val_49_; uint8_t v___x_50_; lean_object* v___x_51_; lean_object* v___f_52_; lean_object* v___x_53_; 
lean_del_object(v___x_45_);
v_val_49_ = lean_ctor_get(v___x_48_, 0);
lean_inc(v_val_49_);
lean_dec_ref_known(v___x_48_, 1);
v___x_50_ = lean_sarray_dec_eq(v_val_43_, v_val_49_);
v___x_51_ = l_Lean_Meta_mkByteArrayLitNeProof(v_val_43_, v_val_49_);
v___f_52_ = lean_alloc_closure((void*)(l_ByteArray_reduceEq___lam__0___boxed), 9, 1);
lean_closure_set(v___f_52_, 0, v___x_51_);
v___x_53_ = l_Lean_Meta_Simp_evalEqPropStep(v_e_26_, v___x_50_, v___f_52_, v_a_27_, v_a_28_, v_a_29_, v_a_30_, v_a_31_, v_a_32_, v_a_33_);
return v___x_53_;
}
else
{
lean_object* v___x_54_; lean_object* v___x_56_; 
lean_dec(v___x_48_);
lean_dec(v_val_43_);
lean_dec_ref(v_e_26_);
v___x_54_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
if (v_isShared_46_ == 0)
{
lean_ctor_set_tag(v___x_45_, 0);
lean_ctor_set(v___x_45_, 0, v___x_54_);
v___x_56_ = v___x_45_;
goto v_reusejp_55_;
}
else
{
lean_object* v_reuseFailAlloc_57_; 
v_reuseFailAlloc_57_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_57_, 0, v___x_54_);
v___x_56_ = v_reuseFailAlloc_57_;
goto v_reusejp_55_;
}
v_reusejp_55_:
{
return v___x_56_;
}
}
}
}
else
{
lean_object* v___x_59_; lean_object* v___x_60_; 
lean_dec(v___x_42_);
lean_dec_ref(v_e_26_);
v___x_59_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
v___x_60_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_60_, 0, v___x_59_);
return v___x_60_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceEq___boxed(lean_object* v_e_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_ByteArray_reduceEq(v_e_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_);
lean_dec(v_a_68_);
lean_dec_ref(v_a_67_);
lean_dec(v_a_66_);
lean_dec_ref(v_a_65_);
lean_dec(v_a_64_);
lean_dec_ref(v_a_63_);
lean_dec(v_a_62_);
return v_res_70_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_94_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_));
v___x_95_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_));
v___x_96_ = lean_alloc_closure((void*)(l_ByteArray_reduceEq___boxed), 9, 0);
v___x_97_ = l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_94_, v___x_95_, v___x_96_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27____boxed(lean_object* v_a_98_){
_start:
{
lean_object* v_res_99_; 
v_res_99_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_();
return v_res_99_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_100_ = lean_alloc_closure((void*)(l_ByteArray_reduceEq___boxed), 9, 0);
v___x_101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_101_, 0, v___x_100_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_103_; uint8_t v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_103_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_));
v___x_104_ = 1;
v___x_105_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_);
v___x_106_ = l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_103_, v___x_104_, v___x_105_);
return v___x_106_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29____boxed(lean_object* v_a_107_){
_start:
{
lean_object* v_res_108_; 
v_res_108_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_();
return v_res_108_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_110_; uint8_t v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_110_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6___closed__2_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_));
v___x_111_ = 1;
v___x_112_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_);
v___x_113_ = l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_110_, v___x_111_, v___x_112_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31____boxed(lean_object* v_a_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31_();
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceNe(lean_object* v_e_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v___x_130_; 
v___x_128_ = ((lean_object*)(l_ByteArray_reduceNe___closed__1));
v___x_129_ = lean_unsigned_to_nat(3u);
v___x_130_ = l_Lean_Expr_isAppOfArity(v_e_119_, v___x_128_, v___x_129_);
if (v___x_130_ == 0)
{
lean_object* v___x_131_; lean_object* v___x_132_; 
lean_dec_ref(v_e_119_);
v___x_131_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
v___x_132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_132_, 0, v___x_131_);
return v___x_132_;
}
else
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_133_ = l_Lean_Expr_appFn_x21(v_e_119_);
v___x_134_ = l_Lean_Expr_appArg_x21(v___x_133_);
lean_dec_ref(v___x_133_);
v___x_135_ = l_Lean_Meta_getByteArrayValue_x3f(v___x_134_);
if (lean_obj_tag(v___x_135_) == 1)
{
lean_object* v_val_136_; lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_154_; 
v_val_136_ = lean_ctor_get(v___x_135_, 0);
v_isSharedCheck_154_ = !lean_is_exclusive(v___x_135_);
if (v_isSharedCheck_154_ == 0)
{
v___x_138_ = v___x_135_;
v_isShared_139_ = v_isSharedCheck_154_;
goto v_resetjp_137_;
}
else
{
lean_inc(v_val_136_);
lean_dec(v___x_135_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_154_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_140_ = l_Lean_Expr_appArg_x21(v_e_119_);
v___x_141_ = l_Lean_Meta_getByteArrayValue_x3f(v___x_140_);
if (lean_obj_tag(v___x_141_) == 1)
{
lean_object* v_val_142_; uint8_t v___y_144_; uint8_t v___x_148_; 
lean_del_object(v___x_138_);
v_val_142_ = lean_ctor_get(v___x_141_, 0);
lean_inc(v_val_142_);
lean_dec_ref_known(v___x_141_, 1);
v___x_148_ = lean_sarray_dec_eq(v_val_136_, v_val_142_);
if (v___x_148_ == 0)
{
v___y_144_ = v___x_130_;
goto v___jp_143_;
}
else
{
uint8_t v___x_149_; 
v___x_149_ = 0;
v___y_144_ = v___x_149_;
goto v___jp_143_;
}
v___jp_143_:
{
lean_object* v___x_145_; lean_object* v___f_146_; lean_object* v___x_147_; 
v___x_145_ = l_Lean_Meta_mkByteArrayLitNeProof(v_val_136_, v_val_142_);
v___f_146_ = lean_alloc_closure((void*)(l_ByteArray_reduceEq___lam__0___boxed), 9, 1);
lean_closure_set(v___f_146_, 0, v___x_145_);
v___x_147_ = l_Lean_Meta_Simp_evalNePropStep(v_e_119_, v___y_144_, v___f_146_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_, v_a_126_);
return v___x_147_;
}
}
else
{
lean_object* v___x_150_; lean_object* v___x_152_; 
lean_dec(v___x_141_);
lean_dec(v_val_136_);
lean_dec_ref(v_e_119_);
v___x_150_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
if (v_isShared_139_ == 0)
{
lean_ctor_set_tag(v___x_138_, 0);
lean_ctor_set(v___x_138_, 0, v___x_150_);
v___x_152_ = v___x_138_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v___x_150_);
v___x_152_ = v_reuseFailAlloc_153_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
return v___x_152_;
}
}
}
}
else
{
lean_object* v___x_155_; lean_object* v___x_156_; 
lean_dec(v___x_135_);
lean_dec_ref(v_e_119_);
v___x_155_ = ((lean_object*)(l_ByteArray_reduceEq___closed__2));
v___x_156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
return v___x_156_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceNe___boxed(lean_object* v_e_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = l_ByteArray_reduceNe(v_e_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_);
lean_dec(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec_ref(v_a_161_);
lean_dec(v_a_160_);
lean_dec_ref(v_a_159_);
lean_dec(v_a_158_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_(){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_189_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_));
v___x_190_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__5_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_));
v___x_191_ = lean_alloc_closure((void*)(l_ByteArray_reduceNe___boxed), 9, 0);
v___x_192_ = l_Lean_Meta_Simp_registerBuiltinSimproc(v___x_189_, v___x_190_, v___x_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27____boxed(lean_object* v_a_193_){
_start:
{
lean_object* v_res_194_; 
v_res_194_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_();
return v_res_194_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_(void){
_start:
{
lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_195_ = lean_alloc_closure((void*)(l_ByteArray_reduceNe___boxed), 9, 0);
v___x_196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_196_, 0, v___x_195_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_(){
_start:
{
lean_object* v___x_198_; uint8_t v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_198_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_));
v___x_199_ = 1;
v___x_200_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_);
v___x_201_ = l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_198_, v___x_199_, v___x_200_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29____boxed(lean_object* v_a_202_){
_start:
{
lean_object* v_res_203_; 
v_res_203_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_();
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31_(){
_start:
{
lean_object* v___x_205_; uint8_t v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_205_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_));
v___x_206_ = 1;
v___x_207_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_);
v___x_208_ = l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_205_, v___x_206_, v___x_207_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31____boxed(lean_object* v_a_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31_();
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceSize___redArg(lean_object* v_e_217_){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; uint8_t v___x_221_; 
v___x_219_ = ((lean_object*)(l_ByteArray_reduceSize___redArg___closed__1));
v___x_220_ = lean_unsigned_to_nat(1u);
v___x_221_ = l_Lean_Expr_isAppOfArity(v_e_217_, v___x_219_, v___x_220_);
if (v___x_221_ == 0)
{
lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_222_ = ((lean_object*)(l_ByteArray_reduceSize___redArg___closed__2));
v___x_223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
return v___x_223_;
}
else
{
lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_224_ = l_Lean_Expr_appArg_x21(v_e_217_);
v___x_225_ = l_Lean_Meta_getByteArrayValue_x3f(v___x_224_);
if (lean_obj_tag(v___x_225_) == 1)
{
lean_object* v_val_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_236_; 
v_val_226_ = lean_ctor_get(v___x_225_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_225_);
if (v_isSharedCheck_236_ == 0)
{
v___x_228_ = v___x_225_;
v_isShared_229_ = v_isSharedCheck_236_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_val_226_);
lean_dec(v___x_225_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_236_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_233_; 
v___x_230_ = lean_byte_array_size(v_val_226_);
lean_dec(v_val_226_);
v___x_231_ = l_Lean_mkNatLit(v___x_230_);
if (v_isShared_229_ == 0)
{
lean_ctor_set_tag(v___x_228_, 0);
lean_ctor_set(v___x_228_, 0, v___x_231_);
v___x_233_ = v___x_228_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_231_);
v___x_233_ = v_reuseFailAlloc_235_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_234_; 
v___x_234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_234_, 0, v___x_233_);
return v___x_234_;
}
}
}
else
{
lean_object* v___x_237_; lean_object* v___x_238_; 
lean_dec(v___x_225_);
v___x_237_ = ((lean_object*)(l_ByteArray_reduceSize___redArg___closed__2));
v___x_238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
return v___x_238_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceSize___redArg___boxed(lean_object* v_e_239_, lean_object* v_a_240_){
_start:
{
lean_object* v_res_241_; 
v_res_241_ = l_ByteArray_reduceSize___redArg(v_e_239_);
lean_dec_ref(v_e_239_);
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceSize(lean_object* v_e_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = l_ByteArray_reduceSize___redArg(v_e_242_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l_ByteArray_reduceSize___boxed(lean_object* v_e_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_ByteArray_reduceSize(v_e_252_, v_a_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_);
lean_dec(v_a_259_);
lean_dec_ref(v_a_258_);
lean_dec(v_a_257_);
lean_dec_ref(v_a_256_);
lean_dec(v_a_255_);
lean_dec_ref(v_a_254_);
lean_dec(v_a_253_);
lean_dec_ref(v_e_252_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_(){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_276_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_));
v___x_277_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__3_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_));
v___x_278_ = lean_alloc_closure((void*)(l_ByteArray_reduceSize___boxed), 9, 0);
v___x_279_ = l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_276_, v___x_277_, v___x_278_);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20____boxed(lean_object* v_a_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_();
return v_res_281_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_(void){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = lean_alloc_closure((void*)(l_ByteArray_reduceSize___boxed), 9, 0);
v___x_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_283_, 0, v___x_282_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_285_; uint8_t v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_285_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_));
v___x_286_ = 1;
v___x_287_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_);
v___x_288_ = l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_285_, v___x_286_, v___x_287_);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22____boxed(lean_object* v_a_289_){
_start:
{
lean_object* v_res_290_; 
v_res_290_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_();
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_292_; uint8_t v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_292_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_));
v___x_293_ = 1;
v___x_294_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_);
v___x_295_ = l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_292_, v___x_293_, v___x_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_24____boxed(lean_object* v_a_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_24_();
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
LEAN_EXPORT lean_object* l_String_reduceToByteArray___redArg(lean_object* v_e_312_){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_314_ = ((lean_object*)(l_String_reduceToByteArray___redArg___closed__2));
v___x_315_ = lean_unsigned_to_nat(1u);
v___x_316_ = l_Lean_Expr_isAppOfArity(v_e_312_, v___x_314_, v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = ((lean_object*)(l_ByteArray_reduceSize___redArg___closed__2));
v___x_318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
return v___x_318_;
}
else
{
lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_319_ = l_Lean_Expr_appArg_x21(v_e_312_);
v___x_320_ = l_Lean_Meta_getStringValue_x3f(v___x_319_);
if (lean_obj_tag(v___x_320_) == 1)
{
lean_object* v_val_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_339_; 
v_val_321_ = lean_ctor_get(v___x_320_, 0);
v_isSharedCheck_339_ = !lean_is_exclusive(v___x_320_);
if (v_isSharedCheck_339_ == 0)
{
v___x_323_ = v___x_320_;
v_isShared_324_ = v_isSharedCheck_339_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_val_321_);
lean_dec(v___x_320_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_339_;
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
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_331_ = l_Lean_Expr_lit___override(v___x_330_);
v___x_332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_332_, 0, v___x_331_);
v___x_333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_333_, 0, v___x_332_);
return v___x_333_;
}
}
else
{
lean_object* v___x_335_; lean_object* v___x_337_; 
lean_dec(v_val_321_);
v___x_335_ = lean_obj_once(&l_String_reduceToByteArray___redArg___closed__6, &l_String_reduceToByteArray___redArg___closed__6_once, _init_l_String_reduceToByteArray___redArg___closed__6);
if (v_isShared_324_ == 0)
{
lean_ctor_set_tag(v___x_323_, 0);
lean_ctor_set(v___x_323_, 0, v___x_335_);
v___x_337_ = v___x_323_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v___x_335_);
v___x_337_ = v_reuseFailAlloc_338_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
return v___x_337_;
}
}
}
}
else
{
lean_object* v___x_340_; lean_object* v___x_341_; 
lean_dec(v___x_320_);
v___x_340_ = ((lean_object*)(l_ByteArray_reduceSize___redArg___closed__2));
v___x_341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
return v___x_341_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_reduceToByteArray___redArg___boxed(lean_object* v_e_342_, lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l_String_reduceToByteArray___redArg(v_e_342_);
lean_dec_ref(v_e_342_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_String_reduceToByteArray(lean_object* v_e_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
lean_object* v___x_354_; 
v___x_354_ = l_String_reduceToByteArray___redArg(v_e_345_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_String_reduceToByteArray___boxed(lean_object* v_e_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l_String_reduceToByteArray(v_e_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_);
lean_dec(v_a_362_);
lean_dec_ref(v_a_361_);
lean_dec(v_a_360_);
lean_dec_ref(v_a_359_);
lean_dec(v_a_358_);
lean_dec_ref(v_a_357_);
lean_dec(v_a_356_);
lean_dec_ref(v_e_355_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_(){
_start:
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_381_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_));
v___x_382_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__4_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_));
v___x_383_ = lean_alloc_closure((void*)(l_String_reduceToByteArray___boxed), 9, 0);
v___x_384_ = l_Lean_Meta_Simp_registerBuiltinDSimproc(v___x_381_, v___x_382_, v___x_383_);
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20____boxed(lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_();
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_(){
_start:
{
lean_object* v___x_390_; uint8_t v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_390_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_));
v___x_391_ = 0;
v___x_392_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_);
v___x_393_ = l_Lean_Meta_Simp_addSimprocBuiltinAttr(v___x_390_, v___x_391_, v___x_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22____boxed(lean_object* v_a_394_){
_start:
{
lean_object* v_res_395_; 
v_res_395_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_();
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24_(){
_start:
{
lean_object* v___x_397_; uint8_t v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_397_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24___closed__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_));
v___x_398_ = 0;
v___x_399_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_, &l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22__once, _init_l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1___closed__0_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_);
v___x_400_ = l_Lean_Meta_Simp_addSEvalprocBuiltinAttr(v___x_397_, v___x_398_, v___x_399_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24____boxed(lean_object* v_a_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24_();
return v_res_402_;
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
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceEq_declare__6_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_27_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_29_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceEq___regBuiltin_ByteArray_reduceEq_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_2806030081____hygCtx___hyg_31_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceNe_declare__11_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_27_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_29_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceNe___regBuiltin_ByteArray_reduceNe_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_4094441032____hygCtx___hyg_31_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_ByteArray_reduceSize_declare__16_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_20_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_22_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__ByteArray_reduceSize___regBuiltin_ByteArray_reduceSize_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_414078356____hygCtx___hyg_24_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0____regBuiltin_String_reduceToByteArray_declare__24_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_20_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_22_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_0__String_reduceToByteArray___regBuiltin_String_reduceToByteArray_declare__1_00___x40_Lean_Meta_Tactic_Simp_BuiltinSimprocs_ByteArray_1855916189____hygCtx___hyg_24_();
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
