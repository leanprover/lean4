// Lean compiler output
// Module: Lean.Meta.NatInstTesters
// Imports: public import Lean.Meta.Basic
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
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
extern lean_object* l_Lean_Nat_mkInstHMul;
struct lean_results_1 l_Lean_Meta_isDefEqI(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Nat_mkInstLE;
extern lean_object* l_Lean_Nat_mkInstHAdd;
extern lean_object* l_Lean_Nat_mkInstLT;
extern lean_object* l_Lean_Nat_mkInstAdd;
extern lean_object* l_Lean_Nat_mkInstMul;
static const lean_string_object l_Lean_Meta_Structural_isInstOfNatNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "instOfNatNat"};
static const lean_object* l_Lean_Meta_Structural_isInstOfNatNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstOfNatNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstOfNatNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstOfNatNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(217, 8, 172, 44, 179, 254, 147, 95)}};
static const lean_object* l_Lean_Meta_Structural_isInstOfNatNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstOfNatNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstOfNatNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstOfNatNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstOfNatNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstOfNatNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstAddNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instAddNat"};
static const lean_object* l_Lean_Meta_Structural_isInstAddNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstAddNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstAddNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstAddNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(228, 164, 175, 25, 228, 165, 175, 183)}};
static const lean_object* l_Lean_Meta_Structural_isInstAddNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstAddNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAddNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAddNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAddNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAddNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstSubNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instSubNat"};
static const lean_object* l_Lean_Meta_Structural_isInstSubNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstSubNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstSubNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstSubNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 126, 242, 252, 139, 96, 73, 92)}};
static const lean_object* l_Lean_Meta_Structural_isInstSubNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstSubNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstSubNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstSubNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstSubNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstSubNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstMulNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instMulNat"};
static const lean_object* l_Lean_Meta_Structural_isInstMulNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstMulNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstMulNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstMulNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(251, 250, 177, 143, 4, 122, 150, 94)}};
static const lean_object* l_Lean_Meta_Structural_isInstMulNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstMulNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstMulNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstMulNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstMulNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstMulNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstDivNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Meta_Structural_isInstDivNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstDivNat___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Structural_isInstDivNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instDiv"};
static const lean_object* l_Lean_Meta_Structural_isInstDivNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstDivNat___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstDivNat___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstDivNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstDivNat___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstDivNat___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstDivNat___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(164, 220, 27, 244, 214, 254, 46, 170)}};
static const lean_object* l_Lean_Meta_Structural_isInstDivNat___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Structural_isInstDivNat___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDivNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDivNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDivNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDivNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstModNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instMod"};
static const lean_object* l_Lean_Meta_Structural_isInstModNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstModNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstModNat___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstDivNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstModNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstModNat___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstModNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 28, 178, 185, 13, 18, 77, 86)}};
static const lean_object* l_Lean_Meta_Structural_isInstModNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstModNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstModNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstModNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstModNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstModNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstNatPowNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "instNatPowNat"};
static const lean_object* l_Lean_Meta_Structural_isInstNatPowNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstNatPowNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstNatPowNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstNatPowNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(151, 252, 138, 245, 102, 141, 87, 126)}};
static const lean_object* l_Lean_Meta_Structural_isInstNatPowNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstNatPowNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNatPowNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNatPowNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNatPowNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNatPowNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstPowNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instPowNat"};
static const lean_object* l_Lean_Meta_Structural_isInstPowNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstPowNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstPowNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstPowNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(173, 228, 103, 52, 5, 80, 7, 4)}};
static const lean_object* l_Lean_Meta_Structural_isInstPowNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstPowNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstPowNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstPowNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstPowNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstPowNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHAddNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHAdd"};
static const lean_object* l_Lean_Meta_Structural_isInstHAddNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHAddNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHAddNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHAddNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 81, 239, 34, 203, 244, 36, 133)}};
static const lean_object* l_Lean_Meta_Structural_isInstHAddNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHAddNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAddNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAddNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAddNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAddNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHSubNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHSub"};
static const lean_object* l_Lean_Meta_Structural_isInstHSubNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHSubNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHSubNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHSubNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 225, 92, 14, 170, 61, 170, 140)}};
static const lean_object* l_Lean_Meta_Structural_isInstHSubNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHSubNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHSubNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHSubNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHSubNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHSubNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHMulNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMul"};
static const lean_object* l_Lean_Meta_Structural_isInstHMulNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHMulNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHMulNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHMulNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 107, 107, 59, 202, 230, 169, 251)}};
static const lean_object* l_Lean_Meta_Structural_isInstHMulNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHMulNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHMulNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHMulNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHMulNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHMulNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHDivNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHDiv"};
static const lean_object* l_Lean_Meta_Structural_isInstHDivNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHDivNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHDivNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHDivNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 70, 113, 198, 157, 211, 131, 18)}};
static const lean_object* l_Lean_Meta_Structural_isInstHDivNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHDivNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHDivNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHDivNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHDivNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHDivNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHModNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMod"};
static const lean_object* l_Lean_Meta_Structural_isInstHModNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHModNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHModNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHModNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 7, 29, 140, 31, 32, 204, 87)}};
static const lean_object* l_Lean_Meta_Structural_isInstHModNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHModNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHModNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHModNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHModNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHModNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHPowNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHPow"};
static const lean_object* l_Lean_Meta_Structural_isInstHPowNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHPowNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHPowNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHPowNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 197, 76, 235, 199, 0, 254, 199)}};
static const lean_object* l_Lean_Meta_Structural_isInstHPowNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHPowNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHPowNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHPowNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHPowNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHPowNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstLTNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLTNat"};
static const lean_object* l_Lean_Meta_Structural_isInstLTNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstLTNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstLTNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstLTNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 27, 201, 217, 48, 203, 85, 203)}};
static const lean_object* l_Lean_Meta_Structural_isInstLTNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstLTNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLTNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLTNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLTNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLTNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstLENat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLENat"};
static const lean_object* l_Lean_Meta_Structural_isInstLENat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstLENat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstLENat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstLENat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 47, 64, 46, 87, 101, 57, 105)}};
static const lean_object* l_Lean_Meta_Structural_isInstLENat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstLENat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLENat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLENat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLENat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLENat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstDvdNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instDvd"};
static const lean_object* l_Lean_Meta_Structural_isInstDvdNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstDvdNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstDvdNat___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstDivNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstDvdNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstDvdNat___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstDvdNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(154, 210, 229, 77, 176, 177, 112, 145)}};
static const lean_object* l_Lean_Meta_Structural_isInstDvdNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstDvdNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDvdNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDvdNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDvdNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDvdNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstAndOpNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instAndOp"};
static const lean_object* l_Lean_Meta_Structural_isInstAndOpNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstAndOpNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstAndOpNat___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstDivNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstAndOpNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstAndOpNat___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstAndOpNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 213, 171, 194, 19, 60, 153, 32)}};
static const lean_object* l_Lean_Meta_Structural_isInstAndOpNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstAndOpNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAndOpNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAndOpNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAndOpNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAndOpNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHAndNat___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "instHAndOfAndOp"};
static const lean_object* l_Lean_Meta_Structural_isInstHAndNat___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHAndNat___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHAndNat___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHAndNat___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 130, 4, 53, 248, 235, 50, 226)}};
static const lean_object* l_Lean_Meta_Structural_isInstHAndNat___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHAndNat___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAndNat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAndNat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAndNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAndNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstAddNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstAddNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstHAddNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstHAddNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstMulNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstMulNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstHMulNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstHMulNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstLTNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstLTNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstLENat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstLENat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstOfNatNat___redArg(lean_object* v_e_4_, lean_object* v_a_5_){
_start:
{
lean_object* v___y_11_; uint8_t v___y_12_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_4_, v_a_5_);
v___y_11_ = _res.v0;
v___y_12_ = _res.v1;
}
if (v___y_12_ == 0)
{
lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_13_ = l_Lean_Expr_cleanupAnnotations(v___y_11_);
lean_dec(v___y_11_);
v___x_14_ = l_Lean_Expr_isApp(v___x_13_);
if (v___x_14_ == 0)
{
lean_dec_ref(v___x_13_);
goto v___jp_7_;
}
else
{
lean_object* v___x_15_; lean_object* v___x_16_; uint8_t v___x_17_; 
v___x_15_ = l_Lean_Expr_appFnCleanup___redArg(v___x_13_);
lean_dec_ref(v___x_13_);
v___x_16_ = ((lean_object*)(l_Lean_Meta_Structural_isInstOfNatNat___redArg___closed__1));
v___x_17_ = l_Lean_Expr_isConstOf(v___x_15_, v___x_16_);
lean_dec_ref(v___x_15_);
if (v___x_17_ == 0)
{
goto v___jp_7_;
}
else
{
uint8_t v_tag_18_; lean_object* v___x_19_; 
v_tag_18_ = 0;
v___x_19_ = lean_box(v___x_17_);
struct lean_results_1 _res = {v___x_19_, v_tag_18_};
return _res;
}
}
}
else
{
uint8_t v_tag_20_; 
v_tag_20_ = 1;
struct lean_results_1 _res = {v___y_11_, v_tag_20_};
return _res;
}
v___jp_7_:
{
uint8_t v___x_8_; uint8_t v_tag_9_; lean_object* v___x_10_; 
v___x_8_ = 0;
v_tag_9_ = 0;
v___x_10_ = lean_box(v___x_8_);
struct lean_results_1 _res = {v___x_10_, v_tag_9_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstOfNatNat___redArg___boxed(lean_object* v_e_21_, lean_object* v_a_22_, lean_object* v_a_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstOfNatNat___redArg(v_e_21_, v_a_22_);
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
lean_dec(v_a_22_);
return v_res_24_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstOfNatNat(lean_object* v_e_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
return l_Lean_Meta_Structural_isInstOfNatNat___redArg(v_e_25_, v_a_27_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstOfNatNat___boxed(lean_object* v_e_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_){
_start:
{
lean_object* v_res_39_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstOfNatNat(v_e_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
v_res_39_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_39_, 0, _res.v0);
}
lean_dec(v_a_37_);
lean_dec_ref(v_a_36_);
lean_dec(v_a_35_);
lean_dec_ref(v_a_34_);
return v_res_39_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAddNat___redArg(lean_object* v_e_43_, lean_object* v_a_44_){
_start:
{
lean_object* v___y_46_; uint8_t v___y_47_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_43_, v_a_44_);
v___y_46_ = _res.v0;
v___y_47_ = _res.v1;
}
if (v___y_47_ == 0)
{
lean_object* v___x_48_; lean_object* v___x_49_; uint8_t v___x_50_; uint8_t v_tag_51_; lean_object* v___x_52_; 
v___x_48_ = l_Lean_Expr_cleanupAnnotations(v___y_46_);
lean_dec(v___y_46_);
v___x_49_ = ((lean_object*)(l_Lean_Meta_Structural_isInstAddNat___redArg___closed__1));
v___x_50_ = l_Lean_Expr_isConstOf(v___x_48_, v___x_49_);
lean_dec_ref(v___x_48_);
v_tag_51_ = 0;
v___x_52_ = lean_box(v___x_50_);
struct lean_results_1 _res = {v___x_52_, v_tag_51_};
return _res;
}
else
{
uint8_t v_tag_53_; 
v_tag_53_ = 1;
struct lean_results_1 _res = {v___y_46_, v_tag_53_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAddNat___redArg___boxed(lean_object* v_e_54_, lean_object* v_a_55_, lean_object* v_a_56_){
_start:
{
lean_object* v_res_57_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstAddNat___redArg(v_e_54_, v_a_55_);
v_res_57_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_57_, 0, _res.v0);
}
lean_dec(v_a_55_);
return v_res_57_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAddNat(lean_object* v_e_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_){
_start:
{
return l_Lean_Meta_Structural_isInstAddNat___redArg(v_e_58_, v_a_60_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAddNat___boxed(lean_object* v_e_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_){
_start:
{
lean_object* v_res_72_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstAddNat(v_e_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_);
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
lean_dec(v_a_70_);
lean_dec_ref(v_a_69_);
lean_dec(v_a_68_);
lean_dec_ref(v_a_67_);
return v_res_72_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstSubNat___redArg(lean_object* v_e_76_, lean_object* v_a_77_){
_start:
{
lean_object* v___y_79_; uint8_t v___y_80_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_76_, v_a_77_);
v___y_79_ = _res.v0;
v___y_80_ = _res.v1;
}
if (v___y_80_ == 0)
{
lean_object* v___x_81_; lean_object* v___x_82_; uint8_t v___x_83_; uint8_t v_tag_84_; lean_object* v___x_85_; 
v___x_81_ = l_Lean_Expr_cleanupAnnotations(v___y_79_);
lean_dec(v___y_79_);
v___x_82_ = ((lean_object*)(l_Lean_Meta_Structural_isInstSubNat___redArg___closed__1));
v___x_83_ = l_Lean_Expr_isConstOf(v___x_81_, v___x_82_);
lean_dec_ref(v___x_81_);
v_tag_84_ = 0;
v___x_85_ = lean_box(v___x_83_);
struct lean_results_1 _res = {v___x_85_, v_tag_84_};
return _res;
}
else
{
uint8_t v_tag_86_; 
v_tag_86_ = 1;
struct lean_results_1 _res = {v___y_79_, v_tag_86_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstSubNat___redArg___boxed(lean_object* v_e_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstSubNat___redArg(v_e_87_, v_a_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v_a_88_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstSubNat(lean_object* v_e_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_){
_start:
{
return l_Lean_Meta_Structural_isInstSubNat___redArg(v_e_91_, v_a_93_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstSubNat___boxed(lean_object* v_e_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_){
_start:
{
lean_object* v_res_105_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstSubNat(v_e_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_);
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
lean_dec(v_a_103_);
lean_dec_ref(v_a_102_);
lean_dec(v_a_101_);
lean_dec_ref(v_a_100_);
return v_res_105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstMulNat___redArg(lean_object* v_e_109_, lean_object* v_a_110_){
_start:
{
lean_object* v___y_112_; uint8_t v___y_113_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_109_, v_a_110_);
v___y_112_ = _res.v0;
v___y_113_ = _res.v1;
}
if (v___y_113_ == 0)
{
lean_object* v___x_114_; lean_object* v___x_115_; uint8_t v___x_116_; uint8_t v_tag_117_; lean_object* v___x_118_; 
v___x_114_ = l_Lean_Expr_cleanupAnnotations(v___y_112_);
lean_dec(v___y_112_);
v___x_115_ = ((lean_object*)(l_Lean_Meta_Structural_isInstMulNat___redArg___closed__1));
v___x_116_ = l_Lean_Expr_isConstOf(v___x_114_, v___x_115_);
lean_dec_ref(v___x_114_);
v_tag_117_ = 0;
v___x_118_ = lean_box(v___x_116_);
struct lean_results_1 _res = {v___x_118_, v_tag_117_};
return _res;
}
else
{
uint8_t v_tag_119_; 
v_tag_119_ = 1;
struct lean_results_1 _res = {v___y_112_, v_tag_119_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstMulNat___redArg___boxed(lean_object* v_e_120_, lean_object* v_a_121_, lean_object* v_a_122_){
_start:
{
lean_object* v_res_123_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstMulNat___redArg(v_e_120_, v_a_121_);
v_res_123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_123_, 0, _res.v0);
}
lean_dec(v_a_121_);
return v_res_123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstMulNat(lean_object* v_e_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_){
_start:
{
return l_Lean_Meta_Structural_isInstMulNat___redArg(v_e_124_, v_a_126_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstMulNat___boxed(lean_object* v_e_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v_res_138_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstMulNat(v_e_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v_res_138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_138_, 0, _res.v0);
}
lean_dec(v_a_136_);
lean_dec_ref(v_a_135_);
lean_dec(v_a_134_);
lean_dec_ref(v_a_133_);
return v_res_138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDivNat___redArg(lean_object* v_e_144_, lean_object* v_a_145_){
_start:
{
lean_object* v___y_147_; uint8_t v___y_148_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_144_, v_a_145_);
v___y_147_ = _res.v0;
v___y_148_ = _res.v1;
}
if (v___y_148_ == 0)
{
lean_object* v___x_149_; lean_object* v___x_150_; uint8_t v___x_151_; uint8_t v_tag_152_; lean_object* v___x_153_; 
v___x_149_ = l_Lean_Expr_cleanupAnnotations(v___y_147_);
lean_dec(v___y_147_);
v___x_150_ = ((lean_object*)(l_Lean_Meta_Structural_isInstDivNat___redArg___closed__2));
v___x_151_ = l_Lean_Expr_isConstOf(v___x_149_, v___x_150_);
lean_dec_ref(v___x_149_);
v_tag_152_ = 0;
v___x_153_ = lean_box(v___x_151_);
struct lean_results_1 _res = {v___x_153_, v_tag_152_};
return _res;
}
else
{
uint8_t v_tag_154_; 
v_tag_154_ = 1;
struct lean_results_1 _res = {v___y_147_, v_tag_154_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDivNat___redArg___boxed(lean_object* v_e_155_, lean_object* v_a_156_, lean_object* v_a_157_){
_start:
{
lean_object* v_res_158_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDivNat___redArg(v_e_155_, v_a_156_);
v_res_158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_158_, 0, _res.v0);
}
lean_dec(v_a_156_);
return v_res_158_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDivNat(lean_object* v_e_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_){
_start:
{
return l_Lean_Meta_Structural_isInstDivNat___redArg(v_e_159_, v_a_161_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDivNat___boxed(lean_object* v_e_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
lean_object* v_res_173_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDivNat(v_e_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_);
v_res_173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_173_, 0, _res.v0);
}
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
lean_dec(v_a_169_);
lean_dec_ref(v_a_168_);
return v_res_173_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstModNat___redArg(lean_object* v_e_178_, lean_object* v_a_179_){
_start:
{
lean_object* v___y_181_; uint8_t v___y_182_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_178_, v_a_179_);
v___y_181_ = _res.v0;
v___y_182_ = _res.v1;
}
if (v___y_182_ == 0)
{
lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; uint8_t v_tag_186_; lean_object* v___x_187_; 
v___x_183_ = l_Lean_Expr_cleanupAnnotations(v___y_181_);
lean_dec(v___y_181_);
v___x_184_ = ((lean_object*)(l_Lean_Meta_Structural_isInstModNat___redArg___closed__1));
v___x_185_ = l_Lean_Expr_isConstOf(v___x_183_, v___x_184_);
lean_dec_ref(v___x_183_);
v_tag_186_ = 0;
v___x_187_ = lean_box(v___x_185_);
struct lean_results_1 _res = {v___x_187_, v_tag_186_};
return _res;
}
else
{
uint8_t v_tag_188_; 
v_tag_188_ = 1;
struct lean_results_1 _res = {v___y_181_, v_tag_188_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstModNat___redArg___boxed(lean_object* v_e_189_, lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v_res_192_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstModNat___redArg(v_e_189_, v_a_190_);
v_res_192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_192_, 0, _res.v0);
}
lean_dec(v_a_190_);
return v_res_192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstModNat(lean_object* v_e_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_){
_start:
{
return l_Lean_Meta_Structural_isInstModNat___redArg(v_e_193_, v_a_195_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstModNat___boxed(lean_object* v_e_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_){
_start:
{
lean_object* v_res_207_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstModNat(v_e_201_, v_a_202_, v_a_203_, v_a_204_, v_a_205_);
v_res_207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_207_, 0, _res.v0);
}
lean_dec(v_a_205_);
lean_dec_ref(v_a_204_);
lean_dec(v_a_203_);
lean_dec_ref(v_a_202_);
return v_res_207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNatPowNat___redArg(lean_object* v_e_211_, lean_object* v_a_212_){
_start:
{
lean_object* v___y_214_; uint8_t v___y_215_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_211_, v_a_212_);
v___y_214_ = _res.v0;
v___y_215_ = _res.v1;
}
if (v___y_215_ == 0)
{
lean_object* v___x_216_; lean_object* v___x_217_; uint8_t v___x_218_; uint8_t v_tag_219_; lean_object* v___x_220_; 
v___x_216_ = l_Lean_Expr_cleanupAnnotations(v___y_214_);
lean_dec(v___y_214_);
v___x_217_ = ((lean_object*)(l_Lean_Meta_Structural_isInstNatPowNat___redArg___closed__1));
v___x_218_ = l_Lean_Expr_isConstOf(v___x_216_, v___x_217_);
lean_dec_ref(v___x_216_);
v_tag_219_ = 0;
v___x_220_ = lean_box(v___x_218_);
struct lean_results_1 _res = {v___x_220_, v_tag_219_};
return _res;
}
else
{
uint8_t v_tag_221_; 
v_tag_221_ = 1;
struct lean_results_1 _res = {v___y_214_, v_tag_221_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNatPowNat___redArg___boxed(lean_object* v_e_222_, lean_object* v_a_223_, lean_object* v_a_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstNatPowNat___redArg(v_e_222_, v_a_223_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
lean_dec(v_a_223_);
return v_res_225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNatPowNat(lean_object* v_e_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_){
_start:
{
return l_Lean_Meta_Structural_isInstNatPowNat___redArg(v_e_226_, v_a_228_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNatPowNat___boxed(lean_object* v_e_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v_res_240_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstNatPowNat(v_e_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec(v_a_238_);
lean_dec_ref(v_a_237_);
lean_dec(v_a_236_);
lean_dec_ref(v_a_235_);
return v_res_240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstPowNat___redArg(lean_object* v_e_244_, lean_object* v_a_245_){
_start:
{
lean_object* v___y_251_; uint8_t v___y_252_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_244_, v_a_245_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
if (v___y_252_ == 0)
{
lean_object* v___x_253_; uint8_t v___x_254_; 
v___x_253_ = l_Lean_Expr_cleanupAnnotations(v___y_251_);
lean_dec(v___y_251_);
v___x_254_ = l_Lean_Expr_isApp(v___x_253_);
if (v___x_254_ == 0)
{
lean_dec_ref(v___x_253_);
goto v___jp_247_;
}
else
{
lean_object* v___x_255_; uint8_t v___x_256_; 
v___x_255_ = l_Lean_Expr_appFnCleanup___redArg(v___x_253_);
v___x_256_ = l_Lean_Expr_isApp(v___x_255_);
if (v___x_256_ == 0)
{
lean_dec_ref(v___x_255_);
lean_dec_ref(v___x_253_);
goto v___jp_247_;
}
else
{
lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_257_ = l_Lean_Expr_appFnCleanup___redArg(v___x_255_);
lean_dec_ref(v___x_255_);
v___x_258_ = ((lean_object*)(l_Lean_Meta_Structural_isInstPowNat___redArg___closed__1));
v___x_259_ = l_Lean_Expr_isConstOf(v___x_257_, v___x_258_);
lean_dec_ref(v___x_257_);
if (v___x_259_ == 0)
{
lean_dec_ref(v___x_253_);
goto v___jp_247_;
}
else
{
lean_object* v_arg_260_; 
v_arg_260_ = lean_ctor_get(v___x_253_, 1);
lean_inc_ref(v_arg_260_);
lean_dec_ref(v___x_253_);
return l_Lean_Meta_Structural_isInstNatPowNat___redArg(v_arg_260_, v_a_245_);
}
}
}
}
else
{
uint8_t v_tag_263_; 
v_tag_263_ = 1;
struct lean_results_1 _res = {v___y_251_, v_tag_263_};
return _res;
}
v___jp_247_:
{
uint8_t v___x_248_; uint8_t v_tag_249_; lean_object* v___x_250_; 
v___x_248_ = 0;
v_tag_249_ = 0;
v___x_250_ = lean_box(v___x_248_);
struct lean_results_1 _res = {v___x_250_, v_tag_249_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstPowNat___redArg___boxed(lean_object* v_e_264_, lean_object* v_a_265_, lean_object* v_a_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstPowNat___redArg(v_e_264_, v_a_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v_a_265_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstPowNat(lean_object* v_e_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_){
_start:
{
return l_Lean_Meta_Structural_isInstPowNat___redArg(v_e_268_, v_a_270_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstPowNat___boxed(lean_object* v_e_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_){
_start:
{
lean_object* v_res_282_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstPowNat(v_e_276_, v_a_277_, v_a_278_, v_a_279_, v_a_280_);
v_res_282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_282_, 0, _res.v0);
}
lean_dec(v_a_280_);
lean_dec_ref(v_a_279_);
lean_dec(v_a_278_);
lean_dec_ref(v_a_277_);
return v_res_282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAddNat___redArg(lean_object* v_e_286_, lean_object* v_a_287_){
_start:
{
lean_object* v___y_293_; uint8_t v___y_294_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_286_, v_a_287_);
v___y_293_ = _res.v0;
v___y_294_ = _res.v1;
}
if (v___y_294_ == 0)
{
lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_295_ = l_Lean_Expr_cleanupAnnotations(v___y_293_);
lean_dec(v___y_293_);
v___x_296_ = l_Lean_Expr_isApp(v___x_295_);
if (v___x_296_ == 0)
{
lean_dec_ref(v___x_295_);
goto v___jp_289_;
}
else
{
lean_object* v___x_297_; uint8_t v___x_298_; 
v___x_297_ = l_Lean_Expr_appFnCleanup___redArg(v___x_295_);
v___x_298_ = l_Lean_Expr_isApp(v___x_297_);
if (v___x_298_ == 0)
{
lean_dec_ref(v___x_297_);
lean_dec_ref(v___x_295_);
goto v___jp_289_;
}
else
{
lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_299_ = l_Lean_Expr_appFnCleanup___redArg(v___x_297_);
lean_dec_ref(v___x_297_);
v___x_300_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHAddNat___redArg___closed__1));
v___x_301_ = l_Lean_Expr_isConstOf(v___x_299_, v___x_300_);
lean_dec_ref(v___x_299_);
if (v___x_301_ == 0)
{
lean_dec_ref(v___x_295_);
goto v___jp_289_;
}
else
{
lean_object* v_arg_302_; 
v_arg_302_ = lean_ctor_get(v___x_295_, 1);
lean_inc_ref(v_arg_302_);
lean_dec_ref(v___x_295_);
return l_Lean_Meta_Structural_isInstAddNat___redArg(v_arg_302_, v_a_287_);
}
}
}
}
else
{
uint8_t v_tag_305_; 
v_tag_305_ = 1;
struct lean_results_1 _res = {v___y_293_, v_tag_305_};
return _res;
}
v___jp_289_:
{
uint8_t v___x_290_; uint8_t v_tag_291_; lean_object* v___x_292_; 
v___x_290_ = 0;
v_tag_291_ = 0;
v___x_292_ = lean_box(v___x_290_);
struct lean_results_1 _res = {v___x_292_, v_tag_291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAddNat___redArg___boxed(lean_object* v_e_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
lean_object* v_res_309_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddNat___redArg(v_e_306_, v_a_307_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec(v_a_307_);
return v_res_309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAddNat(lean_object* v_e_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_){
_start:
{
return l_Lean_Meta_Structural_isInstHAddNat___redArg(v_e_310_, v_a_312_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAddNat___boxed(lean_object* v_e_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_){
_start:
{
lean_object* v_res_324_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddNat(v_e_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
v_res_324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_324_, 0, _res.v0);
}
lean_dec(v_a_322_);
lean_dec_ref(v_a_321_);
lean_dec(v_a_320_);
lean_dec_ref(v_a_319_);
return v_res_324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHSubNat___redArg(lean_object* v_e_328_, lean_object* v_a_329_){
_start:
{
lean_object* v___y_335_; uint8_t v___y_336_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_328_, v_a_329_);
v___y_335_ = _res.v0;
v___y_336_ = _res.v1;
}
if (v___y_336_ == 0)
{
lean_object* v___x_337_; uint8_t v___x_338_; 
v___x_337_ = l_Lean_Expr_cleanupAnnotations(v___y_335_);
lean_dec(v___y_335_);
v___x_338_ = l_Lean_Expr_isApp(v___x_337_);
if (v___x_338_ == 0)
{
lean_dec_ref(v___x_337_);
goto v___jp_331_;
}
else
{
lean_object* v___x_339_; uint8_t v___x_340_; 
v___x_339_ = l_Lean_Expr_appFnCleanup___redArg(v___x_337_);
v___x_340_ = l_Lean_Expr_isApp(v___x_339_);
if (v___x_340_ == 0)
{
lean_dec_ref(v___x_339_);
lean_dec_ref(v___x_337_);
goto v___jp_331_;
}
else
{
lean_object* v___x_341_; lean_object* v___x_342_; uint8_t v___x_343_; 
v___x_341_ = l_Lean_Expr_appFnCleanup___redArg(v___x_339_);
lean_dec_ref(v___x_339_);
v___x_342_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHSubNat___redArg___closed__1));
v___x_343_ = l_Lean_Expr_isConstOf(v___x_341_, v___x_342_);
lean_dec_ref(v___x_341_);
if (v___x_343_ == 0)
{
lean_dec_ref(v___x_337_);
goto v___jp_331_;
}
else
{
lean_object* v_arg_344_; 
v_arg_344_ = lean_ctor_get(v___x_337_, 1);
lean_inc_ref(v_arg_344_);
lean_dec_ref(v___x_337_);
return l_Lean_Meta_Structural_isInstSubNat___redArg(v_arg_344_, v_a_329_);
}
}
}
}
else
{
uint8_t v_tag_347_; 
v_tag_347_ = 1;
struct lean_results_1 _res = {v___y_335_, v_tag_347_};
return _res;
}
v___jp_331_:
{
uint8_t v___x_332_; uint8_t v_tag_333_; lean_object* v___x_334_; 
v___x_332_ = 0;
v_tag_333_ = 0;
v___x_334_ = lean_box(v___x_332_);
struct lean_results_1 _res = {v___x_334_, v_tag_333_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHSubNat___redArg___boxed(lean_object* v_e_348_, lean_object* v_a_349_, lean_object* v_a_350_){
_start:
{
lean_object* v_res_351_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHSubNat___redArg(v_e_348_, v_a_349_);
v_res_351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_351_, 0, _res.v0);
}
lean_dec(v_a_349_);
return v_res_351_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHSubNat(lean_object* v_e_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_){
_start:
{
return l_Lean_Meta_Structural_isInstHSubNat___redArg(v_e_352_, v_a_354_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHSubNat___boxed(lean_object* v_e_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_){
_start:
{
lean_object* v_res_366_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHSubNat(v_e_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_);
v_res_366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_366_, 0, _res.v0);
}
lean_dec(v_a_364_);
lean_dec_ref(v_a_363_);
lean_dec(v_a_362_);
lean_dec_ref(v_a_361_);
return v_res_366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHMulNat___redArg(lean_object* v_e_370_, lean_object* v_a_371_){
_start:
{
lean_object* v___y_377_; uint8_t v___y_378_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_370_, v_a_371_);
v___y_377_ = _res.v0;
v___y_378_ = _res.v1;
}
if (v___y_378_ == 0)
{
lean_object* v___x_379_; uint8_t v___x_380_; 
v___x_379_ = l_Lean_Expr_cleanupAnnotations(v___y_377_);
lean_dec(v___y_377_);
v___x_380_ = l_Lean_Expr_isApp(v___x_379_);
if (v___x_380_ == 0)
{
lean_dec_ref(v___x_379_);
goto v___jp_373_;
}
else
{
lean_object* v___x_381_; uint8_t v___x_382_; 
v___x_381_ = l_Lean_Expr_appFnCleanup___redArg(v___x_379_);
v___x_382_ = l_Lean_Expr_isApp(v___x_381_);
if (v___x_382_ == 0)
{
lean_dec_ref(v___x_381_);
lean_dec_ref(v___x_379_);
goto v___jp_373_;
}
else
{
lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v___x_385_; 
v___x_383_ = l_Lean_Expr_appFnCleanup___redArg(v___x_381_);
lean_dec_ref(v___x_381_);
v___x_384_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHMulNat___redArg___closed__1));
v___x_385_ = l_Lean_Expr_isConstOf(v___x_383_, v___x_384_);
lean_dec_ref(v___x_383_);
if (v___x_385_ == 0)
{
lean_dec_ref(v___x_379_);
goto v___jp_373_;
}
else
{
lean_object* v_arg_386_; 
v_arg_386_ = lean_ctor_get(v___x_379_, 1);
lean_inc_ref(v_arg_386_);
lean_dec_ref(v___x_379_);
return l_Lean_Meta_Structural_isInstMulNat___redArg(v_arg_386_, v_a_371_);
}
}
}
}
else
{
uint8_t v_tag_389_; 
v_tag_389_ = 1;
struct lean_results_1 _res = {v___y_377_, v_tag_389_};
return _res;
}
v___jp_373_:
{
uint8_t v___x_374_; uint8_t v_tag_375_; lean_object* v___x_376_; 
v___x_374_ = 0;
v_tag_375_ = 0;
v___x_376_ = lean_box(v___x_374_);
struct lean_results_1 _res = {v___x_376_, v_tag_375_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHMulNat___redArg___boxed(lean_object* v_e_390_, lean_object* v_a_391_, lean_object* v_a_392_){
_start:
{
lean_object* v_res_393_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulNat___redArg(v_e_390_, v_a_391_);
v_res_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_393_, 0, _res.v0);
}
lean_dec(v_a_391_);
return v_res_393_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHMulNat(lean_object* v_e_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_){
_start:
{
return l_Lean_Meta_Structural_isInstHMulNat___redArg(v_e_394_, v_a_396_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHMulNat___boxed(lean_object* v_e_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
lean_object* v_res_408_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulNat(v_e_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
v_res_408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_408_, 0, _res.v0);
}
lean_dec(v_a_406_);
lean_dec_ref(v_a_405_);
lean_dec(v_a_404_);
lean_dec_ref(v_a_403_);
return v_res_408_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHDivNat___redArg(lean_object* v_e_412_, lean_object* v_a_413_){
_start:
{
lean_object* v___y_419_; uint8_t v___y_420_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_412_, v_a_413_);
v___y_419_ = _res.v0;
v___y_420_ = _res.v1;
}
if (v___y_420_ == 0)
{
lean_object* v___x_421_; uint8_t v___x_422_; 
v___x_421_ = l_Lean_Expr_cleanupAnnotations(v___y_419_);
lean_dec(v___y_419_);
v___x_422_ = l_Lean_Expr_isApp(v___x_421_);
if (v___x_422_ == 0)
{
lean_dec_ref(v___x_421_);
goto v___jp_415_;
}
else
{
lean_object* v___x_423_; uint8_t v___x_424_; 
v___x_423_ = l_Lean_Expr_appFnCleanup___redArg(v___x_421_);
v___x_424_ = l_Lean_Expr_isApp(v___x_423_);
if (v___x_424_ == 0)
{
lean_dec_ref(v___x_423_);
lean_dec_ref(v___x_421_);
goto v___jp_415_;
}
else
{
lean_object* v___x_425_; lean_object* v___x_426_; uint8_t v___x_427_; 
v___x_425_ = l_Lean_Expr_appFnCleanup___redArg(v___x_423_);
lean_dec_ref(v___x_423_);
v___x_426_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHDivNat___redArg___closed__1));
v___x_427_ = l_Lean_Expr_isConstOf(v___x_425_, v___x_426_);
lean_dec_ref(v___x_425_);
if (v___x_427_ == 0)
{
lean_dec_ref(v___x_421_);
goto v___jp_415_;
}
else
{
lean_object* v_arg_428_; 
v_arg_428_ = lean_ctor_get(v___x_421_, 1);
lean_inc_ref(v_arg_428_);
lean_dec_ref(v___x_421_);
return l_Lean_Meta_Structural_isInstDivNat___redArg(v_arg_428_, v_a_413_);
}
}
}
}
else
{
uint8_t v_tag_431_; 
v_tag_431_ = 1;
struct lean_results_1 _res = {v___y_419_, v_tag_431_};
return _res;
}
v___jp_415_:
{
uint8_t v___x_416_; uint8_t v_tag_417_; lean_object* v___x_418_; 
v___x_416_ = 0;
v_tag_417_ = 0;
v___x_418_ = lean_box(v___x_416_);
struct lean_results_1 _res = {v___x_418_, v_tag_417_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHDivNat___redArg___boxed(lean_object* v_e_432_, lean_object* v_a_433_, lean_object* v_a_434_){
_start:
{
lean_object* v_res_435_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHDivNat___redArg(v_e_432_, v_a_433_);
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
lean_dec(v_a_433_);
return v_res_435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHDivNat(lean_object* v_e_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_){
_start:
{
return l_Lean_Meta_Structural_isInstHDivNat___redArg(v_e_436_, v_a_438_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHDivNat___boxed(lean_object* v_e_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_){
_start:
{
lean_object* v_res_450_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHDivNat(v_e_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
v_res_450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_450_, 0, _res.v0);
}
lean_dec(v_a_448_);
lean_dec_ref(v_a_447_);
lean_dec(v_a_446_);
lean_dec_ref(v_a_445_);
return v_res_450_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHModNat___redArg(lean_object* v_e_454_, lean_object* v_a_455_){
_start:
{
lean_object* v___y_461_; uint8_t v___y_462_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_454_, v_a_455_);
v___y_461_ = _res.v0;
v___y_462_ = _res.v1;
}
if (v___y_462_ == 0)
{
lean_object* v___x_463_; uint8_t v___x_464_; 
v___x_463_ = l_Lean_Expr_cleanupAnnotations(v___y_461_);
lean_dec(v___y_461_);
v___x_464_ = l_Lean_Expr_isApp(v___x_463_);
if (v___x_464_ == 0)
{
lean_dec_ref(v___x_463_);
goto v___jp_457_;
}
else
{
lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_465_ = l_Lean_Expr_appFnCleanup___redArg(v___x_463_);
v___x_466_ = l_Lean_Expr_isApp(v___x_465_);
if (v___x_466_ == 0)
{
lean_dec_ref(v___x_465_);
lean_dec_ref(v___x_463_);
goto v___jp_457_;
}
else
{
lean_object* v___x_467_; lean_object* v___x_468_; uint8_t v___x_469_; 
v___x_467_ = l_Lean_Expr_appFnCleanup___redArg(v___x_465_);
lean_dec_ref(v___x_465_);
v___x_468_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHModNat___redArg___closed__1));
v___x_469_ = l_Lean_Expr_isConstOf(v___x_467_, v___x_468_);
lean_dec_ref(v___x_467_);
if (v___x_469_ == 0)
{
lean_dec_ref(v___x_463_);
goto v___jp_457_;
}
else
{
lean_object* v_arg_470_; 
v_arg_470_ = lean_ctor_get(v___x_463_, 1);
lean_inc_ref(v_arg_470_);
lean_dec_ref(v___x_463_);
return l_Lean_Meta_Structural_isInstModNat___redArg(v_arg_470_, v_a_455_);
}
}
}
}
else
{
uint8_t v_tag_473_; 
v_tag_473_ = 1;
struct lean_results_1 _res = {v___y_461_, v_tag_473_};
return _res;
}
v___jp_457_:
{
uint8_t v___x_458_; uint8_t v_tag_459_; lean_object* v___x_460_; 
v___x_458_ = 0;
v_tag_459_ = 0;
v___x_460_ = lean_box(v___x_458_);
struct lean_results_1 _res = {v___x_460_, v_tag_459_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHModNat___redArg___boxed(lean_object* v_e_474_, lean_object* v_a_475_, lean_object* v_a_476_){
_start:
{
lean_object* v_res_477_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHModNat___redArg(v_e_474_, v_a_475_);
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
lean_dec(v_a_475_);
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHModNat(lean_object* v_e_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_){
_start:
{
return l_Lean_Meta_Structural_isInstHModNat___redArg(v_e_478_, v_a_480_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHModNat___boxed(lean_object* v_e_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_){
_start:
{
lean_object* v_res_492_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHModNat(v_e_486_, v_a_487_, v_a_488_, v_a_489_, v_a_490_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
lean_dec(v_a_490_);
lean_dec_ref(v_a_489_);
lean_dec(v_a_488_);
lean_dec_ref(v_a_487_);
return v_res_492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHPowNat___redArg(lean_object* v_e_496_, lean_object* v_a_497_){
_start:
{
lean_object* v___y_503_; uint8_t v___y_504_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_496_, v_a_497_);
v___y_503_ = _res.v0;
v___y_504_ = _res.v1;
}
if (v___y_504_ == 0)
{
lean_object* v___x_505_; uint8_t v___x_506_; 
v___x_505_ = l_Lean_Expr_cleanupAnnotations(v___y_503_);
lean_dec(v___y_503_);
v___x_506_ = l_Lean_Expr_isApp(v___x_505_);
if (v___x_506_ == 0)
{
lean_dec_ref(v___x_505_);
goto v___jp_499_;
}
else
{
lean_object* v___x_507_; uint8_t v___x_508_; 
v___x_507_ = l_Lean_Expr_appFnCleanup___redArg(v___x_505_);
v___x_508_ = l_Lean_Expr_isApp(v___x_507_);
if (v___x_508_ == 0)
{
lean_dec_ref(v___x_507_);
lean_dec_ref(v___x_505_);
goto v___jp_499_;
}
else
{
lean_object* v___x_509_; uint8_t v___x_510_; 
v___x_509_ = l_Lean_Expr_appFnCleanup___redArg(v___x_507_);
lean_dec_ref(v___x_507_);
v___x_510_ = l_Lean_Expr_isApp(v___x_509_);
if (v___x_510_ == 0)
{
lean_dec_ref(v___x_509_);
lean_dec_ref(v___x_505_);
goto v___jp_499_;
}
else
{
lean_object* v___x_511_; lean_object* v___x_512_; uint8_t v___x_513_; 
v___x_511_ = l_Lean_Expr_appFnCleanup___redArg(v___x_509_);
lean_dec_ref(v___x_509_);
v___x_512_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHPowNat___redArg___closed__1));
v___x_513_ = l_Lean_Expr_isConstOf(v___x_511_, v___x_512_);
lean_dec_ref(v___x_511_);
if (v___x_513_ == 0)
{
lean_dec_ref(v___x_505_);
goto v___jp_499_;
}
else
{
lean_object* v_arg_514_; 
v_arg_514_ = lean_ctor_get(v___x_505_, 1);
lean_inc_ref(v_arg_514_);
lean_dec_ref(v___x_505_);
return l_Lean_Meta_Structural_isInstPowNat___redArg(v_arg_514_, v_a_497_);
}
}
}
}
}
else
{
uint8_t v_tag_517_; 
v_tag_517_ = 1;
struct lean_results_1 _res = {v___y_503_, v_tag_517_};
return _res;
}
v___jp_499_:
{
uint8_t v___x_500_; uint8_t v_tag_501_; lean_object* v___x_502_; 
v___x_500_ = 0;
v_tag_501_ = 0;
v___x_502_ = lean_box(v___x_500_);
struct lean_results_1 _res = {v___x_502_, v_tag_501_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHPowNat___redArg___boxed(lean_object* v_e_518_, lean_object* v_a_519_, lean_object* v_a_520_){
_start:
{
lean_object* v_res_521_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHPowNat___redArg(v_e_518_, v_a_519_);
v_res_521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_521_, 0, _res.v0);
}
lean_dec(v_a_519_);
return v_res_521_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHPowNat(lean_object* v_e_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_){
_start:
{
return l_Lean_Meta_Structural_isInstHPowNat___redArg(v_e_522_, v_a_524_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHPowNat___boxed(lean_object* v_e_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_){
_start:
{
lean_object* v_res_536_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHPowNat(v_e_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_);
v_res_536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_536_, 0, _res.v0);
}
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
lean_dec(v_a_532_);
lean_dec_ref(v_a_531_);
return v_res_536_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLTNat___redArg(lean_object* v_e_540_, lean_object* v_a_541_){
_start:
{
lean_object* v___y_543_; uint8_t v___y_544_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_540_, v_a_541_);
v___y_543_ = _res.v0;
v___y_544_ = _res.v1;
}
if (v___y_544_ == 0)
{
lean_object* v___x_545_; lean_object* v___x_546_; uint8_t v___x_547_; uint8_t v_tag_548_; lean_object* v___x_549_; 
v___x_545_ = l_Lean_Expr_cleanupAnnotations(v___y_543_);
lean_dec(v___y_543_);
v___x_546_ = ((lean_object*)(l_Lean_Meta_Structural_isInstLTNat___redArg___closed__1));
v___x_547_ = l_Lean_Expr_isConstOf(v___x_545_, v___x_546_);
lean_dec_ref(v___x_545_);
v_tag_548_ = 0;
v___x_549_ = lean_box(v___x_547_);
struct lean_results_1 _res = {v___x_549_, v_tag_548_};
return _res;
}
else
{
uint8_t v_tag_550_; 
v_tag_550_ = 1;
struct lean_results_1 _res = {v___y_543_, v_tag_550_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLTNat___redArg___boxed(lean_object* v_e_551_, lean_object* v_a_552_, lean_object* v_a_553_){
_start:
{
lean_object* v_res_554_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLTNat___redArg(v_e_551_, v_a_552_);
v_res_554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_554_, 0, _res.v0);
}
lean_dec(v_a_552_);
return v_res_554_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLTNat(lean_object* v_e_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_){
_start:
{
return l_Lean_Meta_Structural_isInstLTNat___redArg(v_e_555_, v_a_557_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLTNat___boxed(lean_object* v_e_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_){
_start:
{
lean_object* v_res_569_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLTNat(v_e_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_);
v_res_569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_569_, 0, _res.v0);
}
lean_dec(v_a_567_);
lean_dec_ref(v_a_566_);
lean_dec(v_a_565_);
lean_dec_ref(v_a_564_);
return v_res_569_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLENat___redArg(lean_object* v_e_573_, lean_object* v_a_574_){
_start:
{
lean_object* v___y_576_; uint8_t v___y_577_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_573_, v_a_574_);
v___y_576_ = _res.v0;
v___y_577_ = _res.v1;
}
if (v___y_577_ == 0)
{
lean_object* v___x_578_; lean_object* v___x_579_; uint8_t v___x_580_; uint8_t v_tag_581_; lean_object* v___x_582_; 
v___x_578_ = l_Lean_Expr_cleanupAnnotations(v___y_576_);
lean_dec(v___y_576_);
v___x_579_ = ((lean_object*)(l_Lean_Meta_Structural_isInstLENat___redArg___closed__1));
v___x_580_ = l_Lean_Expr_isConstOf(v___x_578_, v___x_579_);
lean_dec_ref(v___x_578_);
v_tag_581_ = 0;
v___x_582_ = lean_box(v___x_580_);
struct lean_results_1 _res = {v___x_582_, v_tag_581_};
return _res;
}
else
{
uint8_t v_tag_583_; 
v_tag_583_ = 1;
struct lean_results_1 _res = {v___y_576_, v_tag_583_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLENat___redArg___boxed(lean_object* v_e_584_, lean_object* v_a_585_, lean_object* v_a_586_){
_start:
{
lean_object* v_res_587_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLENat___redArg(v_e_584_, v_a_585_);
v_res_587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_587_, 0, _res.v0);
}
lean_dec(v_a_585_);
return v_res_587_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLENat(lean_object* v_e_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_){
_start:
{
return l_Lean_Meta_Structural_isInstLENat___redArg(v_e_588_, v_a_590_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLENat___boxed(lean_object* v_e_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_){
_start:
{
lean_object* v_res_602_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLENat(v_e_596_, v_a_597_, v_a_598_, v_a_599_, v_a_600_);
v_res_602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_602_, 0, _res.v0);
}
lean_dec(v_a_600_);
lean_dec_ref(v_a_599_);
lean_dec(v_a_598_);
lean_dec_ref(v_a_597_);
return v_res_602_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDvdNat___redArg(lean_object* v_e_607_, lean_object* v_a_608_){
_start:
{
lean_object* v___y_610_; uint8_t v___y_611_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_607_, v_a_608_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
if (v___y_611_ == 0)
{
lean_object* v___x_612_; lean_object* v___x_613_; uint8_t v___x_614_; uint8_t v_tag_615_; lean_object* v___x_616_; 
v___x_612_ = l_Lean_Expr_cleanupAnnotations(v___y_610_);
lean_dec(v___y_610_);
v___x_613_ = ((lean_object*)(l_Lean_Meta_Structural_isInstDvdNat___redArg___closed__1));
v___x_614_ = l_Lean_Expr_isConstOf(v___x_612_, v___x_613_);
lean_dec_ref(v___x_612_);
v_tag_615_ = 0;
v___x_616_ = lean_box(v___x_614_);
struct lean_results_1 _res = {v___x_616_, v_tag_615_};
return _res;
}
else
{
uint8_t v_tag_617_; 
v_tag_617_ = 1;
struct lean_results_1 _res = {v___y_610_, v_tag_617_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDvdNat___redArg___boxed(lean_object* v_e_618_, lean_object* v_a_619_, lean_object* v_a_620_){
_start:
{
lean_object* v_res_621_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDvdNat___redArg(v_e_618_, v_a_619_);
v_res_621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_621_, 0, _res.v0);
}
lean_dec(v_a_619_);
return v_res_621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDvdNat(lean_object* v_e_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_){
_start:
{
return l_Lean_Meta_Structural_isInstDvdNat___redArg(v_e_622_, v_a_624_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDvdNat___boxed(lean_object* v_e_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_){
_start:
{
lean_object* v_res_636_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDvdNat(v_e_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_);
v_res_636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_636_, 0, _res.v0);
}
lean_dec(v_a_634_);
lean_dec_ref(v_a_633_);
lean_dec(v_a_632_);
lean_dec_ref(v_a_631_);
return v_res_636_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAndOpNat___redArg(lean_object* v_e_641_, lean_object* v_a_642_){
_start:
{
lean_object* v___y_644_; uint8_t v___y_645_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_641_, v_a_642_);
v___y_644_ = _res.v0;
v___y_645_ = _res.v1;
}
if (v___y_645_ == 0)
{
lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v___x_648_; uint8_t v_tag_649_; lean_object* v___x_650_; 
v___x_646_ = l_Lean_Expr_cleanupAnnotations(v___y_644_);
lean_dec(v___y_644_);
v___x_647_ = ((lean_object*)(l_Lean_Meta_Structural_isInstAndOpNat___redArg___closed__1));
v___x_648_ = l_Lean_Expr_isConstOf(v___x_646_, v___x_647_);
lean_dec_ref(v___x_646_);
v_tag_649_ = 0;
v___x_650_ = lean_box(v___x_648_);
struct lean_results_1 _res = {v___x_650_, v_tag_649_};
return _res;
}
else
{
uint8_t v_tag_651_; 
v_tag_651_ = 1;
struct lean_results_1 _res = {v___y_644_, v_tag_651_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAndOpNat___redArg___boxed(lean_object* v_e_652_, lean_object* v_a_653_, lean_object* v_a_654_){
_start:
{
lean_object* v_res_655_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstAndOpNat___redArg(v_e_652_, v_a_653_);
v_res_655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_655_, 0, _res.v0);
}
lean_dec(v_a_653_);
return v_res_655_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAndOpNat(lean_object* v_e_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_){
_start:
{
return l_Lean_Meta_Structural_isInstAndOpNat___redArg(v_e_656_, v_a_658_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAndOpNat___boxed(lean_object* v_e_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_){
_start:
{
lean_object* v_res_670_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstAndOpNat(v_e_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_);
v_res_670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_670_, 0, _res.v0);
}
lean_dec(v_a_668_);
lean_dec_ref(v_a_667_);
lean_dec(v_a_666_);
lean_dec_ref(v_a_665_);
return v_res_670_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAndNat___redArg(lean_object* v_e_674_, lean_object* v_a_675_){
_start:
{
lean_object* v___y_681_; uint8_t v___y_682_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_674_, v_a_675_);
v___y_681_ = _res.v0;
v___y_682_ = _res.v1;
}
if (v___y_682_ == 0)
{
lean_object* v___x_683_; uint8_t v___x_684_; 
v___x_683_ = l_Lean_Expr_cleanupAnnotations(v___y_681_);
lean_dec(v___y_681_);
v___x_684_ = l_Lean_Expr_isApp(v___x_683_);
if (v___x_684_ == 0)
{
lean_dec_ref(v___x_683_);
goto v___jp_677_;
}
else
{
lean_object* v___x_685_; uint8_t v___x_686_; 
v___x_685_ = l_Lean_Expr_appFnCleanup___redArg(v___x_683_);
v___x_686_ = l_Lean_Expr_isApp(v___x_685_);
if (v___x_686_ == 0)
{
lean_dec_ref(v___x_685_);
lean_dec_ref(v___x_683_);
goto v___jp_677_;
}
else
{
lean_object* v___x_687_; lean_object* v___x_688_; uint8_t v___x_689_; 
v___x_687_ = l_Lean_Expr_appFnCleanup___redArg(v___x_685_);
lean_dec_ref(v___x_685_);
v___x_688_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHAndNat___redArg___closed__1));
v___x_689_ = l_Lean_Expr_isConstOf(v___x_687_, v___x_688_);
lean_dec_ref(v___x_687_);
if (v___x_689_ == 0)
{
lean_dec_ref(v___x_683_);
goto v___jp_677_;
}
else
{
lean_object* v_arg_690_; 
v_arg_690_ = lean_ctor_get(v___x_683_, 1);
lean_inc_ref(v_arg_690_);
lean_dec_ref(v___x_683_);
return l_Lean_Meta_Structural_isInstAndOpNat___redArg(v_arg_690_, v_a_675_);
}
}
}
}
else
{
uint8_t v_tag_693_; 
v_tag_693_ = 1;
struct lean_results_1 _res = {v___y_681_, v_tag_693_};
return _res;
}
v___jp_677_:
{
uint8_t v___x_678_; uint8_t v_tag_679_; lean_object* v___x_680_; 
v___x_678_ = 0;
v_tag_679_ = 0;
v___x_680_ = lean_box(v___x_678_);
struct lean_results_1 _res = {v___x_680_, v_tag_679_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAndNat___redArg___boxed(lean_object* v_e_694_, lean_object* v_a_695_, lean_object* v_a_696_){
_start:
{
lean_object* v_res_697_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAndNat___redArg(v_e_694_, v_a_695_);
v_res_697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_697_, 0, _res.v0);
}
lean_dec(v_a_695_);
return v_res_697_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAndNat(lean_object* v_e_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_){
_start:
{
return l_Lean_Meta_Structural_isInstHAndNat___redArg(v_e_698_, v_a_700_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAndNat___boxed(lean_object* v_e_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_){
_start:
{
lean_object* v_res_712_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAndNat(v_e_706_, v_a_707_, v_a_708_, v_a_709_, v_a_710_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstAddNat(lean_object* v_e_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_){
_start:
{
lean_object* v___y_719_; uint8_t v___y_720_; 
lean_inc_ref(v_e_713_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstAddNat___redArg(v_e_713_, v_a_715_);
v___y_719_ = _res.v0;
v___y_720_ = _res.v1;
}
if (v___y_720_ == 0)
{
uint8_t v___x_721_; 
v___x_721_ = lean_unbox(v___y_719_);
if (v___x_721_ == 0)
{
lean_object* v___x_722_; 
lean_dec(v___y_719_);
v___x_722_ = l_Lean_Nat_mkInstAdd;
return l_Lean_Meta_isDefEqI(v_e_713_, v___x_722_, v_a_714_, v_a_715_, v_a_716_, v_a_717_);
}
else
{
lean_dec_ref(v_e_713_);
struct lean_results_1 _res = {v___y_719_, v___y_720_};
return _res;
}
}
else
{
lean_dec_ref(v_e_713_);
struct lean_results_1 _res = {v___y_719_, v___y_720_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstAddNat___boxed(lean_object* v_e_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_){
_start:
{
lean_object* v_res_731_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstAddNat(v_e_725_, v_a_726_, v_a_727_, v_a_728_, v_a_729_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstHAddNat(lean_object* v_e_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_){
_start:
{
lean_object* v___y_738_; uint8_t v___y_739_; 
lean_inc_ref(v_e_732_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddNat___redArg(v_e_732_, v_a_734_);
v___y_738_ = _res.v0;
v___y_739_ = _res.v1;
}
if (v___y_739_ == 0)
{
uint8_t v___x_740_; 
v___x_740_ = lean_unbox(v___y_738_);
if (v___x_740_ == 0)
{
lean_object* v___x_741_; 
lean_dec(v___y_738_);
v___x_741_ = l_Lean_Nat_mkInstHAdd;
return l_Lean_Meta_isDefEqI(v_e_732_, v___x_741_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
}
else
{
lean_dec_ref(v_e_732_);
struct lean_results_1 _res = {v___y_738_, v___y_739_};
return _res;
}
}
else
{
lean_dec_ref(v_e_732_);
struct lean_results_1 _res = {v___y_738_, v___y_739_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstHAddNat___boxed(lean_object* v_e_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_){
_start:
{
lean_object* v_res_750_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstHAddNat(v_e_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_);
v_res_750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_750_, 0, _res.v0);
}
lean_dec(v_a_748_);
lean_dec_ref(v_a_747_);
lean_dec(v_a_746_);
lean_dec_ref(v_a_745_);
return v_res_750_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstMulNat(lean_object* v_e_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_){
_start:
{
lean_object* v___y_757_; uint8_t v___y_758_; 
lean_inc_ref(v_e_751_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstMulNat___redArg(v_e_751_, v_a_753_);
v___y_757_ = _res.v0;
v___y_758_ = _res.v1;
}
if (v___y_758_ == 0)
{
uint8_t v___x_759_; 
v___x_759_ = lean_unbox(v___y_757_);
if (v___x_759_ == 0)
{
lean_object* v___x_760_; 
lean_dec(v___y_757_);
v___x_760_ = l_Lean_Nat_mkInstMul;
return l_Lean_Meta_isDefEqI(v_e_751_, v___x_760_, v_a_752_, v_a_753_, v_a_754_, v_a_755_);
}
else
{
lean_dec_ref(v_e_751_);
struct lean_results_1 _res = {v___y_757_, v___y_758_};
return _res;
}
}
else
{
lean_dec_ref(v_e_751_);
struct lean_results_1 _res = {v___y_757_, v___y_758_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstMulNat___boxed(lean_object* v_e_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_){
_start:
{
lean_object* v_res_769_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstMulNat(v_e_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_);
v_res_769_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_769_, 0, _res.v0);
}
lean_dec(v_a_767_);
lean_dec_ref(v_a_766_);
lean_dec(v_a_765_);
lean_dec_ref(v_a_764_);
return v_res_769_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstHMulNat(lean_object* v_e_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_){
_start:
{
lean_object* v___y_776_; uint8_t v___y_777_; 
lean_inc_ref(v_e_770_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulNat___redArg(v_e_770_, v_a_772_);
v___y_776_ = _res.v0;
v___y_777_ = _res.v1;
}
if (v___y_777_ == 0)
{
uint8_t v___x_778_; 
v___x_778_ = lean_unbox(v___y_776_);
if (v___x_778_ == 0)
{
lean_object* v___x_779_; 
lean_dec(v___y_776_);
v___x_779_ = l_Lean_Nat_mkInstHMul;
return l_Lean_Meta_isDefEqI(v_e_770_, v___x_779_, v_a_771_, v_a_772_, v_a_773_, v_a_774_);
}
else
{
lean_dec_ref(v_e_770_);
struct lean_results_1 _res = {v___y_776_, v___y_777_};
return _res;
}
}
else
{
lean_dec_ref(v_e_770_);
struct lean_results_1 _res = {v___y_776_, v___y_777_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstHMulNat___boxed(lean_object* v_e_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_){
_start:
{
lean_object* v_res_788_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstHMulNat(v_e_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_);
v_res_788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_788_, 0, _res.v0);
}
lean_dec(v_a_786_);
lean_dec_ref(v_a_785_);
lean_dec(v_a_784_);
lean_dec_ref(v_a_783_);
return v_res_788_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstLTNat(lean_object* v_e_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_){
_start:
{
lean_object* v___y_795_; uint8_t v___y_796_; 
lean_inc_ref(v_e_789_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLTNat___redArg(v_e_789_, v_a_791_);
v___y_795_ = _res.v0;
v___y_796_ = _res.v1;
}
if (v___y_796_ == 0)
{
uint8_t v___x_797_; 
v___x_797_ = lean_unbox(v___y_795_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; 
lean_dec(v___y_795_);
v___x_798_ = l_Lean_Nat_mkInstLT;
return l_Lean_Meta_isDefEqI(v_e_789_, v___x_798_, v_a_790_, v_a_791_, v_a_792_, v_a_793_);
}
else
{
lean_dec_ref(v_e_789_);
struct lean_results_1 _res = {v___y_795_, v___y_796_};
return _res;
}
}
else
{
lean_dec_ref(v_e_789_);
struct lean_results_1 _res = {v___y_795_, v___y_796_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstLTNat___boxed(lean_object* v_e_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_){
_start:
{
lean_object* v_res_807_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstLTNat(v_e_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_);
v_res_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_807_, 0, _res.v0);
}
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
lean_dec(v_a_803_);
lean_dec_ref(v_a_802_);
return v_res_807_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstLENat(lean_object* v_e_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_){
_start:
{
lean_object* v___y_814_; uint8_t v___y_815_; 
lean_inc_ref(v_e_808_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLENat___redArg(v_e_808_, v_a_810_);
v___y_814_ = _res.v0;
v___y_815_ = _res.v1;
}
if (v___y_815_ == 0)
{
uint8_t v___x_816_; 
v___x_816_ = lean_unbox(v___y_814_);
if (v___x_816_ == 0)
{
lean_object* v___x_817_; 
lean_dec(v___y_814_);
v___x_817_ = l_Lean_Nat_mkInstLE;
return l_Lean_Meta_isDefEqI(v_e_808_, v___x_817_, v_a_809_, v_a_810_, v_a_811_, v_a_812_);
}
else
{
lean_dec_ref(v_e_808_);
struct lean_results_1 _res = {v___y_814_, v___y_815_};
return _res;
}
}
else
{
lean_dec_ref(v_e_808_);
struct lean_results_1 _res = {v___y_814_, v___y_815_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstLENat___boxed(lean_object* v_e_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_){
_start:
{
lean_object* v_res_826_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstLENat(v_e_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
lean_dec(v_a_824_);
lean_dec_ref(v_a_823_);
lean_dec(v_a_822_);
lean_dec_ref(v_a_821_);
return v_res_826_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_NatInstTesters(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_NatInstTesters(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_NatInstTesters(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_NatInstTesters(builtin);
}
#ifdef __cplusplus
}
#endif
