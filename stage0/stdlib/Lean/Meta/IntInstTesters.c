// Lean compiler output
// Module: Lean.Meta.IntInstTesters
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
extern lean_object* l_Lean_Int_mkInstHAdd;
struct lean_results_1 l_Lean_Meta_isDefEqI(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkInstHMul;
extern lean_object* l_Lean_Int_mkInstLT;
extern lean_object* l_Lean_Int_mkInstMul;
extern lean_object* l_Lean_Int_mkInstSub;
extern lean_object* l_Lean_Int_mkInstAdd;
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkInstNeg;
extern lean_object* l_Lean_Int_mkInstLE;
extern lean_object* l_Lean_Int_mkInstHSub;
static const lean_string_object l_Lean_Meta_Structural_isInstOfNatInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instOfNat"};
static const lean_object* l_Lean_Meta_Structural_isInstOfNatInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstOfNatInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstOfNatInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstOfNatInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 68, 253, 199, 38, 151, 242, 146)}};
static const lean_object* l_Lean_Meta_Structural_isInstOfNatInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstOfNatInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstOfNatInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstOfNatInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstOfNatInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstOfNatInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Structural_isInstNegInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l_Lean_Meta_Structural_isInstNegInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstNegInt___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstNegInt___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l_Lean_Meta_Structural_isInstNegInt___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNegInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNegInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNegInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNegInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstAddInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instAdd"};
static const lean_object* l_Lean_Meta_Structural_isInstAddInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstAddInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstAddInt___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstAddInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstAddInt___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstAddInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(142, 99, 69, 75, 84, 154, 200, 179)}};
static const lean_object* l_Lean_Meta_Structural_isInstAddInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstAddInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAddInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAddInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAddInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAddInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstSubInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instSub"};
static const lean_object* l_Lean_Meta_Structural_isInstSubInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstSubInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstSubInt___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstSubInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstSubInt___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstSubInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 85, 79, 77, 38, 86, 116, 189)}};
static const lean_object* l_Lean_Meta_Structural_isInstSubInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstSubInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstSubInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstSubInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstSubInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstSubInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstMulInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instMul"};
static const lean_object* l_Lean_Meta_Structural_isInstMulInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstMulInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstMulInt___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstMulInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstMulInt___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstMulInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 121, 189, 72, 180, 169, 35, 121)}};
static const lean_object* l_Lean_Meta_Structural_isInstMulInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstMulInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstMulInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstMulInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstMulInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstMulInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstDivInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instDiv"};
static const lean_object* l_Lean_Meta_Structural_isInstDivInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstDivInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstDivInt___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstDivInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstDivInt___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstDivInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(154, 154, 103, 19, 118, 118, 20, 12)}};
static const lean_object* l_Lean_Meta_Structural_isInstDivInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstDivInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDivInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDivInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDivInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDivInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstModInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instMod"};
static const lean_object* l_Lean_Meta_Structural_isInstModInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstModInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstModInt___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstModInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstModInt___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstModInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 18, 147, 153, 76, 63, 153, 183)}};
static const lean_object* l_Lean_Meta_Structural_isInstModInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstModInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstModInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstModInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstModInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstModInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstDvdInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "instDvd"};
static const lean_object* l_Lean_Meta_Structural_isInstDvdInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstDvdInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstDvdInt___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstDvdInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstDvdInt___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstDvdInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 20, 243, 72, 185, 226, 91, 120)}};
static const lean_object* l_Lean_Meta_Structural_isInstDvdInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstDvdInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDvdInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDvdInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDvdInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDvdInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHAddInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHAdd"};
static const lean_object* l_Lean_Meta_Structural_isInstHAddInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHAddInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHAddInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHAddInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 81, 239, 34, 203, 244, 36, 133)}};
static const lean_object* l_Lean_Meta_Structural_isInstHAddInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHAddInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAddInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAddInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAddInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAddInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHSubInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHSub"};
static const lean_object* l_Lean_Meta_Structural_isInstHSubInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHSubInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHSubInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHSubInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 225, 92, 14, 170, 61, 170, 140)}};
static const lean_object* l_Lean_Meta_Structural_isInstHSubInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHSubInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHSubInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHSubInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHSubInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHSubInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHMulInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMul"};
static const lean_object* l_Lean_Meta_Structural_isInstHMulInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHMulInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHMulInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHMulInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 107, 107, 59, 202, 230, 169, 251)}};
static const lean_object* l_Lean_Meta_Structural_isInstHMulInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHMulInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHMulInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHMulInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHMulInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHMulInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHDivInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHDiv"};
static const lean_object* l_Lean_Meta_Structural_isInstHDivInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHDivInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHDivInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHDivInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 70, 113, 198, 157, 211, 131, 18)}};
static const lean_object* l_Lean_Meta_Structural_isInstHDivInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHDivInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHDivInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHDivInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHDivInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHDivInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHModInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMod"};
static const lean_object* l_Lean_Meta_Structural_isInstHModInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHModInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHModInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHModInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 7, 29, 140, 31, 32, 204, 87)}};
static const lean_object* l_Lean_Meta_Structural_isInstHModInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHModInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHModInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHModInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHModInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHModInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstLTInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLTInt"};
static const lean_object* l_Lean_Meta_Structural_isInstLTInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstLTInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstLTInt___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstLTInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstLTInt___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstLTInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(174, 212, 102, 196, 69, 170, 149, 126)}};
static const lean_object* l_Lean_Meta_Structural_isInstLTInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstLTInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLTInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLTInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLTInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLTInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstLEInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLEInt"};
static const lean_object* l_Lean_Meta_Structural_isInstLEInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstLEInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstLEInt___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstLEInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstLEInt___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstLEInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(190, 143, 147, 243, 104, 145, 221, 241)}};
static const lean_object* l_Lean_Meta_Structural_isInstLEInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstLEInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLEInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLEInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLEInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLEInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstNatPowInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNatPow"};
static const lean_object* l_Lean_Meta_Structural_isInstNatPowInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstNatPowInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstNatPowInt___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstNegInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Structural_isInstNatPowInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Structural_isInstNatPowInt___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Structural_isInstNatPowInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 111, 246, 9, 99, 98, 200, 100)}};
static const lean_object* l_Lean_Meta_Structural_isInstNatPowInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstNatPowInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNatPowInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNatPowInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNatPowInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNatPowInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstPowInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instPowNat"};
static const lean_object* l_Lean_Meta_Structural_isInstPowInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstPowInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstPowInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstPowInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(173, 228, 103, 52, 5, 80, 7, 4)}};
static const lean_object* l_Lean_Meta_Structural_isInstPowInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstPowInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstPowInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstPowInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstPowInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstPowInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Structural_isInstHPowInt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHPow"};
static const lean_object* l_Lean_Meta_Structural_isInstHPowInt___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Structural_isInstHPowInt___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Structural_isInstHPowInt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Structural_isInstHPowInt___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 197, 76, 235, 199, 0, 254, 199)}};
static const lean_object* l_Lean_Meta_Structural_isInstHPowInt___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Structural_isInstHPowInt___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHPowInt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHPowInt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHPowInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHPowInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstNegInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstNegInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstAddInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstAddInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstHAddInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstHAddInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstSubInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstSubInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstHSubInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstHSubInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstMulInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstMulInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstHMulInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstHMulInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstLTInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstLTInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstLEInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstLEInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_DefEq_isInstDvdInt___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DefEq_isInstDvdInt___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstDvdInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstDvdInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstOfNatInt___redArg(lean_object* v_e_4_, lean_object* v_a_5_){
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
v___x_16_ = ((lean_object*)(l_Lean_Meta_Structural_isInstOfNatInt___redArg___closed__1));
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
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstOfNatInt___redArg___boxed(lean_object* v_e_21_, lean_object* v_a_22_, lean_object* v_a_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstOfNatInt___redArg(v_e_21_, v_a_22_);
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
lean_dec(v_a_22_);
return v_res_24_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstOfNatInt(lean_object* v_e_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
return l_Lean_Meta_Structural_isInstOfNatInt___redArg(v_e_25_, v_a_27_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstOfNatInt___boxed(lean_object* v_e_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_){
_start:
{
lean_object* v_res_39_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstOfNatInt(v_e_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNegInt___redArg(lean_object* v_e_45_, lean_object* v_a_46_){
_start:
{
lean_object* v___y_48_; uint8_t v___y_49_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_45_, v_a_46_);
v___y_48_ = _res.v0;
v___y_49_ = _res.v1;
}
if (v___y_49_ == 0)
{
lean_object* v___x_50_; lean_object* v___x_51_; uint8_t v___x_52_; uint8_t v_tag_53_; lean_object* v___x_54_; 
v___x_50_ = l_Lean_Expr_cleanupAnnotations(v___y_48_);
lean_dec(v___y_48_);
v___x_51_ = ((lean_object*)(l_Lean_Meta_Structural_isInstNegInt___redArg___closed__2));
v___x_52_ = l_Lean_Expr_isConstOf(v___x_50_, v___x_51_);
lean_dec_ref(v___x_50_);
v_tag_53_ = 0;
v___x_54_ = lean_box(v___x_52_);
struct lean_results_1 _res = {v___x_54_, v_tag_53_};
return _res;
}
else
{
uint8_t v_tag_55_; 
v_tag_55_ = 1;
struct lean_results_1 _res = {v___y_48_, v_tag_55_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNegInt___redArg___boxed(lean_object* v_e_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v_res_59_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstNegInt___redArg(v_e_56_, v_a_57_);
v_res_59_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_59_, 0, _res.v0);
}
lean_dec(v_a_57_);
return v_res_59_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNegInt(lean_object* v_e_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
return l_Lean_Meta_Structural_isInstNegInt___redArg(v_e_60_, v_a_62_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNegInt___boxed(lean_object* v_e_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
lean_object* v_res_74_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstNegInt(v_e_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_);
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
lean_dec(v_a_72_);
lean_dec_ref(v_a_71_);
lean_dec(v_a_70_);
lean_dec_ref(v_a_69_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAddInt___redArg(lean_object* v_e_79_, lean_object* v_a_80_){
_start:
{
lean_object* v___y_82_; uint8_t v___y_83_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_79_, v_a_80_);
v___y_82_ = _res.v0;
v___y_83_ = _res.v1;
}
if (v___y_83_ == 0)
{
lean_object* v___x_84_; lean_object* v___x_85_; uint8_t v___x_86_; uint8_t v_tag_87_; lean_object* v___x_88_; 
v___x_84_ = l_Lean_Expr_cleanupAnnotations(v___y_82_);
lean_dec(v___y_82_);
v___x_85_ = ((lean_object*)(l_Lean_Meta_Structural_isInstAddInt___redArg___closed__1));
v___x_86_ = l_Lean_Expr_isConstOf(v___x_84_, v___x_85_);
lean_dec_ref(v___x_84_);
v_tag_87_ = 0;
v___x_88_ = lean_box(v___x_86_);
struct lean_results_1 _res = {v___x_88_, v_tag_87_};
return _res;
}
else
{
uint8_t v_tag_89_; 
v_tag_89_ = 1;
struct lean_results_1 _res = {v___y_82_, v_tag_89_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAddInt___redArg___boxed(lean_object* v_e_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstAddInt___redArg(v_e_90_, v_a_91_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v_a_91_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstAddInt(lean_object* v_e_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
return l_Lean_Meta_Structural_isInstAddInt___redArg(v_e_94_, v_a_96_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstAddInt___boxed(lean_object* v_e_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
lean_object* v_res_108_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstAddInt(v_e_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
v_res_108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_108_, 0, _res.v0);
}
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
return v_res_108_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstSubInt___redArg(lean_object* v_e_113_, lean_object* v_a_114_){
_start:
{
lean_object* v___y_116_; uint8_t v___y_117_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_113_, v_a_114_);
v___y_116_ = _res.v0;
v___y_117_ = _res.v1;
}
if (v___y_117_ == 0)
{
lean_object* v___x_118_; lean_object* v___x_119_; uint8_t v___x_120_; uint8_t v_tag_121_; lean_object* v___x_122_; 
v___x_118_ = l_Lean_Expr_cleanupAnnotations(v___y_116_);
lean_dec(v___y_116_);
v___x_119_ = ((lean_object*)(l_Lean_Meta_Structural_isInstSubInt___redArg___closed__1));
v___x_120_ = l_Lean_Expr_isConstOf(v___x_118_, v___x_119_);
lean_dec_ref(v___x_118_);
v_tag_121_ = 0;
v___x_122_ = lean_box(v___x_120_);
struct lean_results_1 _res = {v___x_122_, v_tag_121_};
return _res;
}
else
{
uint8_t v_tag_123_; 
v_tag_123_ = 1;
struct lean_results_1 _res = {v___y_116_, v_tag_123_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstSubInt___redArg___boxed(lean_object* v_e_124_, lean_object* v_a_125_, lean_object* v_a_126_){
_start:
{
lean_object* v_res_127_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstSubInt___redArg(v_e_124_, v_a_125_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
lean_dec(v_a_125_);
return v_res_127_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstSubInt(lean_object* v_e_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_){
_start:
{
return l_Lean_Meta_Structural_isInstSubInt___redArg(v_e_128_, v_a_130_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstSubInt___boxed(lean_object* v_e_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
lean_object* v_res_142_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstSubInt(v_e_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
v_res_142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_142_, 0, _res.v0);
}
lean_dec(v_a_140_);
lean_dec_ref(v_a_139_);
lean_dec(v_a_138_);
lean_dec_ref(v_a_137_);
return v_res_142_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstMulInt___redArg(lean_object* v_e_147_, lean_object* v_a_148_){
_start:
{
lean_object* v___y_150_; uint8_t v___y_151_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_147_, v_a_148_);
v___y_150_ = _res.v0;
v___y_151_ = _res.v1;
}
if (v___y_151_ == 0)
{
lean_object* v___x_152_; lean_object* v___x_153_; uint8_t v___x_154_; uint8_t v_tag_155_; lean_object* v___x_156_; 
v___x_152_ = l_Lean_Expr_cleanupAnnotations(v___y_150_);
lean_dec(v___y_150_);
v___x_153_ = ((lean_object*)(l_Lean_Meta_Structural_isInstMulInt___redArg___closed__1));
v___x_154_ = l_Lean_Expr_isConstOf(v___x_152_, v___x_153_);
lean_dec_ref(v___x_152_);
v_tag_155_ = 0;
v___x_156_ = lean_box(v___x_154_);
struct lean_results_1 _res = {v___x_156_, v_tag_155_};
return _res;
}
else
{
uint8_t v_tag_157_; 
v_tag_157_ = 1;
struct lean_results_1 _res = {v___y_150_, v_tag_157_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstMulInt___redArg___boxed(lean_object* v_e_158_, lean_object* v_a_159_, lean_object* v_a_160_){
_start:
{
lean_object* v_res_161_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstMulInt___redArg(v_e_158_, v_a_159_);
v_res_161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_161_, 0, _res.v0);
}
lean_dec(v_a_159_);
return v_res_161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstMulInt(lean_object* v_e_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_){
_start:
{
return l_Lean_Meta_Structural_isInstMulInt___redArg(v_e_162_, v_a_164_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstMulInt___boxed(lean_object* v_e_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_){
_start:
{
lean_object* v_res_176_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstMulInt(v_e_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_);
v_res_176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_176_, 0, _res.v0);
}
lean_dec(v_a_174_);
lean_dec_ref(v_a_173_);
lean_dec(v_a_172_);
lean_dec_ref(v_a_171_);
return v_res_176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDivInt___redArg(lean_object* v_e_181_, lean_object* v_a_182_){
_start:
{
lean_object* v___y_184_; uint8_t v___y_185_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_181_, v_a_182_);
v___y_184_ = _res.v0;
v___y_185_ = _res.v1;
}
if (v___y_185_ == 0)
{
lean_object* v___x_186_; lean_object* v___x_187_; uint8_t v___x_188_; uint8_t v_tag_189_; lean_object* v___x_190_; 
v___x_186_ = l_Lean_Expr_cleanupAnnotations(v___y_184_);
lean_dec(v___y_184_);
v___x_187_ = ((lean_object*)(l_Lean_Meta_Structural_isInstDivInt___redArg___closed__1));
v___x_188_ = l_Lean_Expr_isConstOf(v___x_186_, v___x_187_);
lean_dec_ref(v___x_186_);
v_tag_189_ = 0;
v___x_190_ = lean_box(v___x_188_);
struct lean_results_1 _res = {v___x_190_, v_tag_189_};
return _res;
}
else
{
uint8_t v_tag_191_; 
v_tag_191_ = 1;
struct lean_results_1 _res = {v___y_184_, v_tag_191_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDivInt___redArg___boxed(lean_object* v_e_192_, lean_object* v_a_193_, lean_object* v_a_194_){
_start:
{
lean_object* v_res_195_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDivInt___redArg(v_e_192_, v_a_193_);
v_res_195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_195_, 0, _res.v0);
}
lean_dec(v_a_193_);
return v_res_195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDivInt(lean_object* v_e_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
return l_Lean_Meta_Structural_isInstDivInt___redArg(v_e_196_, v_a_198_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDivInt___boxed(lean_object* v_e_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v_res_210_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDivInt(v_e_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_);
v_res_210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_210_, 0, _res.v0);
}
lean_dec(v_a_208_);
lean_dec_ref(v_a_207_);
lean_dec(v_a_206_);
lean_dec_ref(v_a_205_);
return v_res_210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstModInt___redArg(lean_object* v_e_215_, lean_object* v_a_216_){
_start:
{
lean_object* v___y_218_; uint8_t v___y_219_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_215_, v_a_216_);
v___y_218_ = _res.v0;
v___y_219_ = _res.v1;
}
if (v___y_219_ == 0)
{
lean_object* v___x_220_; lean_object* v___x_221_; uint8_t v___x_222_; uint8_t v_tag_223_; lean_object* v___x_224_; 
v___x_220_ = l_Lean_Expr_cleanupAnnotations(v___y_218_);
lean_dec(v___y_218_);
v___x_221_ = ((lean_object*)(l_Lean_Meta_Structural_isInstModInt___redArg___closed__1));
v___x_222_ = l_Lean_Expr_isConstOf(v___x_220_, v___x_221_);
lean_dec_ref(v___x_220_);
v_tag_223_ = 0;
v___x_224_ = lean_box(v___x_222_);
struct lean_results_1 _res = {v___x_224_, v_tag_223_};
return _res;
}
else
{
uint8_t v_tag_225_; 
v_tag_225_ = 1;
struct lean_results_1 _res = {v___y_218_, v_tag_225_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstModInt___redArg___boxed(lean_object* v_e_226_, lean_object* v_a_227_, lean_object* v_a_228_){
_start:
{
lean_object* v_res_229_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstModInt___redArg(v_e_226_, v_a_227_);
v_res_229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_229_, 0, _res.v0);
}
lean_dec(v_a_227_);
return v_res_229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstModInt(lean_object* v_e_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_){
_start:
{
return l_Lean_Meta_Structural_isInstModInt___redArg(v_e_230_, v_a_232_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstModInt___boxed(lean_object* v_e_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_){
_start:
{
lean_object* v_res_244_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstModInt(v_e_238_, v_a_239_, v_a_240_, v_a_241_, v_a_242_);
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
lean_dec(v_a_242_);
lean_dec_ref(v_a_241_);
lean_dec(v_a_240_);
lean_dec_ref(v_a_239_);
return v_res_244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDvdInt___redArg(lean_object* v_e_249_, lean_object* v_a_250_){
_start:
{
lean_object* v___y_252_; uint8_t v___y_253_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_249_, v_a_250_);
v___y_252_ = _res.v0;
v___y_253_ = _res.v1;
}
if (v___y_253_ == 0)
{
lean_object* v___x_254_; lean_object* v___x_255_; uint8_t v___x_256_; uint8_t v_tag_257_; lean_object* v___x_258_; 
v___x_254_ = l_Lean_Expr_cleanupAnnotations(v___y_252_);
lean_dec(v___y_252_);
v___x_255_ = ((lean_object*)(l_Lean_Meta_Structural_isInstDvdInt___redArg___closed__1));
v___x_256_ = l_Lean_Expr_isConstOf(v___x_254_, v___x_255_);
lean_dec_ref(v___x_254_);
v_tag_257_ = 0;
v___x_258_ = lean_box(v___x_256_);
struct lean_results_1 _res = {v___x_258_, v_tag_257_};
return _res;
}
else
{
uint8_t v_tag_259_; 
v_tag_259_ = 1;
struct lean_results_1 _res = {v___y_252_, v_tag_259_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDvdInt___redArg___boxed(lean_object* v_e_260_, lean_object* v_a_261_, lean_object* v_a_262_){
_start:
{
lean_object* v_res_263_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDvdInt___redArg(v_e_260_, v_a_261_);
v_res_263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_263_, 0, _res.v0);
}
lean_dec(v_a_261_);
return v_res_263_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstDvdInt(lean_object* v_e_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_){
_start:
{
return l_Lean_Meta_Structural_isInstDvdInt___redArg(v_e_264_, v_a_266_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstDvdInt___boxed(lean_object* v_e_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_){
_start:
{
lean_object* v_res_278_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDvdInt(v_e_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_);
v_res_278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_278_, 0, _res.v0);
}
lean_dec(v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec(v_a_274_);
lean_dec_ref(v_a_273_);
return v_res_278_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAddInt___redArg(lean_object* v_e_282_, lean_object* v_a_283_){
_start:
{
lean_object* v___y_289_; uint8_t v___y_290_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_282_, v_a_283_);
v___y_289_ = _res.v0;
v___y_290_ = _res.v1;
}
if (v___y_290_ == 0)
{
lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = l_Lean_Expr_cleanupAnnotations(v___y_289_);
lean_dec(v___y_289_);
v___x_292_ = l_Lean_Expr_isApp(v___x_291_);
if (v___x_292_ == 0)
{
lean_dec_ref(v___x_291_);
goto v___jp_285_;
}
else
{
lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_293_ = l_Lean_Expr_appFnCleanup___redArg(v___x_291_);
v___x_294_ = l_Lean_Expr_isApp(v___x_293_);
if (v___x_294_ == 0)
{
lean_dec_ref(v___x_293_);
lean_dec_ref(v___x_291_);
goto v___jp_285_;
}
else
{
lean_object* v___x_295_; lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_295_ = l_Lean_Expr_appFnCleanup___redArg(v___x_293_);
lean_dec_ref(v___x_293_);
v___x_296_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHAddInt___redArg___closed__1));
v___x_297_ = l_Lean_Expr_isConstOf(v___x_295_, v___x_296_);
lean_dec_ref(v___x_295_);
if (v___x_297_ == 0)
{
lean_dec_ref(v___x_291_);
goto v___jp_285_;
}
else
{
lean_object* v_arg_298_; 
v_arg_298_ = lean_ctor_get(v___x_291_, 1);
lean_inc_ref(v_arg_298_);
lean_dec_ref(v___x_291_);
return l_Lean_Meta_Structural_isInstAddInt___redArg(v_arg_298_, v_a_283_);
}
}
}
}
else
{
uint8_t v_tag_301_; 
v_tag_301_ = 1;
struct lean_results_1 _res = {v___y_289_, v_tag_301_};
return _res;
}
v___jp_285_:
{
uint8_t v___x_286_; uint8_t v_tag_287_; lean_object* v___x_288_; 
v___x_286_ = 0;
v_tag_287_ = 0;
v___x_288_ = lean_box(v___x_286_);
struct lean_results_1 _res = {v___x_288_, v_tag_287_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAddInt___redArg___boxed(lean_object* v_e_302_, lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
lean_object* v_res_305_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddInt___redArg(v_e_302_, v_a_303_);
v_res_305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_305_, 0, _res.v0);
}
lean_dec(v_a_303_);
return v_res_305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHAddInt(lean_object* v_e_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_){
_start:
{
return l_Lean_Meta_Structural_isInstHAddInt___redArg(v_e_306_, v_a_308_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHAddInt___boxed(lean_object* v_e_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_){
_start:
{
lean_object* v_res_320_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddInt(v_e_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHSubInt___redArg(lean_object* v_e_324_, lean_object* v_a_325_){
_start:
{
lean_object* v___y_331_; uint8_t v___y_332_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_324_, v_a_325_);
v___y_331_ = _res.v0;
v___y_332_ = _res.v1;
}
if (v___y_332_ == 0)
{
lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_333_ = l_Lean_Expr_cleanupAnnotations(v___y_331_);
lean_dec(v___y_331_);
v___x_334_ = l_Lean_Expr_isApp(v___x_333_);
if (v___x_334_ == 0)
{
lean_dec_ref(v___x_333_);
goto v___jp_327_;
}
else
{
lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_335_ = l_Lean_Expr_appFnCleanup___redArg(v___x_333_);
v___x_336_ = l_Lean_Expr_isApp(v___x_335_);
if (v___x_336_ == 0)
{
lean_dec_ref(v___x_335_);
lean_dec_ref(v___x_333_);
goto v___jp_327_;
}
else
{
lean_object* v___x_337_; lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_337_ = l_Lean_Expr_appFnCleanup___redArg(v___x_335_);
lean_dec_ref(v___x_335_);
v___x_338_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHSubInt___redArg___closed__1));
v___x_339_ = l_Lean_Expr_isConstOf(v___x_337_, v___x_338_);
lean_dec_ref(v___x_337_);
if (v___x_339_ == 0)
{
lean_dec_ref(v___x_333_);
goto v___jp_327_;
}
else
{
lean_object* v_arg_340_; 
v_arg_340_ = lean_ctor_get(v___x_333_, 1);
lean_inc_ref(v_arg_340_);
lean_dec_ref(v___x_333_);
return l_Lean_Meta_Structural_isInstSubInt___redArg(v_arg_340_, v_a_325_);
}
}
}
}
else
{
uint8_t v_tag_343_; 
v_tag_343_ = 1;
struct lean_results_1 _res = {v___y_331_, v_tag_343_};
return _res;
}
v___jp_327_:
{
uint8_t v___x_328_; uint8_t v_tag_329_; lean_object* v___x_330_; 
v___x_328_ = 0;
v_tag_329_ = 0;
v___x_330_ = lean_box(v___x_328_);
struct lean_results_1 _res = {v___x_330_, v_tag_329_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHSubInt___redArg___boxed(lean_object* v_e_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHSubInt___redArg(v_e_344_, v_a_345_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
lean_dec(v_a_345_);
return v_res_347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHSubInt(lean_object* v_e_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
return l_Lean_Meta_Structural_isInstHSubInt___redArg(v_e_348_, v_a_350_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHSubInt___boxed(lean_object* v_e_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_){
_start:
{
lean_object* v_res_362_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHSubInt(v_e_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
v_res_362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_362_, 0, _res.v0);
}
lean_dec(v_a_360_);
lean_dec_ref(v_a_359_);
lean_dec(v_a_358_);
lean_dec_ref(v_a_357_);
return v_res_362_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHMulInt___redArg(lean_object* v_e_366_, lean_object* v_a_367_){
_start:
{
lean_object* v___y_373_; uint8_t v___y_374_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_366_, v_a_367_);
v___y_373_ = _res.v0;
v___y_374_ = _res.v1;
}
if (v___y_374_ == 0)
{
lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_375_ = l_Lean_Expr_cleanupAnnotations(v___y_373_);
lean_dec(v___y_373_);
v___x_376_ = l_Lean_Expr_isApp(v___x_375_);
if (v___x_376_ == 0)
{
lean_dec_ref(v___x_375_);
goto v___jp_369_;
}
else
{
lean_object* v___x_377_; uint8_t v___x_378_; 
v___x_377_ = l_Lean_Expr_appFnCleanup___redArg(v___x_375_);
v___x_378_ = l_Lean_Expr_isApp(v___x_377_);
if (v___x_378_ == 0)
{
lean_dec_ref(v___x_377_);
lean_dec_ref(v___x_375_);
goto v___jp_369_;
}
else
{
lean_object* v___x_379_; lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_379_ = l_Lean_Expr_appFnCleanup___redArg(v___x_377_);
lean_dec_ref(v___x_377_);
v___x_380_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHMulInt___redArg___closed__1));
v___x_381_ = l_Lean_Expr_isConstOf(v___x_379_, v___x_380_);
lean_dec_ref(v___x_379_);
if (v___x_381_ == 0)
{
lean_dec_ref(v___x_375_);
goto v___jp_369_;
}
else
{
lean_object* v_arg_382_; 
v_arg_382_ = lean_ctor_get(v___x_375_, 1);
lean_inc_ref(v_arg_382_);
lean_dec_ref(v___x_375_);
return l_Lean_Meta_Structural_isInstMulInt___redArg(v_arg_382_, v_a_367_);
}
}
}
}
else
{
uint8_t v_tag_385_; 
v_tag_385_ = 1;
struct lean_results_1 _res = {v___y_373_, v_tag_385_};
return _res;
}
v___jp_369_:
{
uint8_t v___x_370_; uint8_t v_tag_371_; lean_object* v___x_372_; 
v___x_370_ = 0;
v_tag_371_ = 0;
v___x_372_ = lean_box(v___x_370_);
struct lean_results_1 _res = {v___x_372_, v_tag_371_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHMulInt___redArg___boxed(lean_object* v_e_386_, lean_object* v_a_387_, lean_object* v_a_388_){
_start:
{
lean_object* v_res_389_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_e_386_, v_a_387_);
v_res_389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_389_, 0, _res.v0);
}
lean_dec(v_a_387_);
return v_res_389_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHMulInt(lean_object* v_e_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_){
_start:
{
return l_Lean_Meta_Structural_isInstHMulInt___redArg(v_e_390_, v_a_392_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHMulInt___boxed(lean_object* v_e_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_){
_start:
{
lean_object* v_res_404_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulInt(v_e_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
v_res_404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_404_, 0, _res.v0);
}
lean_dec(v_a_402_);
lean_dec_ref(v_a_401_);
lean_dec(v_a_400_);
lean_dec_ref(v_a_399_);
return v_res_404_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHDivInt___redArg(lean_object* v_e_408_, lean_object* v_a_409_){
_start:
{
lean_object* v___y_415_; uint8_t v___y_416_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_408_, v_a_409_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
if (v___y_416_ == 0)
{
lean_object* v___x_417_; uint8_t v___x_418_; 
v___x_417_ = l_Lean_Expr_cleanupAnnotations(v___y_415_);
lean_dec(v___y_415_);
v___x_418_ = l_Lean_Expr_isApp(v___x_417_);
if (v___x_418_ == 0)
{
lean_dec_ref(v___x_417_);
goto v___jp_411_;
}
else
{
lean_object* v___x_419_; uint8_t v___x_420_; 
v___x_419_ = l_Lean_Expr_appFnCleanup___redArg(v___x_417_);
v___x_420_ = l_Lean_Expr_isApp(v___x_419_);
if (v___x_420_ == 0)
{
lean_dec_ref(v___x_419_);
lean_dec_ref(v___x_417_);
goto v___jp_411_;
}
else
{
lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v___x_423_; 
v___x_421_ = l_Lean_Expr_appFnCleanup___redArg(v___x_419_);
lean_dec_ref(v___x_419_);
v___x_422_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHDivInt___redArg___closed__1));
v___x_423_ = l_Lean_Expr_isConstOf(v___x_421_, v___x_422_);
lean_dec_ref(v___x_421_);
if (v___x_423_ == 0)
{
lean_dec_ref(v___x_417_);
goto v___jp_411_;
}
else
{
lean_object* v_arg_424_; 
v_arg_424_ = lean_ctor_get(v___x_417_, 1);
lean_inc_ref(v_arg_424_);
lean_dec_ref(v___x_417_);
return l_Lean_Meta_Structural_isInstDivInt___redArg(v_arg_424_, v_a_409_);
}
}
}
}
else
{
uint8_t v_tag_427_; 
v_tag_427_ = 1;
struct lean_results_1 _res = {v___y_415_, v_tag_427_};
return _res;
}
v___jp_411_:
{
uint8_t v___x_412_; uint8_t v_tag_413_; lean_object* v___x_414_; 
v___x_412_ = 0;
v_tag_413_ = 0;
v___x_414_ = lean_box(v___x_412_);
struct lean_results_1 _res = {v___x_414_, v_tag_413_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHDivInt___redArg___boxed(lean_object* v_e_428_, lean_object* v_a_429_, lean_object* v_a_430_){
_start:
{
lean_object* v_res_431_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHDivInt___redArg(v_e_428_, v_a_429_);
v_res_431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_431_, 0, _res.v0);
}
lean_dec(v_a_429_);
return v_res_431_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHDivInt(lean_object* v_e_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_){
_start:
{
return l_Lean_Meta_Structural_isInstHDivInt___redArg(v_e_432_, v_a_434_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHDivInt___boxed(lean_object* v_e_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
lean_object* v_res_446_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHDivInt(v_e_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_);
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
lean_dec(v_a_444_);
lean_dec_ref(v_a_443_);
lean_dec(v_a_442_);
lean_dec_ref(v_a_441_);
return v_res_446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHModInt___redArg(lean_object* v_e_450_, lean_object* v_a_451_){
_start:
{
lean_object* v___y_457_; uint8_t v___y_458_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_450_, v_a_451_);
v___y_457_ = _res.v0;
v___y_458_ = _res.v1;
}
if (v___y_458_ == 0)
{
lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_459_ = l_Lean_Expr_cleanupAnnotations(v___y_457_);
lean_dec(v___y_457_);
v___x_460_ = l_Lean_Expr_isApp(v___x_459_);
if (v___x_460_ == 0)
{
lean_dec_ref(v___x_459_);
goto v___jp_453_;
}
else
{
lean_object* v___x_461_; uint8_t v___x_462_; 
v___x_461_ = l_Lean_Expr_appFnCleanup___redArg(v___x_459_);
v___x_462_ = l_Lean_Expr_isApp(v___x_461_);
if (v___x_462_ == 0)
{
lean_dec_ref(v___x_461_);
lean_dec_ref(v___x_459_);
goto v___jp_453_;
}
else
{
lean_object* v___x_463_; lean_object* v___x_464_; uint8_t v___x_465_; 
v___x_463_ = l_Lean_Expr_appFnCleanup___redArg(v___x_461_);
lean_dec_ref(v___x_461_);
v___x_464_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHModInt___redArg___closed__1));
v___x_465_ = l_Lean_Expr_isConstOf(v___x_463_, v___x_464_);
lean_dec_ref(v___x_463_);
if (v___x_465_ == 0)
{
lean_dec_ref(v___x_459_);
goto v___jp_453_;
}
else
{
lean_object* v_arg_466_; 
v_arg_466_ = lean_ctor_get(v___x_459_, 1);
lean_inc_ref(v_arg_466_);
lean_dec_ref(v___x_459_);
return l_Lean_Meta_Structural_isInstModInt___redArg(v_arg_466_, v_a_451_);
}
}
}
}
else
{
uint8_t v_tag_469_; 
v_tag_469_ = 1;
struct lean_results_1 _res = {v___y_457_, v_tag_469_};
return _res;
}
v___jp_453_:
{
uint8_t v___x_454_; uint8_t v_tag_455_; lean_object* v___x_456_; 
v___x_454_ = 0;
v_tag_455_ = 0;
v___x_456_ = lean_box(v___x_454_);
struct lean_results_1 _res = {v___x_456_, v_tag_455_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHModInt___redArg___boxed(lean_object* v_e_470_, lean_object* v_a_471_, lean_object* v_a_472_){
_start:
{
lean_object* v_res_473_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHModInt___redArg(v_e_470_, v_a_471_);
v_res_473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_473_, 0, _res.v0);
}
lean_dec(v_a_471_);
return v_res_473_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHModInt(lean_object* v_e_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_){
_start:
{
return l_Lean_Meta_Structural_isInstHModInt___redArg(v_e_474_, v_a_476_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHModInt___boxed(lean_object* v_e_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_){
_start:
{
lean_object* v_res_488_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHModInt(v_e_482_, v_a_483_, v_a_484_, v_a_485_, v_a_486_);
v_res_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_488_, 0, _res.v0);
}
lean_dec(v_a_486_);
lean_dec_ref(v_a_485_);
lean_dec(v_a_484_);
lean_dec_ref(v_a_483_);
return v_res_488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLTInt___redArg(lean_object* v_e_493_, lean_object* v_a_494_){
_start:
{
lean_object* v___y_496_; uint8_t v___y_497_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_493_, v_a_494_);
v___y_496_ = _res.v0;
v___y_497_ = _res.v1;
}
if (v___y_497_ == 0)
{
lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v___x_500_; uint8_t v_tag_501_; lean_object* v___x_502_; 
v___x_498_ = l_Lean_Expr_cleanupAnnotations(v___y_496_);
lean_dec(v___y_496_);
v___x_499_ = ((lean_object*)(l_Lean_Meta_Structural_isInstLTInt___redArg___closed__1));
v___x_500_ = l_Lean_Expr_isConstOf(v___x_498_, v___x_499_);
lean_dec_ref(v___x_498_);
v_tag_501_ = 0;
v___x_502_ = lean_box(v___x_500_);
struct lean_results_1 _res = {v___x_502_, v_tag_501_};
return _res;
}
else
{
uint8_t v_tag_503_; 
v_tag_503_ = 1;
struct lean_results_1 _res = {v___y_496_, v_tag_503_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLTInt___redArg___boxed(lean_object* v_e_504_, lean_object* v_a_505_, lean_object* v_a_506_){
_start:
{
lean_object* v_res_507_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLTInt___redArg(v_e_504_, v_a_505_);
v_res_507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_507_, 0, _res.v0);
}
lean_dec(v_a_505_);
return v_res_507_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLTInt(lean_object* v_e_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_){
_start:
{
return l_Lean_Meta_Structural_isInstLTInt___redArg(v_e_508_, v_a_510_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLTInt___boxed(lean_object* v_e_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_){
_start:
{
lean_object* v_res_522_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLTInt(v_e_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_);
v_res_522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_522_, 0, _res.v0);
}
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec(v_a_518_);
lean_dec_ref(v_a_517_);
return v_res_522_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLEInt___redArg(lean_object* v_e_527_, lean_object* v_a_528_){
_start:
{
lean_object* v___y_530_; uint8_t v___y_531_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_527_, v_a_528_);
v___y_530_ = _res.v0;
v___y_531_ = _res.v1;
}
if (v___y_531_ == 0)
{
lean_object* v___x_532_; lean_object* v___x_533_; uint8_t v___x_534_; uint8_t v_tag_535_; lean_object* v___x_536_; 
v___x_532_ = l_Lean_Expr_cleanupAnnotations(v___y_530_);
lean_dec(v___y_530_);
v___x_533_ = ((lean_object*)(l_Lean_Meta_Structural_isInstLEInt___redArg___closed__1));
v___x_534_ = l_Lean_Expr_isConstOf(v___x_532_, v___x_533_);
lean_dec_ref(v___x_532_);
v_tag_535_ = 0;
v___x_536_ = lean_box(v___x_534_);
struct lean_results_1 _res = {v___x_536_, v_tag_535_};
return _res;
}
else
{
uint8_t v_tag_537_; 
v_tag_537_ = 1;
struct lean_results_1 _res = {v___y_530_, v_tag_537_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLEInt___redArg___boxed(lean_object* v_e_538_, lean_object* v_a_539_, lean_object* v_a_540_){
_start:
{
lean_object* v_res_541_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLEInt___redArg(v_e_538_, v_a_539_);
v_res_541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_541_, 0, _res.v0);
}
lean_dec(v_a_539_);
return v_res_541_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstLEInt(lean_object* v_e_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_){
_start:
{
return l_Lean_Meta_Structural_isInstLEInt___redArg(v_e_542_, v_a_544_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstLEInt___boxed(lean_object* v_e_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_){
_start:
{
lean_object* v_res_556_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLEInt(v_e_550_, v_a_551_, v_a_552_, v_a_553_, v_a_554_);
v_res_556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_556_, 0, _res.v0);
}
lean_dec(v_a_554_);
lean_dec_ref(v_a_553_);
lean_dec(v_a_552_);
lean_dec_ref(v_a_551_);
return v_res_556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNatPowInt___redArg(lean_object* v_e_561_, lean_object* v_a_562_){
_start:
{
lean_object* v___y_564_; uint8_t v___y_565_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_561_, v_a_562_);
v___y_564_ = _res.v0;
v___y_565_ = _res.v1;
}
if (v___y_565_ == 0)
{
lean_object* v___x_566_; lean_object* v___x_567_; uint8_t v___x_568_; uint8_t v_tag_569_; lean_object* v___x_570_; 
v___x_566_ = l_Lean_Expr_cleanupAnnotations(v___y_564_);
lean_dec(v___y_564_);
v___x_567_ = ((lean_object*)(l_Lean_Meta_Structural_isInstNatPowInt___redArg___closed__1));
v___x_568_ = l_Lean_Expr_isConstOf(v___x_566_, v___x_567_);
lean_dec_ref(v___x_566_);
v_tag_569_ = 0;
v___x_570_ = lean_box(v___x_568_);
struct lean_results_1 _res = {v___x_570_, v_tag_569_};
return _res;
}
else
{
uint8_t v_tag_571_; 
v_tag_571_ = 1;
struct lean_results_1 _res = {v___y_564_, v_tag_571_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNatPowInt___redArg___boxed(lean_object* v_e_572_, lean_object* v_a_573_, lean_object* v_a_574_){
_start:
{
lean_object* v_res_575_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstNatPowInt___redArg(v_e_572_, v_a_573_);
v_res_575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_575_, 0, _res.v0);
}
lean_dec(v_a_573_);
return v_res_575_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstNatPowInt(lean_object* v_e_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_){
_start:
{
return l_Lean_Meta_Structural_isInstNatPowInt___redArg(v_e_576_, v_a_578_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstNatPowInt___boxed(lean_object* v_e_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_){
_start:
{
lean_object* v_res_590_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstNatPowInt(v_e_584_, v_a_585_, v_a_586_, v_a_587_, v_a_588_);
v_res_590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_590_, 0, _res.v0);
}
lean_dec(v_a_588_);
lean_dec_ref(v_a_587_);
lean_dec(v_a_586_);
lean_dec_ref(v_a_585_);
return v_res_590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstPowInt___redArg(lean_object* v_e_594_, lean_object* v_a_595_){
_start:
{
lean_object* v___y_601_; uint8_t v___y_602_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_594_, v_a_595_);
v___y_601_ = _res.v0;
v___y_602_ = _res.v1;
}
if (v___y_602_ == 0)
{
lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_603_ = l_Lean_Expr_cleanupAnnotations(v___y_601_);
lean_dec(v___y_601_);
v___x_604_ = l_Lean_Expr_isApp(v___x_603_);
if (v___x_604_ == 0)
{
lean_dec_ref(v___x_603_);
goto v___jp_597_;
}
else
{
lean_object* v___x_605_; uint8_t v___x_606_; 
v___x_605_ = l_Lean_Expr_appFnCleanup___redArg(v___x_603_);
v___x_606_ = l_Lean_Expr_isApp(v___x_605_);
if (v___x_606_ == 0)
{
lean_dec_ref(v___x_605_);
lean_dec_ref(v___x_603_);
goto v___jp_597_;
}
else
{
lean_object* v___x_607_; lean_object* v___x_608_; uint8_t v___x_609_; 
v___x_607_ = l_Lean_Expr_appFnCleanup___redArg(v___x_605_);
lean_dec_ref(v___x_605_);
v___x_608_ = ((lean_object*)(l_Lean_Meta_Structural_isInstPowInt___redArg___closed__1));
v___x_609_ = l_Lean_Expr_isConstOf(v___x_607_, v___x_608_);
lean_dec_ref(v___x_607_);
if (v___x_609_ == 0)
{
lean_dec_ref(v___x_603_);
goto v___jp_597_;
}
else
{
lean_object* v_arg_610_; 
v_arg_610_ = lean_ctor_get(v___x_603_, 1);
lean_inc_ref(v_arg_610_);
lean_dec_ref(v___x_603_);
return l_Lean_Meta_Structural_isInstNatPowInt___redArg(v_arg_610_, v_a_595_);
}
}
}
}
else
{
uint8_t v_tag_613_; 
v_tag_613_ = 1;
struct lean_results_1 _res = {v___y_601_, v_tag_613_};
return _res;
}
v___jp_597_:
{
uint8_t v___x_598_; uint8_t v_tag_599_; lean_object* v___x_600_; 
v___x_598_ = 0;
v_tag_599_ = 0;
v___x_600_ = lean_box(v___x_598_);
struct lean_results_1 _res = {v___x_600_, v_tag_599_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstPowInt___redArg___boxed(lean_object* v_e_614_, lean_object* v_a_615_, lean_object* v_a_616_){
_start:
{
lean_object* v_res_617_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstPowInt___redArg(v_e_614_, v_a_615_);
v_res_617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_617_, 0, _res.v0);
}
lean_dec(v_a_615_);
return v_res_617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstPowInt(lean_object* v_e_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_){
_start:
{
return l_Lean_Meta_Structural_isInstPowInt___redArg(v_e_618_, v_a_620_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstPowInt___boxed(lean_object* v_e_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_){
_start:
{
lean_object* v_res_632_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstPowInt(v_e_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_);
v_res_632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_632_, 0, _res.v0);
}
lean_dec(v_a_630_);
lean_dec_ref(v_a_629_);
lean_dec(v_a_628_);
lean_dec_ref(v_a_627_);
return v_res_632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHPowInt___redArg(lean_object* v_e_636_, lean_object* v_a_637_){
_start:
{
lean_object* v___y_643_; uint8_t v___y_644_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_636_, v_a_637_);
v___y_643_ = _res.v0;
v___y_644_ = _res.v1;
}
if (v___y_644_ == 0)
{
lean_object* v___x_645_; uint8_t v___x_646_; 
v___x_645_ = l_Lean_Expr_cleanupAnnotations(v___y_643_);
lean_dec(v___y_643_);
v___x_646_ = l_Lean_Expr_isApp(v___x_645_);
if (v___x_646_ == 0)
{
lean_dec_ref(v___x_645_);
goto v___jp_639_;
}
else
{
lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_647_ = l_Lean_Expr_appFnCleanup___redArg(v___x_645_);
v___x_648_ = l_Lean_Expr_isApp(v___x_647_);
if (v___x_648_ == 0)
{
lean_dec_ref(v___x_647_);
lean_dec_ref(v___x_645_);
goto v___jp_639_;
}
else
{
lean_object* v___x_649_; uint8_t v___x_650_; 
v___x_649_ = l_Lean_Expr_appFnCleanup___redArg(v___x_647_);
lean_dec_ref(v___x_647_);
v___x_650_ = l_Lean_Expr_isApp(v___x_649_);
if (v___x_650_ == 0)
{
lean_dec_ref(v___x_649_);
lean_dec_ref(v___x_645_);
goto v___jp_639_;
}
else
{
lean_object* v___x_651_; lean_object* v___x_652_; uint8_t v___x_653_; 
v___x_651_ = l_Lean_Expr_appFnCleanup___redArg(v___x_649_);
lean_dec_ref(v___x_649_);
v___x_652_ = ((lean_object*)(l_Lean_Meta_Structural_isInstHPowInt___redArg___closed__1));
v___x_653_ = l_Lean_Expr_isConstOf(v___x_651_, v___x_652_);
lean_dec_ref(v___x_651_);
if (v___x_653_ == 0)
{
lean_dec_ref(v___x_645_);
goto v___jp_639_;
}
else
{
lean_object* v_arg_654_; 
v_arg_654_ = lean_ctor_get(v___x_645_, 1);
lean_inc_ref(v_arg_654_);
lean_dec_ref(v___x_645_);
return l_Lean_Meta_Structural_isInstPowInt___redArg(v_arg_654_, v_a_637_);
}
}
}
}
}
else
{
uint8_t v_tag_657_; 
v_tag_657_ = 1;
struct lean_results_1 _res = {v___y_643_, v_tag_657_};
return _res;
}
v___jp_639_:
{
uint8_t v___x_640_; uint8_t v_tag_641_; lean_object* v___x_642_; 
v___x_640_ = 0;
v_tag_641_ = 0;
v___x_642_ = lean_box(v___x_640_);
struct lean_results_1 _res = {v___x_642_, v_tag_641_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHPowInt___redArg___boxed(lean_object* v_e_658_, lean_object* v_a_659_, lean_object* v_a_660_){
_start:
{
lean_object* v_res_661_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHPowInt___redArg(v_e_658_, v_a_659_);
v_res_661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_661_, 0, _res.v0);
}
lean_dec(v_a_659_);
return v_res_661_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Structural_isInstHPowInt(lean_object* v_e_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_){
_start:
{
return l_Lean_Meta_Structural_isInstHPowInt___redArg(v_e_662_, v_a_664_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Structural_isInstHPowInt___boxed(lean_object* v_e_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_){
_start:
{
lean_object* v_res_676_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHPowInt(v_e_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_);
v_res_676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_676_, 0, _res.v0);
}
lean_dec(v_a_674_);
lean_dec_ref(v_a_673_);
lean_dec(v_a_672_);
lean_dec_ref(v_a_671_);
return v_res_676_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstNegInt(lean_object* v_e_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_){
_start:
{
lean_object* v___y_683_; uint8_t v___y_684_; 
lean_inc_ref(v_e_677_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstNegInt___redArg(v_e_677_, v_a_679_);
v___y_683_ = _res.v0;
v___y_684_ = _res.v1;
}
if (v___y_684_ == 0)
{
uint8_t v___x_685_; 
v___x_685_ = lean_unbox(v___y_683_);
if (v___x_685_ == 0)
{
lean_object* v___x_686_; 
lean_dec(v___y_683_);
v___x_686_ = l_Lean_Int_mkInstNeg;
return l_Lean_Meta_isDefEqI(v_e_677_, v___x_686_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
}
else
{
lean_dec_ref(v_e_677_);
struct lean_results_1 _res = {v___y_683_, v___y_684_};
return _res;
}
}
else
{
lean_dec_ref(v_e_677_);
struct lean_results_1 _res = {v___y_683_, v___y_684_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstNegInt___boxed(lean_object* v_e_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_){
_start:
{
lean_object* v_res_695_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstNegInt(v_e_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
lean_dec(v_a_691_);
lean_dec_ref(v_a_690_);
return v_res_695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstAddInt(lean_object* v_e_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_){
_start:
{
lean_object* v___y_702_; uint8_t v___y_703_; 
lean_inc_ref(v_e_696_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstAddInt___redArg(v_e_696_, v_a_698_);
v___y_702_ = _res.v0;
v___y_703_ = _res.v1;
}
if (v___y_703_ == 0)
{
uint8_t v___x_704_; 
v___x_704_ = lean_unbox(v___y_702_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; 
lean_dec(v___y_702_);
v___x_705_ = l_Lean_Int_mkInstAdd;
return l_Lean_Meta_isDefEqI(v_e_696_, v___x_705_, v_a_697_, v_a_698_, v_a_699_, v_a_700_);
}
else
{
lean_dec_ref(v_e_696_);
struct lean_results_1 _res = {v___y_702_, v___y_703_};
return _res;
}
}
else
{
lean_dec_ref(v_e_696_);
struct lean_results_1 _res = {v___y_702_, v___y_703_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstAddInt___boxed(lean_object* v_e_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_){
_start:
{
lean_object* v_res_714_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstAddInt(v_e_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_);
v_res_714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_714_, 0, _res.v0);
}
lean_dec(v_a_712_);
lean_dec_ref(v_a_711_);
lean_dec(v_a_710_);
lean_dec_ref(v_a_709_);
return v_res_714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstHAddInt(lean_object* v_e_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v___y_721_; uint8_t v___y_722_; 
lean_inc_ref(v_e_715_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHAddInt___redArg(v_e_715_, v_a_717_);
v___y_721_ = _res.v0;
v___y_722_ = _res.v1;
}
if (v___y_722_ == 0)
{
uint8_t v___x_723_; 
v___x_723_ = lean_unbox(v___y_721_);
if (v___x_723_ == 0)
{
lean_object* v___x_724_; 
lean_dec(v___y_721_);
v___x_724_ = l_Lean_Int_mkInstHAdd;
return l_Lean_Meta_isDefEqI(v_e_715_, v___x_724_, v_a_716_, v_a_717_, v_a_718_, v_a_719_);
}
else
{
lean_dec_ref(v_e_715_);
struct lean_results_1 _res = {v___y_721_, v___y_722_};
return _res;
}
}
else
{
lean_dec_ref(v_e_715_);
struct lean_results_1 _res = {v___y_721_, v___y_722_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstHAddInt___boxed(lean_object* v_e_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
lean_object* v_res_733_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstHAddInt(v_e_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_);
v_res_733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_733_, 0, _res.v0);
}
lean_dec(v_a_731_);
lean_dec_ref(v_a_730_);
lean_dec(v_a_729_);
lean_dec_ref(v_a_728_);
return v_res_733_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstSubInt(lean_object* v_e_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_){
_start:
{
lean_object* v___y_740_; uint8_t v___y_741_; 
lean_inc_ref(v_e_734_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstSubInt___redArg(v_e_734_, v_a_736_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
if (v___y_741_ == 0)
{
uint8_t v___x_742_; 
v___x_742_ = lean_unbox(v___y_740_);
if (v___x_742_ == 0)
{
lean_object* v___x_743_; 
lean_dec(v___y_740_);
v___x_743_ = l_Lean_Int_mkInstSub;
return l_Lean_Meta_isDefEqI(v_e_734_, v___x_743_, v_a_735_, v_a_736_, v_a_737_, v_a_738_);
}
else
{
lean_dec_ref(v_e_734_);
struct lean_results_1 _res = {v___y_740_, v___y_741_};
return _res;
}
}
else
{
lean_dec_ref(v_e_734_);
struct lean_results_1 _res = {v___y_740_, v___y_741_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstSubInt___boxed(lean_object* v_e_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_){
_start:
{
lean_object* v_res_752_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstSubInt(v_e_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_);
v_res_752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_752_, 0, _res.v0);
}
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
lean_dec(v_a_748_);
lean_dec_ref(v_a_747_);
return v_res_752_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstHSubInt(lean_object* v_e_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_){
_start:
{
lean_object* v___y_759_; uint8_t v___y_760_; 
lean_inc_ref(v_e_753_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHSubInt___redArg(v_e_753_, v_a_755_);
v___y_759_ = _res.v0;
v___y_760_ = _res.v1;
}
if (v___y_760_ == 0)
{
uint8_t v___x_761_; 
v___x_761_ = lean_unbox(v___y_759_);
if (v___x_761_ == 0)
{
lean_object* v___x_762_; 
lean_dec(v___y_759_);
v___x_762_ = l_Lean_Int_mkInstHSub;
return l_Lean_Meta_isDefEqI(v_e_753_, v___x_762_, v_a_754_, v_a_755_, v_a_756_, v_a_757_);
}
else
{
lean_dec_ref(v_e_753_);
struct lean_results_1 _res = {v___y_759_, v___y_760_};
return _res;
}
}
else
{
lean_dec_ref(v_e_753_);
struct lean_results_1 _res = {v___y_759_, v___y_760_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstHSubInt___boxed(lean_object* v_e_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_){
_start:
{
lean_object* v_res_771_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstHSubInt(v_e_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_);
v_res_771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_771_, 0, _res.v0);
}
lean_dec(v_a_769_);
lean_dec_ref(v_a_768_);
lean_dec(v_a_767_);
lean_dec_ref(v_a_766_);
return v_res_771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstMulInt(lean_object* v_e_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_){
_start:
{
lean_object* v___y_778_; uint8_t v___y_779_; 
lean_inc_ref(v_e_772_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstMulInt___redArg(v_e_772_, v_a_774_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
if (v___y_779_ == 0)
{
uint8_t v___x_780_; 
v___x_780_ = lean_unbox(v___y_778_);
if (v___x_780_ == 0)
{
lean_object* v___x_781_; 
lean_dec(v___y_778_);
v___x_781_ = l_Lean_Int_mkInstMul;
return l_Lean_Meta_isDefEqI(v_e_772_, v___x_781_, v_a_773_, v_a_774_, v_a_775_, v_a_776_);
}
else
{
lean_dec_ref(v_e_772_);
struct lean_results_1 _res = {v___y_778_, v___y_779_};
return _res;
}
}
else
{
lean_dec_ref(v_e_772_);
struct lean_results_1 _res = {v___y_778_, v___y_779_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstMulInt___boxed(lean_object* v_e_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_){
_start:
{
lean_object* v_res_790_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstMulInt(v_e_784_, v_a_785_, v_a_786_, v_a_787_, v_a_788_);
v_res_790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_790_, 0, _res.v0);
}
lean_dec(v_a_788_);
lean_dec_ref(v_a_787_);
lean_dec(v_a_786_);
lean_dec_ref(v_a_785_);
return v_res_790_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstHMulInt(lean_object* v_e_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_){
_start:
{
lean_object* v___y_797_; uint8_t v___y_798_; 
lean_inc_ref(v_e_791_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstHMulInt___redArg(v_e_791_, v_a_793_);
v___y_797_ = _res.v0;
v___y_798_ = _res.v1;
}
if (v___y_798_ == 0)
{
uint8_t v___x_799_; 
v___x_799_ = lean_unbox(v___y_797_);
if (v___x_799_ == 0)
{
lean_object* v___x_800_; 
lean_dec(v___y_797_);
v___x_800_ = l_Lean_Int_mkInstHMul;
return l_Lean_Meta_isDefEqI(v_e_791_, v___x_800_, v_a_792_, v_a_793_, v_a_794_, v_a_795_);
}
else
{
lean_dec_ref(v_e_791_);
struct lean_results_1 _res = {v___y_797_, v___y_798_};
return _res;
}
}
else
{
lean_dec_ref(v_e_791_);
struct lean_results_1 _res = {v___y_797_, v___y_798_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstHMulInt___boxed(lean_object* v_e_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_){
_start:
{
lean_object* v_res_809_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstHMulInt(v_e_803_, v_a_804_, v_a_805_, v_a_806_, v_a_807_);
v_res_809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_809_, 0, _res.v0);
}
lean_dec(v_a_807_);
lean_dec_ref(v_a_806_);
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
return v_res_809_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstLTInt(lean_object* v_e_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_){
_start:
{
lean_object* v___y_816_; uint8_t v___y_817_; 
lean_inc_ref(v_e_810_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLTInt___redArg(v_e_810_, v_a_812_);
v___y_816_ = _res.v0;
v___y_817_ = _res.v1;
}
if (v___y_817_ == 0)
{
uint8_t v___x_818_; 
v___x_818_ = lean_unbox(v___y_816_);
if (v___x_818_ == 0)
{
lean_object* v___x_819_; 
lean_dec(v___y_816_);
v___x_819_ = l_Lean_Int_mkInstLT;
return l_Lean_Meta_isDefEqI(v_e_810_, v___x_819_, v_a_811_, v_a_812_, v_a_813_, v_a_814_);
}
else
{
lean_dec_ref(v_e_810_);
struct lean_results_1 _res = {v___y_816_, v___y_817_};
return _res;
}
}
else
{
lean_dec_ref(v_e_810_);
struct lean_results_1 _res = {v___y_816_, v___y_817_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstLTInt___boxed(lean_object* v_e_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_){
_start:
{
lean_object* v_res_828_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstLTInt(v_e_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_);
v_res_828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_828_, 0, _res.v0);
}
lean_dec(v_a_826_);
lean_dec_ref(v_a_825_);
lean_dec(v_a_824_);
lean_dec_ref(v_a_823_);
return v_res_828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstLEInt(lean_object* v_e_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_){
_start:
{
lean_object* v___y_835_; uint8_t v___y_836_; 
lean_inc_ref(v_e_829_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstLEInt___redArg(v_e_829_, v_a_831_);
v___y_835_ = _res.v0;
v___y_836_ = _res.v1;
}
if (v___y_836_ == 0)
{
uint8_t v___x_837_; 
v___x_837_ = lean_unbox(v___y_835_);
if (v___x_837_ == 0)
{
lean_object* v___x_838_; 
lean_dec(v___y_835_);
v___x_838_ = l_Lean_Int_mkInstLE;
return l_Lean_Meta_isDefEqI(v_e_829_, v___x_838_, v_a_830_, v_a_831_, v_a_832_, v_a_833_);
}
else
{
lean_dec_ref(v_e_829_);
struct lean_results_1 _res = {v___y_835_, v___y_836_};
return _res;
}
}
else
{
lean_dec_ref(v_e_829_);
struct lean_results_1 _res = {v___y_835_, v___y_836_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstLEInt___boxed(lean_object* v_e_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_){
_start:
{
lean_object* v_res_847_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstLEInt(v_e_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_);
v_res_847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_847_, 0, _res.v0);
}
lean_dec(v_a_845_);
lean_dec_ref(v_a_844_);
lean_dec(v_a_843_);
lean_dec_ref(v_a_842_);
return v_res_847_;
}
}
static lean_object* _init_l_Lean_Meta_DefEq_isInstDvdInt___closed__0(void){
_start:
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_848_ = lean_box(0);
v___x_849_ = ((lean_object*)(l_Lean_Meta_Structural_isInstDvdInt___redArg___closed__1));
v___x_850_ = l_Lean_mkConst(v___x_849_, v___x_848_);
return v___x_850_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_DefEq_isInstDvdInt(lean_object* v_e_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_){
_start:
{
lean_object* v___y_857_; uint8_t v___y_858_; 
lean_inc_ref(v_e_851_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstDvdInt___redArg(v_e_851_, v_a_853_);
v___y_857_ = _res.v0;
v___y_858_ = _res.v1;
}
if (v___y_858_ == 0)
{
uint8_t v___x_859_; 
v___x_859_ = lean_unbox(v___y_857_);
if (v___x_859_ == 0)
{
lean_object* v___x_860_; 
lean_dec(v___y_857_);
v___x_860_ = lean_obj_once(&l_Lean_Meta_DefEq_isInstDvdInt___closed__0, &l_Lean_Meta_DefEq_isInstDvdInt___closed__0_once, _init_l_Lean_Meta_DefEq_isInstDvdInt___closed__0);
return l_Lean_Meta_isDefEqI(v_e_851_, v___x_860_, v_a_852_, v_a_853_, v_a_854_, v_a_855_);
}
else
{
lean_dec_ref(v_e_851_);
struct lean_results_1 _res = {v___y_857_, v___y_858_};
return _res;
}
}
else
{
lean_dec_ref(v_e_851_);
struct lean_results_1 _res = {v___y_857_, v___y_858_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DefEq_isInstDvdInt___boxed(lean_object* v_e_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_){
_start:
{
lean_object* v_res_869_; 
{
struct lean_results_1 _res = l_Lean_Meta_DefEq_isInstDvdInt(v_e_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_);
v_res_869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_869_, 0, _res.v0);
}
lean_dec(v_a_867_);
lean_dec_ref(v_a_866_);
lean_dec(v_a_865_);
lean_dec_ref(v_a_864_);
return v_res_869_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_IntInstTesters(uint8_t builtin) {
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
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_IntInstTesters(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_IntInstTesters(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_IntInstTesters(builtin);
}
#ifdef __cplusplus
}
#endif
