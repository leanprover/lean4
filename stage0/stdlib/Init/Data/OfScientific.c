// Lean compiler output
// Module: Init.Data.OfScientific
// Imports: public import Init.Data.OfScientific.Basic public import Init.Data.Float.Float32 import Init.Data.Nat.Log2 import Init.Meta import Init.Data.Array.Lemmas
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
uint32_t l_Float32_Model_ofScientific(lean_object*, lean_object*);
float lean_float32_of_bits(uint32_t);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Int_negOfNat(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
float lean_uint64_to_float32(uint64_t);
float lean_float32_mul(float, float);
float lean_float32_div(float, float);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
uint64_t l_Float_Model_ofScientific(lean_object*, lean_object*);
double lean_float_of_bits(uint64_t);
double lean_uint64_to_float(uint64_t);
double lean_float_mul(double, double);
double lean_float_div(double, double);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
double lean_float_negate(double);
float lean_float32_negate(float);
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(146, 213, 77, 6, 207, 240, 128, 68)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__1 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__1_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(80, 239, 226, 214, 228, 26, 75, 68)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__2 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__2_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(64, 140, 181, 120, 29, 175, 21, 68)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__3 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__3_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 61, 145, 96, 228, 88, 225, 67)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__4 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__4_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 200, 78, 103, 109, 193, 171, 67)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__5 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__5_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 160, 216, 133, 87, 52, 118, 67)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__6 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__6_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 128, 224, 55, 121, 195, 65, 67)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__7 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__7_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 52, 38, 245, 107, 12, 67)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__8 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__8_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 144, 30, 196, 188, 214, 66)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__9 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__9_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 64, 229, 156, 48, 162, 66)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__10 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__10_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 162, 148, 26, 109, 66)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__11 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__11_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 232, 118, 72, 55, 66)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__12 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__12_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 32, 95, 160, 2, 66)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__13 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__13_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 101, 205, 205, 65)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__14 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__14_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 132, 215, 151, 65)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__15 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__15_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 208, 18, 99, 65)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__16 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__16_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 128, 132, 46, 65)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__17 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__17_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 106, 248, 64)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__18 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__18_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 136, 195, 64)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__19 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__19_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 64, 143, 64)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__20 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__20_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 89, 64)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__21 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__21_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 36, 64)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__22 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__22_value;
static const lean_ctor_object l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 240, 63)}};
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__23 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__23_value;
static const lean_array_object l_Float_exactlyRepresentablePowersOfTen___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*23, .m_other = 0, .m_tag = 246}, .m_size = 23, .m_capacity = 23, .m_data = {((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__23_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__22_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__21_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__20_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__19_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__18_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__17_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__16_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__15_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__14_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__13_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__12_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__11_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__10_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__9_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__8_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__7_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__6_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__5_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__4_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__3_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__2_value),((lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0___boxed__const__1_value)}};
static const lean_object* l_Float_exactlyRepresentablePowersOfTen___closed__0 = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0_value;
LEAN_EXPORT const lean_object* l_Float_exactlyRepresentablePowersOfTen = (const lean_object*)&l_Float_exactlyRepresentablePowersOfTen___closed__0_value;
LEAN_EXPORT double l_Float_ofScientific(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Float_ofScientific___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_instOfScientificFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float_ofScientific___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instOfScientificFloat___closed__0 = (const lean_object*)&l_instOfScientificFloat___closed__0_value;
LEAN_EXPORT const lean_object* l_instOfScientificFloat = (const lean_object*)&l_instOfScientificFloat___closed__0_value;
LEAN_EXPORT double lean_float_of_nat(lean_object*);
LEAN_EXPORT lean_object* l_Float_ofNat___boxed(lean_object*);
static lean_once_cell_t l_Float_ofInt___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Float_ofInt___closed__0;
LEAN_EXPORT double l_Float_ofInt(lean_object*);
LEAN_EXPORT lean_object* l_Float_ofInt___boxed(lean_object*);
LEAN_EXPORT double l_instOfNatFloat(lean_object*);
LEAN_EXPORT lean_object* l_instOfNatFloat___boxed(lean_object*);
LEAN_EXPORT double l_Nat_toFloat(lean_object*);
LEAN_EXPORT lean_object* l_Nat_toFloat___boxed(lean_object*);
LEAN_EXPORT double l_Int_toFloat(lean_object*);
LEAN_EXPORT lean_object* l_Int_toFloat___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__1;
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__2;
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__3;
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__4;
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__5;
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__6;
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__7;
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__8;
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__9;
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__10;
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__11;
static lean_once_cell_t l_Float32_exactlyRepresentablePowersOfTen___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Float32_exactlyRepresentablePowersOfTen___closed__0;
LEAN_EXPORT lean_object* l_Float32_exactlyRepresentablePowersOfTen;
LEAN_EXPORT float l_Float32_ofScientific(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Float32_ofScientific___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_instOfScientificFloat32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Float32_ofScientific___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instOfScientificFloat32___closed__0 = (const lean_object*)&l_instOfScientificFloat32___closed__0_value;
LEAN_EXPORT const lean_object* l_instOfScientificFloat32 = (const lean_object*)&l_instOfScientificFloat32___closed__0_value;
LEAN_EXPORT float lean_float32_of_nat(lean_object*);
LEAN_EXPORT lean_object* l_Float32_ofNat___boxed(lean_object*);
LEAN_EXPORT float l_Float32_ofInt(lean_object*);
LEAN_EXPORT lean_object* l_Float32_ofInt___boxed(lean_object*);
LEAN_EXPORT float l_instOfNatFloat32(lean_object*);
LEAN_EXPORT lean_object* l_instOfNatFloat32___boxed(lean_object*);
LEAN_EXPORT float l_Nat_toFloat32(lean_object*);
LEAN_EXPORT lean_object* l_Nat_toFloat32___boxed(lean_object*);
LEAN_EXPORT float l_Int_toFloat32(lean_object*);
LEAN_EXPORT lean_object* l_Int_toFloat32___boxed(lean_object*);
LEAN_EXPORT double l_Float_ofScientific(lean_object* v_m_96_, uint8_t v_s_97_, lean_object* v_e_98_){
_start:
{
lean_object* v___y_100_; lean_object* v___x_106_; uint8_t v___x_107_; 
v___x_106_ = lean_uint64_to_nat(9007199254740992ULL);
v___x_107_ = lean_nat_dec_lt(v_m_96_, v___x_106_);
lean_dec(v___x_106_);
if (v___x_107_ == 0)
{
goto v___jp_103_;
}
else
{
lean_object* v___x_108_; uint8_t v___x_109_; 
v___x_108_ = lean_unsigned_to_nat(22u);
v___x_109_ = lean_nat_dec_le(v_e_98_, v___x_108_);
if (v___x_109_ == 0)
{
goto v___jp_103_;
}
else
{
lean_object* v___x_110_; lean_object* v_powerOfTen_111_; 
v___x_110_ = ((lean_object*)(l_Float_exactlyRepresentablePowersOfTen));
v_powerOfTen_111_ = lean_array_fget_borrowed(v___x_110_, v_e_98_);
lean_dec(v_e_98_);
if (v_s_97_ == 0)
{
uint64_t v___x_112_; double v___x_113_; double v___x_114_; double v___x_115_; 
v___x_112_ = lean_uint64_of_nat(v_m_96_);
lean_dec(v_m_96_);
v___x_113_ = lean_uint64_to_float(v___x_112_);
v___x_114_ = lean_unbox_float(v_powerOfTen_111_);
v___x_115_ = lean_float_mul(v___x_113_, v___x_114_);
return v___x_115_;
}
else
{
uint64_t v___x_116_; double v___x_117_; double v___x_118_; double v___x_119_; 
v___x_116_ = lean_uint64_of_nat(v_m_96_);
lean_dec(v_m_96_);
v___x_117_ = lean_uint64_to_float(v___x_116_);
v___x_118_ = lean_unbox_float(v_powerOfTen_111_);
v___x_119_ = lean_float_div(v___x_117_, v___x_118_);
return v___x_119_;
}
}
}
v___jp_99_:
{
uint64_t v___x_101_; double v___x_102_; 
v___x_101_ = l_Float_Model_ofScientific(v_m_96_, v___y_100_);
lean_dec(v___y_100_);
v___x_102_ = lean_float_of_bits(v___x_101_);
return v___x_102_;
}
v___jp_103_:
{
if (v_s_97_ == 0)
{
lean_object* v___x_104_; 
v___x_104_ = lean_nat_to_int(v_e_98_);
v___y_100_ = v___x_104_;
goto v___jp_99_;
}
else
{
lean_object* v___x_105_; 
v___x_105_ = l_Int_negOfNat(v_e_98_);
lean_dec(v_e_98_);
v___y_100_ = v___x_105_;
goto v___jp_99_;
}
}
}
}
LEAN_EXPORT lean_object* l_Float_ofScientific___boxed(lean_object* v_m_120_, lean_object* v_s_121_, lean_object* v_e_122_){
_start:
{
uint8_t v_s_boxed_123_; double v_res_124_; lean_object* v_r_125_; 
v_s_boxed_123_ = lean_unbox(v_s_121_);
v_res_124_ = l_Float_ofScientific(v_m_120_, v_s_boxed_123_, v_e_122_);
v_r_125_ = lean_box_float(v_res_124_);
return v_r_125_;
}
}
LEAN_EXPORT double lean_float_of_nat(lean_object* v_n_128_){
_start:
{
uint8_t v___x_129_; lean_object* v___x_130_; double v___x_131_; 
v___x_129_ = 0;
v___x_130_ = lean_unsigned_to_nat(0u);
lean_inc(v_n_128_);
v___x_131_ = l_Float_ofScientific(v_n_128_, v___x_129_, v___x_130_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_Float_ofNat___boxed(lean_object* v_n_132_){
_start:
{
double v_res_133_; lean_object* v_r_134_; 
v_res_133_ = lean_float_of_nat(v_n_132_);
lean_dec(v_n_132_);
v_r_134_ = lean_box_float(v_res_133_);
return v_r_134_;
}
}
static lean_object* _init_l_Float_ofInt___closed__0(void){
_start:
{
lean_object* v_natZero_135_; lean_object* v_intZero_136_; 
v_natZero_135_ = lean_unsigned_to_nat(0u);
v_intZero_136_ = lean_nat_to_int(v_natZero_135_);
return v_intZero_136_;
}
}
LEAN_EXPORT double l_Float_ofInt(lean_object* v_x_137_){
_start:
{
lean_object* v_intZero_138_; uint8_t v_isNeg_139_; 
v_intZero_138_ = lean_obj_once(&l_Float_ofInt___closed__0, &l_Float_ofInt___closed__0_once, _init_l_Float_ofInt___closed__0);
v_isNeg_139_ = lean_int_dec_lt(v_x_137_, v_intZero_138_);
if (v_isNeg_139_ == 0)
{
lean_object* v_a_140_; double v___x_141_; 
v_a_140_ = lean_nat_abs(v_x_137_);
v___x_141_ = lean_float_of_nat(v_a_140_);
lean_dec(v_a_140_);
return v___x_141_;
}
else
{
lean_object* v_abs_142_; lean_object* v_one_143_; lean_object* v_a_144_; lean_object* v___x_145_; double v___x_146_; double v___x_147_; 
v_abs_142_ = lean_nat_abs(v_x_137_);
v_one_143_ = lean_unsigned_to_nat(1u);
v_a_144_ = lean_nat_sub(v_abs_142_, v_one_143_);
lean_dec(v_abs_142_);
v___x_145_ = lean_nat_add(v_a_144_, v_one_143_);
lean_dec(v_a_144_);
v___x_146_ = lean_float_of_nat(v___x_145_);
lean_dec(v___x_145_);
v___x_147_ = lean_float_negate(v___x_146_);
return v___x_147_;
}
}
}
LEAN_EXPORT lean_object* l_Float_ofInt___boxed(lean_object* v_x_148_){
_start:
{
double v_res_149_; lean_object* v_r_150_; 
v_res_149_ = l_Float_ofInt(v_x_148_);
lean_dec(v_x_148_);
v_r_150_ = lean_box_float(v_res_149_);
return v_r_150_;
}
}
LEAN_EXPORT double l_instOfNatFloat(lean_object* v_n_151_){
_start:
{
double v___x_152_; 
v___x_152_ = lean_float_of_nat(v_n_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_instOfNatFloat___boxed(lean_object* v_n_153_){
_start:
{
double v_res_154_; lean_object* v_r_155_; 
v_res_154_ = l_instOfNatFloat(v_n_153_);
lean_dec(v_n_153_);
v_r_155_ = lean_box_float(v_res_154_);
return v_r_155_;
}
}
LEAN_EXPORT double l_Nat_toFloat(lean_object* v_n_156_){
_start:
{
double v___x_157_; 
v___x_157_ = lean_float_of_nat(v_n_156_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l_Nat_toFloat___boxed(lean_object* v_n_158_){
_start:
{
double v_res_159_; lean_object* v_r_160_; 
v_res_159_ = l_Nat_toFloat(v_n_158_);
lean_dec(v_n_158_);
v_r_160_ = lean_box_float(v_res_159_);
return v_r_160_;
}
}
LEAN_EXPORT double l_Int_toFloat(lean_object* v_n_161_){
_start:
{
double v___x_162_; 
v___x_162_ = l_Float_ofInt(v_n_161_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l_Int_toFloat___boxed(lean_object* v_n_163_){
_start:
{
double v_res_164_; lean_object* v_r_165_; 
v_res_164_ = l_Int_toFloat(v_n_163_);
lean_dec(v_n_163_);
v_r_165_ = lean_box_float(v_res_164_);
return v_r_165_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__1(void){
_start:
{
float v___x_166_; lean_object* v___x_167_; 
v___x_166_ = lean_float32_of_bits(1343554297U);
v___x_167_ = lean_box_float32(v___x_166_);
return v___x_167_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__2(void){
_start:
{
float v___x_168_; lean_object* v___x_169_; 
v___x_168_ = lean_float32_of_bits(1315859240U);
v___x_169_ = lean_box_float32(v___x_168_);
return v___x_169_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__3(void){
_start:
{
float v___x_170_; lean_object* v___x_171_; 
v___x_170_ = lean_float32_of_bits(1287568416U);
v___x_171_ = lean_box_float32(v___x_170_);
return v___x_171_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__4(void){
_start:
{
float v___x_172_; lean_object* v___x_173_; 
v___x_172_ = lean_float32_of_bits(1259902592U);
v___x_173_ = lean_box_float32(v___x_172_);
return v___x_173_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__5(void){
_start:
{
float v___x_174_; lean_object* v___x_175_; 
v___x_174_ = lean_float32_of_bits(1232348160U);
v___x_175_ = lean_box_float32(v___x_174_);
return v___x_175_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__6(void){
_start:
{
float v___x_176_; lean_object* v___x_177_; 
v___x_176_ = lean_float32_of_bits(1203982336U);
v___x_177_ = lean_box_float32(v___x_176_);
return v___x_177_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__7(void){
_start:
{
float v___x_178_; lean_object* v___x_179_; 
v___x_178_ = lean_float32_of_bits(1176256512U);
v___x_179_ = lean_box_float32(v___x_178_);
return v___x_179_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__8(void){
_start:
{
float v___x_180_; lean_object* v___x_181_; 
v___x_180_ = lean_float32_of_bits(1148846080U);
v___x_181_ = lean_box_float32(v___x_180_);
return v___x_181_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__9(void){
_start:
{
float v___x_182_; lean_object* v___x_183_; 
v___x_182_ = lean_float32_of_bits(1120403456U);
v___x_183_ = lean_box_float32(v___x_182_);
return v___x_183_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__10(void){
_start:
{
float v___x_184_; lean_object* v___x_185_; 
v___x_184_ = lean_float32_of_bits(1092616192U);
v___x_185_ = lean_box_float32(v___x_184_);
return v___x_185_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__11(void){
_start:
{
float v___x_186_; lean_object* v___x_187_; 
v___x_186_ = lean_float32_of_bits(1065353216U);
v___x_187_ = lean_box_float32(v___x_186_);
return v___x_187_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0(void){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_188_ = lean_unsigned_to_nat(11u);
v___x_189_ = lean_mk_empty_array_with_capacity(v___x_188_);
v___x_190_ = l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__11;
v___x_191_ = lean_array_push(v___x_189_, v___x_190_);
v___x_192_ = l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__10;
v___x_193_ = lean_array_push(v___x_191_, v___x_192_);
v___x_194_ = l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__9;
v___x_195_ = lean_array_push(v___x_193_, v___x_194_);
v___x_196_ = l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__8;
v___x_197_ = lean_array_push(v___x_195_, v___x_196_);
v___x_198_ = l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__7;
v___x_199_ = lean_array_push(v___x_197_, v___x_198_);
v___x_200_ = l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__6;
v___x_201_ = lean_array_push(v___x_199_, v___x_200_);
v___x_202_ = l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__5;
v___x_203_ = lean_array_push(v___x_201_, v___x_202_);
v___x_204_ = l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__4;
v___x_205_ = lean_array_push(v___x_203_, v___x_204_);
v___x_206_ = l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__3;
v___x_207_ = lean_array_push(v___x_205_, v___x_206_);
v___x_208_ = l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__2;
v___x_209_ = lean_array_push(v___x_207_, v___x_208_);
v___x_210_ = l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__1;
v___x_211_ = lean_array_push(v___x_209_, v___x_210_);
return v___x_211_;
}
}
static lean_object* _init_l_Float32_exactlyRepresentablePowersOfTen(void){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = lean_obj_once(&l_Float32_exactlyRepresentablePowersOfTen___closed__0, &l_Float32_exactlyRepresentablePowersOfTen___closed__0_once, _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0);
return v___x_212_;
}
}
LEAN_EXPORT float l_Float32_ofScientific(lean_object* v_m_213_, uint8_t v_s_214_, lean_object* v_e_215_){
_start:
{
lean_object* v___y_217_; lean_object* v___x_223_; uint8_t v___x_224_; 
v___x_223_ = lean_unsigned_to_nat(8388608u);
v___x_224_ = lean_nat_dec_lt(v_m_213_, v___x_223_);
if (v___x_224_ == 0)
{
goto v___jp_220_;
}
else
{
lean_object* v___x_225_; uint8_t v___x_226_; 
v___x_225_ = lean_unsigned_to_nat(10u);
v___x_226_ = lean_nat_dec_le(v_e_215_, v___x_225_);
if (v___x_226_ == 0)
{
goto v___jp_220_;
}
else
{
lean_object* v___x_227_; lean_object* v_powerOfTen_228_; 
v___x_227_ = l_Float32_exactlyRepresentablePowersOfTen;
v_powerOfTen_228_ = lean_array_fget_borrowed(v___x_227_, v_e_215_);
lean_dec(v_e_215_);
if (v_s_214_ == 0)
{
uint64_t v___x_229_; float v___x_230_; float v___x_231_; float v___x_232_; 
v___x_229_ = lean_uint64_of_nat(v_m_213_);
lean_dec(v_m_213_);
v___x_230_ = lean_uint64_to_float32(v___x_229_);
v___x_231_ = lean_unbox_float32(v_powerOfTen_228_);
v___x_232_ = lean_float32_mul(v___x_230_, v___x_231_);
return v___x_232_;
}
else
{
uint64_t v___x_233_; float v___x_234_; float v___x_235_; float v___x_236_; 
v___x_233_ = lean_uint64_of_nat(v_m_213_);
lean_dec(v_m_213_);
v___x_234_ = lean_uint64_to_float32(v___x_233_);
v___x_235_ = lean_unbox_float32(v_powerOfTen_228_);
v___x_236_ = lean_float32_div(v___x_234_, v___x_235_);
return v___x_236_;
}
}
}
v___jp_216_:
{
uint32_t v___x_218_; float v___x_219_; 
v___x_218_ = l_Float32_Model_ofScientific(v_m_213_, v___y_217_);
lean_dec(v___y_217_);
v___x_219_ = lean_float32_of_bits(v___x_218_);
return v___x_219_;
}
v___jp_220_:
{
if (v_s_214_ == 0)
{
lean_object* v___x_221_; 
v___x_221_ = lean_nat_to_int(v_e_215_);
v___y_217_ = v___x_221_;
goto v___jp_216_;
}
else
{
lean_object* v___x_222_; 
v___x_222_ = l_Int_negOfNat(v_e_215_);
lean_dec(v_e_215_);
v___y_217_ = v___x_222_;
goto v___jp_216_;
}
}
}
}
LEAN_EXPORT lean_object* l_Float32_ofScientific___boxed(lean_object* v_m_237_, lean_object* v_s_238_, lean_object* v_e_239_){
_start:
{
uint8_t v_s_boxed_240_; float v_res_241_; lean_object* v_r_242_; 
v_s_boxed_240_ = lean_unbox(v_s_238_);
v_res_241_ = l_Float32_ofScientific(v_m_237_, v_s_boxed_240_, v_e_239_);
v_r_242_ = lean_box_float32(v_res_241_);
return v_r_242_;
}
}
LEAN_EXPORT float lean_float32_of_nat(lean_object* v_n_245_){
_start:
{
uint8_t v___x_246_; lean_object* v___x_247_; float v___x_248_; 
v___x_246_ = 0;
v___x_247_ = lean_unsigned_to_nat(0u);
lean_inc(v_n_245_);
v___x_248_ = l_Float32_ofScientific(v_n_245_, v___x_246_, v___x_247_);
return v___x_248_;
}
}
LEAN_EXPORT lean_object* l_Float32_ofNat___boxed(lean_object* v_n_249_){
_start:
{
float v_res_250_; lean_object* v_r_251_; 
v_res_250_ = lean_float32_of_nat(v_n_249_);
lean_dec(v_n_249_);
v_r_251_ = lean_box_float32(v_res_250_);
return v_r_251_;
}
}
LEAN_EXPORT float l_Float32_ofInt(lean_object* v_x_252_){
_start:
{
lean_object* v_intZero_253_; uint8_t v_isNeg_254_; 
v_intZero_253_ = lean_obj_once(&l_Float_ofInt___closed__0, &l_Float_ofInt___closed__0_once, _init_l_Float_ofInt___closed__0);
v_isNeg_254_ = lean_int_dec_lt(v_x_252_, v_intZero_253_);
if (v_isNeg_254_ == 0)
{
lean_object* v_a_255_; float v___x_256_; 
v_a_255_ = lean_nat_abs(v_x_252_);
v___x_256_ = lean_float32_of_nat(v_a_255_);
lean_dec(v_a_255_);
return v___x_256_;
}
else
{
lean_object* v_abs_257_; lean_object* v_one_258_; lean_object* v_a_259_; lean_object* v___x_260_; float v___x_261_; float v___x_262_; 
v_abs_257_ = lean_nat_abs(v_x_252_);
v_one_258_ = lean_unsigned_to_nat(1u);
v_a_259_ = lean_nat_sub(v_abs_257_, v_one_258_);
lean_dec(v_abs_257_);
v___x_260_ = lean_nat_add(v_a_259_, v_one_258_);
lean_dec(v_a_259_);
v___x_261_ = lean_float32_of_nat(v___x_260_);
lean_dec(v___x_260_);
v___x_262_ = lean_float32_negate(v___x_261_);
return v___x_262_;
}
}
}
LEAN_EXPORT lean_object* l_Float32_ofInt___boxed(lean_object* v_x_263_){
_start:
{
float v_res_264_; lean_object* v_r_265_; 
v_res_264_ = l_Float32_ofInt(v_x_263_);
lean_dec(v_x_263_);
v_r_265_ = lean_box_float32(v_res_264_);
return v_r_265_;
}
}
LEAN_EXPORT float l_instOfNatFloat32(lean_object* v_n_266_){
_start:
{
float v___x_267_; 
v___x_267_ = lean_float32_of_nat(v_n_266_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_instOfNatFloat32___boxed(lean_object* v_n_268_){
_start:
{
float v_res_269_; lean_object* v_r_270_; 
v_res_269_ = l_instOfNatFloat32(v_n_268_);
lean_dec(v_n_268_);
v_r_270_ = lean_box_float32(v_res_269_);
return v_r_270_;
}
}
LEAN_EXPORT float l_Nat_toFloat32(lean_object* v_n_271_){
_start:
{
float v___x_272_; 
v___x_272_ = lean_float32_of_nat(v_n_271_);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l_Nat_toFloat32___boxed(lean_object* v_n_273_){
_start:
{
float v_res_274_; lean_object* v_r_275_; 
v_res_274_ = l_Nat_toFloat32(v_n_273_);
lean_dec(v_n_273_);
v_r_275_ = lean_box_float32(v_res_274_);
return v_r_275_;
}
}
LEAN_EXPORT float l_Int_toFloat32(lean_object* v_n_276_){
_start:
{
float v___x_277_; 
v___x_277_ = l_Float32_ofInt(v_n_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l_Int_toFloat32___boxed(lean_object* v_n_278_){
_start:
{
float v_res_279_; lean_object* v_r_280_; 
v_res_279_ = l_Int_toFloat32(v_n_278_);
lean_dec(v_n_278_);
v_r_280_ = lean_box_float32(v_res_279_);
return v_r_280_;
}
}
lean_object* runtime_initialize_Init_Data_OfScientific_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Float_Float32(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Log2(uint8_t builtin);
lean_object* runtime_initialize_Init_Meta(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_OfScientific(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_OfScientific_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Float_Float32(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Log2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__1 = _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__1();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__1);
l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__2 = _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__2();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__2);
l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__3 = _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__3();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__3);
l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__4 = _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__4();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__4);
l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__5 = _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__5();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__5);
l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__6 = _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__6();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__6);
l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__7 = _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__7();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__7);
l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__8 = _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__8();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__8);
l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__9 = _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__9();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__9);
l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__10 = _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__10();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__10);
l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__11 = _init_l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__11();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen___closed__0___boxed__const__11);
l_Float32_exactlyRepresentablePowersOfTen = _init_l_Float32_exactlyRepresentablePowersOfTen();
lean_mark_persistent(l_Float32_exactlyRepresentablePowersOfTen);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_OfScientific(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_OfScientific_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Float_Float32(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Log2(uint8_t builtin);
lean_object* initialize_Init_Meta(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_OfScientific(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_OfScientific_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Float_Float32(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Log2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_OfScientific(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_OfScientific(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_OfScientific(builtin);
}
#ifdef __cplusplus
}
#endif
