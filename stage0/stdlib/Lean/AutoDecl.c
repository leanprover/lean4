// Lean compiler output
// Module: Lean.AutoDecl
// Imports: public import Lean.Structure public import Lean.CoreM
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
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
uint8_t l_Lean_Name_isInternal(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t lean_is_reserved_name(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_casesOnSuffix;
uint8_t l_Lean_Environment_isConstructor(lean_object*, lean_object*);
extern lean_object* l_Lean_belowSuffix;
extern lean_object* l_Lean_brecOnSuffix;
extern lean_object* l_Lean_recOnSuffix;
lean_object* l_Lean_isSubobjectField_x3f(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_isAutoDeclOrPrivate__Internal_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_isAutoDeclOrPrivate__Internal_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_functor"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__0 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__0_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "functor_unfold"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__1 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__1_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mutual"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__2 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__2_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ndrec"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__3 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__3_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ndrecOn"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__4 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__4_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "noConfusionType"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__5 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__5_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "noConfusion"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__6 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__6_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__7 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__7_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "toCtorIdx"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__8 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__8_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ctorIdx"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__9 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__9_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ctorElim"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__10 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__10_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ctorElimType"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__11 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__11_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__12 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__12_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__10_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__12_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__13 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__13_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__9_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__13_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__14 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__14_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__8_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__14_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__15 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__15_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__7_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__15_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__16 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__16_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__6_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__16_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__17 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__17_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__5_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__17_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__18 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__18_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__4_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__18_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__19 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__19_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__3_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__19_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__20 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__20_value;
static lean_once_cell_t l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__21;
static lean_once_cell_t l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__22;
static lean_once_cell_t l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__23;
static lean_once_cell_t l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__24;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "below_"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__25 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__25_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "brecOn_"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__26 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__26_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "injEq"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__27 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__27_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inj"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__28 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__28_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "sizeOf_spec"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__29 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__29_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "elim"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__30 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__30_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__31 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__31_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__30_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__31_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__32 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__32_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__29_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__32_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__33 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__33_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__28_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__33_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__34 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__34_value;
static const lean_ctor_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__27_value),((lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__34_value)}};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__35 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__35_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "grind_"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__36 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__36_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "unsafe_"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__37 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__37_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "match_"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__38 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__38_value;
static const lean_string_object l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "proof_"};
static const lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__39 = (const lean_object*)&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__39_value;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_isAutoDeclOrPrivate__Internal___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isAutoDeclOrPrivate__Internal(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isAutoDeclOrPrivate__Internal___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_isAutoDeclOrPrivate__Internal_spec__0(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_head_4_; lean_object* v_tail_5_; uint8_t v___x_6_; 
v_head_4_ = lean_ctor_get(v_x_2_, 0);
v_tail_5_ = lean_ctor_get(v_x_2_, 1);
v___x_6_ = lean_string_dec_eq(v_a_1_, v_head_4_);
if (v___x_6_ == 0)
{
v_x_2_ = v_tail_5_;
goto _start;
}
else
{
return v___x_6_;
}
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 0;
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_isAutoDeclOrPrivate__Internal_spec__0___boxed(lean_object* v_a_8_, lean_object* v_x_9_){
_start:
{
uint8_t v_res_10_; lean_object* v_r_11_; 
v_res_10_ = l_List_elem___at___00Lean_isAutoDeclOrPrivate__Internal_spec__0(v_a_8_, v_x_9_);
lean_dec(v_x_9_);
lean_dec_ref(v_a_8_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
static lean_object* _init_l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__21(void){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_51_ = ((lean_object*)(l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__20));
v___x_52_ = l_Lean_belowSuffix;
v___x_53_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_53_, 0, v___x_52_);
lean_ctor_set(v___x_53_, 1, v___x_51_);
return v___x_53_;
}
}
static lean_object* _init_l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__22(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_54_ = lean_obj_once(&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__21, &l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__21_once, _init_l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__21);
v___x_55_ = l_Lean_brecOnSuffix;
v___x_56_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v___x_54_);
return v___x_56_;
}
}
static lean_object* _init_l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__23(void){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_57_ = lean_obj_once(&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__22, &l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__22_once, _init_l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__22);
v___x_58_ = l_Lean_recOnSuffix;
v___x_59_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_59_, 0, v___x_58_);
lean_ctor_set(v___x_59_, 1, v___x_57_);
return v___x_59_;
}
}
static lean_object* _init_l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__24(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_60_ = lean_obj_once(&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__23, &l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__23_once, _init_l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__23);
v___x_61_ = l_Lean_casesOnSuffix;
v___x_62_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_62_, 0, v___x_61_);
lean_ctor_set(v___x_62_, 1, v___x_60_);
return v___x_62_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isAutoDeclOrPrivate__Internal___redArg(lean_object* v_decl_88_, lean_object* v_a_89_){
_start:
{
uint8_t v___x_91_; uint8_t v___x_92_; 
v___x_91_ = l_Lean_Name_hasMacroScopes(v_decl_88_);
v___x_92_ = 1;
if (v___x_91_ == 0)
{
uint8_t v___x_93_; 
v___x_93_ = l_Lean_Name_isInternal(v_decl_88_);
if (v___x_93_ == 0)
{
lean_object* v___x_94_; lean_object* v_env_95_; uint8_t v___x_96_; 
v___x_94_ = lean_st_ref_get(v_a_89_);
v_env_95_ = lean_ctor_get(v___x_94_, 0);
lean_inc_ref(v_env_95_);
lean_dec(v___x_94_);
v___x_96_ = lean_is_reserved_name(v_env_95_, v_decl_88_);
if (v___x_96_ == 0)
{
if (lean_obj_tag(v_decl_88_) == 1)
{
lean_object* v_pre_97_; lean_object* v_str_98_; uint8_t v___y_100_; lean_object* v___y_127_; uint8_t v___y_128_; uint8_t v___y_130_; uint8_t v___y_141_; uint8_t v___y_151_; uint8_t v___y_163_; uint8_t v___x_196_; 
v_pre_97_ = lean_ctor_get(v_decl_88_, 0);
lean_inc_n(v_pre_97_, 2);
v_str_98_ = lean_ctor_get(v_decl_88_, 1);
lean_inc_ref(v_str_98_);
lean_dec_ref_known(v_decl_88_, 2);
{
struct lean_results_1 _res = l_Lean_isAutoDeclOrPrivate__Internal___redArg(v_pre_97_, v_a_89_);
v___y_127_ = _res.v0;
v___y_128_ = _res.v1;
}
v___x_196_ = lean_unbox(v___y_127_);
lean_dec(v___y_127_);
if (v___x_196_ == 0)
{
lean_object* v___x_197_; lean_object* v___x_198_; uint8_t v___x_199_; 
v___x_197_ = lean_string_utf8_byte_size(v_str_98_);
v___x_198_ = lean_unsigned_to_nat(6u);
v___x_199_ = lean_nat_dec_le(v___x_198_, v___x_197_);
if (v___x_199_ == 0)
{
goto v___jp_187_;
}
else
{
lean_object* v___x_200_; lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_200_ = ((lean_object*)(l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__39));
v___x_201_ = lean_unsigned_to_nat(0u);
v___x_202_ = lean_string_memcmp(v_str_98_, v___x_200_, v___x_201_, v___x_201_, v___x_198_);
if (v___x_202_ == 0)
{
goto v___jp_187_;
}
else
{
uint8_t v_tag_203_; lean_object* v___x_204_; 
lean_dec_ref(v_str_98_);
lean_dec(v_pre_97_);
lean_dec_ref(v_env_95_);
v_tag_203_ = 0;
v___x_204_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_204_, v_tag_203_};
return _res;
}
}
}
else
{
uint8_t v_tag_205_; lean_object* v___x_206_; 
lean_dec_ref(v_str_98_);
lean_dec(v_pre_97_);
lean_dec_ref(v_env_95_);
v_tag_205_ = 0;
v___x_206_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_206_, v_tag_205_};
return _res;
}
v___jp_99_:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_101_ = ((lean_object*)(l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__0));
v___x_102_ = l_Lean_Name_str___override(v_pre_97_, v___x_101_);
v___x_103_ = l_Lean_Environment_find_x3f(v_env_95_, v___x_102_, v___y_100_);
if (lean_obj_tag(v___x_103_) == 1)
{
lean_object* v_val_104_; 
v_val_104_ = lean_ctor_get(v___x_103_, 0);
lean_inc(v_val_104_);
lean_dec_ref_known(v___x_103_, 1);
if (lean_obj_tag(v_val_104_) == 5)
{
lean_object* v___x_105_; uint8_t v___x_106_; 
lean_dec_ref_known(v_val_104_, 1);
v___x_105_ = ((lean_object*)(l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__1));
v___x_106_ = lean_string_dec_eq(v_str_98_, v___x_105_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_107_ = l_Lean_casesOnSuffix;
v___x_108_ = lean_string_dec_eq(v_str_98_, v___x_107_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; uint8_t v___x_110_; 
v___x_109_ = ((lean_object*)(l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__2));
v___x_110_ = lean_string_dec_eq(v_str_98_, v___x_109_);
if (v___x_110_ == 0)
{
lean_object* v___x_111_; uint8_t v___x_112_; 
v___x_111_ = l_Lean_Name_str___override(v___x_102_, v_str_98_);
v___x_112_ = l_Lean_Environment_isConstructor(v_env_95_, v___x_111_);
lean_dec(v___x_111_);
lean_dec_ref(v_env_95_);
if (v___x_112_ == 0)
{
uint8_t v_tag_113_; lean_object* v___x_114_; 
v_tag_113_ = 0;
v___x_114_ = lean_box(v___x_96_);
struct lean_results_1 _res = {v___x_114_, v_tag_113_};
return _res;
}
else
{
uint8_t v_tag_115_; lean_object* v___x_116_; 
v_tag_115_ = 0;
v___x_116_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_116_, v_tag_115_};
return _res;
}
}
else
{
uint8_t v_tag_117_; lean_object* v___x_118_; 
lean_dec(v___x_102_);
lean_dec_ref(v_str_98_);
lean_dec_ref(v_env_95_);
v_tag_117_ = 0;
v___x_118_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_118_, v_tag_117_};
return _res;
}
}
else
{
uint8_t v_tag_119_; lean_object* v___x_120_; 
lean_dec(v___x_102_);
lean_dec_ref(v_str_98_);
lean_dec_ref(v_env_95_);
v_tag_119_ = 0;
v___x_120_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_120_, v_tag_119_};
return _res;
}
}
else
{
uint8_t v_tag_121_; lean_object* v___x_122_; 
lean_dec(v___x_102_);
lean_dec_ref(v_str_98_);
lean_dec_ref(v_env_95_);
v_tag_121_ = 0;
v___x_122_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_122_, v_tag_121_};
return _res;
}
}
else
{
uint8_t v_tag_123_; lean_object* v___x_124_; 
lean_dec(v_val_104_);
lean_dec(v___x_102_);
lean_dec_ref(v_str_98_);
lean_dec_ref(v_env_95_);
v_tag_123_ = 0;
v___x_124_ = lean_box(v___x_96_);
struct lean_results_1 _res = {v___x_124_, v_tag_123_};
return _res;
}
}
else
{
uint8_t v_tag_125_; lean_object* v___x_126_; 
lean_dec(v___x_103_);
lean_dec(v___x_102_);
lean_dec_ref(v_str_98_);
lean_dec_ref(v_env_95_);
v_tag_125_ = 0;
v___x_126_ = lean_box(v___x_96_);
struct lean_results_1 _res = {v___x_126_, v_tag_125_};
return _res;
}
}
v___jp_129_:
{
lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_131_ = lean_obj_once(&l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__24, &l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__24_once, _init_l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__24);
v___x_132_ = l_List_elem___at___00Lean_isAutoDeclOrPrivate__Internal_spec__0(v_str_98_, v___x_131_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_133_ = lean_box(0);
lean_inc_ref(v_str_98_);
v___x_134_ = l_Lean_Name_str___override(v___x_133_, v_str_98_);
lean_inc(v_pre_97_);
v___x_135_ = l_Lean_isSubobjectField_x3f(v_env_95_, v_pre_97_, v___x_134_);
if (lean_obj_tag(v___x_135_) == 1)
{
uint8_t v_tag_136_; lean_object* v___x_137_; 
lean_dec_ref_known(v___x_135_, 1);
lean_dec_ref(v_str_98_);
lean_dec(v_pre_97_);
lean_dec_ref(v_env_95_);
v_tag_136_ = 0;
v___x_137_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_137_, v_tag_136_};
return _res;
}
else
{
lean_dec(v___x_135_);
v___y_100_ = v___y_130_;
goto v___jp_99_;
}
}
else
{
uint8_t v_tag_138_; lean_object* v___x_139_; 
lean_dec_ref(v_str_98_);
lean_dec(v_pre_97_);
lean_dec_ref(v_env_95_);
v_tag_138_ = 0;
v___x_139_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_139_, v_tag_138_};
return _res;
}
}
v___jp_140_:
{
lean_object* v___x_142_; lean_object* v___x_143_; uint8_t v___x_144_; 
v___x_142_ = lean_string_utf8_byte_size(v_str_98_);
v___x_143_ = lean_unsigned_to_nat(6u);
v___x_144_ = lean_nat_dec_le(v___x_143_, v___x_142_);
if (v___x_144_ == 0)
{
v___y_130_ = v___y_141_;
goto v___jp_129_;
}
else
{
lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_145_ = ((lean_object*)(l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__25));
v___x_146_ = lean_unsigned_to_nat(0u);
v___x_147_ = lean_string_memcmp(v_str_98_, v___x_145_, v___x_146_, v___x_146_, v___x_143_);
if (v___x_147_ == 0)
{
v___y_130_ = v___y_141_;
goto v___jp_129_;
}
else
{
uint8_t v_tag_148_; lean_object* v___x_149_; 
lean_dec_ref(v_str_98_);
lean_dec(v_pre_97_);
lean_dec_ref(v_env_95_);
v_tag_148_ = 0;
v___x_149_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_149_, v_tag_148_};
return _res;
}
}
}
v___jp_150_:
{
lean_object* v___x_152_; 
v___x_152_ = l_Lean_Environment_find_x3f(v_env_95_, v_pre_97_, v___y_151_);
if (lean_obj_tag(v___x_152_) == 1)
{
lean_object* v_val_153_; 
v_val_153_ = lean_ctor_get(v___x_152_, 0);
lean_inc(v_val_153_);
lean_dec_ref_known(v___x_152_, 1);
if (lean_obj_tag(v_val_153_) == 5)
{
lean_object* v___x_154_; lean_object* v___x_155_; uint8_t v___x_156_; 
lean_dec_ref_known(v_val_153_, 1);
v___x_154_ = lean_string_utf8_byte_size(v_str_98_);
v___x_155_ = lean_unsigned_to_nat(7u);
v___x_156_ = lean_nat_dec_le(v___x_155_, v___x_154_);
if (v___x_156_ == 0)
{
v___y_141_ = v___y_151_;
goto v___jp_140_;
}
else
{
lean_object* v___x_157_; lean_object* v___x_158_; uint8_t v___x_159_; 
v___x_157_ = ((lean_object*)(l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__26));
v___x_158_ = lean_unsigned_to_nat(0u);
v___x_159_ = lean_string_memcmp(v_str_98_, v___x_157_, v___x_158_, v___x_158_, v___x_155_);
if (v___x_159_ == 0)
{
v___y_141_ = v___y_151_;
goto v___jp_140_;
}
else
{
uint8_t v_tag_160_; lean_object* v___x_161_; 
lean_dec_ref(v_str_98_);
lean_dec(v_pre_97_);
lean_dec_ref(v_env_95_);
v_tag_160_ = 0;
v___x_161_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_161_, v_tag_160_};
return _res;
}
}
}
else
{
lean_dec(v_val_153_);
v___y_100_ = v___y_151_;
goto v___jp_99_;
}
}
else
{
lean_dec(v___x_152_);
v___y_100_ = v___y_151_;
goto v___jp_99_;
}
}
v___jp_162_:
{
uint8_t v___x_164_; 
v___x_164_ = l_Lean_Environment_isConstructor(v_env_95_, v_pre_97_);
if (v___x_164_ == 0)
{
v___y_151_ = v___y_163_;
goto v___jp_150_;
}
else
{
lean_object* v___x_165_; uint8_t v___x_166_; 
v___x_165_ = ((lean_object*)(l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__35));
v___x_166_ = l_List_elem___at___00Lean_isAutoDeclOrPrivate__Internal_spec__0(v_str_98_, v___x_165_);
if (v___x_166_ == 0)
{
v___y_151_ = v___x_166_;
goto v___jp_150_;
}
else
{
uint8_t v_tag_167_; lean_object* v___x_168_; 
lean_dec_ref(v_str_98_);
lean_dec(v_pre_97_);
lean_dec_ref(v_env_95_);
v_tag_167_ = 0;
v___x_168_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_168_, v_tag_167_};
return _res;
}
}
}
v___jp_169_:
{
lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_170_ = lean_string_utf8_byte_size(v_str_98_);
v___x_171_ = lean_unsigned_to_nat(6u);
v___x_172_ = lean_nat_dec_le(v___x_171_, v___x_170_);
if (v___x_172_ == 0)
{
v___y_163_ = v___x_172_;
goto v___jp_162_;
}
else
{
lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v___x_175_; 
v___x_173_ = ((lean_object*)(l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__36));
v___x_174_ = lean_unsigned_to_nat(0u);
v___x_175_ = lean_string_memcmp(v_str_98_, v___x_173_, v___x_174_, v___x_174_, v___x_171_);
if (v___x_175_ == 0)
{
v___y_163_ = v___x_175_;
goto v___jp_162_;
}
else
{
uint8_t v_tag_176_; lean_object* v___x_177_; 
lean_dec_ref(v_str_98_);
lean_dec(v_pre_97_);
lean_dec_ref(v_env_95_);
v_tag_176_ = 0;
v___x_177_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_177_, v_tag_176_};
return _res;
}
}
}
v___jp_178_:
{
lean_object* v___x_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_179_ = lean_string_utf8_byte_size(v_str_98_);
v___x_180_ = lean_unsigned_to_nat(7u);
v___x_181_ = lean_nat_dec_le(v___x_180_, v___x_179_);
if (v___x_181_ == 0)
{
goto v___jp_169_;
}
else
{
lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_182_ = ((lean_object*)(l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__37));
v___x_183_ = lean_unsigned_to_nat(0u);
v___x_184_ = lean_string_memcmp(v_str_98_, v___x_182_, v___x_183_, v___x_183_, v___x_180_);
if (v___x_184_ == 0)
{
goto v___jp_169_;
}
else
{
uint8_t v_tag_185_; lean_object* v___x_186_; 
lean_dec_ref(v_str_98_);
lean_dec(v_pre_97_);
lean_dec_ref(v_env_95_);
v_tag_185_ = 0;
v___x_186_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_186_, v_tag_185_};
return _res;
}
}
}
v___jp_187_:
{
lean_object* v___x_188_; lean_object* v___x_189_; uint8_t v___x_190_; 
v___x_188_ = lean_string_utf8_byte_size(v_str_98_);
v___x_189_ = lean_unsigned_to_nat(6u);
v___x_190_ = lean_nat_dec_le(v___x_189_, v___x_188_);
if (v___x_190_ == 0)
{
goto v___jp_178_;
}
else
{
lean_object* v___x_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v___x_191_ = ((lean_object*)(l_Lean_isAutoDeclOrPrivate__Internal___redArg___closed__38));
v___x_192_ = lean_unsigned_to_nat(0u);
v___x_193_ = lean_string_memcmp(v_str_98_, v___x_191_, v___x_192_, v___x_192_, v___x_189_);
if (v___x_193_ == 0)
{
goto v___jp_178_;
}
else
{
uint8_t v_tag_194_; lean_object* v___x_195_; 
lean_dec_ref(v_str_98_);
lean_dec(v_pre_97_);
lean_dec_ref(v_env_95_);
v_tag_194_ = 0;
v___x_195_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_195_, v_tag_194_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_207_; lean_object* v___x_208_; 
lean_dec_ref(v_env_95_);
lean_dec(v_decl_88_);
v_tag_207_ = 0;
v___x_208_ = lean_box(v___x_96_);
struct lean_results_1 _res = {v___x_208_, v_tag_207_};
return _res;
}
}
else
{
uint8_t v_tag_209_; lean_object* v___x_210_; 
lean_dec_ref(v_env_95_);
lean_dec(v_decl_88_);
v_tag_209_ = 0;
v___x_210_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_210_, v_tag_209_};
return _res;
}
}
else
{
uint8_t v_tag_211_; lean_object* v___x_212_; 
lean_dec(v_decl_88_);
v_tag_211_ = 0;
v___x_212_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_212_, v_tag_211_};
return _res;
}
}
else
{
uint8_t v_tag_213_; lean_object* v___x_214_; 
lean_dec(v_decl_88_);
v_tag_213_ = 0;
v___x_214_ = lean_box(v___x_92_);
struct lean_results_1 _res = {v___x_214_, v_tag_213_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isAutoDeclOrPrivate__Internal___redArg___boxed(lean_object* v_decl_215_, lean_object* v_a_216_, lean_object* v_a_217_){
_start:
{
lean_object* v_res_218_; 
{
struct lean_results_1 _res = l_Lean_isAutoDeclOrPrivate__Internal___redArg(v_decl_215_, v_a_216_);
v_res_218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_218_, 0, _res.v0);
}
lean_dec(v_a_216_);
return v_res_218_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isAutoDeclOrPrivate__Internal(lean_object* v_decl_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
return l_Lean_isAutoDeclOrPrivate__Internal___redArg(v_decl_219_, v_a_221_);
}
}
LEAN_EXPORT lean_object* l_Lean_isAutoDeclOrPrivate__Internal___boxed(lean_object* v_decl_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_){
_start:
{
lean_object* v_res_229_; 
{
struct lean_results_1 _res = l_Lean_isAutoDeclOrPrivate__Internal(v_decl_225_, v_a_226_, v_a_227_);
v_res_229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_229_, 0, _res.v0);
}
lean_dec(v_a_227_);
lean_dec_ref(v_a_226_);
return v_res_229_;
}
}
lean_object* runtime_initialize_Lean_Structure(uint8_t builtin);
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_AutoDecl(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_AutoDecl(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Structure(uint8_t builtin);
lean_object* initialize_Lean_CoreM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_AutoDecl(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_AutoDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_AutoDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_AutoDecl(builtin);
}
#ifdef __cplusplus
}
#endif
