// Lean compiler output
// Module: Lean.Elab.Tactic.VCGen.ExcessArgsFrame
// Imports: public import Lean.Meta.Basic import Lean.Meta.AppBuilder import Std.Internal.Order.Heyting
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_List_range(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Order"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "CompleteLattice"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ofProp"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__4_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__4_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 140, 127, 117, 148, 144, 166, 107)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__4_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 160, 150, 32, 134, 96, 114, 42)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meet"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__6_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__6_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(194, 193, 63, 6, 53, 61, 199, 176)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "u"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(232, 178, 247, 241, 102, 42, 87, 174)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_frame(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_frame___boxed(lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "le_apply_of_point_meet_le"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 15, 136, 52, 94, 223, 161, 163)}};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "point_meet_le_of_le_apply"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__1_value_aux_1),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 12, 18, 17, 144, 205, 23, 196)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___x_8_; 
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc_ref(v___y_3_);
v___x_8_ = lean_apply_6(v_k_1_, v_b_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_8_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_8_);
lean_dec_ref(v___x_8_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_9_, lean_object* v_b_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_){
_start:
{
lean_object* v_res_16_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg___lam__0(v_k_9_, v_b_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_);
v_res_16_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_16_, 0, _res.v0);
}
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
lean_dec(v___y_12_);
lean_dec_ref(v___y_11_);
return v_res_16_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg(lean_object* v_name_17_, uint8_t v_bi_18_, lean_object* v_type_19_, lean_object* v_k_20_, uint8_t v_kind_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v___f_27_; lean_object* v___y_28_; uint8_t v___y_29_; 
v___f_27_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_27_, 0, v_k_20_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_17_, v_bi_18_, v_type_19_, v___f_27_, v_kind_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
v___y_28_ = _res.v0;
v___y_29_ = _res.v1;
}
if (v___y_29_ == 0)
{
uint8_t v_tag_30_; 
v_tag_30_ = 0;
struct lean_results_1 _res = {v___y_28_, v_tag_30_};
return _res;
}
else
{
uint8_t v_tag_31_; 
v_tag_31_ = 1;
struct lean_results_1 _res = {v___y_28_, v_tag_31_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg___boxed(lean_object* v_name_32_, lean_object* v_bi_33_, lean_object* v_type_34_, lean_object* v_k_35_, lean_object* v_kind_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
uint8_t v_bi_boxed_42_; uint8_t v_kind_boxed_43_; lean_object* v_res_44_; 
v_bi_boxed_42_ = lean_unbox(v_bi_33_);
v_kind_boxed_43_ = lean_unbox(v_kind_36_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg(v_name_32_, v_bi_boxed_42_, v_type_34_, v_k_35_, v_kind_boxed_43_, v___y_37_, v___y_38_, v___y_39_, v___y_40_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
return v_res_44_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0___redArg(lean_object* v_name_45_, lean_object* v_type_46_, lean_object* v_k_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_){
_start:
{
uint8_t v___x_53_; uint8_t v___x_54_; 
v___x_53_ = 0;
v___x_54_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg(v_name_45_, v___x_53_, v_type_46_, v_k_47_, v___x_54_, v___y_48_, v___y_49_, v___y_50_, v___y_51_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0___redArg___boxed(lean_object* v_name_57_, lean_object* v_type_58_, lean_object* v_k_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0___redArg(v_name_57_, v_type_58_, v_k_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0(lean_object* v___x_80_, lean_object* v_a_81_, lean_object* v___x_82_, uint8_t v___x_83_, lean_object* v_u_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
lean_object* v___x_90_; 
lean_inc_ref(v___x_80_);
v___x_90_ = lean_infer_type(v___x_80_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
if (lean_ptr_tag(v___x_90_) == 0)
{
lean_object* v_a_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_123_; 
v_a_91_ = lean_ctor_get(v___x_90_, 0);
v_isSharedCheck_123_ = !lean_is_exclusive(v___x_90_);
if (v_isSharedCheck_123_ == 0)
{
v___x_93_ = v___x_90_;
v_isShared_94_ = v_isSharedCheck_123_;
goto v_resetjp_92_;
}
else
{
lean_inc(v_a_91_);
lean_dec(v___x_90_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_123_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
lean_object* v___y_95_; uint8_t v___y_96_; 
lean_inc_ref(v_u_84_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_u_84_, v_a_81_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
v___y_95_ = _res.v0;
v___y_96_ = _res.v1;
}
if (v___y_96_ == 0)
{
lean_object* v___x_97_; lean_object* v___x_99_; 
v___x_97_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__4));
if (v_isShared_94_ == 0)
{
lean_ctor_set_tag(v___x_93_, 1);
v___x_99_ = v___x_93_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v_a_91_);
v___x_99_ = v_reuseFailAlloc_122_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___y_107_; uint8_t v___y_108_; 
v___x_100_ = lean_box(0);
v___x_101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_101_, 0, v___y_95_);
v___x_102_ = lean_unsigned_to_nat(3u);
v___x_103_ = lean_mk_empty_array_with_capacity(v___x_102_);
v___x_104_ = lean_array_push(v___x_103_, v___x_99_);
v___x_105_ = lean_array_push(v___x_104_, v___x_100_);
v___x_106_ = lean_array_push(v___x_105_, v___x_101_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_97_, v___x_106_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
v___y_107_ = _res.v0;
v___y_108_ = _res.v1;
}
if (v___y_108_ == 0)
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___y_114_; uint8_t v___y_115_; 
v___x_109_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___closed__6));
v___x_110_ = lean_unsigned_to_nat(2u);
v___x_111_ = lean_mk_empty_array_with_capacity(v___x_110_);
v___x_112_ = lean_array_push(v___x_111_, v___y_107_);
v___x_113_ = lean_array_push(v___x_112_, v___x_80_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_109_, v___x_113_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
v___y_114_ = _res.v0;
v___y_115_ = _res.v1;
}
if (v___y_115_ == 0)
{
lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; uint8_t v___x_119_; lean_object* v___y_120_; uint8_t v___y_121_; 
v___x_116_ = lean_mk_empty_array_with_capacity(v___x_82_);
v___x_117_ = lean_array_push(v___x_116_, v_u_84_);
v___x_118_ = 0;
v___x_119_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_117_, v___y_114_, v___x_118_, v___x_83_, v___x_118_, v___x_83_, v___x_119_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
v___y_120_ = _res.v0;
v___y_121_ = _res.v1;
}
lean_dec_ref(v___x_117_);
struct lean_results_1 _res = {v___y_120_, v___y_121_};
return _res;
}
else
{
lean_dec_ref(v_u_84_);
struct lean_results_1 _res = {v___y_114_, v___y_115_};
return _res;
}
}
else
{
lean_dec_ref(v_u_84_);
lean_dec_ref(v___x_80_);
struct lean_results_1 _res = {v___y_107_, v___y_108_};
return _res;
}
}
}
else
{
lean_del_object(v___x_93_);
lean_dec(v_a_91_);
lean_dec_ref(v_u_84_);
lean_dec_ref(v___x_80_);
struct lean_results_1 _res = {v___y_95_, v___y_96_};
return _res;
}
}
}
else
{
lean_dec_ref(v_u_84_);
lean_dec_ref(v_a_81_);
lean_dec_ref(v___x_80_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_90_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_90_);
lean_dec_ref(v___x_90_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___boxed(lean_object* v___x_124_, lean_object* v_a_125_, lean_object* v___x_126_, lean_object* v___x_127_, lean_object* v_u_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_){
_start:
{
uint8_t v___x_1680__boxed_134_; lean_object* v_res_135_; 
v___x_1680__boxed_134_ = lean_unbox(v___x_127_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0(v___x_124_, v_a_125_, v___x_126_, v___x_1680__boxed_134_, v_u_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_);
v_res_135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_135_, 0, _res.v0);
}
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
lean_dec(v___y_130_);
lean_dec_ref(v___y_129_);
lean_dec(v___x_126_);
return v_res_135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1(lean_object* v_as_139_, size_t v_sz_140_, size_t v_i_141_, lean_object* v_b_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_){
_start:
{
uint8_t v___x_148_; 
v___x_148_ = lean_usize_dec_lt(v_i_141_, v_sz_140_);
if (v___x_148_ == 0)
{
uint8_t v_tag_149_; 
v_tag_149_ = 0;
struct lean_results_1 _res = {v_b_142_, v_tag_149_};
return _res;
}
else
{
lean_object* v___x_150_; lean_object* v_a_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___f_157_; lean_object* v___x_158_; 
v___x_150_ = l_Lean_instInhabitedExpr;
v_a_151_ = lean_array_uget_borrowed(v_as_139_, v_i_141_);
v___x_152_ = lean_array_get_size(v_b_142_);
v___x_153_ = lean_unsigned_to_nat(1u);
v___x_154_ = lean_nat_sub(v___x_152_, v___x_153_);
v___x_155_ = lean_array_get_borrowed(v___x_150_, v_b_142_, v___x_154_);
lean_dec(v___x_154_);
v___x_156_ = lean_box(v___x_148_);
lean_inc_n(v_a_151_, 2);
lean_inc(v___x_155_);
v___f_157_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___lam__0___boxed), 10, 4);
lean_closure_set(v___f_157_, 0, v___x_155_);
lean_closure_set(v___f_157_, 1, v_a_151_);
lean_closure_set(v___f_157_, 2, v___x_153_);
lean_closure_set(v___f_157_, 3, v___x_156_);
v___x_158_ = lean_infer_type(v_a_151_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
if (lean_ptr_tag(v___x_158_) == 0)
{
lean_object* v_a_159_; lean_object* v___x_160_; lean_object* v___y_161_; uint8_t v___y_162_; 
v_a_159_ = lean_ctor_get(v___x_158_, 0);
lean_inc(v_a_159_);
lean_dec_ref_known(v___x_158_, 1);
v___x_160_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0___redArg(v___x_160_, v_a_159_, v___f_157_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
v___y_161_ = _res.v0;
v___y_162_ = _res.v1;
}
if (v___y_162_ == 0)
{
lean_object* v___x_163_; size_t v___x_164_; size_t v___x_165_; 
v___x_163_ = lean_array_push(v_b_142_, v___y_161_);
v___x_164_ = ((size_t)1ULL);
v___x_165_ = lean_usize_add(v_i_141_, v___x_164_);
v_i_141_ = v___x_165_;
v_b_142_ = v___x_163_;
goto _start;
}
else
{
uint8_t v_tag_168_; 
lean_dec_ref(v_b_142_);
v_tag_168_ = 1;
struct lean_results_1 _res = {v___y_161_, v_tag_168_};
return _res;
}
}
else
{
lean_object* v_a_169_; uint8_t v_tag_170_; 
lean_dec_ref(v___f_157_);
lean_dec_ref(v_b_142_);
v_a_169_ = lean_ctor_get(v___x_158_, 0);
lean_inc(v_a_169_);
lean_dec_ref_known(v___x_158_, 1);
v_tag_170_ = 1;
struct lean_results_1 _res = {v_a_169_, v_tag_170_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1___boxed(lean_object* v_as_171_, lean_object* v_sz_172_, lean_object* v_i_173_, lean_object* v_b_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_){
_start:
{
size_t v_sz_boxed_180_; size_t v_i_boxed_181_; lean_object* v_res_182_; 
v_sz_boxed_180_ = lean_unbox_usize(v_sz_172_);
lean_dec(v_sz_172_);
v_i_boxed_181_ = lean_unbox_usize(v_i_173_);
lean_dec(v_i_173_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1(v_as_171_, v_sz_boxed_180_, v_i_boxed_181_, v_b_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_);
v_res_182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_182_, 0, _res.v0);
}
lean_dec(v___y_178_);
lean_dec_ref(v___y_177_);
lean_dec(v___y_176_);
lean_dec_ref(v___y_175_);
lean_dec_ref(v_as_171_);
return v_res_182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new(lean_object* v_pre_183_, lean_object* v_ss_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_){
_start:
{
lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v_frames_192_; lean_object* v___x_193_; size_t v_sz_194_; size_t v___x_195_; lean_object* v___y_196_; uint8_t v___y_197_; 
v___x_190_ = lean_unsigned_to_nat(1u);
v___x_191_ = lean_mk_empty_array_with_capacity(v___x_190_);
v_frames_192_ = lean_array_push(v___x_191_, v_pre_183_);
v___x_193_ = l_Array_reverse___redArg(v_ss_184_);
v_sz_194_ = lean_array_size(v___x_193_);
v___x_195_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__1(v___x_193_, v_sz_194_, v___x_195_, v_frames_192_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
v___y_196_ = _res.v0;
v___y_197_ = _res.v1;
}
lean_dec_ref(v___x_193_);
if (v___y_197_ == 0)
{
lean_object* v___x_198_; uint8_t v_tag_199_; 
v___x_198_ = l_Array_reverse___redArg(v___y_196_);
v_tag_199_ = 0;
struct lean_results_1 _res = {v___x_198_, v_tag_199_};
return _res;
}
else
{
uint8_t v_tag_200_; 
v_tag_200_ = 1;
struct lean_results_1 _res = {v___y_196_, v_tag_200_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new___boxed(lean_object* v_pre_201_, lean_object* v_ss_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_){
_start:
{
lean_object* v_res_208_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new(v_pre_201_, v_ss_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_);
v_res_208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_208_, 0, _res.v0);
}
lean_dec(v_a_206_);
lean_dec_ref(v_a_205_);
lean_dec(v_a_204_);
lean_dec_ref(v_a_203_);
return v_res_208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0(lean_object* v_00_u03b1_209_, lean_object* v_name_210_, uint8_t v_bi_211_, lean_object* v_type_212_, lean_object* v_k_213_, uint8_t v_kind_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___redArg(v_name_210_, v_bi_211_, v_type_212_, v_k_213_, v_kind_214_, v___y_215_, v___y_216_, v___y_217_, v___y_218_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0___boxed(lean_object* v_00_u03b1_222_, lean_object* v_name_223_, lean_object* v_bi_224_, lean_object* v_type_225_, lean_object* v_k_226_, lean_object* v_kind_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_){
_start:
{
uint8_t v_bi_boxed_233_; uint8_t v_kind_boxed_234_; lean_object* v_res_235_; 
v_bi_boxed_233_ = lean_unbox(v_bi_224_);
v_kind_boxed_234_ = lean_unbox(v_kind_227_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0_spec__0(v_00_u03b1_222_, v_name_223_, v_bi_boxed_233_, v_type_225_, v_k_226_, v_kind_boxed_234_, v___y_228_, v___y_229_, v___y_230_, v___y_231_);
v_res_235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_235_, 0, _res.v0);
}
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
lean_dec(v___y_229_);
lean_dec_ref(v___y_228_);
return v_res_235_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0(lean_object* v_00_u03b1_236_, lean_object* v_name_237_, lean_object* v_type_238_, lean_object* v_k_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0___redArg(v_name_237_, v_type_238_, v_k_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0___boxed(lean_object* v_00_u03b1_247_, lean_object* v_name_248_, lean_object* v_type_249_, lean_object* v_k_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_){
_start:
{
lean_object* v_res_256_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_new_spec__0(v_00_u03b1_247_, v_name_248_, v_type_249_, v_k_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_);
v_res_256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_256_, 0, _res.v0);
}
lean_dec(v___y_254_);
lean_dec_ref(v___y_253_);
lean_dec(v___y_252_);
lean_dec_ref(v___y_251_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_frame(lean_object* v_i_257_){
_start:
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_258_ = l_Lean_instInhabitedExpr;
v___x_259_ = lean_unsigned_to_nat(0u);
v___x_260_ = lean_array_get_borrowed(v___x_258_, v_i_257_, v___x_259_);
lean_inc(v___x_260_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_frame___boxed(lean_object* v_i_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_frame(v_i_261_);
lean_dec_ref(v_i_261_);
return v_res_262_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg(lean_object* v_ss_268_, lean_object* v_i_269_, lean_object* v_X_270_, lean_object* v_range_271_, lean_object* v_b_272_, lean_object* v_i_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v_stop_279_; lean_object* v_step_280_; uint8_t v___x_281_; 
v_stop_279_ = lean_ctor_get(v_range_271_, 1);
v_step_280_ = lean_ctor_get(v_range_271_, 2);
v___x_281_ = lean_nat_dec_lt(v_i_273_, v_stop_279_);
if (v___x_281_ == 0)
{
uint8_t v_tag_282_; 
lean_dec(v_i_273_);
lean_dec_ref(v_X_270_);
v_tag_282_ = 0;
struct lean_results_1 _res = {v_b_272_, v_tag_282_};
return _res;
}
else
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___y_298_; uint8_t v___y_299_; 
v___x_283_ = l_Lean_instInhabitedExpr;
v___x_284_ = lean_unsigned_to_nat(1u);
v___x_285_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___closed__1));
v___x_286_ = lean_array_get_borrowed(v___x_283_, v_ss_268_, v_i_273_);
v___x_287_ = lean_nat_add(v_i_273_, v___x_284_);
v___x_288_ = lean_array_get_borrowed(v___x_283_, v_i_269_, v___x_287_);
lean_dec(v___x_287_);
v___x_289_ = lean_unsigned_to_nat(0u);
lean_inc(v_i_273_);
v___x_290_ = l_Array_extract___redArg(v_ss_268_, v___x_289_, v_i_273_);
lean_inc_ref(v_X_270_);
v___x_291_ = l_Lean_mkAppN(v_X_270_, v___x_290_);
lean_dec_ref(v___x_290_);
v___x_292_ = lean_unsigned_to_nat(4u);
v___x_293_ = lean_mk_empty_array_with_capacity(v___x_292_);
lean_inc(v___x_286_);
v___x_294_ = lean_array_push(v___x_293_, v___x_286_);
lean_inc(v___x_288_);
v___x_295_ = lean_array_push(v___x_294_, v___x_288_);
v___x_296_ = lean_array_push(v___x_295_, v___x_291_);
v___x_297_ = lean_array_push(v___x_296_, v_b_272_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_285_, v___x_297_, v___y_274_, v___y_275_, v___y_276_, v___y_277_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
if (v___y_299_ == 0)
{
lean_object* v___x_300_; 
v___x_300_ = lean_nat_add(v_i_273_, v_step_280_);
lean_dec(v_i_273_);
v_b_272_ = v___y_298_;
v_i_273_ = v___x_300_;
goto _start;
}
else
{
lean_dec(v_i_273_);
lean_dec_ref(v_X_270_);
struct lean_results_1 _res = {v___y_298_, v___y_299_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg___boxed(lean_object* v_ss_303_, lean_object* v_i_304_, lean_object* v_X_305_, lean_object* v_range_306_, lean_object* v_b_307_, lean_object* v_i_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_){
_start:
{
lean_object* v_res_314_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg(v_ss_303_, v_i_304_, v_X_305_, v_range_306_, v_b_307_, v_i_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v_res_314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_314_, 0, _res.v0);
}
lean_dec(v___y_312_);
lean_dec_ref(v___y_311_);
lean_dec(v___y_310_);
lean_dec_ref(v___y_309_);
lean_dec_ref(v_range_306_);
lean_dec_ref(v_i_304_);
lean_dec_ref(v_ss_303_);
return v_res_314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate(lean_object* v_i_315_, lean_object* v_X_316_, lean_object* v_ss_317_, lean_object* v_h_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___y_328_; uint8_t v___y_329_; 
v___x_324_ = lean_unsigned_to_nat(0u);
v___x_325_ = lean_array_get_size(v_ss_317_);
v___x_326_ = lean_unsigned_to_nat(1u);
v___x_327_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_327_, 0, v___x_324_);
lean_ctor_set(v___x_327_, 1, v___x_325_);
lean_ctor_set(v___x_327_, 2, v___x_326_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg(v_ss_317_, v_i_315_, v_X_316_, v___x_327_, v_h_318_, v___x_324_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
v___y_328_ = _res.v0;
v___y_329_ = _res.v1;
}
lean_dec_ref_known(v___x_327_, 3);
struct lean_results_1 _res = {v___y_328_, v___y_329_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate___boxed(lean_object* v_i_330_, lean_object* v_X_331_, lean_object* v_ss_332_, lean_object* v_h_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_){
_start:
{
lean_object* v_res_339_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate(v_i_330_, v_X_331_, v_ss_332_, v_h_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
v_res_339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_339_, 0, _res.v0);
}
lean_dec(v_a_337_);
lean_dec_ref(v_a_336_);
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec_ref(v_ss_332_);
lean_dec_ref(v_i_330_);
return v_res_339_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0(lean_object* v_ss_340_, lean_object* v_i_341_, lean_object* v_X_342_, lean_object* v_range_343_, lean_object* v_b_344_, lean_object* v_i_345_, lean_object* v_hs_346_, lean_object* v_hl_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___redArg(v_ss_340_, v_i_341_, v_X_342_, v_range_343_, v_b_344_, v_i_345_, v___y_348_, v___y_349_, v___y_350_, v___y_351_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0___boxed(lean_object* v_ss_355_, lean_object* v_i_356_, lean_object* v_X_357_, lean_object* v_range_358_, lean_object* v_b_359_, lean_object* v_i_360_, lean_object* v_hs_361_, lean_object* v_hl_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_){
_start:
{
lean_object* v_res_368_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_instantiate_spec__0(v_ss_355_, v_i_356_, v_X_357_, v_range_358_, v_b_359_, v_i_360_, v_hs_361_, v_hl_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
v_res_368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_368_, 0, _res.v0);
}
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec_ref(v_range_358_);
lean_dec_ref(v_i_356_);
lean_dec_ref(v_ss_355_);
return v_res_368_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg(lean_object* v_ss_374_, lean_object* v_i_375_, lean_object* v_X_376_, lean_object* v_as_x27_377_, lean_object* v_b_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_){
_start:
{
if (!lean_is_scalar(v_as_x27_377_))
{
lean_object* v_head_385_; lean_object* v_tail_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___y_402_; uint8_t v___y_403_; 
v_head_385_ = lean_ctor_get(v_as_x27_377_, 0);
v_tail_386_ = lean_ctor_get(v_as_x27_377_, 1);
v___x_387_ = l_Lean_instInhabitedExpr;
v___x_388_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___closed__1));
v___x_389_ = lean_array_get_borrowed(v___x_387_, v_ss_374_, v_head_385_);
v___x_390_ = lean_unsigned_to_nat(1u);
v___x_391_ = lean_nat_add(v_head_385_, v___x_390_);
v___x_392_ = lean_array_get_borrowed(v___x_387_, v_i_375_, v___x_391_);
lean_dec(v___x_391_);
v___x_393_ = lean_unsigned_to_nat(0u);
lean_inc(v_head_385_);
v___x_394_ = l_Array_extract___redArg(v_ss_374_, v___x_393_, v_head_385_);
lean_inc_ref(v_X_376_);
v___x_395_ = l_Lean_mkAppN(v_X_376_, v___x_394_);
lean_dec_ref(v___x_394_);
v___x_396_ = lean_unsigned_to_nat(4u);
v___x_397_ = lean_mk_empty_array_with_capacity(v___x_396_);
lean_inc(v___x_389_);
v___x_398_ = lean_array_push(v___x_397_, v___x_389_);
lean_inc(v___x_392_);
v___x_399_ = lean_array_push(v___x_398_, v___x_392_);
v___x_400_ = lean_array_push(v___x_399_, v___x_395_);
v___x_401_ = lean_array_push(v___x_400_, v_b_378_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_388_, v___x_401_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
v___y_402_ = _res.v0;
v___y_403_ = _res.v1;
}
if (v___y_403_ == 0)
{
v_as_x27_377_ = v_tail_386_;
v_b_378_ = v___y_402_;
goto _start;
}
else
{
lean_dec_ref(v_X_376_);
struct lean_results_1 _res = {v___y_402_, v___y_403_};
return _res;
}
}
else
{
uint8_t v_tag_384_; 
lean_dec_ref(v_X_376_);
v_tag_384_ = 0;
struct lean_results_1 _res = {v_b_378_, v_tag_384_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg___boxed(lean_object* v_ss_406_, lean_object* v_i_407_, lean_object* v_X_408_, lean_object* v_as_x27_409_, lean_object* v_b_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
lean_object* v_res_416_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg(v_ss_406_, v_i_407_, v_X_408_, v_as_x27_409_, v_b_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_);
v_res_416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_416_, 0, _res.v0);
}
lean_dec(v___y_414_);
lean_dec_ref(v___y_413_);
lean_dec(v___y_412_);
lean_dec_ref(v___y_411_);
lean_dec(v_as_x27_409_);
lean_dec_ref(v_i_407_);
lean_dec_ref(v_ss_406_);
return v_res_416_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract(lean_object* v_i_417_, lean_object* v_X_418_, lean_object* v_ss_419_, lean_object* v_h_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_){
_start:
{
lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___y_429_; uint8_t v___y_430_; 
v___x_426_ = lean_array_get_size(v_ss_419_);
v___x_427_ = l_List_range(v___x_426_);
v___x_428_ = l_List_reverse___redArg(v___x_427_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg(v_ss_419_, v_i_417_, v_X_418_, v___x_428_, v_h_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_);
v___y_429_ = _res.v0;
v___y_430_ = _res.v1;
}
lean_dec(v___x_428_);
struct lean_results_1 _res = {v___y_429_, v___y_430_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract___boxed(lean_object* v_i_431_, lean_object* v_X_432_, lean_object* v_ss_433_, lean_object* v_h_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v_res_440_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract(v_i_431_, v_X_432_, v_ss_433_, v_h_434_, v_a_435_, v_a_436_, v_a_437_, v_a_438_);
v_res_440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_440_, 0, _res.v0);
}
lean_dec(v_a_438_);
lean_dec_ref(v_a_437_);
lean_dec(v_a_436_);
lean_dec_ref(v_a_435_);
lean_dec_ref(v_ss_433_);
lean_dec_ref(v_i_431_);
return v_res_440_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0(lean_object* v_ss_441_, lean_object* v_i_442_, lean_object* v_X_443_, lean_object* v_as_444_, lean_object* v_as_x27_445_, lean_object* v_b_446_, lean_object* v_a_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___redArg(v_ss_441_, v_i_442_, v_X_443_, v_as_x27_445_, v_b_446_, v___y_448_, v___y_449_, v___y_450_, v___y_451_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0___boxed(lean_object* v_ss_455_, lean_object* v_i_456_, lean_object* v_X_457_, lean_object* v_as_458_, lean_object* v_as_x27_459_, lean_object* v_b_460_, lean_object* v_a_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_){
_start:
{
lean_object* v_res_467_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_VCGen_ExcessArgsFrameInfo_abstract_spec__0(v_ss_455_, v_i_456_, v_X_457_, v_as_458_, v_as_x27_459_, v_b_460_, v_a_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_);
v_res_467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_467_, 0, _res.v0);
}
lean_dec(v___y_465_);
lean_dec_ref(v___y_464_);
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec(v_as_x27_459_);
lean_dec(v_as_458_);
lean_dec_ref(v_i_456_);
lean_dec_ref(v_ss_455_);
return v_res_467_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_Order_Heyting(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_ExcessArgsFrame(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Order_Heyting(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_VCGen_ExcessArgsFrame(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Std_Internal_Order_Heyting(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_VCGen_ExcessArgsFrame(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_Order_Heyting(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_ExcessArgsFrame(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_VCGen_ExcessArgsFrame(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_VCGen_ExcessArgsFrame(builtin);
}
#ifdef __cplusplus
}
#endif
