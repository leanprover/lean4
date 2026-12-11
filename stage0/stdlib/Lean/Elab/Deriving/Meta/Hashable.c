// Lean compiler output
// Module: Lean.Elab.Deriving.Meta.Hashable
// Imports: public import Lean.Elab.Deriving.Meta.Util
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Level_isAlwaysZero(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Deriving_synthInstanceDeriving(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_Lean_Meta_Deriving_deriveTransformationInstPerConstructor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Deriving_mkInductiveDerivingHandler(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_registerDerivingHandler(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Hashable"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 184, 111, 151, 29, 127, 247, 194)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hash"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 184, 111, 151, 29, 127, 247, 194)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(241, 83, 211, 250, 180, 43, 84, 158)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "mixHash"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(189, 74, 20, 35, 61, 24, 14, 25)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__6;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0;
static const lean_string_object l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__1_value;
static const lean_string_object l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__4;
static lean_once_cell_t l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__5;
static lean_once_cell_t l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6;
static const lean_string_object l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__7 = (const lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__8 = (const lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9;
static const lean_string_object l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instOfNat"};
static const lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__10 = (const lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_ctor_object l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(8, 204, 85, 89, 36, 115, 101, 7)}};
static const lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__11 = (const lean_object*)&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__11_value;
static lean_once_cell_t l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12;
static lean_once_cell_t l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__13;
static lean_once_cell_t l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__14;
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Deriving_deriveHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Deriving_deriveHashable___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Deriving_deriveHashable___closed__0 = (const lean_object*)&l_Lean_Meta_Deriving_deriveHashable___closed__0_value;
static const lean_closure_object l_Lean_Meta_Deriving_deriveHashable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Deriving_deriveTransformationInstPerConstructor___boxed, .m_arity = 12, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Meta_Deriving_deriveHashable___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Deriving_deriveHashable___closed__1 = (const lean_object*)&l_Lean_Meta_Deriving_deriveHashable___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_Hashable_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_Hashable_4006618335____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_Hashable_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_Hashable_4006618335____hygCtx___hyg_2____boxed(lean_object*);
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__6(void){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_11_ = lean_box(0);
v___x_12_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__5));
v___x_13_ = l_Lean_Expr_const___override(v___x_12_, v___x_11_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0(lean_object* v_as_14_, size_t v_sz_15_, size_t v_i_16_, lean_object* v_b_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v_a_28_; uint8_t v___x_32_; 
v___x_32_ = lean_usize_dec_lt(v_i_16_, v_sz_15_);
if (v___x_32_ == 0)
{
lean_object* v___x_33_; 
v___x_33_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_33_, 0, v_b_17_);
return v___x_33_;
}
else
{
lean_object* v___x_34_; lean_object* v_a_35_; lean_object* v___x_36_; 
v___x_34_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__1));
v_a_35_ = lean_array_uget_borrowed(v_as_14_, v_i_16_);
lean_inc(v___y_25_);
lean_inc_ref(v___y_24_);
lean_inc(v___y_23_);
lean_inc_ref(v___y_22_);
lean_inc(v_a_35_);
v___x_36_ = lean_infer_type(v_a_35_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
if (lean_obj_tag(v___x_36_) == 0)
{
lean_object* v_a_37_; lean_object* v___x_38_; 
v_a_37_ = lean_ctor_get(v___x_36_, 0);
lean_inc_n(v_a_37_, 2);
lean_dec_ref_known(v___x_36_, 1);
v___x_38_ = l_Lean_Meta_getLevel(v_a_37_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
if (lean_obj_tag(v___x_38_) == 0)
{
lean_object* v_a_39_; uint8_t v___x_40_; 
v_a_39_ = lean_ctor_get(v___x_38_, 0);
lean_inc(v_a_39_);
lean_dec_ref_known(v___x_38_, 1);
v___x_40_ = l_Lean_Level_isAlwaysZero(v_a_39_);
if (v___x_40_ == 0)
{
lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_41_ = lean_box(0);
v___x_42_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_42_, 0, v_a_39_);
lean_ctor_set(v___x_42_, 1, v___x_41_);
lean_inc_ref(v___x_42_);
v___x_43_ = l_Lean_Expr_const___override(v___x_34_, v___x_42_);
lean_inc(v_a_37_);
v___x_44_ = l_Lean_Expr_app___override(v___x_43_, v_a_37_);
v___x_45_ = l_Lean_Meta_Deriving_synthInstanceDeriving(v___x_44_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
if (lean_obj_tag(v___x_45_) == 0)
{
lean_object* v_a_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v_a_46_ = lean_ctor_get(v___x_45_, 0);
lean_inc(v_a_46_);
lean_dec_ref_known(v___x_45_, 1);
v___x_47_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__3));
v___x_48_ = l_Lean_Expr_const___override(v___x_47_, v___x_42_);
lean_inc(v_a_35_);
v___x_49_ = l_Lean_mkApp3(v___x_48_, v_a_37_, v_a_46_, v_a_35_);
if (lean_obj_tag(v_b_17_) == 1)
{
lean_object* v_val_50_; lean_object* v___x_52_; uint8_t v_isShared_53_; uint8_t v_isSharedCheck_59_; 
v_val_50_ = lean_ctor_get(v_b_17_, 0);
v_isSharedCheck_59_ = !lean_is_exclusive(v_b_17_);
if (v_isSharedCheck_59_ == 0)
{
v___x_52_ = v_b_17_;
v_isShared_53_ = v_isSharedCheck_59_;
goto v_resetjp_51_;
}
else
{
lean_inc(v_val_50_);
lean_dec(v_b_17_);
v___x_52_ = lean_box(0);
v_isShared_53_ = v_isSharedCheck_59_;
goto v_resetjp_51_;
}
v_resetjp_51_:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_57_; 
v___x_54_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__6);
v___x_55_ = l_Lean_mkAppB(v___x_54_, v_val_50_, v___x_49_);
if (v_isShared_53_ == 0)
{
lean_ctor_set(v___x_52_, 0, v___x_55_);
v___x_57_ = v___x_52_;
goto v_reusejp_56_;
}
else
{
lean_object* v_reuseFailAlloc_58_; 
v_reuseFailAlloc_58_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_58_, 0, v___x_55_);
v___x_57_ = v_reuseFailAlloc_58_;
goto v_reusejp_56_;
}
v_reusejp_56_:
{
v_a_28_ = v___x_57_;
goto v___jp_27_;
}
}
}
else
{
lean_object* v___x_60_; 
lean_dec(v_b_17_);
v___x_60_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_60_, 0, v___x_49_);
v_a_28_ = v___x_60_;
goto v___jp_27_;
}
}
else
{
lean_object* v_a_61_; lean_object* v___x_63_; uint8_t v_isShared_64_; uint8_t v_isSharedCheck_68_; 
lean_dec_ref_known(v___x_42_, 2);
lean_dec(v_a_37_);
lean_dec(v_b_17_);
v_a_61_ = lean_ctor_get(v___x_45_, 0);
v_isSharedCheck_68_ = !lean_is_exclusive(v___x_45_);
if (v_isSharedCheck_68_ == 0)
{
v___x_63_ = v___x_45_;
v_isShared_64_ = v_isSharedCheck_68_;
goto v_resetjp_62_;
}
else
{
lean_inc(v_a_61_);
lean_dec(v___x_45_);
v___x_63_ = lean_box(0);
v_isShared_64_ = v_isSharedCheck_68_;
goto v_resetjp_62_;
}
v_resetjp_62_:
{
lean_object* v___x_66_; 
if (v_isShared_64_ == 0)
{
v___x_66_ = v___x_63_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v_a_61_);
v___x_66_ = v_reuseFailAlloc_67_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
return v___x_66_;
}
}
}
}
else
{
lean_dec(v_a_39_);
lean_dec(v_a_37_);
v_a_28_ = v_b_17_;
goto v___jp_27_;
}
}
else
{
lean_object* v_a_69_; lean_object* v___x_71_; uint8_t v_isShared_72_; uint8_t v_isSharedCheck_76_; 
lean_dec(v_a_37_);
lean_dec(v_b_17_);
v_a_69_ = lean_ctor_get(v___x_38_, 0);
v_isSharedCheck_76_ = !lean_is_exclusive(v___x_38_);
if (v_isSharedCheck_76_ == 0)
{
v___x_71_ = v___x_38_;
v_isShared_72_ = v_isSharedCheck_76_;
goto v_resetjp_70_;
}
else
{
lean_inc(v_a_69_);
lean_dec(v___x_38_);
v___x_71_ = lean_box(0);
v_isShared_72_ = v_isSharedCheck_76_;
goto v_resetjp_70_;
}
v_resetjp_70_:
{
lean_object* v___x_74_; 
if (v_isShared_72_ == 0)
{
v___x_74_ = v___x_71_;
goto v_reusejp_73_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v_a_69_);
v___x_74_ = v_reuseFailAlloc_75_;
goto v_reusejp_73_;
}
v_reusejp_73_:
{
return v___x_74_;
}
}
}
}
else
{
lean_object* v_a_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_84_; 
lean_dec(v_b_17_);
v_a_77_ = lean_ctor_get(v___x_36_, 0);
v_isSharedCheck_84_ = !lean_is_exclusive(v___x_36_);
if (v_isSharedCheck_84_ == 0)
{
v___x_79_ = v___x_36_;
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_a_77_);
lean_dec(v___x_36_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___x_82_; 
if (v_isShared_80_ == 0)
{
v___x_82_ = v___x_79_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_a_77_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
return v___x_82_;
}
}
}
}
v___jp_27_:
{
size_t v___x_29_; size_t v___x_30_; 
v___x_29_ = ((size_t)1ULL);
v___x_30_ = lean_usize_add(v_i_16_, v___x_29_);
v_i_16_ = v___x_30_;
v_b_17_ = v_a_28_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___boxed(lean_object* v_as_85_, lean_object* v_sz_86_, lean_object* v_i_87_, lean_object* v_b_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_){
_start:
{
size_t v_sz_boxed_98_; size_t v_i_boxed_99_; lean_object* v_res_100_; 
v_sz_boxed_98_ = lean_unbox_usize(v_sz_86_);
lean_dec(v_sz_86_);
v_i_boxed_99_ = lean_unbox_usize(v_i_87_);
lean_dec(v_i_87_);
v_res_100_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0(v_as_85_, v_sz_boxed_98_, v_i_boxed_99_, v_b_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
lean_dec(v___y_96_);
lean_dec_ref(v___y_95_);
lean_dec(v___y_94_);
lean_dec_ref(v___y_93_);
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
lean_dec_ref(v_as_85_);
return v_res_100_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0(void){
_start:
{
lean_object* v___x_101_; lean_object* v_r_102_; 
v___x_101_ = lean_unsigned_to_nat(0u);
v_r_102_ = l_Lean_mkRawNatLit(v___x_101_);
return v_r_102_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__4(void){
_start:
{
lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_108_ = lean_unsigned_to_nat(0u);
v___x_109_ = l_Lean_Level_ofNat(v___x_108_);
return v___x_109_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__5(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_110_ = lean_box(0);
v___x_111_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__4, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__4_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__4);
v___x_112_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_112_, 0, v___x_111_);
lean_ctor_set(v___x_112_, 1, v___x_110_);
return v___x_112_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6(void){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_113_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__5, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__5_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__5);
v___x_114_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__3));
v___x_115_ = l_Lean_Expr_const___override(v___x_114_, v___x_113_);
return v___x_115_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9(void){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_119_ = lean_box(0);
v___x_120_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__8));
v___x_121_ = l_Lean_mkConst(v___x_120_, v___x_119_);
return v___x_121_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12(void){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_126_ = lean_box(0);
v___x_127_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__11));
v___x_128_ = l_Lean_Expr_const___override(v___x_127_, v___x_126_);
return v___x_128_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__13(void){
_start:
{
lean_object* v_r_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v_r_129_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0);
v___x_130_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12);
v___x_131_ = l_Lean_Expr_app___override(v___x_130_, v_r_129_);
return v___x_131_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__14(void){
_start:
{
lean_object* v___x_132_; lean_object* v_r_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_132_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__13, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__13_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__13);
v_r_133_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0);
v___x_134_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9);
v___x_135_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6);
v___x_136_ = l_Lean_mkApp3(v___x_135_, v___x_134_, v_r_133_, v___x_132_);
return v___x_136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0(lean_object* v_ival_137_, lean_object* v_cval_138_, lean_object* v_fields_139_, lean_object* v___ctorApp_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_){
_start:
{
lean_object* v_hash_x3f_151_; lean_object* v___y_152_; lean_object* v___y_153_; lean_object* v___y_154_; lean_object* v___y_155_; lean_object* v___y_156_; lean_object* v___y_157_; lean_object* v___y_158_; lean_object* v___y_159_; lean_object* v_ctors_195_; 
v_ctors_195_ = lean_ctor_get(v_ival_137_, 4);
if (lean_obj_tag(v_ctors_195_) == 1)
{
lean_object* v_tail_196_; 
v_tail_196_ = lean_ctor_get(v_ctors_195_, 1);
if (lean_obj_tag(v_tail_196_) == 0)
{
lean_object* v_hash_x3f_197_; 
v_hash_x3f_197_ = lean_box(0);
v_hash_x3f_151_ = v_hash_x3f_197_;
v___y_152_ = v___y_141_;
v___y_153_ = v___y_142_;
v___y_154_ = v___y_143_;
v___y_155_ = v___y_144_;
v___y_156_ = v___y_145_;
v___y_157_ = v___y_146_;
v___y_158_ = v___y_147_;
v___y_159_ = v___y_148_;
goto v___jp_150_;
}
else
{
goto v___jp_184_;
}
}
else
{
goto v___jp_184_;
}
v___jp_150_:
{
size_t v_sz_160_; size_t v___x_161_; lean_object* v___x_162_; 
v_sz_160_ = lean_array_size(v_fields_139_);
v___x_161_ = ((size_t)0ULL);
v___x_162_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0(v_fields_139_, v_sz_160_, v___x_161_, v_hash_x3f_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_, v___y_159_);
if (lean_obj_tag(v___x_162_) == 0)
{
lean_object* v_a_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_175_; 
v_a_163_ = lean_ctor_get(v___x_162_, 0);
v_isSharedCheck_175_ = !lean_is_exclusive(v___x_162_);
if (v_isSharedCheck_175_ == 0)
{
v___x_165_ = v___x_162_;
v_isShared_166_ = v_isSharedCheck_175_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_a_163_);
lean_dec(v___x_162_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_175_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
if (lean_obj_tag(v_a_163_) == 0)
{
lean_object* v___x_167_; lean_object* v___x_169_; 
v___x_167_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__14, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__14_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__14);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_167_);
v___x_169_ = v___x_165_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v___x_167_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
else
{
lean_object* v_val_171_; lean_object* v___x_173_; 
v_val_171_ = lean_ctor_get(v_a_163_, 0);
lean_inc(v_val_171_);
lean_dec_ref_known(v_a_163_, 1);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v_val_171_);
v___x_173_ = v___x_165_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v_val_171_);
v___x_173_ = v_reuseFailAlloc_174_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
return v___x_173_;
}
}
}
}
else
{
lean_object* v_a_176_; lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_183_; 
v_a_176_ = lean_ctor_get(v___x_162_, 0);
v_isSharedCheck_183_ = !lean_is_exclusive(v___x_162_);
if (v_isSharedCheck_183_ == 0)
{
v___x_178_ = v___x_162_;
v_isShared_179_ = v_isSharedCheck_183_;
goto v_resetjp_177_;
}
else
{
lean_inc(v_a_176_);
lean_dec(v___x_162_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_183_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v___x_181_; 
if (v_isShared_179_ == 0)
{
v___x_181_ = v___x_178_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v_a_176_);
v___x_181_ = v_reuseFailAlloc_182_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
return v___x_181_;
}
}
}
}
v___jp_184_:
{
lean_object* v_cidx_185_; uint64_t v___x_186_; lean_object* v___x_187_; lean_object* v_r_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v_hash_x3f_194_; 
v_cidx_185_ = lean_ctor_get(v_cval_138_, 2);
v___x_186_ = lean_uint64_of_nat(v_cidx_185_);
v___x_187_ = lean_uint64_to_nat(v___x_186_);
v_r_188_ = l_Lean_mkRawNatLit(v___x_187_);
v___x_189_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6);
v___x_190_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9);
v___x_191_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12);
lean_inc_ref(v_r_188_);
v___x_192_ = l_Lean_Expr_app___override(v___x_191_, v_r_188_);
v___x_193_ = l_Lean_mkApp3(v___x_189_, v___x_190_, v_r_188_, v___x_192_);
v_hash_x3f_194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_hash_x3f_194_, 0, v___x_193_);
v_hash_x3f_151_ = v_hash_x3f_194_;
v___y_152_ = v___y_141_;
v___y_153_ = v___y_142_;
v___y_154_ = v___y_143_;
v___y_155_ = v___y_144_;
v___y_156_ = v___y_145_;
v___y_157_ = v___y_146_;
v___y_158_ = v___y_147_;
v___y_159_ = v___y_148_;
goto v___jp_150_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___boxed(lean_object* v_ival_198_, lean_object* v_cval_199_, lean_object* v_fields_200_, lean_object* v___ctorApp_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l_Lean_Meta_Deriving_deriveHashable___lam__0(v_ival_198_, v_cval_199_, v_fields_200_, v___ctorApp_201_, v___y_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_, v___y_209_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
lean_dec(v___y_205_);
lean_dec_ref(v___y_204_);
lean_dec(v___y_203_);
lean_dec_ref(v___y_202_);
lean_dec_ref(v___ctorApp_201_);
lean_dec_ref(v_fields_200_);
lean_dec_ref(v_cval_199_);
lean_dec_ref(v_ival_198_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable(lean_object* v_typeNames_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; 
v___x_223_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__1));
v___x_224_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveHashable___closed__1));
v___x_225_ = lean_box(0);
v___x_226_ = l_Lean_Meta_Deriving_mkInductiveDerivingHandler(v___x_223_, v___x_224_, v___x_225_, v_typeNames_219_, v_a_220_, v_a_221_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable___boxed(lean_object* v_typeNames_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Lean_Meta_Deriving_deriveHashable(v_typeNames_227_, v_a_228_, v_a_229_);
lean_dec(v_a_229_);
lean_dec_ref(v_a_228_);
lean_dec_ref(v_typeNames_227_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_Hashable_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_Hashable_4006618335____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_233_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__1));
v___x_234_ = lean_alloc_closure((void*)(l_Lean_Meta_Deriving_deriveHashable___boxed), 4, 0);
v___x_235_ = l_Lean_Elab_registerDerivingHandler(v___x_233_, v___x_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_Hashable_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_Hashable_4006618335____hygCtx___hyg_2____boxed(lean_object* v_a_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l___private_Lean_Elab_Deriving_Meta_Hashable_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_Hashable_4006618335____hygCtx___hyg_2_();
return v_res_237_;
}
}
lean_object* runtime_initialize_Lean_Elab_Deriving_Meta_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Deriving_Meta_Hashable(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Deriving_Meta_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Deriving_Meta_Hashable_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_Hashable_4006618335____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Deriving_Meta_Hashable(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Deriving_Meta_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Deriving_Meta_Hashable(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Deriving_Meta_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Deriving_Meta_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Deriving_Meta_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Deriving_Meta_Hashable(builtin);
}
#ifdef __cplusplus
}
#endif
