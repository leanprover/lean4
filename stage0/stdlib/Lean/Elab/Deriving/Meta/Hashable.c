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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Level_isAlwaysZero(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Deriving_synthInstanceDeriving(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_Lean_Meta_Deriving_deriveTransformationInstPerConstructor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Deriving_mkInductiveDerivingHandler(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_registerDerivingHandler(lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveHashable___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Deriving_deriveHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Deriving_deriveHashable___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Deriving_deriveHashable___closed__0 = (const lean_object*)&l_Lean_Meta_Deriving_deriveHashable___closed__0_value;
static const lean_closure_object l_Lean_Meta_Deriving_deriveHashable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Deriving_deriveTransformationInstPerConstructor___boxed, .m_arity = 12, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Meta_Deriving_deriveHashable___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Deriving_deriveHashable___closed__1 = (const lean_object*)&l_Lean_Meta_Deriving_deriveHashable___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveHashable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Meta_Hashable_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_Hashable_4006618335____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0(lean_object* v_as_14_, size_t v_sz_15_, size_t v_i_16_, lean_object* v_b_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v_a_28_; uint8_t v___x_33_; 
v___x_33_ = lean_usize_dec_lt(v_i_16_, v_sz_15_);
if (v___x_33_ == 0)
{
uint8_t v_tag_34_; 
v_tag_34_ = 0;
struct lean_results_1 _res = {v_b_17_, v_tag_34_};
return _res;
}
else
{
lean_object* v___x_35_; lean_object* v_a_36_; lean_object* v___x_37_; 
v___x_35_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__1));
v_a_36_ = lean_array_uget_borrowed(v_as_14_, v_i_16_);
lean_inc(v_a_36_);
v___x_37_ = lean_infer_type(v_a_36_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
if (lean_ptr_tag(v___x_37_) == 0)
{
lean_object* v_a_38_; lean_object* v___x_40_; uint8_t v_isShared_41_; uint8_t v_isSharedCheck_69_; 
v_a_38_ = lean_ctor_get(v___x_37_, 0);
v_isSharedCheck_69_ = !lean_is_exclusive(v___x_37_);
if (v_isSharedCheck_69_ == 0)
{
v___x_40_ = v___x_37_;
v_isShared_41_ = v_isSharedCheck_69_;
goto v_resetjp_39_;
}
else
{
lean_inc(v_a_38_);
lean_dec(v___x_37_);
v___x_40_ = lean_box(0);
v_isShared_41_ = v_isSharedCheck_69_;
goto v_resetjp_39_;
}
v_resetjp_39_:
{
lean_object* v___y_42_; uint8_t v___y_43_; 
lean_inc(v_a_38_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_38_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
v___y_42_ = _res.v0;
v___y_43_ = _res.v1;
}
if (v___y_43_ == 0)
{
uint8_t v___x_44_; 
v___x_44_ = l_Lean_Level_isAlwaysZero(v___y_42_);
if (v___x_44_ == 0)
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___y_49_; uint8_t v___y_50_; 
v___x_45_ = lean_box(0);
v___x_46_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_46_, 0, v___y_42_);
lean_ctor_set(v___x_46_, 1, v___x_45_);
lean_inc_ref(v___x_46_);
v___x_47_ = l_Lean_Expr_const___override(v___x_35_, v___x_46_);
lean_inc(v_a_38_);
v___x_48_ = l_Lean_Expr_app___override(v___x_47_, v_a_38_);
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_synthInstanceDeriving(v___x_48_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
v___y_49_ = _res.v0;
v___y_50_ = _res.v1;
}
if (v___y_50_ == 0)
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_51_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__3));
v___x_52_ = l_Lean_Expr_const___override(v___x_51_, v___x_46_);
lean_inc(v_a_36_);
v___x_53_ = l_Lean_mkApp3(v___x_52_, v_a_38_, v___y_49_, v_a_36_);
if (lean_obj_tag(v_b_17_) == 1)
{
lean_object* v_val_54_; lean_object* v___x_56_; uint8_t v_isShared_57_; uint8_t v_isSharedCheck_63_; 
lean_del_object(v___x_40_);
v_val_54_ = lean_ctor_get(v_b_17_, 0);
v_isSharedCheck_63_ = !lean_is_exclusive(v_b_17_);
if (v_isSharedCheck_63_ == 0)
{
v___x_56_ = v_b_17_;
v_isShared_57_ = v_isSharedCheck_63_;
goto v_resetjp_55_;
}
else
{
lean_inc(v_val_54_);
lean_dec(v_b_17_);
v___x_56_ = lean_box(0);
v_isShared_57_ = v_isSharedCheck_63_;
goto v_resetjp_55_;
}
v_resetjp_55_:
{
lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_61_; 
v___x_58_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__6);
v___x_59_ = l_Lean_mkAppB(v___x_58_, v_val_54_, v___x_53_);
if (v_isShared_57_ == 0)
{
lean_ctor_set(v___x_56_, 0, v___x_59_);
v___x_61_ = v___x_56_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v___x_59_);
v___x_61_ = v_reuseFailAlloc_62_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
v_a_28_ = v___x_61_;
goto v___jp_27_;
}
}
}
else
{
lean_object* v___x_65_; 
lean_dec(v_b_17_);
if (v_isShared_41_ == 0)
{
lean_ctor_set_tag(v___x_40_, 1);
lean_ctor_set(v___x_40_, 0, v___x_53_);
v___x_65_ = v___x_40_;
goto v_reusejp_64_;
}
else
{
lean_object* v_reuseFailAlloc_66_; 
v_reuseFailAlloc_66_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_66_, 0, v___x_53_);
v___x_65_ = v_reuseFailAlloc_66_;
goto v_reusejp_64_;
}
v_reusejp_64_:
{
v_a_28_ = v___x_65_;
goto v___jp_27_;
}
}
}
else
{
uint8_t v_tag_67_; 
lean_dec_ref_known(v___x_46_, 2);
lean_del_object(v___x_40_);
lean_dec(v_a_38_);
lean_dec(v_b_17_);
v_tag_67_ = 1;
struct lean_results_1 _res = {v___y_49_, v_tag_67_};
return _res;
}
}
else
{
lean_dec(v___y_42_);
lean_del_object(v___x_40_);
lean_dec(v_a_38_);
v_a_28_ = v_b_17_;
goto v___jp_27_;
}
}
else
{
uint8_t v_tag_68_; 
lean_del_object(v___x_40_);
lean_dec(v_a_38_);
lean_dec(v_b_17_);
v_tag_68_ = 1;
struct lean_results_1 _res = {v___y_42_, v_tag_68_};
return _res;
}
}
}
else
{
lean_object* v_a_70_; uint8_t v_tag_71_; 
lean_dec(v_b_17_);
v_a_70_ = lean_ctor_get(v___x_37_, 0);
lean_inc(v_a_70_);
lean_dec_ref_known(v___x_37_, 1);
v_tag_71_ = 1;
struct lean_results_1 _res = {v_a_70_, v_tag_71_};
return _res;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___boxed(lean_object* v_as_72_, lean_object* v_sz_73_, lean_object* v_i_74_, lean_object* v_b_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_){
_start:
{
size_t v_sz_boxed_85_; size_t v_i_boxed_86_; lean_object* v_res_87_; 
v_sz_boxed_85_ = lean_unbox_usize(v_sz_73_);
lean_dec(v_sz_73_);
v_i_boxed_86_ = lean_unbox_usize(v_i_74_);
lean_dec(v_i_74_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0(v_as_72_, v_sz_boxed_85_, v_i_boxed_86_, v_b_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_);
v_res_87_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_87_, 0, _res.v0);
}
lean_dec(v___y_83_);
lean_dec_ref(v___y_82_);
lean_dec(v___y_81_);
lean_dec_ref(v___y_80_);
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
lean_dec(v___y_77_);
lean_dec_ref(v___y_76_);
lean_dec_ref(v_as_72_);
return v_res_87_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0(void){
_start:
{
lean_object* v___x_88_; lean_object* v_r_89_; 
v___x_88_ = lean_unsigned_to_nat(0u);
v_r_89_ = l_Lean_mkRawNatLit(v___x_88_);
return v_r_89_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__4(void){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_95_ = lean_unsigned_to_nat(0u);
v___x_96_ = l_Lean_Level_ofNat(v___x_95_);
return v___x_96_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__5(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = lean_box(0);
v___x_98_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__4, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__4_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__4);
v___x_99_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v___x_97_);
return v___x_99_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6(void){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_100_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__5, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__5_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__5);
v___x_101_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__3));
v___x_102_ = l_Lean_Expr_const___override(v___x_101_, v___x_100_);
return v___x_102_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9(void){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_106_ = lean_box(0);
v___x_107_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__8));
v___x_108_ = l_Lean_mkConst(v___x_107_, v___x_106_);
return v___x_108_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12(void){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_113_ = lean_box(0);
v___x_114_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__11));
v___x_115_ = l_Lean_Expr_const___override(v___x_114_, v___x_113_);
return v___x_115_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__13(void){
_start:
{
lean_object* v_r_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v_r_116_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0);
v___x_117_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12);
v___x_118_ = l_Lean_Expr_app___override(v___x_117_, v_r_116_);
return v___x_118_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__14(void){
_start:
{
lean_object* v___x_119_; lean_object* v_r_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_119_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__13, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__13_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__13);
v_r_120_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__0);
v___x_121_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9);
v___x_122_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6);
v___x_123_ = l_Lean_mkApp3(v___x_122_, v___x_121_, v_r_120_, v___x_119_);
return v___x_123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveHashable___lam__0(lean_object* v_ival_124_, lean_object* v_cval_125_, lean_object* v_fields_126_, lean_object* v___ctorApp_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v_hash_x3f_138_; lean_object* v___y_139_; lean_object* v___y_140_; lean_object* v___y_141_; lean_object* v___y_142_; lean_object* v___y_143_; lean_object* v___y_144_; lean_object* v___y_145_; lean_object* v___y_146_; lean_object* v_ctors_167_; 
v_ctors_167_ = lean_ctor_get(v_ival_124_, 4);
if (lean_obj_tag(v_ctors_167_) == 1)
{
lean_object* v_tail_168_; 
v_tail_168_ = lean_ctor_get(v_ctors_167_, 1);
if (lean_obj_tag(v_tail_168_) == 0)
{
lean_object* v_hash_x3f_169_; 
v_hash_x3f_169_ = lean_box(0);
v_hash_x3f_138_ = v_hash_x3f_169_;
v___y_139_ = v___y_128_;
v___y_140_ = v___y_129_;
v___y_141_ = v___y_130_;
v___y_142_ = v___y_131_;
v___y_143_ = v___y_132_;
v___y_144_ = v___y_133_;
v___y_145_ = v___y_134_;
v___y_146_ = v___y_135_;
goto v___jp_137_;
}
else
{
goto v___jp_156_;
}
}
else
{
goto v___jp_156_;
}
v___jp_137_:
{
size_t v_sz_147_; size_t v___x_148_; lean_object* v___y_149_; uint8_t v___y_150_; 
v_sz_147_ = lean_array_size(v_fields_126_);
v___x_148_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0(v_fields_126_, v_sz_147_, v___x_148_, v_hash_x3f_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
v___y_149_ = _res.v0;
v___y_150_ = _res.v1;
}
if (v___y_150_ == 0)
{
if (!lean_is_scalar(v___y_149_))
{
lean_object* v_val_153_; uint8_t v_tag_154_; 
v_val_153_ = lean_ctor_get(v___y_149_, 0);
lean_inc(v_val_153_);
lean_dec_ref_known(v___y_149_, 1);
v_tag_154_ = 0;
struct lean_results_1 _res = {v_val_153_, v_tag_154_};
return _res;
}
else
{
lean_object* v___x_151_; uint8_t v_tag_152_; 
v___x_151_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__14, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__14_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__14);
v_tag_152_ = 0;
struct lean_results_1 _res = {v___x_151_, v_tag_152_};
return _res;
}
}
else
{
uint8_t v_tag_155_; 
v_tag_155_ = 1;
struct lean_results_1 _res = {v___y_149_, v_tag_155_};
return _res;
}
}
v___jp_156_:
{
lean_object* v_cidx_157_; uint64_t v___x_158_; lean_object* v___x_159_; lean_object* v_r_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v_hash_x3f_166_; 
v_cidx_157_ = lean_ctor_get(v_cval_125_, 2);
v___x_158_ = lean_uint64_of_nat(v_cidx_157_);
v___x_159_ = lean_uint64_to_nat(v___x_158_);
v_r_160_ = l_Lean_mkRawNatLit(v___x_159_);
v___x_161_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__6);
v___x_162_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__9);
v___x_163_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12, &l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12_once, _init_l_Lean_Meta_Deriving_deriveHashable___lam__0___closed__12);
lean_inc_ref(v_r_160_);
v___x_164_ = l_Lean_Expr_app___override(v___x_163_, v_r_160_);
v___x_165_ = l_Lean_mkApp3(v___x_161_, v___x_162_, v_r_160_, v___x_164_);
v_hash_x3f_166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_hash_x3f_166_, 0, v___x_165_);
v_hash_x3f_138_ = v_hash_x3f_166_;
v___y_139_ = v___y_128_;
v___y_140_ = v___y_129_;
v___y_141_ = v___y_130_;
v___y_142_ = v___y_131_;
v___y_143_ = v___y_132_;
v___y_144_ = v___y_133_;
v___y_145_ = v___y_134_;
v___y_146_ = v___y_135_;
goto v___jp_137_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable___lam__0___boxed(lean_object* v_ival_170_, lean_object* v_cval_171_, lean_object* v_fields_172_, lean_object* v___ctorApp_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
lean_object* v_res_183_; 
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_deriveHashable___lam__0(v_ival_170_, v_cval_171_, v_fields_172_, v___ctorApp_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_);
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
lean_dec(v___y_179_);
lean_dec_ref(v___y_178_);
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
lean_dec_ref(v___ctorApp_173_);
lean_dec_ref(v_fields_172_);
lean_dec_ref(v_cval_171_);
lean_dec_ref(v_ival_170_);
return v_res_183_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveHashable(lean_object* v_typeNames_191_, lean_object* v_a_192_, lean_object* v_a_193_){
_start:
{
lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_195_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__1));
v___x_196_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveHashable___closed__1));
v___x_197_ = lean_box(0);
return l_Lean_Meta_Deriving_mkInductiveDerivingHandler(v___x_195_, v___x_196_, v___x_197_, v_typeNames_191_, v_a_192_, v_a_193_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveHashable___boxed(lean_object* v_typeNames_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_){
_start:
{
lean_object* v_res_204_; 
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_deriveHashable(v_typeNames_200_, v_a_201_, v_a_202_);
v_res_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_204_, 0, _res.v0);
}
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
lean_dec_ref(v_typeNames_200_);
return v_res_204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Meta_Hashable_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_Hashable_4006618335____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_206_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Deriving_deriveHashable_spec__0___closed__1));
v___x_207_ = lean_alloc_closure((void*)(l_Lean_Meta_Deriving_deriveHashable___boxed), 4, 0);
return l_Lean_Elab_registerDerivingHandler(v___x_206_, v___x_207_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_Hashable_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_Hashable_4006618335____hygCtx___hyg_2____boxed(lean_object* v_a_210_){
_start:
{
lean_object* v_res_211_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Meta_Hashable_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_Hashable_4006618335____hygCtx___hyg_2_();
v_res_211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_211_, 0, _res.v0);
}
return v_res_211_;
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
res = l___private_Lean_Elab_Deriving_Meta_Hashable_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_Hashable_4006618335____hygCtx___hyg_2____boxed(lean_box(0));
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
