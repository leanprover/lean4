// Lean compiler output
// Module: Lean.Meta.HasNotBit
// Imports: public import Lean.Meta.Basic import Lean.Meta.MatchUtil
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_nat_shiftl(lean_object*, lean_object*);
lean_object* lean_nat_lor(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_matchNe_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_reflBoolTrue;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkHasNotBit_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkHasNotBit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkHasNotBit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_mkHasNotBit___closed__0 = (const lean_object*)&l_Lean_mkHasNotBit___closed__0_value;
static const lean_string_object l_Lean_mkHasNotBit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "HasNotBit"};
static const lean_object* l_Lean_mkHasNotBit___closed__1 = (const lean_object*)&l_Lean_mkHasNotBit___closed__1_value;
static const lean_ctor_object l_Lean_mkHasNotBit___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkHasNotBit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_mkHasNotBit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkHasNotBit___closed__2_value_aux_0),((lean_object*)&l_Lean_mkHasNotBit___closed__1_value),LEAN_SCALAR_PTR_LITERAL(67, 147, 189, 220, 65, 225, 129, 189)}};
static const lean_object* l_Lean_mkHasNotBit___closed__2 = (const lean_object*)&l_Lean_mkHasNotBit___closed__2_value;
static lean_once_cell_t l_Lean_mkHasNotBit___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkHasNotBit___closed__3;
LEAN_EXPORT lean_object* l_Lean_mkHasNotBit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkHasNotBit___boxed(lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_mkHasNotBitProof_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_mkHasNotBitProof_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_mkHasNotBitProof_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkHasNotBitProof_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkHasNotBitProof_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkHasNotBitProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_mkHasNotBitProof___closed__0 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__0_value;
static const lean_string_object l_Lean_mkHasNotBitProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "ne_of_beq_eq_false"};
static const lean_object* l_Lean_mkHasNotBitProof___closed__1 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__1_value;
static const lean_ctor_object l_Lean_mkHasNotBitProof___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkHasNotBitProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_mkHasNotBitProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkHasNotBitProof___closed__2_value_aux_0),((lean_object*)&l_Lean_mkHasNotBitProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(152, 213, 144, 137, 140, 238, 73, 24)}};
static const lean_object* l_Lean_mkHasNotBitProof___closed__2 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__2_value;
static lean_once_cell_t l_Lean_mkHasNotBitProof___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkHasNotBitProof___closed__3;
static const lean_string_object l_Lean_mkHasNotBitProof___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_mkHasNotBitProof___closed__4 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__4_value;
static const lean_string_object l_Lean_mkHasNotBitProof___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l_Lean_mkHasNotBitProof___closed__5 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__5_value;
static const lean_ctor_object l_Lean_mkHasNotBitProof___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkHasNotBitProof___closed__4_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_mkHasNotBitProof___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkHasNotBitProof___closed__6_value_aux_0),((lean_object*)&l_Lean_mkHasNotBitProof___closed__5_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l_Lean_mkHasNotBitProof___closed__6 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__6_value;
static lean_once_cell_t l_Lean_mkHasNotBitProof___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkHasNotBitProof___closed__7;
static lean_once_cell_t l_Lean_mkHasNotBitProof___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkHasNotBitProof___closed__8;
static lean_once_cell_t l_Lean_mkHasNotBitProof___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkHasNotBitProof___closed__9;
static const lean_string_object l_Lean_mkHasNotBitProof___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_mkHasNotBitProof___closed__10 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__10_value;
static const lean_ctor_object l_Lean_mkHasNotBitProof___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkHasNotBitProof___closed__10_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_mkHasNotBitProof___closed__11 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__11_value;
static lean_once_cell_t l_Lean_mkHasNotBitProof___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkHasNotBitProof___closed__12;
static const lean_string_object l_Lean_mkHasNotBitProof___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_mkHasNotBitProof___closed__13 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__13_value;
static const lean_ctor_object l_Lean_mkHasNotBitProof___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkHasNotBitProof___closed__10_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_mkHasNotBitProof___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkHasNotBitProof___closed__14_value_aux_0),((lean_object*)&l_Lean_mkHasNotBitProof___closed__13_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_mkHasNotBitProof___closed__14 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__14_value;
static lean_once_cell_t l_Lean_mkHasNotBitProof___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkHasNotBitProof___closed__15;
static lean_once_cell_t l_Lean_mkHasNotBitProof___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkHasNotBitProof___closed__16;
static const lean_string_object l_Lean_mkHasNotBitProof___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Meta.HasNotBit"};
static const lean_object* l_Lean_mkHasNotBitProof___closed__17 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__17_value;
static const lean_string_object l_Lean_mkHasNotBitProof___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.mkHasNotBitProof"};
static const lean_object* l_Lean_mkHasNotBitProof___closed__18 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__18_value;
static const lean_string_object l_Lean_mkHasNotBitProof___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_mkHasNotBitProof___closed__19 = (const lean_object*)&l_Lean_mkHasNotBitProof___closed__19_value;
static lean_once_cell_t l_Lean_mkHasNotBitProof___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkHasNotBitProof___closed__20;
LEAN_EXPORT lean_object* l_Lean_mkHasNotBitProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkHasNotBitProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isHasNotBit_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isHasNotBit_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_refutableHasNotBit_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_refutableHasNotBit_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_refutableHasNotBit_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "eq_of_beq_eq_true"};
static const lean_object* l_Lean_refutableHasNotBit_x3f___closed__0 = (const lean_object*)&l_Lean_refutableHasNotBit_x3f___closed__0_value;
static const lean_ctor_object l_Lean_refutableHasNotBit_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkHasNotBitProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_refutableHasNotBit_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_refutableHasNotBit_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_refutableHasNotBit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 61, 33, 216, 114, 139, 90, 184)}};
static const lean_object* l_Lean_refutableHasNotBit_x3f___closed__1 = (const lean_object*)&l_Lean_refutableHasNotBit_x3f___closed__1_value;
static lean_once_cell_t l_Lean_refutableHasNotBit_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_refutableHasNotBit_x3f___closed__2;
static const lean_string_object l_Lean_refutableHasNotBit_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.refutableHasNotBit\?"};
static const lean_object* l_Lean_refutableHasNotBit_x3f___closed__3 = (const lean_object*)&l_Lean_refutableHasNotBit_x3f___closed__3_value;
static lean_once_cell_t l_Lean_refutableHasNotBit_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_refutableHasNotBit_x3f___closed__4;
LEAN_EXPORT lean_object* l_Lean_refutableHasNotBit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_refutableHasNotBit_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkHasNotBit_spec__0(lean_object* v_as_1_, size_t v_sz_2_, size_t v_i_3_, lean_object* v_b_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_usize_dec_lt(v_i_3_, v_sz_2_);
if (v___x_5_ == 0)
{
return v_b_4_;
}
else
{
lean_object* v_a_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; size_t v___x_10_; size_t v___x_11_; 
v_a_6_ = lean_array_uget_borrowed(v_as_1_, v_i_3_);
v___x_7_ = lean_unsigned_to_nat(1u);
v___x_8_ = lean_nat_shiftl(v___x_7_, v_a_6_);
v___x_9_ = lean_nat_lor(v_b_4_, v___x_8_);
lean_dec(v___x_8_);
lean_dec(v_b_4_);
v___x_10_ = ((size_t)1ULL);
v___x_11_ = lean_usize_add(v_i_3_, v___x_10_);
v_i_3_ = v___x_11_;
v_b_4_ = v___x_9_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkHasNotBit_spec__0___boxed(lean_object* v_as_13_, lean_object* v_sz_14_, lean_object* v_i_15_, lean_object* v_b_16_){
_start:
{
size_t v_sz_boxed_17_; size_t v_i_boxed_18_; lean_object* v_res_19_; 
v_sz_boxed_17_ = lean_unbox_usize(v_sz_14_);
lean_dec(v_sz_14_);
v_i_boxed_18_ = lean_unbox_usize(v_i_15_);
lean_dec(v_i_15_);
v_res_19_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkHasNotBit_spec__0(v_as_13_, v_sz_boxed_17_, v_i_boxed_18_, v_b_16_);
lean_dec_ref(v_as_13_);
return v_res_19_;
}
}
static lean_object* _init_l_Lean_mkHasNotBit___closed__3(void){
_start:
{
lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_25_ = lean_box(0);
v___x_26_ = ((lean_object*)(l_Lean_mkHasNotBit___closed__2));
v___x_27_ = l_Lean_mkConst(v___x_26_, v___x_25_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkHasNotBit(lean_object* v_e_28_, lean_object* v_ns_29_){
_start:
{
lean_object* v_mask_30_; size_t v_sz_31_; size_t v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v_mask_30_ = lean_unsigned_to_nat(0u);
v_sz_31_ = lean_array_size(v_ns_29_);
v___x_32_ = ((size_t)0ULL);
v___x_33_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkHasNotBit_spec__0(v_ns_29_, v_sz_31_, v___x_32_, v_mask_30_);
v___x_34_ = lean_obj_once(&l_Lean_mkHasNotBit___closed__3, &l_Lean_mkHasNotBit___closed__3_once, _init_l_Lean_mkHasNotBit___closed__3);
v___x_35_ = l_Lean_mkRawNatLit(v___x_33_);
v___x_36_ = l_Lean_mkAppB(v___x_34_, v___x_35_, v_e_28_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkHasNotBit___boxed(lean_object* v_e_37_, lean_object* v_ns_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_Lean_mkHasNotBit(v_e_37_, v_ns_38_);
lean_dec_ref(v_ns_38_);
return v_res_39_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkHasNotBitProof_spec__0(lean_object* v_msg_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
lean_object* v___f_47_; lean_object* v___x_340__overap_48_; lean_object* v___x_49_; 
v___f_47_ = ((lean_object*)(l_panic___at___00Lean_mkHasNotBitProof_spec__0___closed__0));
v___x_340__overap_48_ = lean_panic_fn_borrowed(v___f_47_, v_msg_41_);
lean_inc(v___y_45_);
lean_inc_ref(v___y_44_);
lean_inc(v___y_43_);
lean_inc_ref(v___y_42_);
v___x_49_ = lean_apply_5(v___x_340__overap_48_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, lean_box(0));
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkHasNotBitProof_spec__0___boxed(lean_object* v_msg_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l_panic___at___00Lean_mkHasNotBitProof_spec__0(v_msg_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
return v_res_56_;
}
}
static lean_object* _init_l_Lean_mkHasNotBitProof___closed__3(void){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_62_ = lean_box(0);
v___x_63_ = ((lean_object*)(l_Lean_mkHasNotBitProof___closed__2));
v___x_64_ = l_Lean_mkConst(v___x_63_, v___x_62_);
return v___x_64_;
}
}
static lean_object* _init_l_Lean_mkHasNotBitProof___closed__7(void){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_70_ = lean_unsigned_to_nat(1u);
v___x_71_ = l_Lean_Level_ofNat(v___x_70_);
return v___x_71_;
}
}
static lean_object* _init_l_Lean_mkHasNotBitProof___closed__8(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_72_ = lean_box(0);
v___x_73_ = lean_obj_once(&l_Lean_mkHasNotBitProof___closed__7, &l_Lean_mkHasNotBitProof___closed__7_once, _init_l_Lean_mkHasNotBitProof___closed__7);
v___x_74_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_74_, 0, v___x_73_);
lean_ctor_set(v___x_74_, 1, v___x_72_);
return v___x_74_;
}
}
static lean_object* _init_l_Lean_mkHasNotBitProof___closed__9(void){
_start:
{
lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_75_ = lean_obj_once(&l_Lean_mkHasNotBitProof___closed__8, &l_Lean_mkHasNotBitProof___closed__8_once, _init_l_Lean_mkHasNotBitProof___closed__8);
v___x_76_ = ((lean_object*)(l_Lean_mkHasNotBitProof___closed__6));
v___x_77_ = l_Lean_mkConst(v___x_76_, v___x_75_);
return v___x_77_;
}
}
static lean_object* _init_l_Lean_mkHasNotBitProof___closed__12(void){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_81_ = lean_box(0);
v___x_82_ = ((lean_object*)(l_Lean_mkHasNotBitProof___closed__11));
v___x_83_ = l_Lean_mkConst(v___x_82_, v___x_81_);
return v___x_83_;
}
}
static lean_object* _init_l_Lean_mkHasNotBitProof___closed__15(void){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_88_ = lean_box(0);
v___x_89_ = ((lean_object*)(l_Lean_mkHasNotBitProof___closed__14));
v___x_90_ = l_Lean_mkConst(v___x_89_, v___x_88_);
return v___x_90_;
}
}
static lean_object* _init_l_Lean_mkHasNotBitProof___closed__16(void){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_91_ = lean_obj_once(&l_Lean_mkHasNotBitProof___closed__15, &l_Lean_mkHasNotBitProof___closed__15_once, _init_l_Lean_mkHasNotBitProof___closed__15);
v___x_92_ = lean_obj_once(&l_Lean_mkHasNotBitProof___closed__12, &l_Lean_mkHasNotBitProof___closed__12_once, _init_l_Lean_mkHasNotBitProof___closed__12);
v___x_93_ = lean_obj_once(&l_Lean_mkHasNotBitProof___closed__9, &l_Lean_mkHasNotBitProof___closed__9_once, _init_l_Lean_mkHasNotBitProof___closed__9);
v___x_94_ = l_Lean_mkAppB(v___x_93_, v___x_92_, v___x_91_);
return v___x_94_;
}
}
static lean_object* _init_l_Lean_mkHasNotBitProof___closed__20(void){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_98_ = ((lean_object*)(l_Lean_mkHasNotBitProof___closed__19));
v___x_99_ = lean_unsigned_to_nat(57u);
v___x_100_ = lean_unsigned_to_nat(35u);
v___x_101_ = ((lean_object*)(l_Lean_mkHasNotBitProof___closed__18));
v___x_102_ = ((lean_object*)(l_Lean_mkHasNotBitProof___closed__17));
v___x_103_ = l_mkPanicMessageWithDecl(v___x_102_, v___x_101_, v___x_100_, v___x_99_, v___x_98_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkHasNotBitProof(lean_object* v_e_104_, lean_object* v_ns_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_111_ = l_Lean_mkHasNotBit(v_e_104_, v_ns_105_);
v___x_112_ = l_Lean_Meta_matchNe_x3f(v___x_111_, v_a_106_, v_a_107_, v_a_108_, v_a_109_);
if (lean_obj_tag(v___x_112_) == 0)
{
lean_object* v_a_113_; lean_object* v___x_115_; uint8_t v_isShared_116_; uint8_t v_isSharedCheck_129_; 
v_a_113_ = lean_ctor_get(v___x_112_, 0);
v_isSharedCheck_129_ = !lean_is_exclusive(v___x_112_);
if (v_isSharedCheck_129_ == 0)
{
v___x_115_ = v___x_112_;
v_isShared_116_ = v_isSharedCheck_129_;
goto v_resetjp_114_;
}
else
{
lean_inc(v_a_113_);
lean_dec(v___x_112_);
v___x_115_ = lean_box(0);
v_isShared_116_ = v_isSharedCheck_129_;
goto v_resetjp_114_;
}
v_resetjp_114_:
{
if (lean_obj_tag(v_a_113_) == 1)
{
lean_object* v_val_117_; lean_object* v_snd_118_; lean_object* v_fst_119_; lean_object* v_snd_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_125_; 
v_val_117_ = lean_ctor_get(v_a_113_, 0);
lean_inc(v_val_117_);
lean_dec_ref_known(v_a_113_, 1);
v_snd_118_ = lean_ctor_get(v_val_117_, 1);
lean_inc(v_snd_118_);
lean_dec(v_val_117_);
v_fst_119_ = lean_ctor_get(v_snd_118_, 0);
lean_inc(v_fst_119_);
v_snd_120_ = lean_ctor_get(v_snd_118_, 1);
lean_inc(v_snd_120_);
lean_dec(v_snd_118_);
v___x_121_ = lean_obj_once(&l_Lean_mkHasNotBitProof___closed__3, &l_Lean_mkHasNotBitProof___closed__3_once, _init_l_Lean_mkHasNotBitProof___closed__3);
v___x_122_ = lean_obj_once(&l_Lean_mkHasNotBitProof___closed__16, &l_Lean_mkHasNotBitProof___closed__16_once, _init_l_Lean_mkHasNotBitProof___closed__16);
v___x_123_ = l_Lean_mkApp3(v___x_121_, v_fst_119_, v_snd_120_, v___x_122_);
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 0, v___x_123_);
v___x_125_ = v___x_115_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v___x_123_);
v___x_125_ = v_reuseFailAlloc_126_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
return v___x_125_;
}
}
else
{
lean_object* v___x_127_; lean_object* v___x_128_; 
lean_del_object(v___x_115_);
lean_dec(v_a_113_);
v___x_127_ = lean_obj_once(&l_Lean_mkHasNotBitProof___closed__20, &l_Lean_mkHasNotBitProof___closed__20_once, _init_l_Lean_mkHasNotBitProof___closed__20);
v___x_128_ = l_panic___at___00Lean_mkHasNotBitProof_spec__0(v___x_127_, v_a_106_, v_a_107_, v_a_108_, v_a_109_);
return v___x_128_;
}
}
}
else
{
lean_object* v_a_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_137_; 
v_a_130_ = lean_ctor_get(v___x_112_, 0);
v_isSharedCheck_137_ = !lean_is_exclusive(v___x_112_);
if (v_isSharedCheck_137_ == 0)
{
v___x_132_ = v___x_112_;
v_isShared_133_ = v_isSharedCheck_137_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_a_130_);
lean_dec(v___x_112_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_137_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v___x_135_; 
if (v_isShared_133_ == 0)
{
v___x_135_ = v___x_132_;
goto v_reusejp_134_;
}
else
{
lean_object* v_reuseFailAlloc_136_; 
v_reuseFailAlloc_136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_136_, 0, v_a_130_);
v___x_135_ = v_reuseFailAlloc_136_;
goto v_reusejp_134_;
}
v_reusejp_134_:
{
return v___x_135_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkHasNotBitProof___boxed(lean_object* v_e_138_, lean_object* v_ns_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l_Lean_mkHasNotBitProof(v_e_138_, v_ns_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_);
lean_dec(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
lean_dec_ref(v_ns_139_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_isHasNotBit_x3f(lean_object* v_e_146_){
_start:
{
lean_object* v___x_147_; uint8_t v___x_148_; 
v___x_147_ = l_Lean_Expr_cleanupAnnotations(v_e_146_);
v___x_148_ = l_Lean_Expr_isApp(v___x_147_);
if (v___x_148_ == 0)
{
lean_object* v___x_149_; 
lean_dec_ref(v___x_147_);
v___x_149_ = lean_box(0);
return v___x_149_;
}
else
{
lean_object* v___x_150_; uint8_t v___x_151_; 
v___x_150_ = l_Lean_Expr_appFnCleanup___redArg(v___x_147_);
v___x_151_ = l_Lean_Expr_isApp(v___x_150_);
if (v___x_151_ == 0)
{
lean_object* v___x_152_; 
lean_dec_ref(v___x_150_);
lean_dec_ref(v___x_147_);
v___x_152_ = lean_box(0);
return v___x_152_;
}
else
{
lean_object* v___x_153_; lean_object* v___x_154_; uint8_t v___x_155_; 
v___x_153_ = l_Lean_Expr_appFnCleanup___redArg(v___x_150_);
lean_dec_ref(v___x_150_);
v___x_154_ = ((lean_object*)(l_Lean_mkHasNotBit___closed__2));
v___x_155_ = l_Lean_Expr_isConstOf(v___x_153_, v___x_154_);
lean_dec_ref(v___x_153_);
if (v___x_155_ == 0)
{
lean_object* v___x_156_; 
lean_dec_ref(v___x_147_);
v___x_156_ = lean_box(0);
return v___x_156_;
}
else
{
lean_object* v_arg_157_; lean_object* v___x_158_; 
v_arg_157_ = lean_ctor_get(v___x_147_, 1);
lean_inc_ref(v_arg_157_);
lean_dec_ref(v___x_147_);
v___x_158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_158_, 0, v_arg_157_);
return v___x_158_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isHasNotBit_x3f___boxed(lean_object* v_e_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Lean_isHasNotBit_x3f(v_e_159_);
lean_dec_ref(v_e_159_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_refutableHasNotBit_x3f_spec__0(lean_object* v_msg_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_){
_start:
{
lean_object* v___f_167_; lean_object* v___x_1146__overap_168_; lean_object* v___x_169_; 
v___f_167_ = ((lean_object*)(l_panic___at___00Lean_mkHasNotBitProof_spec__0___closed__0));
v___x_1146__overap_168_ = lean_panic_fn_borrowed(v___f_167_, v_msg_161_);
lean_inc(v___y_165_);
lean_inc_ref(v___y_164_);
lean_inc(v___y_163_);
lean_inc_ref(v___y_162_);
v___x_169_ = lean_apply_5(v___x_1146__overap_168_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, lean_box(0));
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_refutableHasNotBit_x3f_spec__0___boxed(lean_object* v_msg_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_){
_start:
{
lean_object* v_res_176_; 
v_res_176_ = l_panic___at___00Lean_refutableHasNotBit_x3f_spec__0(v_msg_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_);
lean_dec(v___y_174_);
lean_dec_ref(v___y_173_);
lean_dec(v___y_172_);
lean_dec_ref(v___y_171_);
return v_res_176_;
}
}
static lean_object* _init_l_Lean_refutableHasNotBit_x3f___closed__2(void){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_181_ = lean_box(0);
v___x_182_ = ((lean_object*)(l_Lean_refutableHasNotBit_x3f___closed__1));
v___x_183_ = l_Lean_mkConst(v___x_182_, v___x_181_);
return v___x_183_;
}
}
static lean_object* _init_l_Lean_refutableHasNotBit_x3f___closed__4(void){
_start:
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_185_ = ((lean_object*)(l_Lean_mkHasNotBitProof___closed__19));
v___x_186_ = lean_unsigned_to_nat(86u);
v___x_187_ = lean_unsigned_to_nat(55u);
v___x_188_ = ((lean_object*)(l_Lean_refutableHasNotBit_x3f___closed__3));
v___x_189_ = ((lean_object*)(l_Lean_mkHasNotBitProof___closed__17));
v___x_190_ = l_mkPanicMessageWithDecl(v___x_189_, v___x_188_, v___x_187_, v___x_186_, v___x_185_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l_Lean_refutableHasNotBit_x3f(lean_object* v_e_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_191_, v_a_193_);
if (lean_obj_tag(v___x_200_) == 0)
{
lean_object* v_a_201_; lean_object* v___x_202_; uint8_t v___x_203_; 
v_a_201_ = lean_ctor_get(v___x_200_, 0);
lean_inc(v_a_201_);
lean_dec_ref_known(v___x_200_, 1);
v___x_202_ = l_Lean_Expr_cleanupAnnotations(v_a_201_);
lean_dec(v_a_201_);
v___x_203_ = l_Lean_Expr_isApp(v___x_202_);
if (v___x_203_ == 0)
{
lean_dec_ref(v___x_202_);
goto v___jp_197_;
}
else
{
lean_object* v___x_204_; uint8_t v___x_205_; 
v___x_204_ = l_Lean_Expr_appFnCleanup___redArg(v___x_202_);
v___x_205_ = l_Lean_Expr_isApp(v___x_204_);
if (v___x_205_ == 0)
{
lean_dec_ref(v___x_204_);
lean_dec_ref(v___x_202_);
goto v___jp_197_;
}
else
{
lean_object* v___x_206_; lean_object* v___x_207_; uint8_t v___x_208_; 
v___x_206_ = l_Lean_Expr_appFnCleanup___redArg(v___x_204_);
v___x_207_ = ((lean_object*)(l_Lean_mkHasNotBit___closed__2));
v___x_208_ = l_Lean_Expr_isConstOf(v___x_206_, v___x_207_);
lean_dec_ref(v___x_206_);
if (v___x_208_ == 0)
{
lean_dec_ref(v___x_204_);
lean_dec_ref(v___x_202_);
goto v___jp_197_;
}
else
{
lean_object* v_arg_209_; lean_object* v_arg_210_; lean_object* v___x_211_; 
v_arg_209_ = lean_ctor_get(v___x_202_, 1);
lean_inc_ref(v_arg_209_);
lean_dec_ref(v___x_202_);
v_arg_210_ = lean_ctor_get(v___x_204_, 1);
lean_inc_ref(v_arg_210_);
lean_dec_ref(v___x_204_);
lean_inc(v_a_195_);
lean_inc_ref(v_a_194_);
lean_inc(v_a_193_);
lean_inc_ref(v_a_192_);
v___x_211_ = lean_whnf(v_arg_209_, v_a_192_, v_a_193_, v_a_194_, v_a_195_);
if (lean_obj_tag(v___x_211_) == 0)
{
lean_object* v_a_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_271_; 
v_a_212_ = lean_ctor_get(v___x_211_, 0);
v_isSharedCheck_271_ = !lean_is_exclusive(v___x_211_);
if (v_isSharedCheck_271_ == 0)
{
v___x_214_ = v___x_211_;
v_isShared_215_ = v_isSharedCheck_271_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_a_212_);
lean_dec(v___x_211_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_271_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
uint8_t v___x_216_; 
v___x_216_ = l_Lean_Expr_hasFVar(v_a_212_);
if (v___x_216_ == 0)
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
lean_del_object(v___x_214_);
v___x_217_ = lean_obj_once(&l_Lean_mkHasNotBit___closed__3, &l_Lean_mkHasNotBit___closed__3_once, _init_l_Lean_mkHasNotBit___closed__3);
v___x_218_ = l_Lean_mkAppB(v___x_217_, v_arg_210_, v_a_212_);
v___x_219_ = l_Lean_Meta_matchNe_x3f(v___x_218_, v_a_192_, v_a_193_, v_a_194_, v_a_195_);
if (lean_obj_tag(v___x_219_) == 0)
{
lean_object* v_a_220_; 
v_a_220_ = lean_ctor_get(v___x_219_, 0);
lean_inc(v_a_220_);
lean_dec_ref_known(v___x_219_, 1);
if (lean_obj_tag(v_a_220_) == 1)
{
lean_object* v_val_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_256_; 
v_val_221_ = lean_ctor_get(v_a_220_, 0);
v_isSharedCheck_256_ = !lean_is_exclusive(v_a_220_);
if (v_isSharedCheck_256_ == 0)
{
v___x_223_ = v_a_220_;
v_isShared_224_ = v_isSharedCheck_256_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_val_221_);
lean_dec(v_a_220_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_256_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v_snd_225_; lean_object* v_fst_226_; lean_object* v_snd_227_; lean_object* v___x_228_; 
v_snd_225_ = lean_ctor_get(v_val_221_, 1);
lean_inc(v_snd_225_);
lean_dec(v_val_221_);
v_fst_226_ = lean_ctor_get(v_snd_225_, 0);
lean_inc_n(v_fst_226_, 2);
v_snd_227_ = lean_ctor_get(v_snd_225_, 1);
lean_inc_n(v_snd_227_, 2);
lean_dec(v_snd_225_);
v___x_228_ = l_Lean_Meta_isExprDefEq(v_fst_226_, v_snd_227_, v_a_192_, v_a_193_, v_a_194_, v_a_195_);
if (lean_obj_tag(v___x_228_) == 0)
{
lean_object* v_a_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_247_; 
v_a_229_ = lean_ctor_get(v___x_228_, 0);
v_isSharedCheck_247_ = !lean_is_exclusive(v___x_228_);
if (v_isSharedCheck_247_ == 0)
{
v___x_231_ = v___x_228_;
v_isShared_232_ = v_isSharedCheck_247_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_a_229_);
lean_dec(v___x_228_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_247_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
uint8_t v___x_233_; 
v___x_233_ = lean_unbox(v_a_229_);
lean_dec(v_a_229_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; lean_object* v___x_236_; 
lean_dec(v_snd_227_);
lean_dec(v_fst_226_);
lean_del_object(v___x_223_);
v___x_234_ = lean_box(0);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 0, v___x_234_);
v___x_236_ = v___x_231_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v___x_234_);
v___x_236_ = v_reuseFailAlloc_237_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
return v___x_236_;
}
}
else
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_242_; 
v___x_238_ = lean_obj_once(&l_Lean_refutableHasNotBit_x3f___closed__2, &l_Lean_refutableHasNotBit_x3f___closed__2_once, _init_l_Lean_refutableHasNotBit_x3f___closed__2);
v___x_239_ = l_Lean_reflBoolTrue;
v___x_240_ = l_Lean_mkApp3(v___x_238_, v_fst_226_, v_snd_227_, v___x_239_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 0, v___x_240_);
v___x_242_ = v___x_223_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_240_);
v___x_242_ = v_reuseFailAlloc_246_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
lean_object* v___x_244_; 
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 0, v___x_242_);
v___x_244_ = v___x_231_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_242_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
return v___x_244_;
}
}
}
}
}
else
{
lean_object* v_a_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_255_; 
lean_dec(v_snd_227_);
lean_dec(v_fst_226_);
lean_del_object(v___x_223_);
v_a_248_ = lean_ctor_get(v___x_228_, 0);
v_isSharedCheck_255_ = !lean_is_exclusive(v___x_228_);
if (v_isSharedCheck_255_ == 0)
{
v___x_250_ = v___x_228_;
v_isShared_251_ = v_isSharedCheck_255_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_a_248_);
lean_dec(v___x_228_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_255_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v___x_253_; 
if (v_isShared_251_ == 0)
{
v___x_253_ = v___x_250_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v_a_248_);
v___x_253_ = v_reuseFailAlloc_254_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
return v___x_253_;
}
}
}
}
}
else
{
lean_object* v___x_257_; lean_object* v___x_258_; 
lean_dec(v_a_220_);
v___x_257_ = lean_obj_once(&l_Lean_refutableHasNotBit_x3f___closed__4, &l_Lean_refutableHasNotBit_x3f___closed__4_once, _init_l_Lean_refutableHasNotBit_x3f___closed__4);
v___x_258_ = l_panic___at___00Lean_refutableHasNotBit_x3f_spec__0(v___x_257_, v_a_192_, v_a_193_, v_a_194_, v_a_195_);
return v___x_258_;
}
}
else
{
lean_object* v_a_259_; lean_object* v___x_261_; uint8_t v_isShared_262_; uint8_t v_isSharedCheck_266_; 
v_a_259_ = lean_ctor_get(v___x_219_, 0);
v_isSharedCheck_266_ = !lean_is_exclusive(v___x_219_);
if (v_isSharedCheck_266_ == 0)
{
v___x_261_ = v___x_219_;
v_isShared_262_ = v_isSharedCheck_266_;
goto v_resetjp_260_;
}
else
{
lean_inc(v_a_259_);
lean_dec(v___x_219_);
v___x_261_ = lean_box(0);
v_isShared_262_ = v_isSharedCheck_266_;
goto v_resetjp_260_;
}
v_resetjp_260_:
{
lean_object* v___x_264_; 
if (v_isShared_262_ == 0)
{
v___x_264_ = v___x_261_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_a_259_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
return v___x_264_;
}
}
}
}
else
{
lean_object* v___x_267_; lean_object* v___x_269_; 
lean_dec(v_a_212_);
lean_dec_ref(v_arg_210_);
v___x_267_ = lean_box(0);
if (v_isShared_215_ == 0)
{
lean_ctor_set(v___x_214_, 0, v___x_267_);
v___x_269_ = v___x_214_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v___x_267_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
}
}
else
{
lean_object* v_a_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_279_; 
lean_dec_ref(v_arg_210_);
v_a_272_ = lean_ctor_get(v___x_211_, 0);
v_isSharedCheck_279_ = !lean_is_exclusive(v___x_211_);
if (v_isSharedCheck_279_ == 0)
{
v___x_274_ = v___x_211_;
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_a_272_);
lean_dec(v___x_211_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_277_; 
if (v_isShared_275_ == 0)
{
v___x_277_ = v___x_274_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v_a_272_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_287_; 
v_a_280_ = lean_ctor_get(v___x_200_, 0);
v_isSharedCheck_287_ = !lean_is_exclusive(v___x_200_);
if (v_isSharedCheck_287_ == 0)
{
v___x_282_ = v___x_200_;
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_a_280_);
lean_dec(v___x_200_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_285_; 
if (v_isShared_283_ == 0)
{
v___x_285_ = v___x_282_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_a_280_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
return v___x_285_;
}
}
}
v___jp_197_:
{
lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_198_ = lean_box(0);
v___x_199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_199_, 0, v___x_198_);
return v___x_199_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_refutableHasNotBit_x3f___boxed(lean_object* v_e_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l_Lean_refutableHasNotBit_x3f(v_e_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_);
lean_dec(v_a_292_);
lean_dec_ref(v_a_291_);
lean_dec(v_a_290_);
lean_dec_ref(v_a_289_);
return v_res_294_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_MatchUtil(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_HasNotBit(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_MatchUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_HasNotBit(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_MatchUtil(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_HasNotBit(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_MatchUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_HasNotBit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_HasNotBit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_HasNotBit(builtin);
}
#ifdef __cplusplus
}
#endif
