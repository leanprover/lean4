// Lean compiler output
// Module: Lean.Compiler.LCNF.Simp.SimpValue
// Imports: public import Lean.Compiler.LCNF.Simp.SimpM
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
lean_object* l_Lean_Compiler_LCNF_Simp_findCtor_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Arg_toLetValue___redArg(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Compiler_getImplementedBy_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Compiler_LCNF_LetValue_toExpr(uint8_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscrCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "add"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decLt"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 116, 195, 81, 41, 93, 3, 179)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ble"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(18, 188, 15, 95, 29, 42, 30, 33)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decLe"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(222, 181, 165, 207, 140, 26, 31, 233)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg(lean_object* v_e_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_){
_start:
{
if (lean_obj_tag(v_e_1_) == 2)
{
lean_object* v_idx_6_; lean_object* v_struct_7_; lean_object* v___x_8_; 
v_idx_6_ = lean_ctor_get(v_e_1_, 1);
v_struct_7_ = lean_ctor_get(v_e_1_, 2);
v___x_8_ = l_Lean_Compiler_LCNF_Simp_findCtor_x3f___redArg(v_struct_7_, v_a_2_, v_a_3_, v_a_4_);
if (lean_obj_tag(v___x_8_) == 0)
{
lean_object* v_a_9_; lean_object* v___x_11_; uint8_t v_isShared_12_; uint8_t v_isSharedCheck_39_; 
v_a_9_ = lean_ctor_get(v___x_8_, 0);
v_isSharedCheck_39_ = !lean_is_exclusive(v___x_8_);
if (v_isSharedCheck_39_ == 0)
{
v___x_11_ = v___x_8_;
v_isShared_12_ = v_isSharedCheck_39_;
goto v_resetjp_10_;
}
else
{
lean_inc(v_a_9_);
lean_dec(v___x_8_);
v___x_11_ = lean_box(0);
v_isShared_12_ = v_isSharedCheck_39_;
goto v_resetjp_10_;
}
v_resetjp_10_:
{
if (lean_obj_tag(v_a_9_) == 1)
{
lean_object* v_val_13_; lean_object* v___x_15_; uint8_t v_isShared_16_; uint8_t v_isSharedCheck_34_; 
v_val_13_ = lean_ctor_get(v_a_9_, 0);
v_isSharedCheck_34_ = !lean_is_exclusive(v_a_9_);
if (v_isSharedCheck_34_ == 0)
{
v___x_15_ = v_a_9_;
v_isShared_16_ = v_isSharedCheck_34_;
goto v_resetjp_14_;
}
else
{
lean_inc(v_val_13_);
lean_dec(v_a_9_);
v___x_15_ = lean_box(0);
v_isShared_16_ = v_isSharedCheck_34_;
goto v_resetjp_14_;
}
v_resetjp_14_:
{
if (lean_obj_tag(v_val_13_) == 0)
{
lean_object* v_val_17_; lean_object* v_args_18_; lean_object* v_numParams_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_25_; 
v_val_17_ = lean_ctor_get(v_val_13_, 0);
lean_inc_ref(v_val_17_);
v_args_18_ = lean_ctor_get(v_val_13_, 1);
lean_inc_ref(v_args_18_);
lean_dec_ref_known(v_val_13_, 2);
v_numParams_19_ = lean_ctor_get(v_val_17_, 3);
lean_inc(v_numParams_19_);
lean_dec_ref(v_val_17_);
v___x_20_ = lean_box(0);
v___x_21_ = lean_nat_add(v_numParams_19_, v_idx_6_);
lean_dec(v_numParams_19_);
v___x_22_ = lean_array_get(v___x_20_, v_args_18_, v___x_21_);
lean_dec(v___x_21_);
lean_dec_ref(v_args_18_);
v___x_23_ = l_Lean_Compiler_LCNF_Arg_toLetValue___redArg(v___x_22_);
lean_dec(v___x_22_);
if (v_isShared_16_ == 0)
{
lean_ctor_set(v___x_15_, 0, v___x_23_);
v___x_25_ = v___x_15_;
goto v_reusejp_24_;
}
else
{
lean_object* v_reuseFailAlloc_29_; 
v_reuseFailAlloc_29_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_29_, 0, v___x_23_);
v___x_25_ = v_reuseFailAlloc_29_;
goto v_reusejp_24_;
}
v_reusejp_24_:
{
lean_object* v___x_27_; 
if (v_isShared_12_ == 0)
{
lean_ctor_set(v___x_11_, 0, v___x_25_);
v___x_27_ = v___x_11_;
goto v_reusejp_26_;
}
else
{
lean_object* v_reuseFailAlloc_28_; 
v_reuseFailAlloc_28_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_28_, 0, v___x_25_);
v___x_27_ = v_reuseFailAlloc_28_;
goto v_reusejp_26_;
}
v_reusejp_26_:
{
return v___x_27_;
}
}
}
else
{
lean_object* v___x_30_; lean_object* v___x_32_; 
lean_dec_ref_known(v_val_13_, 1);
lean_del_object(v___x_15_);
v___x_30_ = lean_box(0);
if (v_isShared_12_ == 0)
{
lean_ctor_set(v___x_11_, 0, v___x_30_);
v___x_32_ = v___x_11_;
goto v_reusejp_31_;
}
else
{
lean_object* v_reuseFailAlloc_33_; 
v_reuseFailAlloc_33_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_33_, 0, v___x_30_);
v___x_32_ = v_reuseFailAlloc_33_;
goto v_reusejp_31_;
}
v_reusejp_31_:
{
return v___x_32_;
}
}
}
}
else
{
lean_object* v___x_35_; lean_object* v___x_37_; 
lean_dec(v_a_9_);
v___x_35_ = lean_box(0);
if (v_isShared_12_ == 0)
{
lean_ctor_set(v___x_11_, 0, v___x_35_);
v___x_37_ = v___x_11_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_38_; 
v_reuseFailAlloc_38_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_38_, 0, v___x_35_);
v___x_37_ = v_reuseFailAlloc_38_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
return v___x_37_;
}
}
}
}
else
{
lean_object* v_a_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_47_; 
v_a_40_ = lean_ctor_get(v___x_8_, 0);
v_isSharedCheck_47_ = !lean_is_exclusive(v___x_8_);
if (v_isSharedCheck_47_ == 0)
{
v___x_42_ = v___x_8_;
v_isShared_43_ = v_isSharedCheck_47_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_a_40_);
lean_dec(v___x_8_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_47_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v___x_45_; 
if (v_isShared_43_ == 0)
{
v___x_45_ = v___x_42_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v_a_40_);
v___x_45_ = v_reuseFailAlloc_46_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
return v___x_45_;
}
}
}
}
else
{
lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_48_ = lean_box(0);
v___x_49_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_49_, 0, v___x_48_);
return v___x_49_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg___boxed(lean_object* v_e_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg(v_e_50_, v_a_51_, v_a_52_, v_a_53_);
lean_dec(v_a_53_);
lean_dec(v_a_52_);
lean_dec_ref(v_a_51_);
lean_dec(v_e_50_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f(lean_object* v_e_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg(v_e_56_, v_a_59_, v_a_61_, v_a_63_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f___boxed(lean_object* v_e_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
lean_object* v_res_75_; 
v_res_75_ = l_Lean_Compiler_LCNF_Simp_simpProj_x3f(v_e_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_);
lean_dec(v_a_73_);
lean_dec_ref(v_a_72_);
lean_dec(v_a_71_);
lean_dec_ref(v_a_70_);
lean_dec_ref(v_a_69_);
lean_dec(v_a_68_);
lean_dec_ref(v_a_67_);
lean_dec(v_e_66_);
return v_res_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg(lean_object* v_e_78_, lean_object* v_a_79_){
_start:
{
if (lean_obj_tag(v_e_78_) == 4)
{
lean_object* v_fvarId_81_; lean_object* v_args_82_; uint8_t v___x_83_; lean_object* v___x_84_; 
v_fvarId_81_ = lean_ctor_get(v_e_78_, 0);
v_args_82_ = lean_ctor_get(v_e_78_, 1);
v___x_83_ = 0;
v___x_84_ = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v___x_83_, v_fvarId_81_, v_a_79_);
if (lean_obj_tag(v___x_84_) == 0)
{
lean_object* v_a_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_154_; 
v_a_85_ = lean_ctor_get(v___x_84_, 0);
v_isSharedCheck_154_ = !lean_is_exclusive(v___x_84_);
if (v_isSharedCheck_154_ == 0)
{
v___x_87_ = v___x_84_;
v_isShared_88_ = v_isSharedCheck_154_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_a_85_);
lean_dec(v___x_84_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_154_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
if (lean_obj_tag(v_a_85_) == 1)
{
lean_object* v_val_89_; lean_object* v___x_91_; uint8_t v_isShared_92_; uint8_t v_isSharedCheck_149_; 
v_val_89_ = lean_ctor_get(v_a_85_, 0);
v_isSharedCheck_149_ = !lean_is_exclusive(v_a_85_);
if (v_isSharedCheck_149_ == 0)
{
v___x_91_ = v_a_85_;
v_isShared_92_ = v_isSharedCheck_149_;
goto v_resetjp_90_;
}
else
{
lean_inc(v_val_89_);
lean_dec(v_a_85_);
v___x_91_ = lean_box(0);
v_isShared_92_ = v_isSharedCheck_149_;
goto v_resetjp_90_;
}
v_resetjp_90_:
{
lean_object* v_value_93_; 
v_value_93_ = lean_ctor_get(v_val_89_, 3);
lean_inc(v_value_93_);
lean_dec(v_val_89_);
switch(lean_obj_tag(v_value_93_))
{
case 1:
{
lean_object* v___x_94_; lean_object* v___x_96_; 
lean_del_object(v___x_91_);
v___x_94_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___closed__0));
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_94_);
v___x_96_ = v___x_87_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_97_; 
v_reuseFailAlloc_97_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_97_, 0, v___x_94_);
v___x_96_ = v_reuseFailAlloc_97_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
return v___x_96_;
}
}
case 3:
{
lean_object* v_declName_98_; lean_object* v_us_99_; lean_object* v_args_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_121_; 
v_declName_98_ = lean_ctor_get(v_value_93_, 0);
v_us_99_ = lean_ctor_get(v_value_93_, 1);
v_args_100_ = lean_ctor_get(v_value_93_, 2);
v_isSharedCheck_121_ = !lean_is_exclusive(v_value_93_);
if (v_isSharedCheck_121_ == 0)
{
v___x_102_ = v_value_93_;
v_isShared_103_ = v_isSharedCheck_121_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_args_100_);
lean_inc(v_us_99_);
lean_inc(v_declName_98_);
lean_dec(v_value_93_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_121_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v___x_104_; lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_104_ = lean_array_get_size(v_args_82_);
v___x_105_ = lean_unsigned_to_nat(0u);
v___x_106_ = lean_nat_dec_eq(v___x_104_, v___x_105_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; lean_object* v___x_109_; 
v___x_107_ = l_Array_append___redArg(v_args_100_, v_args_82_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 2, v___x_107_);
v___x_109_ = v___x_102_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v_declName_98_);
lean_ctor_set(v_reuseFailAlloc_116_, 1, v_us_99_);
lean_ctor_set(v_reuseFailAlloc_116_, 2, v___x_107_);
v___x_109_ = v_reuseFailAlloc_116_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
lean_object* v___x_111_; 
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 0, v___x_109_);
v___x_111_ = v___x_91_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_115_; 
v_reuseFailAlloc_115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_115_, 0, v___x_109_);
v___x_111_ = v_reuseFailAlloc_115_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
lean_object* v___x_113_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_111_);
v___x_113_ = v___x_87_;
goto v_reusejp_112_;
}
else
{
lean_object* v_reuseFailAlloc_114_; 
v_reuseFailAlloc_114_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_114_, 0, v___x_111_);
v___x_113_ = v_reuseFailAlloc_114_;
goto v_reusejp_112_;
}
v_reusejp_112_:
{
return v___x_113_;
}
}
}
}
else
{
lean_object* v___x_117_; lean_object* v___x_119_; 
lean_del_object(v___x_102_);
lean_dec_ref(v_args_100_);
lean_dec(v_us_99_);
lean_dec(v_declName_98_);
lean_del_object(v___x_91_);
v___x_117_ = lean_box(0);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_117_);
v___x_119_ = v___x_87_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v___x_117_);
v___x_119_ = v_reuseFailAlloc_120_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
return v___x_119_;
}
}
}
}
case 4:
{
lean_object* v_fvarId_122_; lean_object* v_args_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_144_; 
v_fvarId_122_ = lean_ctor_get(v_value_93_, 0);
v_args_123_ = lean_ctor_get(v_value_93_, 1);
v_isSharedCheck_144_ = !lean_is_exclusive(v_value_93_);
if (v_isSharedCheck_144_ == 0)
{
v___x_125_ = v_value_93_;
v_isShared_126_ = v_isSharedCheck_144_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_args_123_);
lean_inc(v_fvarId_122_);
lean_dec(v_value_93_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_144_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_127_ = lean_array_get_size(v_args_82_);
v___x_128_ = lean_unsigned_to_nat(0u);
v___x_129_ = lean_nat_dec_eq(v___x_127_, v___x_128_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; lean_object* v___x_132_; 
v___x_130_ = l_Array_append___redArg(v_args_123_, v_args_82_);
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 1, v___x_130_);
v___x_132_ = v___x_125_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_fvarId_122_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v___x_130_);
v___x_132_ = v_reuseFailAlloc_139_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
lean_object* v___x_134_; 
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 0, v___x_132_);
v___x_134_ = v___x_91_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v___x_132_);
v___x_134_ = v_reuseFailAlloc_138_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
lean_object* v___x_136_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_134_);
v___x_136_ = v___x_87_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_137_; 
v_reuseFailAlloc_137_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_137_, 0, v___x_134_);
v___x_136_ = v_reuseFailAlloc_137_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
return v___x_136_;
}
}
}
}
else
{
lean_object* v___x_140_; lean_object* v___x_142_; 
lean_del_object(v___x_125_);
lean_dec_ref(v_args_123_);
lean_dec(v_fvarId_122_);
lean_del_object(v___x_91_);
v___x_140_ = lean_box(0);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_140_);
v___x_142_ = v___x_87_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_143_; 
v_reuseFailAlloc_143_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_143_, 0, v___x_140_);
v___x_142_ = v_reuseFailAlloc_143_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
return v___x_142_;
}
}
}
}
default: 
{
lean_object* v___x_145_; lean_object* v___x_147_; 
lean_dec(v_value_93_);
lean_del_object(v___x_91_);
v___x_145_ = lean_box(0);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_145_);
v___x_147_ = v___x_87_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v___x_145_);
v___x_147_ = v_reuseFailAlloc_148_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
return v___x_147_;
}
}
}
}
}
else
{
lean_object* v___x_150_; lean_object* v___x_152_; 
lean_dec(v_a_85_);
v___x_150_ = lean_box(0);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_150_);
v___x_152_ = v___x_87_;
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
lean_object* v_a_155_; lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_162_; 
v_a_155_ = lean_ctor_get(v___x_84_, 0);
v_isSharedCheck_162_ = !lean_is_exclusive(v___x_84_);
if (v_isSharedCheck_162_ == 0)
{
v___x_157_ = v___x_84_;
v_isShared_158_ = v_isSharedCheck_162_;
goto v_resetjp_156_;
}
else
{
lean_inc(v_a_155_);
lean_dec(v___x_84_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_162_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
lean_object* v___x_160_; 
if (v_isShared_158_ == 0)
{
v___x_160_ = v___x_157_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v_a_155_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
}
}
else
{
lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_163_ = lean_box(0);
v___x_164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_164_, 0, v___x_163_);
return v___x_164_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___boxed(lean_object* v_e_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg(v_e_165_, v_a_166_);
lean_dec(v_a_166_);
lean_dec(v_e_165_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f(lean_object* v_e_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_){
_start:
{
lean_object* v___x_178_; 
v___x_178_ = l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg(v_e_169_, v_a_174_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___boxed(lean_object* v_e_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_){
_start:
{
lean_object* v_res_188_; 
v_res_188_ = l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f(v_e_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_, v_a_186_);
lean_dec(v_a_186_);
lean_dec_ref(v_a_185_);
lean_dec(v_a_184_);
lean_dec_ref(v_a_183_);
lean_dec_ref(v_a_182_);
lean_dec(v_a_181_);
lean_dec_ref(v_a_180_);
lean_dec(v_e_179_);
return v_res_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg(lean_object* v_e_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_){
_start:
{
if (lean_obj_tag(v_e_191_) == 3)
{
lean_object* v_declName_201_; lean_object* v___x_202_; lean_object* v_env_203_; uint8_t v___x_204_; lean_object* v___x_205_; 
v_declName_201_ = lean_ctor_get(v_e_191_, 0);
v___x_202_ = lean_st_ref_get(v_a_196_);
v_env_203_ = lean_ctor_get(v___x_202_, 0);
lean_inc_ref(v_env_203_);
lean_dec(v___x_202_);
v___x_204_ = 0;
v___x_205_ = l_Lean_Environment_find_x3f(v_env_203_, v_declName_201_, v___x_204_);
lean_dec_ref(v_env_203_);
if (lean_obj_tag(v___x_205_) == 1)
{
lean_object* v_val_206_; 
v_val_206_ = lean_ctor_get(v___x_205_, 0);
lean_inc(v_val_206_);
lean_dec_ref_known(v___x_205_, 1);
if (lean_obj_tag(v_val_206_) == 6)
{
uint8_t v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
lean_dec_ref_known(v_val_206_, 1);
v___x_207_ = 0;
v___x_208_ = l_Lean_Compiler_LCNF_LetValue_toExpr(v___x_207_, v_e_191_);
v___x_209_ = l_Lean_Compiler_LCNF_Simp_simpCtorDiscrCore_x3f(v___x_208_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_);
if (lean_obj_tag(v___x_209_) == 0)
{
lean_object* v_a_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_231_; 
v_a_210_ = lean_ctor_get(v___x_209_, 0);
v_isSharedCheck_231_ = !lean_is_exclusive(v___x_209_);
if (v_isSharedCheck_231_ == 0)
{
v___x_212_ = v___x_209_;
v_isShared_213_ = v_isSharedCheck_231_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_a_210_);
lean_dec(v___x_209_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_231_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
if (lean_obj_tag(v_a_210_) == 1)
{
lean_object* v_val_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_226_; 
v_val_214_ = lean_ctor_get(v_a_210_, 0);
v_isSharedCheck_226_ = !lean_is_exclusive(v_a_210_);
if (v_isSharedCheck_226_ == 0)
{
v___x_216_ = v_a_210_;
v_isShared_217_ = v_isSharedCheck_226_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_val_214_);
lean_dec(v_a_210_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_226_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_221_; 
v___x_218_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___closed__0));
v___x_219_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_219_, 0, v_val_214_);
lean_ctor_set(v___x_219_, 1, v___x_218_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 0, v___x_219_);
v___x_221_ = v___x_216_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v___x_219_);
v___x_221_ = v_reuseFailAlloc_225_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
lean_object* v___x_223_; 
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 0, v___x_221_);
v___x_223_ = v___x_212_;
goto v_reusejp_222_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___x_221_);
v___x_223_ = v_reuseFailAlloc_224_;
goto v_reusejp_222_;
}
v_reusejp_222_:
{
return v___x_223_;
}
}
}
}
else
{
lean_object* v___x_227_; lean_object* v___x_229_; 
lean_dec(v_a_210_);
v___x_227_ = lean_box(0);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 0, v___x_227_);
v___x_229_ = v___x_212_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v___x_227_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
return v___x_229_;
}
}
}
}
else
{
lean_object* v_a_232_; lean_object* v___x_234_; uint8_t v_isShared_235_; uint8_t v_isSharedCheck_239_; 
v_a_232_ = lean_ctor_get(v___x_209_, 0);
v_isSharedCheck_239_ = !lean_is_exclusive(v___x_209_);
if (v_isSharedCheck_239_ == 0)
{
v___x_234_ = v___x_209_;
v_isShared_235_ = v_isSharedCheck_239_;
goto v_resetjp_233_;
}
else
{
lean_inc(v_a_232_);
lean_dec(v___x_209_);
v___x_234_ = lean_box(0);
v_isShared_235_ = v_isSharedCheck_239_;
goto v_resetjp_233_;
}
v_resetjp_233_:
{
lean_object* v___x_237_; 
if (v_isShared_235_ == 0)
{
v___x_237_ = v___x_234_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v_a_232_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
return v___x_237_;
}
}
}
}
else
{
lean_dec(v_val_206_);
lean_dec_ref_known(v_e_191_, 3);
goto v___jp_198_;
}
}
else
{
lean_dec(v___x_205_);
lean_dec_ref_known(v_e_191_, 3);
goto v___jp_198_;
}
}
else
{
lean_object* v___x_240_; lean_object* v___x_241_; 
lean_dec(v_e_191_);
v___x_240_ = lean_box(0);
v___x_241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_241_, 0, v___x_240_);
return v___x_241_;
}
v___jp_198_:
{
lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_199_ = lean_box(0);
v___x_200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
return v___x_200_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___boxed(lean_object* v_e_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_){
_start:
{
lean_object* v_res_249_; 
v_res_249_ = l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg(v_e_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_);
lean_dec(v_a_247_);
lean_dec_ref(v_a_246_);
lean_dec(v_a_245_);
lean_dec_ref(v_a_244_);
lean_dec_ref(v_a_243_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f(lean_object* v_e_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_){
_start:
{
lean_object* v___x_259_; 
v___x_259_ = l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg(v_e_250_, v_a_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___boxed(lean_object* v_e_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f(v_e_260_, v_a_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_, v_a_266_, v_a_267_);
lean_dec(v_a_267_);
lean_dec_ref(v_a_266_);
lean_dec(v_a_265_);
lean_dec_ref(v_a_264_);
lean_dec_ref(v_a_263_);
lean_dec(v_a_262_);
lean_dec_ref(v_a_261_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg(lean_object* v_e_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_){
_start:
{
if (lean_obj_tag(v_e_284_) == 3)
{
lean_object* v_declName_298_; lean_object* v_args_299_; lean_object* v___x_300_; lean_object* v___x_390_; uint8_t v___x_391_; 
v_declName_298_ = lean_ctor_get(v_e_284_, 0);
v_args_299_ = lean_ctor_get(v_e_284_, 2);
v___x_300_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0));
v___x_390_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5));
v___x_391_ = lean_name_eq(v_declName_298_, v___x_390_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; uint8_t v___x_393_; 
v___x_392_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7));
v___x_393_ = lean_name_eq(v_declName_298_, v___x_392_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_394_ = lean_box(0);
v___x_395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_395_, 0, v___x_394_);
return v___x_395_;
}
else
{
goto v___jp_301_;
}
}
else
{
goto v___jp_301_;
}
v___jp_301_:
{
uint8_t v___x_302_; lean_object* v___x_303_; 
v___x_302_ = 1;
v___x_303_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_285_);
if (lean_obj_tag(v___x_303_) == 0)
{
lean_object* v_a_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_381_; 
v_a_304_ = lean_ctor_get(v___x_303_, 0);
v_isSharedCheck_381_ = !lean_is_exclusive(v___x_303_);
if (v_isSharedCheck_381_ == 0)
{
v___x_306_ = v___x_303_;
v_isShared_307_ = v_isSharedCheck_381_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_a_304_);
lean_dec(v___x_303_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_381_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_308_; lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_308_ = lean_obj_tag_nat(v_a_304_);
lean_dec(v_a_304_);
v___x_309_ = lean_unsigned_to_nat(1u);
v___x_310_ = lean_nat_dec_eq(v___x_308_, v___x_309_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; lean_object* v___x_313_; 
v___x_311_ = lean_box(0);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 0, v___x_311_);
v___x_313_ = v___x_306_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v___x_311_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
return v___x_313_;
}
}
else
{
lean_object* v___x_315_; lean_object* v___x_316_; uint8_t v___x_317_; 
lean_del_object(v___x_306_);
v___x_315_ = lean_array_get_size(v_args_299_);
v___x_316_ = lean_unsigned_to_nat(2u);
v___x_317_ = lean_nat_dec_eq(v___x_315_, v___x_316_);
if (v___x_317_ == 0)
{
goto v___jp_295_;
}
else
{
lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_318_ = lean_unsigned_to_nat(0u);
v___x_319_ = lean_array_fget_borrowed(v_args_299_, v___x_318_);
if (lean_obj_tag(v___x_319_) == 1)
{
lean_object* v_fvarId_320_; lean_object* v___x_321_; uint8_t v___x_322_; lean_object* v___x_323_; 
v_fvarId_320_ = lean_ctor_get(v___x_319_, 0);
v___x_321_ = lean_array_fget_borrowed(v_args_299_, v___x_309_);
v___x_322_ = 0;
v___x_323_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_322_, v_fvarId_320_, v_a_286_);
if (lean_obj_tag(v___x_323_) == 0)
{
lean_object* v_a_324_; 
v_a_324_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_a_324_);
lean_dec_ref_known(v___x_323_, 1);
if (lean_obj_tag(v_a_324_) == 1)
{
lean_object* v_val_325_; 
v_val_325_ = lean_ctor_get(v_a_324_, 0);
lean_inc(v_val_325_);
lean_dec_ref_known(v_a_324_, 1);
if (lean_obj_tag(v_val_325_) == 3)
{
lean_object* v_declName_326_; 
v_declName_326_ = lean_ctor_get(v_val_325_, 0);
lean_inc(v_declName_326_);
if (lean_obj_tag(v_declName_326_) == 1)
{
lean_object* v_pre_327_; 
v_pre_327_ = lean_ctor_get(v_declName_326_, 0);
lean_inc(v_pre_327_);
if (lean_obj_tag(v_pre_327_) == 1)
{
lean_object* v_pre_328_; 
v_pre_328_ = lean_ctor_get(v_pre_327_, 0);
if (lean_obj_tag(v_pre_328_) == 0)
{
lean_object* v_args_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_378_; 
v_args_329_ = lean_ctor_get(v_val_325_, 2);
v_isSharedCheck_378_ = !lean_is_exclusive(v_val_325_);
if (v_isSharedCheck_378_ == 0)
{
lean_object* v_unused_379_; lean_object* v_unused_380_; 
v_unused_379_ = lean_ctor_get(v_val_325_, 1);
lean_dec(v_unused_379_);
v_unused_380_ = lean_ctor_get(v_val_325_, 0);
lean_dec(v_unused_380_);
v___x_331_ = v_val_325_;
v_isShared_332_ = v_isSharedCheck_378_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_args_329_);
lean_dec(v_val_325_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_378_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v_str_333_; lean_object* v_str_334_; uint8_t v___x_335_; 
v_str_333_ = lean_ctor_get(v_declName_326_, 1);
lean_inc_ref(v_str_333_);
lean_dec_ref_known(v_declName_326_, 2);
v_str_334_ = lean_ctor_get(v_pre_327_, 1);
lean_inc_ref(v_str_334_);
lean_dec_ref_known(v_pre_327_, 2);
v___x_335_ = lean_string_dec_eq(v_str_334_, v___x_300_);
lean_dec_ref(v_str_334_);
if (v___x_335_ == 0)
{
lean_dec_ref(v_str_333_);
lean_del_object(v___x_331_);
lean_dec_ref(v_args_329_);
goto v___jp_292_;
}
else
{
lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_336_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1));
v___x_337_ = lean_string_dec_eq(v_str_333_, v___x_336_);
lean_dec_ref(v_str_333_);
if (v___x_337_ == 0)
{
lean_del_object(v___x_331_);
lean_dec_ref(v_args_329_);
goto v___jp_292_;
}
else
{
lean_object* v___x_338_; uint8_t v___x_339_; 
v___x_338_ = lean_array_get_size(v_args_329_);
v___x_339_ = lean_nat_dec_eq(v___x_338_, v___x_316_);
if (v___x_339_ == 0)
{
lean_del_object(v___x_331_);
lean_dec_ref(v_args_329_);
goto v___jp_292_;
}
else
{
lean_object* v___x_340_; 
v___x_340_ = lean_array_fget_borrowed(v_args_329_, v___x_309_);
if (lean_obj_tag(v___x_340_) == 1)
{
lean_object* v_fvarId_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v_fvarId_341_ = lean_ctor_get(v___x_340_, 0);
lean_inc(v_fvarId_341_);
v___x_342_ = lean_array_fget(v_args_329_, v___x_318_);
lean_dec_ref(v_args_329_);
v___x_343_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_322_, v_fvarId_341_, v_a_286_);
lean_dec(v_fvarId_341_);
if (lean_obj_tag(v___x_343_) == 0)
{
lean_object* v_a_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_377_; 
v_a_344_ = lean_ctor_get(v___x_343_, 0);
v_isSharedCheck_377_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_377_ == 0)
{
v___x_346_ = v___x_343_;
v_isShared_347_ = v_isSharedCheck_377_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_a_344_);
lean_dec(v___x_343_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_377_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
if (lean_obj_tag(v_a_344_) == 1)
{
lean_object* v_val_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_376_; 
v_val_348_ = lean_ctor_get(v_a_344_, 0);
v_isSharedCheck_376_ = !lean_is_exclusive(v_a_344_);
if (v_isSharedCheck_376_ == 0)
{
v___x_350_ = v_a_344_;
v_isShared_351_ = v_isSharedCheck_376_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_val_348_);
lean_dec(v_a_344_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_376_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
if (lean_obj_tag(v_val_348_) == 0)
{
lean_object* v_value_352_; 
v_value_352_ = lean_ctor_get(v_val_348_, 0);
lean_inc_ref(v_value_352_);
lean_dec_ref_known(v_val_348_, 1);
if (lean_obj_tag(v_value_352_) == 0)
{
lean_object* v_val_353_; uint8_t v___x_354_; 
v_val_353_ = lean_ctor_get(v_value_352_, 0);
lean_inc(v_val_353_);
lean_dec_ref_known(v_value_352_, 1);
v___x_354_ = lean_nat_dec_eq(v_val_353_, v___x_309_);
lean_dec(v_val_353_);
if (v___x_354_ == 0)
{
lean_del_object(v___x_350_);
lean_del_object(v___x_346_);
lean_dec(v___x_342_);
lean_del_object(v___x_331_);
goto v___jp_289_;
}
else
{
lean_object* v___x_355_; lean_object* v_env_356_; lean_object* v___x_357_; uint8_t v___x_358_; 
v___x_355_ = lean_st_ref_get(v_a_287_);
v_env_356_ = lean_ctor_get(v___x_355_, 0);
lean_inc_ref(v_env_356_);
lean_dec(v___x_355_);
v___x_357_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3));
v___x_358_ = l_Lean_Environment_contains(v_env_356_, v___x_357_, v___x_302_);
lean_dec_ref(v_env_356_);
if (v___x_358_ == 0)
{
lean_object* v___x_359_; lean_object* v___x_361_; 
lean_del_object(v___x_350_);
lean_dec(v___x_342_);
lean_del_object(v___x_331_);
v___x_359_ = lean_box(0);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 0, v___x_359_);
v___x_361_ = v___x_346_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_359_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
else
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_368_; 
v___x_363_ = lean_box(0);
v___x_364_ = lean_mk_empty_array_with_capacity(v___x_316_);
v___x_365_ = lean_array_push(v___x_364_, v___x_342_);
lean_inc(v___x_321_);
v___x_366_ = lean_array_push(v___x_365_, v___x_321_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 2, v___x_366_);
lean_ctor_set(v___x_331_, 1, v___x_363_);
lean_ctor_set(v___x_331_, 0, v___x_357_);
v___x_368_ = v___x_331_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_357_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v___x_363_);
lean_ctor_set(v_reuseFailAlloc_375_, 2, v___x_366_);
v___x_368_ = v_reuseFailAlloc_375_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
lean_object* v___x_370_; 
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 0, v___x_368_);
v___x_370_ = v___x_350_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v___x_368_);
v___x_370_ = v_reuseFailAlloc_374_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
lean_object* v___x_372_; 
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 0, v___x_370_);
v___x_372_ = v___x_346_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v___x_370_);
v___x_372_ = v_reuseFailAlloc_373_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
return v___x_372_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_value_352_);
lean_del_object(v___x_350_);
lean_del_object(v___x_346_);
lean_dec(v___x_342_);
lean_del_object(v___x_331_);
goto v___jp_289_;
}
}
else
{
lean_del_object(v___x_350_);
lean_dec(v_val_348_);
lean_del_object(v___x_346_);
lean_dec(v___x_342_);
lean_del_object(v___x_331_);
goto v___jp_289_;
}
}
}
else
{
lean_del_object(v___x_346_);
lean_dec(v_a_344_);
lean_dec(v___x_342_);
lean_del_object(v___x_331_);
goto v___jp_289_;
}
}
}
else
{
lean_dec(v___x_342_);
lean_del_object(v___x_331_);
return v___x_343_;
}
}
else
{
lean_del_object(v___x_331_);
lean_dec_ref(v_args_329_);
goto v___jp_292_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_327_, 2);
lean_dec_ref_known(v_declName_326_, 2);
lean_dec_ref_known(v_val_325_, 3);
goto v___jp_292_;
}
}
else
{
lean_dec_ref_known(v_declName_326_, 2);
lean_dec(v_pre_327_);
lean_dec_ref_known(v_val_325_, 3);
goto v___jp_292_;
}
}
else
{
lean_dec(v_declName_326_);
lean_dec_ref_known(v_val_325_, 3);
goto v___jp_292_;
}
}
else
{
lean_dec(v_val_325_);
goto v___jp_292_;
}
}
else
{
lean_dec(v_a_324_);
goto v___jp_292_;
}
}
else
{
return v___x_323_;
}
}
else
{
goto v___jp_295_;
}
}
}
}
}
else
{
lean_object* v_a_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_389_; 
v_a_382_ = lean_ctor_get(v___x_303_, 0);
v_isSharedCheck_389_ = !lean_is_exclusive(v___x_303_);
if (v_isSharedCheck_389_ == 0)
{
v___x_384_ = v___x_303_;
v_isShared_385_ = v_isSharedCheck_389_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_a_382_);
lean_dec(v___x_303_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_389_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
lean_object* v___x_387_; 
if (v_isShared_385_ == 0)
{
v___x_387_ = v___x_384_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v_a_382_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
}
}
else
{
lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_396_ = lean_box(0);
v___x_397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
return v___x_397_;
}
v___jp_289_:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = lean_box(0);
v___x_291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_291_, 0, v___x_290_);
return v___x_291_;
}
v___jp_292_:
{
lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_293_ = lean_box(0);
v___x_294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
return v___x_294_;
}
v___jp_295_:
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = lean_box(0);
v___x_297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_297_, 0, v___x_296_);
return v___x_297_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___boxed(lean_object* v_e_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_){
_start:
{
lean_object* v_res_403_; 
v_res_403_ = l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg(v_e_398_, v_a_399_, v_a_400_, v_a_401_);
lean_dec(v_a_401_);
lean_dec(v_a_400_);
lean_dec_ref(v_a_399_);
lean_dec(v_e_398_);
return v_res_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f(lean_object* v_e_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_){
_start:
{
if (lean_obj_tag(v_e_404_) == 3)
{
lean_object* v_declName_422_; lean_object* v_args_423_; lean_object* v___x_424_; lean_object* v___x_514_; uint8_t v___x_515_; 
v_declName_422_ = lean_ctor_get(v_e_404_, 0);
v_args_423_ = lean_ctor_get(v_e_404_, 2);
v___x_424_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0));
v___x_514_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5));
v___x_515_ = lean_name_eq(v_declName_422_, v___x_514_);
if (v___x_515_ == 0)
{
lean_object* v___x_516_; uint8_t v___x_517_; 
v___x_516_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7));
v___x_517_ = lean_name_eq(v_declName_422_, v___x_516_);
if (v___x_517_ == 0)
{
lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_518_ = lean_box(0);
v___x_519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_519_, 0, v___x_518_);
return v___x_519_;
}
else
{
goto v___jp_425_;
}
}
else
{
goto v___jp_425_;
}
v___jp_425_:
{
uint8_t v___x_426_; lean_object* v___x_427_; 
v___x_426_ = 1;
v___x_427_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_408_);
if (lean_obj_tag(v___x_427_) == 0)
{
lean_object* v_a_428_; lean_object* v___x_430_; uint8_t v_isShared_431_; uint8_t v_isSharedCheck_505_; 
v_a_428_ = lean_ctor_get(v___x_427_, 0);
v_isSharedCheck_505_ = !lean_is_exclusive(v___x_427_);
if (v_isSharedCheck_505_ == 0)
{
v___x_430_ = v___x_427_;
v_isShared_431_ = v_isSharedCheck_505_;
goto v_resetjp_429_;
}
else
{
lean_inc(v_a_428_);
lean_dec(v___x_427_);
v___x_430_ = lean_box(0);
v_isShared_431_ = v_isSharedCheck_505_;
goto v_resetjp_429_;
}
v_resetjp_429_:
{
lean_object* v___x_432_; lean_object* v___x_433_; uint8_t v___x_434_; 
v___x_432_ = lean_obj_tag_nat(v_a_428_);
lean_dec(v_a_428_);
v___x_433_ = lean_unsigned_to_nat(1u);
v___x_434_ = lean_nat_dec_eq(v___x_432_, v___x_433_);
if (v___x_434_ == 0)
{
lean_object* v___x_435_; lean_object* v___x_437_; 
v___x_435_ = lean_box(0);
if (v_isShared_431_ == 0)
{
lean_ctor_set(v___x_430_, 0, v___x_435_);
v___x_437_ = v___x_430_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v___x_435_);
v___x_437_ = v_reuseFailAlloc_438_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
return v___x_437_;
}
}
else
{
lean_object* v___x_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
lean_del_object(v___x_430_);
v___x_439_ = lean_array_get_size(v_args_423_);
v___x_440_ = lean_unsigned_to_nat(2u);
v___x_441_ = lean_nat_dec_eq(v___x_439_, v___x_440_);
if (v___x_441_ == 0)
{
goto v___jp_419_;
}
else
{
lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_442_ = lean_unsigned_to_nat(0u);
v___x_443_ = lean_array_fget_borrowed(v_args_423_, v___x_442_);
if (lean_obj_tag(v___x_443_) == 1)
{
lean_object* v_fvarId_444_; lean_object* v___x_445_; uint8_t v___x_446_; lean_object* v___x_447_; 
v_fvarId_444_ = lean_ctor_get(v___x_443_, 0);
v___x_445_ = lean_array_fget_borrowed(v_args_423_, v___x_433_);
v___x_446_ = 0;
v___x_447_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_446_, v_fvarId_444_, v_a_409_);
if (lean_obj_tag(v___x_447_) == 0)
{
lean_object* v_a_448_; 
v_a_448_ = lean_ctor_get(v___x_447_, 0);
lean_inc(v_a_448_);
lean_dec_ref_known(v___x_447_, 1);
if (lean_obj_tag(v_a_448_) == 1)
{
lean_object* v_val_449_; 
v_val_449_ = lean_ctor_get(v_a_448_, 0);
lean_inc(v_val_449_);
lean_dec_ref_known(v_a_448_, 1);
if (lean_obj_tag(v_val_449_) == 3)
{
lean_object* v_declName_450_; 
v_declName_450_ = lean_ctor_get(v_val_449_, 0);
lean_inc(v_declName_450_);
if (lean_obj_tag(v_declName_450_) == 1)
{
lean_object* v_pre_451_; 
v_pre_451_ = lean_ctor_get(v_declName_450_, 0);
lean_inc(v_pre_451_);
if (lean_obj_tag(v_pre_451_) == 1)
{
lean_object* v_pre_452_; 
v_pre_452_ = lean_ctor_get(v_pre_451_, 0);
if (lean_obj_tag(v_pre_452_) == 0)
{
lean_object* v_args_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_502_; 
v_args_453_ = lean_ctor_get(v_val_449_, 2);
v_isSharedCheck_502_ = !lean_is_exclusive(v_val_449_);
if (v_isSharedCheck_502_ == 0)
{
lean_object* v_unused_503_; lean_object* v_unused_504_; 
v_unused_503_ = lean_ctor_get(v_val_449_, 1);
lean_dec(v_unused_503_);
v_unused_504_ = lean_ctor_get(v_val_449_, 0);
lean_dec(v_unused_504_);
v___x_455_ = v_val_449_;
v_isShared_456_ = v_isSharedCheck_502_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_args_453_);
lean_dec(v_val_449_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_502_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
lean_object* v_str_457_; lean_object* v_str_458_; uint8_t v___x_459_; 
v_str_457_ = lean_ctor_get(v_declName_450_, 1);
lean_inc_ref(v_str_457_);
lean_dec_ref_known(v_declName_450_, 2);
v_str_458_ = lean_ctor_get(v_pre_451_, 1);
lean_inc_ref(v_str_458_);
lean_dec_ref_known(v_pre_451_, 2);
v___x_459_ = lean_string_dec_eq(v_str_458_, v___x_424_);
lean_dec_ref(v_str_458_);
if (v___x_459_ == 0)
{
lean_dec_ref(v_str_457_);
lean_del_object(v___x_455_);
lean_dec_ref(v_args_453_);
goto v___jp_416_;
}
else
{
lean_object* v___x_460_; uint8_t v___x_461_; 
v___x_460_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1));
v___x_461_ = lean_string_dec_eq(v_str_457_, v___x_460_);
lean_dec_ref(v_str_457_);
if (v___x_461_ == 0)
{
lean_del_object(v___x_455_);
lean_dec_ref(v_args_453_);
goto v___jp_416_;
}
else
{
lean_object* v___x_462_; uint8_t v___x_463_; 
v___x_462_ = lean_array_get_size(v_args_453_);
v___x_463_ = lean_nat_dec_eq(v___x_462_, v___x_440_);
if (v___x_463_ == 0)
{
lean_del_object(v___x_455_);
lean_dec_ref(v_args_453_);
goto v___jp_416_;
}
else
{
lean_object* v___x_464_; 
v___x_464_ = lean_array_fget_borrowed(v_args_453_, v___x_433_);
if (lean_obj_tag(v___x_464_) == 1)
{
lean_object* v_fvarId_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v_fvarId_465_ = lean_ctor_get(v___x_464_, 0);
lean_inc(v_fvarId_465_);
v___x_466_ = lean_array_fget(v_args_453_, v___x_442_);
lean_dec_ref(v_args_453_);
v___x_467_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_446_, v_fvarId_465_, v_a_409_);
lean_dec(v_fvarId_465_);
if (lean_obj_tag(v___x_467_) == 0)
{
lean_object* v_a_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_501_; 
v_a_468_ = lean_ctor_get(v___x_467_, 0);
v_isSharedCheck_501_ = !lean_is_exclusive(v___x_467_);
if (v_isSharedCheck_501_ == 0)
{
v___x_470_ = v___x_467_;
v_isShared_471_ = v_isSharedCheck_501_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_a_468_);
lean_dec(v___x_467_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_501_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
if (lean_obj_tag(v_a_468_) == 1)
{
lean_object* v_val_472_; lean_object* v___x_474_; uint8_t v_isShared_475_; uint8_t v_isSharedCheck_500_; 
v_val_472_ = lean_ctor_get(v_a_468_, 0);
v_isSharedCheck_500_ = !lean_is_exclusive(v_a_468_);
if (v_isSharedCheck_500_ == 0)
{
v___x_474_ = v_a_468_;
v_isShared_475_ = v_isSharedCheck_500_;
goto v_resetjp_473_;
}
else
{
lean_inc(v_val_472_);
lean_dec(v_a_468_);
v___x_474_ = lean_box(0);
v_isShared_475_ = v_isSharedCheck_500_;
goto v_resetjp_473_;
}
v_resetjp_473_:
{
if (lean_obj_tag(v_val_472_) == 0)
{
lean_object* v_value_476_; 
v_value_476_ = lean_ctor_get(v_val_472_, 0);
lean_inc_ref(v_value_476_);
lean_dec_ref_known(v_val_472_, 1);
if (lean_obj_tag(v_value_476_) == 0)
{
lean_object* v_val_477_; uint8_t v___x_478_; 
v_val_477_ = lean_ctor_get(v_value_476_, 0);
lean_inc(v_val_477_);
lean_dec_ref_known(v_value_476_, 1);
v___x_478_ = lean_nat_dec_eq(v_val_477_, v___x_433_);
lean_dec(v_val_477_);
if (v___x_478_ == 0)
{
lean_del_object(v___x_474_);
lean_del_object(v___x_470_);
lean_dec(v___x_466_);
lean_del_object(v___x_455_);
goto v___jp_413_;
}
else
{
lean_object* v___x_479_; lean_object* v_env_480_; lean_object* v___x_481_; uint8_t v___x_482_; 
v___x_479_ = lean_st_ref_get(v_a_411_);
v_env_480_ = lean_ctor_get(v___x_479_, 0);
lean_inc_ref(v_env_480_);
lean_dec(v___x_479_);
v___x_481_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3));
v___x_482_ = l_Lean_Environment_contains(v_env_480_, v___x_481_, v___x_426_);
lean_dec_ref(v_env_480_);
if (v___x_482_ == 0)
{
lean_object* v___x_483_; lean_object* v___x_485_; 
lean_del_object(v___x_474_);
lean_dec(v___x_466_);
lean_del_object(v___x_455_);
v___x_483_ = lean_box(0);
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 0, v___x_483_);
v___x_485_ = v___x_470_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_483_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
return v___x_485_;
}
}
else
{
lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_492_; 
v___x_487_ = lean_box(0);
v___x_488_ = lean_mk_empty_array_with_capacity(v___x_440_);
v___x_489_ = lean_array_push(v___x_488_, v___x_466_);
lean_inc(v___x_445_);
v___x_490_ = lean_array_push(v___x_489_, v___x_445_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 2, v___x_490_);
lean_ctor_set(v___x_455_, 1, v___x_487_);
lean_ctor_set(v___x_455_, 0, v___x_481_);
v___x_492_ = v___x_455_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v___x_481_);
lean_ctor_set(v_reuseFailAlloc_499_, 1, v___x_487_);
lean_ctor_set(v_reuseFailAlloc_499_, 2, v___x_490_);
v___x_492_ = v_reuseFailAlloc_499_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
lean_object* v___x_494_; 
if (v_isShared_475_ == 0)
{
lean_ctor_set(v___x_474_, 0, v___x_492_);
v___x_494_ = v___x_474_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v___x_492_);
v___x_494_ = v_reuseFailAlloc_498_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
lean_object* v___x_496_; 
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 0, v___x_494_);
v___x_496_ = v___x_470_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v___x_494_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
return v___x_496_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_value_476_);
lean_del_object(v___x_474_);
lean_del_object(v___x_470_);
lean_dec(v___x_466_);
lean_del_object(v___x_455_);
goto v___jp_413_;
}
}
else
{
lean_del_object(v___x_474_);
lean_dec(v_val_472_);
lean_del_object(v___x_470_);
lean_dec(v___x_466_);
lean_del_object(v___x_455_);
goto v___jp_413_;
}
}
}
else
{
lean_del_object(v___x_470_);
lean_dec(v_a_468_);
lean_dec(v___x_466_);
lean_del_object(v___x_455_);
goto v___jp_413_;
}
}
}
else
{
lean_dec(v___x_466_);
lean_del_object(v___x_455_);
return v___x_467_;
}
}
else
{
lean_del_object(v___x_455_);
lean_dec_ref(v_args_453_);
goto v___jp_416_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_451_, 2);
lean_dec_ref_known(v_declName_450_, 2);
lean_dec_ref_known(v_val_449_, 3);
goto v___jp_416_;
}
}
else
{
lean_dec(v_pre_451_);
lean_dec_ref_known(v_declName_450_, 2);
lean_dec_ref_known(v_val_449_, 3);
goto v___jp_416_;
}
}
else
{
lean_dec(v_declName_450_);
lean_dec_ref_known(v_val_449_, 3);
goto v___jp_416_;
}
}
else
{
lean_dec(v_val_449_);
goto v___jp_416_;
}
}
else
{
lean_dec(v_a_448_);
goto v___jp_416_;
}
}
else
{
return v___x_447_;
}
}
else
{
goto v___jp_419_;
}
}
}
}
}
else
{
lean_object* v_a_506_; lean_object* v___x_508_; uint8_t v_isShared_509_; uint8_t v_isSharedCheck_513_; 
v_a_506_ = lean_ctor_get(v___x_427_, 0);
v_isSharedCheck_513_ = !lean_is_exclusive(v___x_427_);
if (v_isSharedCheck_513_ == 0)
{
v___x_508_ = v___x_427_;
v_isShared_509_ = v_isSharedCheck_513_;
goto v_resetjp_507_;
}
else
{
lean_inc(v_a_506_);
lean_dec(v___x_427_);
v___x_508_ = lean_box(0);
v_isShared_509_ = v_isSharedCheck_513_;
goto v_resetjp_507_;
}
v_resetjp_507_:
{
lean_object* v___x_511_; 
if (v_isShared_509_ == 0)
{
v___x_511_ = v___x_508_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v_a_506_);
v___x_511_ = v_reuseFailAlloc_512_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
return v___x_511_;
}
}
}
}
}
else
{
lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_520_ = lean_box(0);
v___x_521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_521_, 0, v___x_520_);
return v___x_521_;
}
v___jp_413_:
{
lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_414_ = lean_box(0);
v___x_415_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
return v___x_415_;
}
v___jp_416_:
{
lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_417_ = lean_box(0);
v___x_418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_418_, 0, v___x_417_);
return v___x_418_;
}
v___jp_419_:
{
lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_420_ = lean_box(0);
v___x_421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_421_, 0, v___x_420_);
return v___x_421_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___boxed(lean_object* v_e_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_){
_start:
{
lean_object* v_res_531_; 
v_res_531_ = l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f(v_e_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_);
lean_dec(v_a_529_);
lean_dec_ref(v_a_528_);
lean_dec(v_a_527_);
lean_dec_ref(v_a_526_);
lean_dec_ref(v_a_525_);
lean_dec(v_a_524_);
lean_dec_ref(v_a_523_);
lean_dec(v_e_522_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(lean_object* v_e_532_, lean_object* v_a_533_, lean_object* v_a_534_){
_start:
{
lean_object* v_config_536_; uint8_t v_implementedBy_537_; 
v_config_536_ = lean_ctor_get(v_a_533_, 1);
v_implementedBy_537_ = lean_ctor_get_uint8(v_config_536_, 2);
if (v_implementedBy_537_ == 0)
{
lean_object* v___x_538_; lean_object* v___x_539_; 
lean_dec(v_e_532_);
v___x_538_ = lean_box(0);
v___x_539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_539_, 0, v___x_538_);
return v___x_539_;
}
else
{
if (lean_obj_tag(v_e_532_) == 3)
{
lean_object* v_declName_540_; lean_object* v_us_541_; lean_object* v_args_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_563_; 
v_declName_540_ = lean_ctor_get(v_e_532_, 0);
v_us_541_ = lean_ctor_get(v_e_532_, 1);
v_args_542_ = lean_ctor_get(v_e_532_, 2);
v_isSharedCheck_563_ = !lean_is_exclusive(v_e_532_);
if (v_isSharedCheck_563_ == 0)
{
v___x_544_ = v_e_532_;
v_isShared_545_ = v_isSharedCheck_563_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_args_542_);
lean_inc(v_us_541_);
lean_inc(v_declName_540_);
lean_dec(v_e_532_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_563_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v___x_546_; lean_object* v_env_547_; lean_object* v___x_548_; 
v___x_546_ = lean_st_ref_get(v_a_534_);
v_env_547_ = lean_ctor_get(v___x_546_, 0);
lean_inc_ref(v_env_547_);
lean_dec(v___x_546_);
v___x_548_ = l_Lean_Compiler_getImplementedBy_x3f(v_env_547_, v_declName_540_);
lean_dec_ref(v_env_547_);
if (lean_obj_tag(v___x_548_) == 1)
{
lean_object* v_val_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_560_; 
v_val_549_ = lean_ctor_get(v___x_548_, 0);
v_isSharedCheck_560_ = !lean_is_exclusive(v___x_548_);
if (v_isSharedCheck_560_ == 0)
{
v___x_551_ = v___x_548_;
v_isShared_552_ = v_isSharedCheck_560_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_val_549_);
lean_dec(v___x_548_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_560_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v___x_554_; 
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 0, v_val_549_);
v___x_554_ = v___x_544_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v_val_549_);
lean_ctor_set(v_reuseFailAlloc_559_, 1, v_us_541_);
lean_ctor_set(v_reuseFailAlloc_559_, 2, v_args_542_);
v___x_554_ = v_reuseFailAlloc_559_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
lean_object* v___x_556_; 
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 0, v___x_554_);
v___x_556_ = v___x_551_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v___x_554_);
v___x_556_ = v_reuseFailAlloc_558_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
lean_object* v___x_557_; 
v___x_557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_557_, 0, v___x_556_);
return v___x_557_;
}
}
}
}
else
{
lean_object* v___x_561_; lean_object* v___x_562_; 
lean_dec(v___x_548_);
lean_del_object(v___x_544_);
lean_dec_ref(v_args_542_);
lean_dec(v_us_541_);
v___x_561_ = lean_box(0);
v___x_562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_562_, 0, v___x_561_);
return v___x_562_;
}
}
}
else
{
lean_object* v___x_564_; lean_object* v___x_565_; 
lean_dec(v_e_532_);
v___x_564_ = lean_box(0);
v___x_565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_565_, 0, v___x_564_);
return v___x_565_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg___boxed(lean_object* v_e_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_){
_start:
{
lean_object* v_res_570_; 
v_res_570_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_566_, v_a_567_, v_a_568_);
lean_dec(v_a_568_);
lean_dec_ref(v_a_567_);
return v_res_570_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f(lean_object* v_e_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_){
_start:
{
lean_object* v___x_580_; 
v___x_580_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_571_, v_a_572_, v_a_578_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___boxed(lean_object* v_e_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_){
_start:
{
lean_object* v_res_590_; 
v_res_590_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f(v_e_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_, v_a_587_, v_a_588_);
lean_dec(v_a_588_);
lean_dec_ref(v_a_587_);
lean_dec(v_a_586_);
lean_dec_ref(v_a_585_);
lean_dec_ref(v_a_584_);
lean_dec(v_a_583_);
lean_dec_ref(v_a_582_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(lean_object* v_e_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_){
_start:
{
switch(lean_obj_tag(v_e_591_))
{
case 2:
{
lean_object* v___x_599_; 
v___x_599_ = l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg(v_e_591_, v_a_593_, v_a_595_, v_a_597_);
lean_dec_ref_known(v_e_591_, 3);
return v___x_599_;
}
case 3:
{
lean_object* v_declName_600_; lean_object* v_args_601_; lean_object* v___x_602_; 
v_declName_600_ = lean_ctor_get(v_e_591_, 0);
v_args_601_ = lean_ctor_get(v_e_591_, 2);
lean_inc_ref(v_e_591_);
v___x_602_ = l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg(v_e_591_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_);
if (lean_obj_tag(v___x_602_) == 0)
{
lean_object* v_a_603_; 
v_a_603_ = lean_ctor_get(v___x_602_, 0);
if (lean_obj_tag(v_a_603_) == 0)
{
lean_object* v___x_604_; lean_object* v___x_699_; uint8_t v___x_700_; 
lean_dec_ref_known(v___x_602_, 1);
v___x_604_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0));
v___x_699_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5));
v___x_700_ = lean_name_eq(v_declName_600_, v___x_699_);
if (v___x_700_ == 0)
{
lean_object* v___x_701_; uint8_t v___x_702_; 
v___x_701_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7));
v___x_702_ = lean_name_eq(v_declName_600_, v___x_701_);
if (v___x_702_ == 0)
{
lean_object* v___x_703_; 
v___x_703_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_703_;
}
else
{
goto v___jp_605_;
}
}
else
{
goto v___jp_605_;
}
v___jp_605_:
{
uint8_t v___x_606_; lean_object* v___x_607_; 
v___x_606_ = 1;
v___x_607_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_594_);
if (lean_obj_tag(v___x_607_) == 0)
{
lean_object* v_a_608_; lean_object* v___x_609_; lean_object* v___x_610_; uint8_t v___x_611_; 
v_a_608_ = lean_ctor_get(v___x_607_, 0);
lean_inc(v_a_608_);
lean_dec_ref_known(v___x_607_, 1);
v___x_609_ = lean_obj_tag_nat(v_a_608_);
lean_dec(v_a_608_);
v___x_610_ = lean_unsigned_to_nat(1u);
v___x_611_ = lean_nat_dec_eq(v___x_609_, v___x_610_);
if (v___x_611_ == 0)
{
lean_object* v___x_612_; 
v___x_612_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_612_;
}
else
{
lean_object* v___x_613_; lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_613_ = lean_array_get_size(v_args_601_);
v___x_614_ = lean_unsigned_to_nat(2u);
v___x_615_ = lean_nat_dec_eq(v___x_613_, v___x_614_);
if (v___x_615_ == 0)
{
lean_object* v___x_616_; 
v___x_616_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_616_;
}
else
{
lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_617_ = lean_unsigned_to_nat(0u);
v___x_618_ = lean_array_fget_borrowed(v_args_601_, v___x_617_);
if (lean_obj_tag(v___x_618_) == 1)
{
lean_object* v_fvarId_619_; lean_object* v___x_620_; uint8_t v___x_621_; lean_object* v___x_622_; 
v_fvarId_619_ = lean_ctor_get(v___x_618_, 0);
v___x_620_ = lean_array_fget_borrowed(v_args_601_, v___x_610_);
v___x_621_ = 0;
v___x_622_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_621_, v_fvarId_619_, v_a_595_);
if (lean_obj_tag(v___x_622_) == 0)
{
lean_object* v_a_623_; 
v_a_623_ = lean_ctor_get(v___x_622_, 0);
lean_inc(v_a_623_);
lean_dec_ref_known(v___x_622_, 1);
if (lean_obj_tag(v_a_623_) == 1)
{
lean_object* v_val_624_; 
v_val_624_ = lean_ctor_get(v_a_623_, 0);
lean_inc(v_val_624_);
lean_dec_ref_known(v_a_623_, 1);
if (lean_obj_tag(v_val_624_) == 3)
{
lean_object* v_declName_625_; 
v_declName_625_ = lean_ctor_get(v_val_624_, 0);
lean_inc(v_declName_625_);
if (lean_obj_tag(v_declName_625_) == 1)
{
lean_object* v_pre_626_; 
v_pre_626_ = lean_ctor_get(v_declName_625_, 0);
lean_inc(v_pre_626_);
if (lean_obj_tag(v_pre_626_) == 1)
{
lean_object* v_pre_627_; 
v_pre_627_ = lean_ctor_get(v_pre_626_, 0);
if (lean_obj_tag(v_pre_627_) == 0)
{
lean_object* v_args_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_682_; 
v_args_628_ = lean_ctor_get(v_val_624_, 2);
v_isSharedCheck_682_ = !lean_is_exclusive(v_val_624_);
if (v_isSharedCheck_682_ == 0)
{
lean_object* v_unused_683_; lean_object* v_unused_684_; 
v_unused_683_ = lean_ctor_get(v_val_624_, 1);
lean_dec(v_unused_683_);
v_unused_684_ = lean_ctor_get(v_val_624_, 0);
lean_dec(v_unused_684_);
v___x_630_ = v_val_624_;
v_isShared_631_ = v_isSharedCheck_682_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_args_628_);
lean_dec(v_val_624_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_682_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
lean_object* v_str_632_; lean_object* v_str_633_; uint8_t v___x_634_; 
v_str_632_ = lean_ctor_get(v_declName_625_, 1);
lean_inc_ref(v_str_632_);
lean_dec_ref_known(v_declName_625_, 2);
v_str_633_ = lean_ctor_get(v_pre_626_, 1);
lean_inc_ref(v_str_633_);
lean_dec_ref_known(v_pre_626_, 2);
v___x_634_ = lean_string_dec_eq(v_str_633_, v___x_604_);
lean_dec_ref(v_str_633_);
if (v___x_634_ == 0)
{
lean_object* v___x_635_; 
lean_dec_ref(v_str_632_);
lean_del_object(v___x_630_);
lean_dec_ref(v_args_628_);
v___x_635_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_635_;
}
else
{
lean_object* v___x_636_; uint8_t v___x_637_; 
v___x_636_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1));
v___x_637_ = lean_string_dec_eq(v_str_632_, v___x_636_);
lean_dec_ref(v_str_632_);
if (v___x_637_ == 0)
{
lean_object* v___x_638_; 
lean_del_object(v___x_630_);
lean_dec_ref(v_args_628_);
v___x_638_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_638_;
}
else
{
lean_object* v___x_639_; uint8_t v___x_640_; 
v___x_639_ = lean_array_get_size(v_args_628_);
v___x_640_ = lean_nat_dec_eq(v___x_639_, v___x_614_);
if (v___x_640_ == 0)
{
lean_object* v___x_641_; 
lean_del_object(v___x_630_);
lean_dec_ref(v_args_628_);
v___x_641_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_641_;
}
else
{
lean_object* v___x_642_; 
v___x_642_ = lean_array_fget_borrowed(v_args_628_, v___x_610_);
if (lean_obj_tag(v___x_642_) == 1)
{
lean_object* v_fvarId_643_; lean_object* v___x_644_; lean_object* v___x_645_; 
v_fvarId_643_ = lean_ctor_get(v___x_642_, 0);
lean_inc(v_fvarId_643_);
v___x_644_ = lean_array_fget(v_args_628_, v___x_617_);
lean_dec_ref(v_args_628_);
v___x_645_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_621_, v_fvarId_643_, v_a_595_);
lean_dec(v_fvarId_643_);
if (lean_obj_tag(v___x_645_) == 0)
{
lean_object* v_a_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_680_; 
v_a_646_ = lean_ctor_get(v___x_645_, 0);
v_isSharedCheck_680_ = !lean_is_exclusive(v___x_645_);
if (v_isSharedCheck_680_ == 0)
{
v___x_648_ = v___x_645_;
v_isShared_649_ = v_isSharedCheck_680_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_a_646_);
lean_dec(v___x_645_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_680_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
if (lean_obj_tag(v_a_646_) == 1)
{
lean_object* v_val_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_678_; 
v_val_650_ = lean_ctor_get(v_a_646_, 0);
v_isSharedCheck_678_ = !lean_is_exclusive(v_a_646_);
if (v_isSharedCheck_678_ == 0)
{
v___x_652_ = v_a_646_;
v_isShared_653_ = v_isSharedCheck_678_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_val_650_);
lean_dec(v_a_646_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_678_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
if (lean_obj_tag(v_val_650_) == 0)
{
lean_object* v_value_654_; 
v_value_654_ = lean_ctor_get(v_val_650_, 0);
lean_inc_ref(v_value_654_);
lean_dec_ref_known(v_val_650_, 1);
if (lean_obj_tag(v_value_654_) == 0)
{
lean_object* v_val_655_; uint8_t v___x_656_; 
v_val_655_ = lean_ctor_get(v_value_654_, 0);
lean_inc(v_val_655_);
lean_dec_ref_known(v_value_654_, 1);
v___x_656_ = lean_nat_dec_eq(v_val_655_, v___x_610_);
lean_dec(v_val_655_);
if (v___x_656_ == 0)
{
lean_object* v___x_657_; 
lean_del_object(v___x_652_);
lean_del_object(v___x_648_);
lean_dec(v___x_644_);
lean_del_object(v___x_630_);
v___x_657_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_657_;
}
else
{
lean_object* v___x_658_; lean_object* v_env_659_; lean_object* v___x_660_; uint8_t v___x_661_; 
v___x_658_ = lean_st_ref_get(v_a_597_);
v_env_659_ = lean_ctor_get(v___x_658_, 0);
lean_inc_ref(v_env_659_);
lean_dec(v___x_658_);
v___x_660_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3));
v___x_661_ = l_Lean_Environment_contains(v_env_659_, v___x_660_, v___x_606_);
lean_dec_ref(v_env_659_);
if (v___x_661_ == 0)
{
lean_object* v___x_662_; 
lean_del_object(v___x_652_);
lean_del_object(v___x_648_);
lean_dec(v___x_644_);
lean_del_object(v___x_630_);
v___x_662_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_662_;
}
else
{
lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_668_; 
lean_inc(v___x_620_);
lean_dec_ref_known(v_e_591_, 3);
v___x_663_ = lean_box(0);
v___x_664_ = lean_mk_empty_array_with_capacity(v___x_614_);
v___x_665_ = lean_array_push(v___x_664_, v___x_644_);
v___x_666_ = lean_array_push(v___x_665_, v___x_620_);
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 2, v___x_666_);
lean_ctor_set(v___x_630_, 1, v___x_663_);
lean_ctor_set(v___x_630_, 0, v___x_660_);
v___x_668_ = v___x_630_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_660_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v___x_663_);
lean_ctor_set(v_reuseFailAlloc_675_, 2, v___x_666_);
v___x_668_ = v_reuseFailAlloc_675_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
lean_object* v___x_670_; 
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 0, v___x_668_);
v___x_670_ = v___x_652_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v___x_668_);
v___x_670_ = v_reuseFailAlloc_674_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
lean_object* v___x_672_; 
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 0, v___x_670_);
v___x_672_ = v___x_648_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v___x_670_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
return v___x_672_;
}
}
}
}
}
}
else
{
lean_object* v___x_676_; 
lean_dec_ref(v_value_654_);
lean_del_object(v___x_652_);
lean_del_object(v___x_648_);
lean_dec(v___x_644_);
lean_del_object(v___x_630_);
v___x_676_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_676_;
}
}
else
{
lean_object* v___x_677_; 
lean_del_object(v___x_652_);
lean_dec(v_val_650_);
lean_del_object(v___x_648_);
lean_dec(v___x_644_);
lean_del_object(v___x_630_);
v___x_677_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_677_;
}
}
}
else
{
lean_object* v___x_679_; 
lean_del_object(v___x_648_);
lean_dec(v_a_646_);
lean_dec(v___x_644_);
lean_del_object(v___x_630_);
v___x_679_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_679_;
}
}
}
else
{
lean_dec(v___x_644_);
lean_del_object(v___x_630_);
lean_dec_ref_known(v_e_591_, 3);
return v___x_645_;
}
}
else
{
lean_object* v___x_681_; 
lean_del_object(v___x_630_);
lean_dec_ref(v_args_628_);
v___x_681_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_681_;
}
}
}
}
}
}
else
{
lean_object* v___x_685_; 
lean_dec_ref_known(v_pre_626_, 2);
lean_dec_ref_known(v_declName_625_, 2);
lean_dec_ref_known(v_val_624_, 3);
v___x_685_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_685_;
}
}
else
{
lean_object* v___x_686_; 
lean_dec(v_pre_626_);
lean_dec_ref_known(v_declName_625_, 2);
lean_dec_ref_known(v_val_624_, 3);
v___x_686_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_686_;
}
}
else
{
lean_object* v___x_687_; 
lean_dec_ref_known(v_val_624_, 3);
lean_dec(v_declName_625_);
v___x_687_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_687_;
}
}
else
{
lean_object* v___x_688_; 
lean_dec(v_val_624_);
v___x_688_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_688_;
}
}
else
{
lean_object* v___x_689_; 
lean_dec(v_a_623_);
v___x_689_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_689_;
}
}
else
{
lean_dec_ref_known(v_e_591_, 3);
return v___x_622_;
}
}
else
{
lean_object* v___x_690_; 
v___x_690_ = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_591_, v_a_592_, v_a_597_);
return v___x_690_;
}
}
}
}
else
{
lean_object* v_a_691_; lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_698_; 
lean_dec_ref_known(v_e_591_, 3);
v_a_691_ = lean_ctor_get(v___x_607_, 0);
v_isSharedCheck_698_ = !lean_is_exclusive(v___x_607_);
if (v_isSharedCheck_698_ == 0)
{
v___x_693_ = v___x_607_;
v_isShared_694_ = v_isSharedCheck_698_;
goto v_resetjp_692_;
}
else
{
lean_inc(v_a_691_);
lean_dec(v___x_607_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_698_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_696_; 
if (v_isShared_694_ == 0)
{
v___x_696_ = v___x_693_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_a_691_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_591_, 3);
return v___x_602_;
}
}
else
{
lean_dec_ref_known(v_e_591_, 3);
return v___x_602_;
}
}
case 4:
{
lean_object* v___x_704_; 
v___x_704_ = l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg(v_e_591_, v_a_595_);
lean_dec_ref_known(v_e_591_, 2);
return v___x_704_;
}
default: 
{
lean_object* v___x_705_; lean_object* v___x_706_; 
lean_dec(v_e_591_);
v___x_705_ = lean_box(0);
v___x_706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_706_, 0, v___x_705_);
return v___x_706_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg___boxed(lean_object* v_e_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_){
_start:
{
lean_object* v_res_715_; 
v_res_715_ = l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(v_e_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_, v_a_713_);
lean_dec(v_a_713_);
lean_dec_ref(v_a_712_);
lean_dec(v_a_711_);
lean_dec_ref(v_a_710_);
lean_dec_ref(v_a_709_);
lean_dec_ref(v_a_708_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f(lean_object* v_e_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_){
_start:
{
lean_object* v___x_725_; 
v___x_725_ = l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(v_e_716_, v_a_717_, v_a_719_, v_a_720_, v_a_721_, v_a_722_, v_a_723_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f___boxed(lean_object* v_e_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_){
_start:
{
lean_object* v_res_735_; 
v_res_735_ = l_Lean_Compiler_LCNF_Simp_simpValue_x3f(v_e_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_, v_a_733_);
lean_dec(v_a_733_);
lean_dec_ref(v_a_732_);
lean_dec(v_a_731_);
lean_dec_ref(v_a_730_);
lean_dec_ref(v_a_729_);
lean_dec(v_a_728_);
lean_dec_ref(v_a_727_);
return v_res_735_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_SimpValue(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Simp_SimpValue(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Simp_SimpValue(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_SimpValue(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Simp_SimpValue(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Simp_SimpValue(builtin);
}
#ifdef __cplusplus
}
#endif
