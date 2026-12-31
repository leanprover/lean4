// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Normalize.ApplyControlFlow
// Imports: public import Lean.Meta.Tactic.Simp import Init.ByCases import Init.Omega public import Lean.Meta.Sym.Simp.SimpM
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__3;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "apply_ite"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(228, 253, 97, 171, 128, 176, 200, 75)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__5_value;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cond"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 140, 200, 235, 144, 197, 118, 1)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__2;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "apply_cond"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(206, 139, 57, 144, 52, 240, 188, 35)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0___redArg(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_4_; lean_object* v_tail_5_; uint8_t v___x_6_; 
v_key_4_ = lean_ctor_get(v_x_2_, 0);
v_tail_5_ = lean_ctor_get(v_x_2_, 2);
v___x_6_ = lean_name_eq(v_key_4_, v_a_1_);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0___redArg___boxed(lean_object* v_a_8_, lean_object* v_x_9_){
_start:
{
uint8_t v_res_10_; lean_object* v_r_11_; 
v_res_10_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0___redArg(v_a_8_, v_x_9_);
lean_dec(v_x_9_);
lean_dec(v_a_8_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0___redArg(lean_object* v_m_12_, lean_object* v_a_13_){
_start:
{
lean_object* v_buckets_14_; lean_object* v___x_15_; uint64_t v___y_17_; 
v_buckets_14_ = lean_ctor_get(v_m_12_, 1);
v___x_15_ = lean_array_get_size(v_buckets_14_);
if (lean_obj_tag(v_a_13_) == 0)
{
uint64_t v___x_31_; 
v___x_31_ = 1723ULL;
v___y_17_ = v___x_31_;
goto v___jp_16_;
}
else
{
uint64_t v_hash_32_; 
v_hash_32_ = lean_ctor_get_uint64(v_a_13_, sizeof(void*)*2);
v___y_17_ = v_hash_32_;
goto v___jp_16_;
}
v___jp_16_:
{
uint64_t v___x_18_; uint64_t v___x_19_; uint64_t v_fold_20_; uint64_t v___x_21_; uint64_t v___x_22_; uint64_t v___x_23_; size_t v___x_24_; size_t v___x_25_; size_t v___x_26_; size_t v___x_27_; size_t v___x_28_; lean_object* v___x_29_; uint8_t v___x_30_; 
v___x_18_ = 32ULL;
v___x_19_ = lean_uint64_shift_right(v___y_17_, v___x_18_);
v_fold_20_ = lean_uint64_xor(v___y_17_, v___x_19_);
v___x_21_ = 16ULL;
v___x_22_ = lean_uint64_shift_right(v_fold_20_, v___x_21_);
v___x_23_ = lean_uint64_xor(v_fold_20_, v___x_22_);
v___x_24_ = lean_uint64_to_usize(v___x_23_);
v___x_25_ = lean_usize_of_nat(v___x_15_);
v___x_26_ = ((size_t)1ULL);
v___x_27_ = lean_usize_sub(v___x_25_, v___x_26_);
v___x_28_ = lean_usize_land(v___x_24_, v___x_27_);
v___x_29_ = lean_array_uget_borrowed(v_buckets_14_, v___x_28_);
v___x_30_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0___redArg(v_a_13_, v___x_29_);
return v___x_30_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0___redArg___boxed(lean_object* v_m_33_, lean_object* v_a_34_){
_start:
{
uint8_t v_res_35_; lean_object* v_r_36_; 
v_res_35_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0___redArg(v_m_33_, v_a_34_);
lean_dec(v_a_34_);
lean_dec_ref(v_m_33_);
v_r_36_ = lean_box(v_res_35_);
return v_r_36_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__3(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_42_ = lean_box(0);
v___x_43_ = lean_unsigned_to_nat(5u);
v___x_44_ = lean_mk_empty_array_with_capacity(v___x_43_);
v___x_45_ = lean_array_push(v___x_44_, v___x_42_);
return v___x_45_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg(lean_object* v_headSyms_51_, lean_object* v_e_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v_fn_64_; lean_object* v_args_65_; lean_object* v___y_66_; lean_object* v___y_67_; lean_object* v___y_68_; lean_object* v___y_69_; lean_object* v___y_70_; lean_object* v___y_71_; lean_object* v___x_143_; uint8_t v___x_144_; 
v___x_143_ = l_Lean_Expr_getAppFn(v_e_52_);
v___x_144_ = l_Lean_Expr_isApp(v_e_52_);
if (v___x_144_ == 0)
{
lean_object* v___x_145_; 
v___x_145_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__6));
v_fn_64_ = v___x_143_;
v_args_65_ = v___x_145_;
v___y_66_ = v_a_53_;
v___y_67_ = v_a_54_;
v___y_68_ = v_a_55_;
v___y_69_ = v_a_56_;
v___y_70_ = v_a_57_;
v___y_71_ = v_a_58_;
goto v___jp_63_;
}
else
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = l_Lean_Expr_getAppNumArgs(v_e_52_);
v___x_147_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_146_, v_e_52_);
lean_dec(v___x_146_);
v_fn_64_ = v___x_143_;
v_args_65_ = v___x_147_;
v___y_66_ = v_a_53_;
v___y_67_ = v_a_54_;
v___y_68_ = v_a_55_;
v___y_69_ = v_a_56_;
v___y_70_ = v_a_57_;
v___y_71_ = v_a_58_;
goto v___jp_63_;
}
v___jp_60_:
{
lean_object* v___x_61_; uint8_t v_tag_62_; 
v___x_61_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__0));
v_tag_62_ = 0;
struct lean_results_1 _res = {v___x_61_, v_tag_62_};
return _res;
}
v___jp_63_:
{
lean_object* v___x_72_; lean_object* v___x_73_; uint8_t v___x_74_; 
v___x_72_ = lean_array_get_size(v_args_65_);
v___x_73_ = lean_unsigned_to_nat(0u);
v___x_74_ = lean_nat_dec_eq(v___x_72_, v___x_73_);
if (v___x_74_ == 0)
{
lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v___x_79_; 
v___x_75_ = lean_unsigned_to_nat(1u);
v___x_76_ = lean_nat_sub(v___x_72_, v___x_75_);
v___x_77_ = lean_array_fget_borrowed(v_args_65_, v___x_76_);
lean_dec(v___x_76_);
v___x_78_ = l_Lean_Expr_cleanupAnnotations(v___x_77_);
v___x_79_ = l_Lean_Expr_isApp(v___x_78_);
if (v___x_79_ == 0)
{
lean_dec_ref(v___x_78_);
lean_dec_ref(v_args_65_);
lean_dec_ref(v_fn_64_);
goto v___jp_60_;
}
else
{
lean_object* v___x_80_; uint8_t v___x_81_; 
v___x_80_ = l_Lean_Expr_appFnCleanup___redArg(v___x_78_);
v___x_81_ = l_Lean_Expr_isApp(v___x_80_);
if (v___x_81_ == 0)
{
lean_dec_ref(v___x_80_);
lean_dec_ref(v___x_78_);
lean_dec_ref(v_args_65_);
lean_dec_ref(v_fn_64_);
goto v___jp_60_;
}
else
{
lean_object* v___x_82_; uint8_t v___x_83_; 
v___x_82_ = l_Lean_Expr_appFnCleanup___redArg(v___x_80_);
v___x_83_ = l_Lean_Expr_isApp(v___x_82_);
if (v___x_83_ == 0)
{
lean_dec_ref(v___x_82_);
lean_dec_ref(v___x_80_);
lean_dec_ref(v___x_78_);
lean_dec_ref(v_args_65_);
lean_dec_ref(v_fn_64_);
goto v___jp_60_;
}
else
{
lean_object* v___x_84_; uint8_t v___x_85_; 
v___x_84_ = l_Lean_Expr_appFnCleanup___redArg(v___x_82_);
v___x_85_ = l_Lean_Expr_isApp(v___x_84_);
if (v___x_85_ == 0)
{
lean_dec_ref(v___x_84_);
lean_dec_ref(v___x_82_);
lean_dec_ref(v___x_80_);
lean_dec_ref(v___x_78_);
lean_dec_ref(v_args_65_);
lean_dec_ref(v_fn_64_);
goto v___jp_60_;
}
else
{
lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_86_ = l_Lean_Expr_appFnCleanup___redArg(v___x_84_);
v___x_87_ = l_Lean_Expr_isApp(v___x_86_);
if (v___x_87_ == 0)
{
lean_dec_ref(v___x_86_);
lean_dec_ref(v___x_84_);
lean_dec_ref(v___x_82_);
lean_dec_ref(v___x_80_);
lean_dec_ref(v___x_78_);
lean_dec_ref(v_args_65_);
lean_dec_ref(v_fn_64_);
goto v___jp_60_;
}
else
{
lean_object* v___x_88_; lean_object* v___x_89_; uint8_t v___x_90_; 
v___x_88_ = l_Lean_Expr_appFnCleanup___redArg(v___x_86_);
v___x_89_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__2));
v___x_90_ = l_Lean_Expr_isConstOf(v___x_88_, v___x_89_);
lean_dec_ref(v___x_88_);
if (v___x_90_ == 0)
{
lean_dec_ref(v___x_86_);
lean_dec_ref(v___x_84_);
lean_dec_ref(v___x_82_);
lean_dec_ref(v___x_80_);
lean_dec_ref(v___x_78_);
lean_dec_ref(v_args_65_);
lean_dec_ref(v_fn_64_);
goto v___jp_60_;
}
else
{
if (lean_ptr_tag(v_fn_64_) == 4)
{
lean_object* v_declName_91_; uint8_t v___x_92_; 
v_declName_91_ = lean_ctor_get(v_fn_64_, 0);
v___x_92_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0___redArg(v_headSyms_51_, v_declName_91_);
if (v___x_92_ == 0)
{
lean_object* v___x_93_; uint8_t v_tag_94_; 
lean_dec_ref_known(v_fn_64_, 2);
lean_dec_ref(v___x_86_);
lean_dec_ref(v___x_84_);
lean_dec_ref(v___x_82_);
lean_dec_ref(v___x_80_);
lean_dec_ref(v___x_78_);
lean_dec_ref(v_args_65_);
v___x_93_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_93_, 0, v___x_92_);
lean_ctor_set_uint8(v___x_93_, 1, v___x_92_);
v_tag_94_ = 0;
struct lean_results_1 _res = {v___x_93_, v_tag_94_};
return _res;
}
else
{
lean_object* v_arg_95_; lean_object* v_arg_96_; lean_object* v_arg_97_; lean_object* v_arg_98_; lean_object* v_arg_99_; lean_object* v_params_100_; lean_object* v_fnApp_101_; lean_object* v_newT_102_; lean_object* v_newE_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___y_114_; uint8_t v___y_115_; 
v_arg_95_ = lean_ctor_get(v___x_78_, 1);
lean_inc_ref_n(v_arg_95_, 2);
lean_dec_ref(v___x_78_);
v_arg_96_ = lean_ctor_get(v___x_80_, 1);
lean_inc_ref_n(v_arg_96_, 2);
lean_dec_ref(v___x_80_);
v_arg_97_ = lean_ctor_get(v___x_82_, 1);
lean_inc_ref(v_arg_97_);
lean_dec_ref(v___x_82_);
v_arg_98_ = lean_ctor_get(v___x_84_, 1);
lean_inc_ref(v_arg_98_);
lean_dec_ref(v___x_84_);
v_arg_99_ = lean_ctor_get(v___x_86_, 1);
lean_inc_ref(v_arg_99_);
lean_dec_ref(v___x_86_);
v_params_100_ = lean_array_pop(v_args_65_);
v_fnApp_101_ = l_Lean_mkAppN(v_fn_64_, v_params_100_);
lean_dec_ref(v_params_100_);
lean_inc_ref_n(v_fnApp_101_, 2);
v_newT_102_ = l_Lean_Expr_app___override(v_fnApp_101_, v_arg_96_);
v_newE_103_ = l_Lean_Expr_app___override(v_fnApp_101_, v_arg_95_);
v___x_104_ = lean_box(0);
v___x_105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_105_, 0, v_arg_98_);
v___x_106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_106_, 0, v_arg_97_);
v___x_107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_107_, 0, v_newT_102_);
v___x_108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_108_, 0, v_newE_103_);
v___x_109_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__3);
lean_inc_ref(v___x_105_);
v___x_110_ = lean_array_push(v___x_109_, v___x_105_);
lean_inc_ref(v___x_106_);
v___x_111_ = lean_array_push(v___x_110_, v___x_106_);
v___x_112_ = lean_array_push(v___x_111_, v___x_107_);
v___x_113_ = lean_array_push(v___x_112_, v___x_108_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_89_, v___x_113_, v___y_68_, v___y_69_, v___y_70_, v___y_71_);
v___y_114_ = _res.v0;
v___y_115_ = _res.v1;
}
if (v___y_115_ == 0)
{
lean_object* v___y_116_; uint8_t v___y_117_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___y_114_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_);
v___y_116_ = _res.v0;
v___y_117_ = _res.v1;
}
if (v___y_117_ == 0)
{
lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___y_132_; uint8_t v___y_133_; 
v___x_118_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__5));
v___x_119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_119_, 0, v_arg_99_);
v___x_120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_120_, 0, v_fnApp_101_);
v___x_121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_121_, 0, v_arg_96_);
v___x_122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_122_, 0, v_arg_95_);
v___x_123_ = lean_unsigned_to_nat(7u);
v___x_124_ = lean_mk_empty_array_with_capacity(v___x_123_);
v___x_125_ = lean_array_push(v___x_124_, v___x_119_);
v___x_126_ = lean_array_push(v___x_125_, v___x_104_);
v___x_127_ = lean_array_push(v___x_126_, v___x_120_);
v___x_128_ = lean_array_push(v___x_127_, v___x_105_);
v___x_129_ = lean_array_push(v___x_128_, v___x_106_);
v___x_130_ = lean_array_push(v___x_129_, v___x_121_);
v___x_131_ = lean_array_push(v___x_130_, v___x_122_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_118_, v___x_131_, v___y_68_, v___y_69_, v___y_70_, v___y_71_);
v___y_132_ = _res.v0;
v___y_133_ = _res.v1;
}
if (v___y_133_ == 0)
{
lean_object* v___x_134_; uint8_t v_tag_135_; 
v___x_134_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_134_, 0, v___y_116_);
lean_ctor_set(v___x_134_, 1, v___y_132_);
lean_ctor_set_uint8(v___x_134_, sizeof(void*)*2, v___x_74_);
lean_ctor_set_uint8(v___x_134_, sizeof(void*)*2 + 1, v___x_74_);
v_tag_135_ = 0;
struct lean_results_1 _res = {v___x_134_, v_tag_135_};
return _res;
}
else
{
uint8_t v_tag_136_; 
lean_dec(v___y_116_);
v_tag_136_ = 1;
struct lean_results_1 _res = {v___y_132_, v_tag_136_};
return _res;
}
}
else
{
uint8_t v_tag_137_; 
lean_dec_ref_known(v___x_106_, 1);
lean_dec_ref_known(v___x_105_, 1);
lean_dec_ref(v_fnApp_101_);
lean_dec_ref(v_arg_99_);
lean_dec_ref(v_arg_96_);
lean_dec_ref(v_arg_95_);
v_tag_137_ = 1;
struct lean_results_1 _res = {v___y_116_, v_tag_137_};
return _res;
}
}
else
{
uint8_t v_tag_138_; 
lean_dec_ref_known(v___x_106_, 1);
lean_dec_ref_known(v___x_105_, 1);
lean_dec_ref(v_fnApp_101_);
lean_dec_ref(v_arg_99_);
lean_dec_ref(v_arg_96_);
lean_dec_ref(v_arg_95_);
v_tag_138_ = 1;
struct lean_results_1 _res = {v___y_114_, v_tag_138_};
return _res;
}
}
}
else
{
lean_object* v___x_139_; uint8_t v_tag_140_; 
lean_dec_ref(v___x_86_);
lean_dec_ref(v___x_84_);
lean_dec_ref(v___x_82_);
lean_dec_ref(v___x_80_);
lean_dec_ref(v___x_78_);
lean_dec_ref(v_args_65_);
lean_dec_ref(v_fn_64_);
v___x_139_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_139_, 0, v___x_74_);
lean_ctor_set_uint8(v___x_139_, 1, v___x_74_);
v_tag_140_ = 0;
struct lean_results_1 _res = {v___x_139_, v_tag_140_};
return _res;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_141_; uint8_t v_tag_142_; 
lean_dec_ref(v_args_65_);
lean_dec_ref(v_fn_64_);
v___x_141_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__0));
v_tag_142_ = 0;
struct lean_results_1 _res = {v___x_141_, v_tag_142_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___boxed(lean_object* v_headSyms_148_, lean_object* v_e_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_){
_start:
{
lean_object* v_res_157_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg(v_headSyms_148_, v_e_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_);
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
lean_dec(v_a_155_);
lean_dec_ref(v_a_154_);
lean_dec(v_a_153_);
lean_dec_ref(v_a_152_);
lean_dec(v_a_151_);
lean_dec_ref(v_a_150_);
lean_dec_ref(v_e_149_);
lean_dec_ref(v_headSyms_148_);
return v_res_157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc(lean_object* v_headSyms_158_, lean_object* v_e_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg(v_headSyms_158_, v_e_159_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___boxed(lean_object* v_headSyms_172_, lean_object* v_e_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_){
_start:
{
lean_object* v_res_184_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc(v_headSyms_172_, v_e_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_, v_a_180_, v_a_181_, v_a_182_);
v_res_184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_184_, 0, _res.v0);
}
lean_dec(v_a_182_);
lean_dec_ref(v_a_181_);
lean_dec(v_a_180_);
lean_dec_ref(v_a_179_);
lean_dec(v_a_178_);
lean_dec_ref(v_a_177_);
lean_dec(v_a_176_);
lean_dec_ref(v_a_175_);
lean_dec(v_a_174_);
lean_dec_ref(v_e_173_);
lean_dec_ref(v_headSyms_172_);
return v_res_184_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0(lean_object* v_00_u03b2_185_, lean_object* v_m_186_, lean_object* v_a_187_){
_start:
{
uint8_t v___x_188_; 
v___x_188_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0___redArg(v_m_186_, v_a_187_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0___boxed(lean_object* v_00_u03b2_189_, lean_object* v_m_190_, lean_object* v_a_191_){
_start:
{
uint8_t v_res_192_; lean_object* v_r_193_; 
v_res_192_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0(v_00_u03b2_189_, v_m_190_, v_a_191_);
lean_dec(v_a_191_);
lean_dec_ref(v_m_190_);
v_r_193_ = lean_box(v_res_192_);
return v_r_193_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0(lean_object* v_00_u03b2_194_, lean_object* v_a_195_, lean_object* v_x_196_){
_start:
{
uint8_t v___x_197_; 
v___x_197_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0___redArg(v_a_195_, v_x_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0___boxed(lean_object* v_00_u03b2_198_, lean_object* v_a_199_, lean_object* v_x_200_){
_start:
{
uint8_t v_res_201_; lean_object* v_r_202_; 
v_res_201_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0_spec__0(v_00_u03b2_198_, v_a_199_, v_x_200_);
lean_dec(v_x_200_);
lean_dec(v_a_199_);
v_r_202_ = lean_box(v_res_201_);
return v_r_202_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__2(void){
_start:
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_206_ = lean_box(0);
v___x_207_ = lean_unsigned_to_nat(4u);
v___x_208_ = lean_mk_empty_array_with_capacity(v___x_207_);
v___x_209_ = lean_array_push(v___x_208_, v___x_206_);
return v___x_209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg(lean_object* v_headSyms_215_, lean_object* v_e_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_fn_228_; lean_object* v_args_229_; lean_object* v___y_230_; lean_object* v___y_231_; lean_object* v___y_232_; lean_object* v___y_233_; lean_object* v___y_234_; lean_object* v___y_235_; lean_object* v___x_301_; uint8_t v___x_302_; 
v___x_301_ = l_Lean_Expr_getAppFn(v_e_216_);
v___x_302_ = l_Lean_Expr_isApp(v_e_216_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; 
v___x_303_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__6));
v_fn_228_ = v___x_301_;
v_args_229_ = v___x_303_;
v___y_230_ = v_a_217_;
v___y_231_ = v_a_218_;
v___y_232_ = v_a_219_;
v___y_233_ = v_a_220_;
v___y_234_ = v_a_221_;
v___y_235_ = v_a_222_;
goto v___jp_227_;
}
else
{
lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_304_ = l_Lean_Expr_getAppNumArgs(v_e_216_);
v___x_305_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_304_, v_e_216_);
lean_dec(v___x_304_);
v_fn_228_ = v___x_301_;
v_args_229_ = v___x_305_;
v___y_230_ = v_a_217_;
v___y_231_ = v_a_218_;
v___y_232_ = v_a_219_;
v___y_233_ = v_a_220_;
v___y_234_ = v_a_221_;
v___y_235_ = v_a_222_;
goto v___jp_227_;
}
v___jp_224_:
{
lean_object* v___x_225_; uint8_t v_tag_226_; 
v___x_225_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__0));
v_tag_226_ = 0;
struct lean_results_1 _res = {v___x_225_, v_tag_226_};
return _res;
}
v___jp_227_:
{
lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_236_ = lean_array_get_size(v_args_229_);
v___x_237_ = lean_unsigned_to_nat(0u);
v___x_238_ = lean_nat_dec_eq(v___x_236_, v___x_237_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_239_ = lean_unsigned_to_nat(1u);
v___x_240_ = lean_nat_sub(v___x_236_, v___x_239_);
v___x_241_ = lean_array_fget_borrowed(v_args_229_, v___x_240_);
lean_dec(v___x_240_);
v___x_242_ = l_Lean_Expr_cleanupAnnotations(v___x_241_);
v___x_243_ = l_Lean_Expr_isApp(v___x_242_);
if (v___x_243_ == 0)
{
lean_dec_ref(v___x_242_);
lean_dec_ref(v_args_229_);
lean_dec_ref(v_fn_228_);
goto v___jp_224_;
}
else
{
lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_244_ = l_Lean_Expr_appFnCleanup___redArg(v___x_242_);
v___x_245_ = l_Lean_Expr_isApp(v___x_244_);
if (v___x_245_ == 0)
{
lean_dec_ref(v___x_244_);
lean_dec_ref(v___x_242_);
lean_dec_ref(v_args_229_);
lean_dec_ref(v_fn_228_);
goto v___jp_224_;
}
else
{
lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_246_ = l_Lean_Expr_appFnCleanup___redArg(v___x_244_);
v___x_247_ = l_Lean_Expr_isApp(v___x_246_);
if (v___x_247_ == 0)
{
lean_dec_ref(v___x_246_);
lean_dec_ref(v___x_244_);
lean_dec_ref(v___x_242_);
lean_dec_ref(v_args_229_);
lean_dec_ref(v_fn_228_);
goto v___jp_224_;
}
else
{
lean_object* v___x_248_; uint8_t v___x_249_; 
v___x_248_ = l_Lean_Expr_appFnCleanup___redArg(v___x_246_);
v___x_249_ = l_Lean_Expr_isApp(v___x_248_);
if (v___x_249_ == 0)
{
lean_dec_ref(v___x_248_);
lean_dec_ref(v___x_246_);
lean_dec_ref(v___x_244_);
lean_dec_ref(v___x_242_);
lean_dec_ref(v_args_229_);
lean_dec_ref(v_fn_228_);
goto v___jp_224_;
}
else
{
lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_250_ = l_Lean_Expr_appFnCleanup___redArg(v___x_248_);
v___x_251_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__1));
v___x_252_ = l_Lean_Expr_isConstOf(v___x_250_, v___x_251_);
lean_dec_ref(v___x_250_);
if (v___x_252_ == 0)
{
lean_dec_ref(v___x_248_);
lean_dec_ref(v___x_246_);
lean_dec_ref(v___x_244_);
lean_dec_ref(v___x_242_);
lean_dec_ref(v_args_229_);
lean_dec_ref(v_fn_228_);
goto v___jp_224_;
}
else
{
if (lean_ptr_tag(v_fn_228_) == 4)
{
lean_object* v_declName_253_; uint8_t v___x_254_; 
v_declName_253_ = lean_ctor_get(v_fn_228_, 0);
v___x_254_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc_spec__0___redArg(v_headSyms_215_, v_declName_253_);
if (v___x_254_ == 0)
{
lean_object* v___x_255_; uint8_t v_tag_256_; 
lean_dec_ref_known(v_fn_228_, 2);
lean_dec_ref(v___x_248_);
lean_dec_ref(v___x_246_);
lean_dec_ref(v___x_244_);
lean_dec_ref(v___x_242_);
lean_dec_ref(v_args_229_);
v___x_255_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_255_, 0, v___x_254_);
lean_ctor_set_uint8(v___x_255_, 1, v___x_254_);
v_tag_256_ = 0;
struct lean_results_1 _res = {v___x_255_, v_tag_256_};
return _res;
}
else
{
lean_object* v_arg_257_; lean_object* v_arg_258_; lean_object* v_arg_259_; lean_object* v_arg_260_; lean_object* v_params_261_; lean_object* v_fnApp_262_; lean_object* v_newT_263_; lean_object* v_newE_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___y_273_; uint8_t v___y_274_; 
v_arg_257_ = lean_ctor_get(v___x_242_, 1);
lean_inc_ref_n(v_arg_257_, 2);
lean_dec_ref(v___x_242_);
v_arg_258_ = lean_ctor_get(v___x_244_, 1);
lean_inc_ref_n(v_arg_258_, 2);
lean_dec_ref(v___x_244_);
v_arg_259_ = lean_ctor_get(v___x_246_, 1);
lean_inc_ref(v_arg_259_);
lean_dec_ref(v___x_246_);
v_arg_260_ = lean_ctor_get(v___x_248_, 1);
lean_inc_ref(v_arg_260_);
lean_dec_ref(v___x_248_);
v_params_261_ = lean_array_pop(v_args_229_);
v_fnApp_262_ = l_Lean_mkAppN(v_fn_228_, v_params_261_);
lean_dec_ref(v_params_261_);
lean_inc_ref_n(v_fnApp_262_, 2);
v_newT_263_ = l_Lean_Expr_app___override(v_fnApp_262_, v_arg_258_);
v_newE_264_ = l_Lean_Expr_app___override(v_fnApp_262_, v_arg_257_);
v___x_265_ = lean_box(0);
v___x_266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_266_, 0, v_arg_259_);
v___x_267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_267_, 0, v_newT_263_);
v___x_268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_268_, 0, v_newE_264_);
v___x_269_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__2);
lean_inc_ref(v___x_266_);
v___x_270_ = lean_array_push(v___x_269_, v___x_266_);
v___x_271_ = lean_array_push(v___x_270_, v___x_267_);
v___x_272_ = lean_array_push(v___x_271_, v___x_268_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_251_, v___x_272_, v___y_232_, v___y_233_, v___y_234_, v___y_235_);
v___y_273_ = _res.v0;
v___y_274_ = _res.v1;
}
if (v___y_274_ == 0)
{
lean_object* v___y_275_; uint8_t v___y_276_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___y_273_, v___y_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_);
v___y_275_ = _res.v0;
v___y_276_ = _res.v1;
}
if (v___y_276_ == 0)
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___y_290_; uint8_t v___y_291_; 
v___x_277_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___closed__5));
v___x_278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_278_, 0, v_arg_260_);
v___x_279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_279_, 0, v_fnApp_262_);
v___x_280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_280_, 0, v_arg_258_);
v___x_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_281_, 0, v_arg_257_);
v___x_282_ = lean_unsigned_to_nat(6u);
v___x_283_ = lean_mk_empty_array_with_capacity(v___x_282_);
v___x_284_ = lean_array_push(v___x_283_, v___x_278_);
v___x_285_ = lean_array_push(v___x_284_, v___x_265_);
v___x_286_ = lean_array_push(v___x_285_, v___x_279_);
v___x_287_ = lean_array_push(v___x_286_, v___x_266_);
v___x_288_ = lean_array_push(v___x_287_, v___x_280_);
v___x_289_ = lean_array_push(v___x_288_, v___x_281_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_277_, v___x_289_, v___y_232_, v___y_233_, v___y_234_, v___y_235_);
v___y_290_ = _res.v0;
v___y_291_ = _res.v1;
}
if (v___y_291_ == 0)
{
lean_object* v___x_292_; uint8_t v_tag_293_; 
v___x_292_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_292_, 0, v___y_275_);
lean_ctor_set(v___x_292_, 1, v___y_290_);
lean_ctor_set_uint8(v___x_292_, sizeof(void*)*2, v___x_238_);
lean_ctor_set_uint8(v___x_292_, sizeof(void*)*2 + 1, v___x_238_);
v_tag_293_ = 0;
struct lean_results_1 _res = {v___x_292_, v_tag_293_};
return _res;
}
else
{
uint8_t v_tag_294_; 
lean_dec(v___y_275_);
v_tag_294_ = 1;
struct lean_results_1 _res = {v___y_290_, v_tag_294_};
return _res;
}
}
else
{
uint8_t v_tag_295_; 
lean_dec_ref_known(v___x_266_, 1);
lean_dec_ref(v_fnApp_262_);
lean_dec_ref(v_arg_260_);
lean_dec_ref(v_arg_258_);
lean_dec_ref(v_arg_257_);
v_tag_295_ = 1;
struct lean_results_1 _res = {v___y_275_, v_tag_295_};
return _res;
}
}
else
{
uint8_t v_tag_296_; 
lean_dec_ref_known(v___x_266_, 1);
lean_dec_ref(v_fnApp_262_);
lean_dec_ref(v_arg_260_);
lean_dec_ref(v_arg_258_);
lean_dec_ref(v_arg_257_);
v_tag_296_ = 1;
struct lean_results_1 _res = {v___y_273_, v_tag_296_};
return _res;
}
}
}
else
{
lean_object* v___x_297_; uint8_t v_tag_298_; 
lean_dec_ref(v___x_248_);
lean_dec_ref(v___x_246_);
lean_dec_ref(v___x_244_);
lean_dec_ref(v___x_242_);
lean_dec_ref(v_args_229_);
lean_dec_ref(v_fn_228_);
v___x_297_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_297_, 0, v___x_238_);
lean_ctor_set_uint8(v___x_297_, 1, v___x_238_);
v_tag_298_ = 0;
struct lean_results_1 _res = {v___x_297_, v_tag_298_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v___x_299_; uint8_t v_tag_300_; 
lean_dec_ref(v_args_229_);
lean_dec_ref(v_fn_228_);
v___x_299_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_applyIteSimproc___redArg___closed__0));
v_tag_300_ = 0;
struct lean_results_1 _res = {v___x_299_, v_tag_300_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg___boxed(lean_object* v_headSyms_306_, lean_object* v_e_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg(v_headSyms_306_, v_e_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec(v_a_313_);
lean_dec_ref(v_a_312_);
lean_dec(v_a_311_);
lean_dec_ref(v_a_310_);
lean_dec(v_a_309_);
lean_dec_ref(v_a_308_);
lean_dec_ref(v_e_307_);
lean_dec_ref(v_headSyms_306_);
return v_res_315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc(lean_object* v_headSyms_316_, lean_object* v_e_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___redArg(v_headSyms_316_, v_e_317_, v_a_321_, v_a_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc___boxed(lean_object* v_headSyms_330_, lean_object* v_e_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_){
_start:
{
lean_object* v_res_342_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_applyCondSimproc(v_headSyms_330_, v_e_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_);
v_res_342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_342_, 0, _res.v0);
}
lean_dec(v_a_340_);
lean_dec_ref(v_a_339_);
lean_dec(v_a_338_);
lean_dec_ref(v_a_337_);
lean_dec(v_a_336_);
lean_dec_ref(v_a_335_);
lean_dec(v_a_334_);
lean_dec_ref(v_a_333_);
lean_dec(v_a_332_);
lean_dec_ref(v_e_331_);
lean_dec_ref(v_headSyms_330_);
return v_res_342_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_ApplyControlFlow(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_ApplyControlFlow(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_ApplyControlFlow(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_ApplyControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_ApplyControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Normalize_ApplyControlFlow(builtin);
}
#ifdef __cplusplus
}
#endif
