// Lean compiler output
// Module: Lean.Compiler.LCNF.Simp.DefaultAlt
// Imports: public import Lean.Compiler.LCNF.Simp.SimpM import Lean.Compiler.LCNF.Simp.Used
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isUsed___redArg(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Compiler_LCNF_Alt_getParams(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Code_alphaEqv(uint8_t, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseParams___redArg(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedAlt_default__1___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Simp_addDefaultAlt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_addDefaultAlt___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_addDefaultAlt___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_addDefaultAlt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Simp_addDefaultAlt___closed__0_value),((lean_object*)&l_Lean_Compiler_LCNF_Simp_addDefaultAlt___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_addDefaultAlt___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_addDefaultAlt___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addDefaultAlt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addDefaultAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0___redArg(lean_object* v_as_1_, size_t v_i_2_, size_t v_stop_3_, lean_object* v___y_4_){
_start:
{
uint8_t v___x_6_; 
v___x_6_ = lean_usize_dec_eq(v_i_2_, v_stop_3_);
if (v___x_6_ == 0)
{
lean_object* v___x_7_; lean_object* v_fvarId_8_; uint8_t v___x_9_; lean_object* v___y_10_; uint8_t v___y_11_; 
v___x_7_ = lean_array_uget_borrowed(v_as_1_, v_i_2_);
v_fvarId_8_ = lean_ctor_get(v___x_7_, 0);
v___x_9_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isUsed___redArg(v_fvarId_8_, v___y_4_);
v___y_10_ = _res.v0;
v___y_11_ = _res.v1;
}
if (v___y_11_ == 0)
{
uint8_t v___x_12_; 
v___x_12_ = lean_unbox(v___y_10_);
lean_dec(v___y_10_);
if (v___x_12_ == 0)
{
size_t v___x_13_; size_t v___x_14_; 
v___x_13_ = ((size_t)1ULL);
v___x_14_ = lean_usize_add(v_i_2_, v___x_13_);
v_i_2_ = v___x_14_;
goto _start;
}
else
{
uint8_t v_tag_17_; lean_object* v___x_18_; 
v_tag_17_ = 0;
v___x_18_ = lean_box(v___x_9_);
struct lean_results_1 _res = {v___x_18_, v_tag_17_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_10_, v___y_11_};
return _res;
}
}
else
{
uint8_t v___x_19_; uint8_t v_tag_20_; lean_object* v___x_21_; 
v___x_19_ = 0;
v_tag_20_ = 0;
v___x_21_ = lean_box(v___x_19_);
struct lean_results_1 _res = {v___x_21_, v_tag_20_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0___redArg___boxed(lean_object* v_as_22_, lean_object* v_i_23_, lean_object* v_stop_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
size_t v_i_boxed_27_; size_t v_stop_boxed_28_; lean_object* v_res_29_; 
v_i_boxed_27_ = lean_unbox_usize(v_i_23_);
lean_dec(v_i_23_);
v_stop_boxed_28_ = lean_unbox_usize(v_stop_24_);
lean_dec(v_stop_24_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0___redArg(v_as_22_, v_i_boxed_27_, v_stop_boxed_28_, v___y_25_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_25_);
lean_dec_ref(v_as_22_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams(lean_object* v_alt_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; uint8_t v___x_46_; 
v___x_43_ = l_Lean_Compiler_LCNF_Alt_getParams(v_alt_30_);
v___x_44_ = lean_unsigned_to_nat(0u);
v___x_45_ = lean_array_get_size(v___x_43_);
v___x_46_ = lean_nat_dec_lt(v___x_44_, v___x_45_);
if (v___x_46_ == 0)
{
lean_dec_ref(v___x_43_);
goto v___jp_39_;
}
else
{
if (v___x_46_ == 0)
{
uint8_t v_tag_47_; lean_object* v___x_48_; 
lean_dec_ref(v___x_43_);
v_tag_47_ = 0;
v___x_48_ = lean_box(v___x_46_);
struct lean_results_1 _res = {v___x_48_, v_tag_47_};
return _res;
}
else
{
size_t v___x_49_; size_t v___x_50_; lean_object* v___y_51_; uint8_t v___y_52_; 
v___x_49_ = ((size_t)0ULL);
v___x_50_ = lean_usize_of_nat(v___x_45_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0___redArg(v___x_43_, v___x_49_, v___x_50_, v_a_32_);
v___y_51_ = _res.v0;
v___y_52_ = _res.v1;
}
lean_dec_ref(v___x_43_);
if (v___y_52_ == 0)
{
uint8_t v___x_53_; 
v___x_53_ = lean_unbox(v___y_51_);
lean_dec(v___y_51_);
if (v___x_53_ == 0)
{
goto v___jp_39_;
}
else
{
uint8_t v___x_54_; uint8_t v_tag_55_; lean_object* v___x_56_; 
v___x_54_ = 0;
v_tag_55_ = 0;
v___x_56_ = lean_box(v___x_54_);
struct lean_results_1 _res = {v___x_56_, v_tag_55_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_51_, v___y_52_};
return _res;
}
}
}
v___jp_39_:
{
uint8_t v___x_40_; uint8_t v_tag_41_; lean_object* v___x_42_; 
v___x_40_ = 1;
v_tag_41_ = 0;
v___x_42_ = lean_box(v___x_40_);
struct lean_results_1 _res = {v___x_42_, v_tag_41_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams___boxed(lean_object* v_alt_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_){
_start:
{
lean_object* v_res_66_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams(v_alt_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_);
v_res_66_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_66_, 0, _res.v0);
}
lean_dec(v_a_64_);
lean_dec_ref(v_a_63_);
lean_dec(v_a_62_);
lean_dec_ref(v_a_61_);
lean_dec_ref(v_a_60_);
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
lean_dec_ref(v_alt_57_);
return v_res_66_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0(lean_object* v_as_67_, size_t v_i_68_, size_t v_stop_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0___redArg(v_as_67_, v_i_68_, v_stop_69_, v___y_71_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0___boxed(lean_object* v_as_80_, lean_object* v_i_81_, lean_object* v_stop_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
size_t v_i_boxed_91_; size_t v_stop_boxed_92_; lean_object* v_res_93_; 
v_i_boxed_91_ = lean_unbox_usize(v_i_81_);
lean_dec(v_i_81_);
v_stop_boxed_92_ = lean_unbox_usize(v_stop_82_);
lean_dec(v_stop_82_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams_spec__0(v_as_80_, v_i_boxed_91_, v_stop_boxed_92_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
lean_dec_ref(v___y_85_);
lean_dec(v___y_84_);
lean_dec_ref(v___y_83_);
lean_dec_ref(v_as_80_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__1(lean_object* v_as_94_, size_t v_sz_95_, size_t v_i_96_, lean_object* v_b_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
uint8_t v___x_106_; 
v___x_106_ = lean_usize_dec_lt(v_i_96_, v_sz_95_);
if (v___x_106_ == 0)
{
uint8_t v_tag_107_; 
v_tag_107_ = 0;
struct lean_results_1 _res = {v_b_97_, v_tag_107_};
return _res;
}
else
{
lean_object* v_snd_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_133_; 
v_snd_108_ = lean_ctor_get(v_b_97_, 1);
v_isSharedCheck_133_ = !lean_is_exclusive(v_b_97_);
if (v_isSharedCheck_133_ == 0)
{
lean_object* v_unused_134_; 
v_unused_134_ = lean_ctor_get(v_b_97_, 0);
lean_dec(v_unused_134_);
v___x_110_ = v_b_97_;
v_isShared_111_ = v_isSharedCheck_133_;
goto v_resetjp_109_;
}
else
{
lean_inc(v_snd_108_);
lean_dec(v_b_97_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_133_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_112_; lean_object* v_a_113_; lean_object* v___y_114_; uint8_t v___y_115_; 
v___x_112_ = lean_box(0);
v_a_113_ = lean_array_uget_borrowed(v_as_94_, v_i_96_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams(v_a_113_, v___y_98_, v___y_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_, v___y_104_);
v___y_114_ = _res.v0;
v___y_115_ = _res.v1;
}
if (v___y_115_ == 0)
{
uint8_t v___x_116_; 
v___x_116_ = lean_unbox(v___y_114_);
lean_dec(v___y_114_);
if (v___x_116_ == 0)
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_120_; 
v___x_117_ = lean_unsigned_to_nat(1u);
v___x_118_ = lean_nat_add(v_snd_108_, v___x_117_);
lean_dec(v_snd_108_);
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 1, v___x_118_);
lean_ctor_set(v___x_110_, 0, v___x_112_);
v___x_120_ = v___x_110_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v___x_118_);
v___x_120_ = v_reuseFailAlloc_125_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
size_t v___x_121_; size_t v___x_122_; 
v___x_121_ = ((size_t)1ULL);
v___x_122_ = lean_usize_add(v_i_96_, v___x_121_);
v_i_96_ = v___x_122_;
v_b_97_ = v___x_120_;
goto _start;
}
}
else
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_129_; 
lean_inc(v_snd_108_);
v___x_126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_126_, 0, v_snd_108_);
v___x_127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 0, v___x_127_);
v___x_129_ = v___x_110_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_snd_108_);
v___x_129_ = v_reuseFailAlloc_131_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
uint8_t v_tag_130_; 
v_tag_130_ = 0;
struct lean_results_1 _res = {v___x_129_, v_tag_130_};
return _res;
}
}
}
else
{
uint8_t v_tag_132_; 
lean_del_object(v___x_110_);
lean_dec(v_snd_108_);
v_tag_132_ = 1;
struct lean_results_1 _res = {v___y_114_, v_tag_132_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__1___boxed(lean_object* v_as_135_, lean_object* v_sz_136_, lean_object* v_i_137_, lean_object* v_b_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_){
_start:
{
size_t v_sz_boxed_147_; size_t v_i_boxed_148_; lean_object* v_res_149_; 
v_sz_boxed_147_ = lean_unbox_usize(v_sz_136_);
lean_dec(v_sz_136_);
v_i_boxed_148_ = lean_unbox_usize(v_i_137_);
lean_dec(v_i_137_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__1(v_as_135_, v_sz_boxed_147_, v_i_boxed_148_, v_b_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_);
v_res_149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_149_, 0, _res.v0);
}
lean_dec(v___y_145_);
lean_dec_ref(v___y_144_);
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec_ref(v___y_141_);
lean_dec(v___y_140_);
lean_dec_ref(v___y_139_);
lean_dec_ref(v_as_135_);
return v_res_149_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__0(lean_object* v_as_150_, lean_object* v_j_151_){
_start:
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = lean_array_get_size(v_as_150_);
v___x_153_ = lean_nat_dec_lt(v_j_151_, v___x_152_);
if (v___x_153_ == 0)
{
lean_object* v___x_154_; 
lean_dec(v_j_151_);
v___x_154_ = lean_box(0);
return v___x_154_;
}
else
{
lean_object* v___x_155_; 
v___x_155_ = lean_array_fget(v_as_150_, v_j_151_);
if (lean_obj_tag(v___x_155_) == 2)
{
lean_object* v___x_157_; uint8_t v_isShared_158_; uint8_t v_isSharedCheck_162_; 
v_isSharedCheck_162_ = !lean_is_exclusive(v___x_155_);
if (v_isSharedCheck_162_ == 0)
{
lean_object* v_unused_163_; 
v_unused_163_ = lean_ctor_get(v___x_155_, 0);
lean_dec(v_unused_163_);
v___x_157_ = v___x_155_;
v_isShared_158_ = v_isSharedCheck_162_;
goto v_resetjp_156_;
}
else
{
lean_dec(v___x_155_);
v___x_157_ = lean_box(0);
v_isShared_158_ = v_isSharedCheck_162_;
goto v_resetjp_156_;
}
v_resetjp_156_:
{
lean_object* v___x_160_; 
if (v_isShared_158_ == 0)
{
lean_ctor_set_tag(v___x_157_, 1);
lean_ctor_set(v___x_157_, 0, v_j_151_);
v___x_160_ = v___x_157_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v_j_151_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
}
else
{
lean_object* v___x_164_; lean_object* v___x_165_; 
lean_dec(v___x_155_);
v___x_164_ = lean_unsigned_to_nat(1u);
v___x_165_ = lean_nat_add(v_j_151_, v___x_164_);
lean_dec(v_j_151_);
v_j_151_ = v___x_165_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__0___boxed(lean_object* v_as_167_, lean_object* v_j_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__0(v_as_167_, v_j_168_);
lean_dec_ref(v_as_167_);
return v_res_169_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx(lean_object* v_alts_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_){
_start:
{
lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_182_ = lean_unsigned_to_nat(0u);
v___x_183_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__0(v_alts_173_, v___x_182_);
if (lean_obj_tag(v___x_183_) == 1)
{
uint8_t v_tag_184_; 
v_tag_184_ = 0;
struct lean_results_1 _res = {v___x_183_, v_tag_184_};
return _res;
}
else
{
lean_object* v___x_185_; lean_object* v___x_186_; size_t v_sz_187_; size_t v___x_188_; lean_object* v___y_189_; uint8_t v___y_190_; 
lean_dec(v___x_183_);
v___x_185_ = lean_box(0);
v___x_186_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx___closed__0));
v_sz_187_ = lean_array_size(v_alts_173_);
v___x_188_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx_spec__1(v_alts_173_, v_sz_187_, v___x_188_, v___x_186_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_, v_a_180_);
v___y_189_ = _res.v0;
v___y_190_ = _res.v1;
}
if (v___y_190_ == 0)
{
lean_object* v_fst_191_; 
v_fst_191_ = lean_ctor_get(v___y_189_, 0);
lean_inc(v_fst_191_);
lean_dec(v___y_189_);
if (!lean_is_scalar(v_fst_191_))
{
lean_object* v_val_193_; uint8_t v_tag_194_; 
v_val_193_ = lean_ctor_get(v_fst_191_, 0);
lean_inc(v_val_193_);
lean_dec_ref_known(v_fst_191_, 1);
v_tag_194_ = 0;
struct lean_results_1 _res = {v_val_193_, v_tag_194_};
return _res;
}
else
{
uint8_t v_tag_192_; 
v_tag_192_ = 0;
struct lean_results_1 _res = {v___x_185_, v_tag_192_};
return _res;
}
}
else
{
uint8_t v_tag_195_; 
v_tag_195_ = 1;
struct lean_results_1 _res = {v___y_189_, v_tag_195_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx___boxed(lean_object* v_alts_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_){
_start:
{
lean_object* v_res_205_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx(v_alts_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_, v_a_203_);
v_res_205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_205_, 0, _res.v0);
}
lean_dec(v_a_203_);
lean_dec_ref(v_a_202_);
lean_dec(v_a_201_);
lean_dec_ref(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec_ref(v_alts_196_);
return v_res_205_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_206_; 
v___x_206_ = l_Lean_Compiler_LCNF_instInhabitedAlt_default__1___redArg();
return v___x_206_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg(lean_object* v_upperBound_207_, lean_object* v_val_208_, lean_object* v_alts_209_, lean_object* v_a_210_, lean_object* v_b_211_){
_start:
{
lean_object* v_a_214_; uint8_t v___x_219_; 
v___x_219_ = lean_nat_dec_lt(v_a_210_, v_upperBound_207_);
if (v___x_219_ == 0)
{
uint8_t v_tag_220_; 
lean_dec(v_a_210_);
v_tag_220_ = 0;
struct lean_results_1 _res = {v_b_211_, v_tag_220_};
return _res;
}
else
{
uint8_t v___x_221_; 
v___x_221_ = lean_nat_dec_eq(v_a_210_, v_val_208_);
if (v___x_221_ == 0)
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_222_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg___closed__0);
v___x_223_ = lean_array_get_borrowed(v___x_222_, v_alts_209_, v_a_210_);
lean_inc(v___x_223_);
v___x_224_ = lean_array_push(v_b_211_, v___x_223_);
v_a_214_ = v___x_224_;
goto v___jp_213_;
}
else
{
v_a_214_ = v_b_211_;
goto v___jp_213_;
}
}
v___jp_213_:
{
lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_215_ = lean_unsigned_to_nat(1u);
v___x_216_ = lean_nat_add(v_a_210_, v___x_215_);
lean_dec(v_a_210_);
v_a_210_ = v___x_216_;
v_b_211_ = v_a_214_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg___boxed(lean_object* v_upperBound_225_, lean_object* v_val_226_, lean_object* v_alts_227_, lean_object* v_a_228_, lean_object* v_b_229_, lean_object* v___y_230_){
_start:
{
lean_object* v_res_231_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg(v_upperBound_225_, v_val_226_, v_alts_227_, v_a_228_, v_b_229_);
v_res_231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_231_, 0, _res.v0);
}
lean_dec_ref(v_alts_227_);
lean_dec(v_val_226_);
lean_dec(v_upperBound_225_);
return v_res_231_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt(lean_object* v_alts_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v___y_241_; uint8_t v___y_242_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootIdx(v_alts_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
if (lean_obj_tag(v___y_241_) == 1)
{
lean_object* v_val_243_; lean_object* v___x_245_; uint8_t v_isShared_246_; uint8_t v_isSharedCheck_262_; 
v_val_243_ = lean_ctor_get(v___y_241_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v___y_241_);
if (v_isSharedCheck_262_ == 0)
{
v___x_245_ = v___y_241_;
v_isShared_246_ = v_isSharedCheck_262_;
goto v_resetjp_244_;
}
else
{
lean_inc(v_val_243_);
lean_dec(v___y_241_);
v___x_245_ = lean_box(0);
v_isShared_246_ = v_isSharedCheck_262_;
goto v_resetjp_244_;
}
v_resetjp_244_:
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___y_254_; uint8_t v___y_255_; 
v___x_247_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg___closed__0);
v___x_248_ = lean_array_get_size(v_alts_232_);
v___x_249_ = lean_unsigned_to_nat(1u);
v___x_250_ = lean_nat_sub(v___x_248_, v___x_249_);
v___x_251_ = lean_unsigned_to_nat(0u);
v___x_252_ = lean_array_get_borrowed(v___x_247_, v_alts_232_, v_val_243_);
v___x_253_ = lean_mk_empty_array_with_capacity(v___x_250_);
lean_dec(v___x_250_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg(v___x_248_, v_val_243_, v_alts_232_, v___x_251_, v___x_253_);
v___y_254_ = _res.v0;
v___y_255_ = _res.v1;
}
lean_dec(v_val_243_);
if (v___y_255_ == 0)
{
lean_object* v___x_256_; lean_object* v___x_258_; 
lean_inc(v___x_252_);
v___x_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_256_, 0, v___x_252_);
lean_ctor_set(v___x_256_, 1, v___y_254_);
if (v_isShared_246_ == 0)
{
lean_ctor_set(v___x_245_, 0, v___x_256_);
v___x_258_ = v___x_245_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_256_);
v___x_258_ = v_reuseFailAlloc_260_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
uint8_t v_tag_259_; 
v_tag_259_ = 0;
struct lean_results_1 _res = {v___x_258_, v_tag_259_};
return _res;
}
}
else
{
uint8_t v_tag_261_; 
lean_del_object(v___x_245_);
v_tag_261_ = 1;
struct lean_results_1 _res = {v___y_254_, v_tag_261_};
return _res;
}
}
}
else
{
lean_object* v___x_263_; uint8_t v_tag_264_; 
lean_dec(v___y_241_);
v___x_263_ = lean_box(0);
v_tag_264_ = 0;
struct lean_results_1 _res = {v___x_263_, v_tag_264_};
return _res;
}
}
else
{
uint8_t v_tag_265_; 
v_tag_265_ = 1;
struct lean_results_1 _res = {v___y_241_, v_tag_265_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt___boxed(lean_object* v_alts_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_){
_start:
{
lean_object* v_res_275_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt(v_alts_266_, v_a_267_, v_a_268_, v_a_269_, v_a_270_, v_a_271_, v_a_272_, v_a_273_);
v_res_275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_275_, 0, _res.v0);
}
lean_dec(v_a_273_);
lean_dec_ref(v_a_272_);
lean_dec(v_a_271_);
lean_dec_ref(v_a_270_);
lean_dec_ref(v_a_269_);
lean_dec(v_a_268_);
lean_dec_ref(v_a_267_);
lean_dec_ref(v_alts_266_);
return v_res_275_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0(lean_object* v_upperBound_276_, lean_object* v_val_277_, lean_object* v_alts_278_, lean_object* v_inst_279_, lean_object* v_R_280_, lean_object* v_a_281_, lean_object* v_b_282_, lean_object* v_c_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___redArg(v_upperBound_276_, v_val_277_, v_alts_278_, v_a_281_, v_b_282_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0___boxed(lean_object* v_upperBound_294_, lean_object* v_val_295_, lean_object* v_alts_296_, lean_object* v_inst_297_, lean_object* v_R_298_, lean_object* v_a_299_, lean_object* v_b_300_, lean_object* v_c_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_){
_start:
{
lean_object* v_res_310_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt_spec__0(v_upperBound_294_, v_val_295_, v_alts_296_, v_inst_297_, v_R_298_, v_a_299_, v_b_300_, v_c_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
v_res_310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_310_, 0, _res.v0);
}
lean_dec(v___y_308_);
lean_dec_ref(v___y_307_);
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec_ref(v___y_304_);
lean_dec(v___y_303_);
lean_dec_ref(v___y_302_);
lean_dec_ref(v_alts_296_);
lean_dec(v_val_295_);
lean_dec(v_upperBound_294_);
return v_res_310_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1___redArg(lean_object* v_as_311_, size_t v_i_312_, size_t v_stop_313_, lean_object* v_b_314_, lean_object* v___y_315_){
_start:
{
uint8_t v___x_317_; 
v___x_317_ = lean_usize_dec_eq(v_i_312_, v_stop_313_);
if (v___x_317_ == 0)
{
uint8_t v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___y_321_; uint8_t v___y_322_; 
v___x_318_ = 0;
v___x_319_ = lean_array_uget_borrowed(v_as_311_, v_i_312_);
v___x_320_ = l_Lean_Compiler_LCNF_Alt_getParams(v___x_319_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_318_, v___x_320_, v___y_315_);
v___y_321_ = _res.v0;
v___y_322_ = _res.v1;
}
lean_dec_ref(v___x_320_);
if (v___y_322_ == 0)
{
lean_object* v___y_324_; 
lean_dec(v___y_321_);
switch(lean_obj_tag(v___x_319_))
{
case 0:
{
lean_object* v_code_331_; 
v_code_331_ = lean_ctor_get(v___x_319_, 2);
v___y_324_ = v_code_331_;
goto v___jp_323_;
}
case 1:
{
lean_object* v_code_332_; 
v_code_332_ = lean_ctor_get(v___x_319_, 1);
v___y_324_ = v_code_332_;
goto v___jp_323_;
}
case 2:
{
lean_object* v_code_333_; 
v_code_333_ = lean_ctor_get(v___x_319_, 0);
v___y_324_ = v_code_333_;
goto v___jp_323_;
}
default: LEAN_UNREACHABLE();
}
v___jp_323_:
{
lean_object* v___y_325_; uint8_t v___y_326_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_318_, v___y_324_, v___y_315_);
v___y_325_ = _res.v0;
v___y_326_ = _res.v1;
}
if (v___y_326_ == 0)
{
size_t v___x_327_; size_t v___x_328_; 
v___x_327_ = ((size_t)1ULL);
v___x_328_ = lean_usize_add(v_i_312_, v___x_327_);
v_i_312_ = v___x_328_;
v_b_314_ = v___y_325_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_325_, v___y_326_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_321_, v___y_322_};
return _res;
}
}
else
{
uint8_t v_tag_334_; 
v_tag_334_ = 0;
struct lean_results_1 _res = {v_b_314_, v_tag_334_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1___redArg___boxed(lean_object* v_as_335_, lean_object* v_i_336_, lean_object* v_stop_337_, lean_object* v_b_338_, lean_object* v___y_339_, lean_object* v___y_340_){
_start:
{
size_t v_i_boxed_341_; size_t v_stop_boxed_342_; lean_object* v_res_343_; 
v_i_boxed_341_ = lean_unbox_usize(v_i_336_);
lean_dec(v_i_336_);
v_stop_boxed_342_ = lean_unbox_usize(v_stop_337_);
lean_dec(v_stop_337_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1___redArg(v_as_335_, v_i_boxed_341_, v_stop_boxed_342_, v_b_338_, v___y_339_);
v_res_343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_343_, 0, _res.v0);
}
lean_dec(v___y_339_);
lean_dec_ref(v_as_335_);
return v_res_343_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__0(lean_object* v_fst_344_, lean_object* v_as_345_, size_t v_sz_346_, size_t v_i_347_, lean_object* v_b_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_){
_start:
{
lean_object* v_a_358_; uint8_t v___x_363_; 
v___x_363_ = lean_usize_dec_lt(v_i_347_, v_sz_346_);
if (v___x_363_ == 0)
{
uint8_t v_tag_364_; 
lean_dec_ref(v_fst_344_);
v_tag_364_ = 0;
struct lean_results_1 _res = {v_b_348_, v_tag_364_};
return _res;
}
else
{
lean_object* v_fst_365_; lean_object* v_snd_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_395_; 
v_fst_365_ = lean_ctor_get(v_b_348_, 0);
v_snd_366_ = lean_ctor_get(v_b_348_, 1);
v_isSharedCheck_395_ = !lean_is_exclusive(v_b_348_);
if (v_isSharedCheck_395_ == 0)
{
v___x_368_ = v_b_348_;
v_isShared_369_ = v_isSharedCheck_395_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_snd_366_);
lean_inc(v_fst_365_);
lean_dec(v_b_348_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_395_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v_a_370_; lean_object* v___y_376_; uint8_t v___y_377_; 
v_a_370_ = lean_array_uget_borrowed(v_as_345_, v_i_347_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_hasNoUsedParams(v_a_370_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_);
v___y_376_ = _res.v0;
v___y_377_ = _res.v1;
}
if (v___y_377_ == 0)
{
uint8_t v___x_378_; 
v___x_378_ = lean_unbox(v___y_376_);
lean_dec(v___y_376_);
if (v___x_378_ == 0)
{
goto v___jp_371_;
}
else
{
uint8_t v___x_379_; lean_object* v___y_381_; lean_object* v___y_382_; lean_object* v___y_387_; 
v___x_379_ = 0;
switch(lean_obj_tag(v_a_370_))
{
case 0:
{
lean_object* v_code_391_; 
v_code_391_ = lean_ctor_get(v_a_370_, 2);
lean_inc_ref(v_code_391_);
v___y_387_ = v_code_391_;
goto v___jp_386_;
}
case 1:
{
lean_object* v_code_392_; 
v_code_392_ = lean_ctor_get(v_a_370_, 1);
lean_inc_ref(v_code_392_);
v___y_387_ = v_code_392_;
goto v___jp_386_;
}
case 2:
{
lean_object* v_code_393_; 
v_code_393_ = lean_ctor_get(v_a_370_, 0);
lean_inc_ref(v_code_393_);
v___y_387_ = v_code_393_;
goto v___jp_386_;
}
default: LEAN_UNREACHABLE();
}
v___jp_380_:
{
uint8_t v___x_383_; 
v___x_383_ = l_Lean_Compiler_LCNF_Code_alphaEqv(v___x_379_, v___y_381_, v___y_382_);
if (v___x_383_ == 0)
{
goto v___jp_371_;
}
else
{
lean_object* v___x_384_; lean_object* v___x_385_; 
lean_del_object(v___x_368_);
lean_inc(v_a_370_);
v___x_384_ = lean_array_push(v_snd_366_, v_a_370_);
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v_fst_365_);
lean_ctor_set(v___x_385_, 1, v___x_384_);
v_a_358_ = v___x_385_;
goto v___jp_357_;
}
}
v___jp_386_:
{
switch(lean_ptr_tag(v_fst_344_))
{
case 0:
{
lean_object* v_code_388_; 
v_code_388_ = lean_ctor_get(v_fst_344_, 2);
lean_inc_ref(v_code_388_);
v___y_381_ = v___y_387_;
v___y_382_ = v_code_388_;
goto v___jp_380_;
}
case 1:
{
lean_object* v_code_389_; 
v_code_389_ = lean_ctor_get(v_fst_344_, 1);
lean_inc_ref(v_code_389_);
v___y_381_ = v___y_387_;
v___y_382_ = v_code_389_;
goto v___jp_380_;
}
case 2:
{
lean_object* v_code_390_; 
v_code_390_ = lean_ctor_get(v_fst_344_, 0);
lean_inc_ref(v_code_390_);
v___y_381_ = v___y_387_;
v___y_382_ = v_code_390_;
goto v___jp_380_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
else
{
uint8_t v_tag_394_; 
lean_del_object(v___x_368_);
lean_dec(v_snd_366_);
lean_dec(v_fst_365_);
lean_dec_ref(v_fst_344_);
v_tag_394_ = 1;
struct lean_results_1 _res = {v___y_376_, v_tag_394_};
return _res;
}
v___jp_371_:
{
lean_object* v___x_372_; lean_object* v___x_374_; 
lean_inc(v_a_370_);
v___x_372_ = lean_array_push(v_fst_365_, v_a_370_);
if (v_isShared_369_ == 0)
{
lean_ctor_set(v___x_368_, 0, v___x_372_);
v___x_374_ = v___x_368_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_372_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v_snd_366_);
v___x_374_ = v_reuseFailAlloc_375_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
v_a_358_ = v___x_374_;
goto v___jp_357_;
}
}
}
}
v___jp_357_:
{
size_t v___x_359_; size_t v___x_360_; 
v___x_359_ = ((size_t)1ULL);
v___x_360_ = lean_usize_add(v_i_347_, v___x_359_);
v_i_347_ = v___x_360_;
v_b_348_ = v_a_358_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__0___boxed(lean_object* v_fst_396_, lean_object* v_as_397_, lean_object* v_sz_398_, lean_object* v_i_399_, lean_object* v_b_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
size_t v_sz_boxed_409_; size_t v_i_boxed_410_; lean_object* v_res_411_; 
v_sz_boxed_409_ = lean_unbox_usize(v_sz_398_);
lean_dec(v_sz_398_);
v_i_boxed_410_ = lean_unbox_usize(v_i_399_);
lean_dec(v_i_399_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__0(v_fst_396_, v_as_397_, v_sz_boxed_409_, v_i_boxed_410_, v_b_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_);
v_res_411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_411_, 0, _res.v0);
}
lean_dec(v___y_407_);
lean_dec_ref(v___y_406_);
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec_ref(v___y_403_);
lean_dec(v___y_402_);
lean_dec_ref(v___y_401_);
lean_dec_ref(v_as_397_);
return v_res_411_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addDefaultAlt(lean_object* v_alts_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; uint8_t v___x_427_; 
v___x_425_ = lean_array_get_size(v_alts_416_);
v___x_426_ = lean_unsigned_to_nat(1u);
v___x_427_ = lean_nat_dec_le(v___x_425_, v___x_426_);
if (v___x_427_ == 0)
{
lean_object* v___y_428_; uint8_t v___y_429_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_DefaultAlt_0__Lean_Compiler_LCNF_Simp_addDefaultAlt_chooseRootAlt(v_alts_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_428_ = _res.v0;
v___y_429_ = _res.v1;
}
if (v___y_429_ == 0)
{
if (lean_obj_tag(v___y_428_) == 1)
{
lean_object* v_val_430_; lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_473_; 
v_val_430_ = lean_ctor_get(v___y_428_, 0);
v_isSharedCheck_473_ = !lean_is_exclusive(v___y_428_);
if (v_isSharedCheck_473_ == 0)
{
v___x_432_ = v___y_428_;
v_isShared_433_ = v_isSharedCheck_473_;
goto v_resetjp_431_;
}
else
{
lean_inc(v_val_430_);
lean_dec(v___y_428_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_473_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
lean_object* v_fst_434_; lean_object* v_snd_435_; lean_object* v___x_436_; lean_object* v___x_437_; size_t v_sz_438_; size_t v___x_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
v_fst_434_ = lean_ctor_get(v_val_430_, 0);
lean_inc_n(v_fst_434_, 2);
v_snd_435_ = lean_ctor_get(v_val_430_, 1);
lean_inc(v_snd_435_);
lean_dec(v_val_430_);
v___x_436_ = lean_unsigned_to_nat(0u);
v___x_437_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_addDefaultAlt___closed__1));
v_sz_438_ = lean_array_size(v_snd_435_);
v___x_439_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__0(v_fst_434_, v_snd_435_, v_sz_438_, v___x_439_, v___x_437_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
lean_dec(v_snd_435_);
if (v___y_441_ == 0)
{
lean_object* v_fst_442_; lean_object* v_snd_443_; lean_object* v___y_445_; lean_object* v___x_455_; uint8_t v___x_456_; 
v_fst_442_ = lean_ctor_get(v___y_440_, 0);
lean_inc(v_fst_442_);
v_snd_443_ = lean_ctor_get(v___y_440_, 1);
lean_inc(v_snd_443_);
lean_dec(v___y_440_);
v___x_455_ = lean_array_get_size(v_snd_443_);
v___x_456_ = lean_nat_dec_eq(v___x_455_, v___x_436_);
if (v___x_456_ == 0)
{
lean_object* v___y_457_; uint8_t v___y_458_; 
lean_dec_ref(v_alts_416_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v_a_418_);
v___y_457_ = _res.v0;
v___y_458_ = _res.v1;
}
if (v___y_458_ == 0)
{
uint8_t v___x_459_; lean_object* v___x_460_; lean_object* v___y_461_; uint8_t v___y_462_; 
lean_dec(v___y_457_);
v___x_459_ = 0;
v___x_460_ = l_Lean_Compiler_LCNF_Alt_getParams(v_fst_434_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_459_, v___x_460_, v_a_421_);
v___y_461_ = _res.v0;
v___y_462_ = _res.v1;
}
lean_dec_ref(v___x_460_);
if (v___y_462_ == 0)
{
uint8_t v___x_463_; 
lean_dec(v___y_461_);
v___x_463_ = lean_nat_dec_lt(v___x_436_, v___x_455_);
if (v___x_463_ == 0)
{
lean_dec(v_snd_443_);
goto v___jp_451_;
}
else
{
lean_object* v___x_464_; size_t v___x_465_; lean_object* v___y_466_; uint8_t v___y_467_; 
v___x_464_ = lean_box(0);
v___x_465_ = lean_usize_of_nat(v___x_455_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1___redArg(v_snd_443_, v___x_439_, v___x_465_, v___x_464_, v_a_421_);
v___y_466_ = _res.v0;
v___y_467_ = _res.v1;
}
lean_dec(v_snd_443_);
if (v___y_467_ == 0)
{
lean_dec(v___y_466_);
goto v___jp_451_;
}
else
{
uint8_t v_tag_468_; 
lean_dec(v_fst_442_);
lean_dec(v_fst_434_);
lean_del_object(v___x_432_);
v_tag_468_ = 1;
struct lean_results_1 _res = {v___y_466_, v_tag_468_};
return _res;
}
}
}
else
{
uint8_t v_tag_469_; 
lean_dec(v_snd_443_);
lean_dec(v_fst_442_);
lean_dec(v_fst_434_);
lean_del_object(v___x_432_);
v_tag_469_ = 1;
struct lean_results_1 _res = {v___y_461_, v_tag_469_};
return _res;
}
}
else
{
uint8_t v_tag_470_; 
lean_dec(v_snd_443_);
lean_dec(v_fst_442_);
lean_dec(v_fst_434_);
lean_del_object(v___x_432_);
v_tag_470_ = 1;
struct lean_results_1 _res = {v___y_457_, v_tag_470_};
return _res;
}
}
else
{
uint8_t v_tag_471_; 
lean_dec(v_snd_443_);
lean_dec(v_fst_442_);
lean_dec(v_fst_434_);
lean_del_object(v___x_432_);
v_tag_471_ = 0;
struct lean_results_1 _res = {v_alts_416_, v_tag_471_};
return _res;
}
v___jp_444_:
{
lean_object* v___x_447_; 
if (v_isShared_433_ == 0)
{
lean_ctor_set_tag(v___x_432_, 2);
lean_ctor_set(v___x_432_, 0, v___y_445_);
v___x_447_ = v___x_432_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_450_; 
v_reuseFailAlloc_450_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_450_, 0, v___y_445_);
v___x_447_ = v_reuseFailAlloc_450_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
lean_object* v___x_448_; uint8_t v_tag_449_; 
v___x_448_ = lean_array_push(v_fst_442_, v___x_447_);
v_tag_449_ = 0;
struct lean_results_1 _res = {v___x_448_, v_tag_449_};
return _res;
}
}
v___jp_451_:
{
switch(lean_obj_tag(v_fst_434_))
{
case 0:
{
lean_object* v_code_452_; 
v_code_452_ = lean_ctor_get(v_fst_434_, 2);
lean_inc_ref(v_code_452_);
lean_dec_ref_known(v_fst_434_, 3);
v___y_445_ = v_code_452_;
goto v___jp_444_;
}
case 1:
{
lean_object* v_code_453_; 
v_code_453_ = lean_ctor_get(v_fst_434_, 1);
lean_inc_ref(v_code_453_);
lean_dec_ref_known(v_fst_434_, 2);
v___y_445_ = v_code_453_;
goto v___jp_444_;
}
case 2:
{
lean_object* v_code_454_; 
v_code_454_ = lean_ctor_get(v_fst_434_, 0);
lean_inc_ref(v_code_454_);
lean_dec_ref_known(v_fst_434_, 1);
v___y_445_ = v_code_454_;
goto v___jp_444_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
uint8_t v_tag_472_; 
lean_dec(v_fst_434_);
lean_del_object(v___x_432_);
lean_dec_ref(v_alts_416_);
v_tag_472_ = 1;
struct lean_results_1 _res = {v___y_440_, v_tag_472_};
return _res;
}
}
}
else
{
uint8_t v_tag_474_; 
lean_dec(v___y_428_);
v_tag_474_ = 0;
struct lean_results_1 _res = {v_alts_416_, v_tag_474_};
return _res;
}
}
else
{
uint8_t v_tag_475_; 
lean_dec_ref(v_alts_416_);
v_tag_475_ = 1;
struct lean_results_1 _res = {v___y_428_, v_tag_475_};
return _res;
}
}
else
{
uint8_t v_tag_476_; 
v_tag_476_ = 0;
struct lean_results_1 _res = {v_alts_416_, v_tag_476_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addDefaultAlt___boxed(lean_object* v_alts_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_){
_start:
{
lean_object* v_res_486_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addDefaultAlt(v_alts_477_, v_a_478_, v_a_479_, v_a_480_, v_a_481_, v_a_482_, v_a_483_, v_a_484_);
v_res_486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_486_, 0, _res.v0);
}
lean_dec(v_a_484_);
lean_dec_ref(v_a_483_);
lean_dec(v_a_482_);
lean_dec_ref(v_a_481_);
lean_dec_ref(v_a_480_);
lean_dec(v_a_479_);
lean_dec_ref(v_a_478_);
return v_res_486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1(lean_object* v_as_487_, size_t v_i_488_, size_t v_stop_489_, lean_object* v_b_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1___redArg(v_as_487_, v_i_488_, v_stop_489_, v_b_490_, v___y_495_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1___boxed(lean_object* v_as_501_, lean_object* v_i_502_, lean_object* v_stop_503_, lean_object* v_b_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_){
_start:
{
size_t v_i_boxed_513_; size_t v_stop_boxed_514_; lean_object* v_res_515_; 
v_i_boxed_513_ = lean_unbox_usize(v_i_502_);
lean_dec(v_i_502_);
v_stop_boxed_514_ = lean_unbox_usize(v_stop_503_);
lean_dec(v_stop_503_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Simp_addDefaultAlt_spec__1(v_as_501_, v_i_boxed_513_, v_stop_boxed_514_, v_b_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
v_res_515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_515_, 0, _res.v0);
}
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec(v___y_509_);
lean_dec_ref(v___y_508_);
lean_dec_ref(v___y_507_);
lean_dec(v___y_506_);
lean_dec_ref(v___y_505_);
lean_dec_ref(v_as_501_);
return v_res_515_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_Used(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_DefaultAlt(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_Used(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Simp_DefaultAlt(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Simp_Used(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Simp_DefaultAlt(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Simp_Used(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_DefaultAlt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Simp_DefaultAlt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Simp_DefaultAlt(builtin);
}
#ifdef __cplusplus
}
#endif
