// Lean compiler output
// Module: Lean.DeclarationRange
// Imports: public import Lean.MonadEnv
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_isAuxRecursor(lean_object*, lean_object*);
uint8_t l_Lean_isNoConfusion(lean_object*, lean_object*);
uint8_t l_Lean_MapDeclarationExtension_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_isRec___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_3757377111____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_3757377111____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_builtinDeclRanges;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value;
static const lean_array_object l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DeclarationRange_0__Lean_initFn___closed__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn___closed__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DeclarationRange_0__Lean_initFn___closed__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DeclarationRange_0__Lean_initFn___closed__1_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn___closed__1_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DeclarationRange_0__Lean_initFn___closed__1_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DeclarationRange_0__Lean_initFn___closed__2_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "declRangeExt"};
static const lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn___closed__2_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DeclarationRange_0__Lean_initFn___closed__2_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DeclarationRange_0__Lean_initFn___closed__3_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DeclarationRange_0__Lean_initFn___closed__1_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DeclarationRange_0__Lean_initFn___closed__3_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DeclarationRange_0__Lean_initFn___closed__3_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_DeclarationRange_0__Lean_initFn___closed__2_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(6, 115, 220, 233, 41, 110, 120, 18)}};
static const lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn___closed__3_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DeclarationRange_0__Lean_initFn___closed__3_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DeclarationRange_0__Lean_initFn___closed__4_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 3}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn___closed__4_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DeclarationRange_0__Lean_initFn___closed__4_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_declRangeExt;
LEAN_EXPORT struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addBuiltinDeclarationRanges___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__1___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_findDeclarationRanges_x3f___redArg___lam__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_3757377111____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; uint8_t v_tag_4_; 
v___x_2_ = lean_box(1);
v___x_3_ = lean_st_mk_ref(v___x_2_);
v_tag_4_ = 0;
struct lean_results_1 _res = {v___x_3_, v_tag_4_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_3757377111____hygCtx___hyg_2____boxed(lean_object* v_a_5_){
_start:
{
lean_object* v_res_6_; 
{
struct lean_results_1 _res = l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_3757377111____hygCtx___hyg_2_();
v_res_6_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6_, 0, _res.v0);
}
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_init_7_, lean_object* v_x_8_){
_start:
{
if (!lean_is_scalar(v_x_8_))
{
lean_object* v_k_9_; lean_object* v_v_10_; lean_object* v_l_11_; lean_object* v_r_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v_k_9_ = lean_ctor_get(v_x_8_, 1);
v_v_10_ = lean_ctor_get(v_x_8_, 2);
v_l_11_ = lean_ctor_get(v_x_8_, 3);
v_r_12_ = lean_ctor_get(v_x_8_, 4);
v___x_13_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0_spec__0(v_init_7_, v_l_11_);
lean_inc(v_v_10_);
lean_inc(v_k_9_);
v___x_14_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_14_, 0, v_k_9_);
lean_ctor_set(v___x_14_, 1, v_v_10_);
v___x_15_ = lean_array_push(v___x_13_, v___x_14_);
v_init_7_ = v___x_15_;
v_x_8_ = v_r_12_;
goto _start;
}
else
{
return v_init_7_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_init_17_, lean_object* v_x_18_){
_start:
{
lean_object* v_res_19_; 
v_res_19_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0_spec__0(v_init_17_, v_x_18_);
lean_dec(v_x_18_);
return v_res_19_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_(lean_object* v_x_24_, lean_object* v_s_25_){
_start:
{
lean_object* v___x_26_; lean_object* v_ents_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_26_ = ((lean_object*)(l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_));
v_ents_27_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0_spec__0(v___x_26_, v_s_25_);
v___x_28_ = ((lean_object*)(l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0___closed__1_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_));
lean_inc_ref(v_ents_27_);
v___x_29_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
lean_ctor_set(v___x_29_, 1, v_ents_27_);
lean_ctor_set(v___x_29_, 2, v_ents_27_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2____boxed(lean_object* v_x_30_, lean_object* v_s_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l___private_Lean_DeclarationRange_0__Lean_initFn___lam__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_(v_x_30_, v_s_31_);
lean_dec(v_s_31_);
lean_dec_ref(v_x_30_);
return v_res_32_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_42_; lean_object* v___x_43_; lean_object* v___x_44_; uint8_t v___x_45_; 
v___f_42_ = ((lean_object*)(l___private_Lean_DeclarationRange_0__Lean_initFn___closed__0_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_));
v___x_43_ = ((lean_object*)(l___private_Lean_DeclarationRange_0__Lean_initFn___closed__3_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_));
v___x_44_ = ((lean_object*)(l___private_Lean_DeclarationRange_0__Lean_initFn___closed__4_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_));
v___x_45_ = 0;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_43_, v___x_44_, v___x_45_, v___f_42_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2____boxed(lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
{
struct lean_results_1 _res = l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2_();
v_res_49_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_49_, 0, _res.v0);
}
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0(lean_object* v_init_50_, lean_object* v_t_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0_spec__0(v_init_50_, v_t_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0___boxed(lean_object* v_init_53_, lean_object* v_t_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2__spec__0(v_init_53_, v_t_54_);
lean_dec(v_t_54_);
return v_res_55_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object* v_declName_56_, lean_object* v_declRanges_57_){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; uint8_t v_tag_63_; 
v___x_59_ = l_Lean_builtinDeclRanges;
v___x_60_ = lean_st_ref_take(v___x_59_);
v___x_61_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_declName_56_, v_declRanges_57_, v___x_60_);
v___x_62_ = lean_st_ref_put(v___x_59_, v___x_61_);
v_tag_63_ = 0;
struct lean_results_1 _res = {v___x_62_, v_tag_63_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addBuiltinDeclarationRanges___boxed(lean_object* v_declName_64_, lean_object* v_declRanges_65_, lean_object* v_a_66_){
_start:
{
lean_object* v_res_67_; 
{
struct lean_results_1 _res = l_Lean_addBuiltinDeclarationRanges(v_declName_64_, v_declRanges_65_);
v_res_67_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_67_, 0, _res.v0);
}
return v_res_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___redArg___lam__0(lean_object* v___x_68_, lean_object* v_declName_69_, lean_object* v_declRanges_70_, uint8_t v___x_71_, lean_object* v_env_72_){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_68_, v_env_72_, v_declName_69_, v_declRanges_70_, v___x_71_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___redArg___lam__0___boxed(lean_object* v___x_74_, lean_object* v_declName_75_, lean_object* v_declRanges_76_, lean_object* v___x_77_, lean_object* v_env_78_){
_start:
{
uint8_t v___x_65__boxed_79_; lean_object* v_res_80_; 
v___x_65__boxed_79_ = lean_unbox(v___x_77_);
v_res_80_ = l_Lean_addDeclarationRanges___redArg___lam__0(v___x_74_, v_declName_75_, v_declRanges_76_, v___x_65__boxed_79_, v_env_78_);
return v_res_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___redArg___lam__1(lean_object* v_declName_81_, lean_object* v_declRanges_82_, lean_object* v_modifyEnv_83_, lean_object* v_toPure_84_, lean_object* v_____do__lift_85_){
_start:
{
lean_object* v___x_86_; lean_object* v___x_87_; uint8_t v___x_88_; 
v___x_86_ = l_Lean_declRangeExt;
v___x_87_ = lean_box(1);
lean_inc(v_declName_81_);
v___x_88_ = l_Lean_MapDeclarationExtension_contains___redArg(v___x_86_, v_____do__lift_85_, v_declName_81_, v___x_87_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; lean_object* v___f_90_; lean_object* v___x_91_; 
lean_dec(v_toPure_84_);
v___x_89_ = lean_box(v___x_88_);
v___f_90_ = lean_alloc_closure((void*)(l_Lean_addDeclarationRanges___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_90_, 0, v___x_86_);
lean_closure_set(v___f_90_, 1, v_declName_81_);
lean_closure_set(v___f_90_, 2, v_declRanges_82_);
lean_closure_set(v___f_90_, 3, v___x_89_);
v___x_91_ = lean_apply_1(v_modifyEnv_83_, v___f_90_);
return v___x_91_;
}
else
{
lean_object* v___x_92_; lean_object* v___x_93_; 
lean_dec(v_modifyEnv_83_);
lean_dec_ref(v_declRanges_82_);
lean_dec(v_declName_81_);
v___x_92_ = lean_box(0);
v___x_93_ = lean_apply_2(v_toPure_84_, lean_box(0), v___x_92_);
return v___x_93_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___redArg___lam__1___boxed(lean_object* v_declName_94_, lean_object* v_declRanges_95_, lean_object* v_modifyEnv_96_, lean_object* v_toPure_97_, lean_object* v_____do__lift_98_){
_start:
{
lean_object* v_res_99_; 
v_res_99_ = l_Lean_addDeclarationRanges___redArg___lam__1(v_declName_94_, v_declRanges_95_, v_modifyEnv_96_, v_toPure_97_, v_____do__lift_98_);
lean_dec_ref(v_____do__lift_98_);
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___redArg(lean_object* v_inst_100_, lean_object* v_inst_101_, lean_object* v_declName_102_, lean_object* v_declRanges_103_){
_start:
{
lean_object* v_toApplicative_104_; lean_object* v_toBind_105_; lean_object* v_toPure_106_; uint8_t v___x_107_; 
v_toApplicative_104_ = lean_ctor_get(v_inst_100_, 0);
lean_inc_ref(v_toApplicative_104_);
v_toBind_105_ = lean_ctor_get(v_inst_100_, 1);
lean_inc(v_toBind_105_);
lean_dec_ref(v_inst_100_);
v_toPure_106_ = lean_ctor_get(v_toApplicative_104_, 1);
lean_inc(v_toPure_106_);
lean_dec_ref(v_toApplicative_104_);
v___x_107_ = l_Lean_Name_isAnonymous(v_declName_102_);
if (v___x_107_ == 0)
{
lean_object* v_getEnv_108_; lean_object* v_modifyEnv_109_; lean_object* v___f_110_; lean_object* v___x_111_; 
v_getEnv_108_ = lean_ctor_get(v_inst_101_, 0);
lean_inc(v_getEnv_108_);
v_modifyEnv_109_ = lean_ctor_get(v_inst_101_, 1);
lean_inc(v_modifyEnv_109_);
lean_dec_ref(v_inst_101_);
v___f_110_ = lean_alloc_closure((void*)(l_Lean_addDeclarationRanges___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_110_, 0, v_declName_102_);
lean_closure_set(v___f_110_, 1, v_declRanges_103_);
lean_closure_set(v___f_110_, 2, v_modifyEnv_109_);
lean_closure_set(v___f_110_, 3, v_toPure_106_);
v___x_111_ = lean_apply_4(v_toBind_105_, lean_box(0), lean_box(0), v_getEnv_108_, v___f_110_);
return v___x_111_;
}
else
{
lean_object* v___x_112_; lean_object* v___x_113_; 
lean_dec(v_toBind_105_);
lean_dec_ref(v_declRanges_103_);
lean_dec(v_declName_102_);
lean_dec_ref(v_inst_101_);
v___x_112_ = lean_box(0);
v___x_113_ = lean_apply_2(v_toPure_106_, lean_box(0), v___x_112_);
return v___x_113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges(lean_object* v_m_114_, lean_object* v_inst_115_, lean_object* v_inst_116_, lean_object* v_declName_117_, lean_object* v_declRanges_118_){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = l_Lean_addDeclarationRanges___redArg(v_inst_115_, v_inst_116_, v_declName_117_, v_declRanges_118_);
return v___x_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___redArg___lam__0(lean_object* v_____do__lift_120_, lean_object* v_declName_121_, lean_object* v_toPure_122_, lean_object* v_____do__lift_123_){
_start:
{
lean_object* v___x_124_; lean_object* v_toEnvExtension_125_; lean_object* v_asyncMode_126_; uint8_t v___x_127_; lean_object* v___x_128_; 
v___x_124_ = l_Lean_declRangeExt;
v_toEnvExtension_125_ = lean_ctor_get(v___x_124_, 0);
v_asyncMode_126_ = lean_ctor_get(v_toEnvExtension_125_, 2);
v___x_127_ = 0;
lean_inc(v_declName_121_);
v___x_128_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_124_, v_____do__lift_120_, v_declName_121_, v_asyncMode_126_, v___x_127_);
if (!lean_is_scalar(v___x_128_))
{
lean_object* v___x_132_; 
lean_dec(v_declName_121_);
v___x_132_ = lean_apply_2(v_toPure_122_, lean_box(0), v___x_128_);
return v___x_132_;
}
else
{
uint8_t v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_129_ = 1;
v___x_130_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_124_, v_____do__lift_123_, v_declName_121_, v_asyncMode_126_, v___x_129_);
v___x_131_ = lean_apply_2(v_toPure_122_, lean_box(0), v___x_130_);
return v___x_131_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___redArg___lam__0___boxed(lean_object* v_____do__lift_133_, lean_object* v_declName_134_, lean_object* v_toPure_135_, lean_object* v_____do__lift_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_Lean_findDeclarationRangesCore_x3f___redArg___lam__0(v_____do__lift_133_, v_declName_134_, v_toPure_135_, v_____do__lift_136_);
lean_dec_ref(v_____do__lift_136_);
lean_dec_ref(v_____do__lift_133_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___redArg___lam__1(lean_object* v_declName_138_, lean_object* v_toPure_139_, lean_object* v_toBind_140_, lean_object* v_getEnv_141_, lean_object* v_____do__lift_142_){
_start:
{
lean_object* v___f_143_; lean_object* v___x_144_; 
v___f_143_ = lean_alloc_closure((void*)(l_Lean_findDeclarationRangesCore_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_143_, 0, v_____do__lift_142_);
lean_closure_set(v___f_143_, 1, v_declName_138_);
lean_closure_set(v___f_143_, 2, v_toPure_139_);
v___x_144_ = lean_apply_4(v_toBind_140_, lean_box(0), lean_box(0), v_getEnv_141_, v___f_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___redArg(lean_object* v_inst_145_, lean_object* v_inst_146_, lean_object* v_declName_147_){
_start:
{
lean_object* v_toApplicative_148_; lean_object* v_toBind_149_; lean_object* v_getEnv_150_; lean_object* v_toPure_151_; lean_object* v___f_152_; lean_object* v___x_153_; 
v_toApplicative_148_ = lean_ctor_get(v_inst_145_, 0);
lean_inc_ref(v_toApplicative_148_);
v_toBind_149_ = lean_ctor_get(v_inst_145_, 1);
lean_inc_n(v_toBind_149_, 2);
lean_dec_ref(v_inst_145_);
v_getEnv_150_ = lean_ctor_get(v_inst_146_, 0);
lean_inc_n(v_getEnv_150_, 2);
lean_dec_ref(v_inst_146_);
v_toPure_151_ = lean_ctor_get(v_toApplicative_148_, 1);
lean_inc(v_toPure_151_);
lean_dec_ref(v_toApplicative_148_);
v___f_152_ = lean_alloc_closure((void*)(l_Lean_findDeclarationRangesCore_x3f___redArg___lam__1), 5, 4);
lean_closure_set(v___f_152_, 0, v_declName_147_);
lean_closure_set(v___f_152_, 1, v_toPure_151_);
lean_closure_set(v___f_152_, 2, v_toBind_149_);
lean_closure_set(v___f_152_, 3, v_getEnv_150_);
v___x_153_ = lean_apply_4(v_toBind_149_, lean_box(0), lean_box(0), v_getEnv_150_, v___f_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f(lean_object* v_m_154_, lean_object* v_inst_155_, lean_object* v_inst_156_, lean_object* v_declName_157_){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = l_Lean_findDeclarationRangesCore_x3f___redArg(v_inst_155_, v_inst_156_, v_declName_157_);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__0(lean_object* v_declName_159_, lean_object* v_toPure_160_, lean_object* v_____do__lift_161_){
_start:
{
lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_162_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_____do__lift_161_, v_declName_159_);
v___x_163_ = lean_apply_2(v_toPure_160_, lean_box(0), v___x_162_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__0___boxed(lean_object* v_declName_164_, lean_object* v_toPure_165_, lean_object* v_____do__lift_166_){
_start:
{
lean_object* v_res_167_; 
v_res_167_ = l_Lean_findDeclarationRanges_x3f___redArg___lam__0(v_declName_164_, v_toPure_165_, v_____do__lift_166_);
lean_dec(v_____do__lift_166_);
lean_dec(v_declName_164_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__1(lean_object* v___x_168_){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = lean_st_ref_get(v___x_168_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__1___boxed(lean_object* v___x_171_, lean_object* v___y_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l_Lean_findDeclarationRanges_x3f___redArg___lam__1(v___x_171_);
lean_dec(v___x_171_);
return v_res_173_;
}
}
static lean_object* _init_l_Lean_findDeclarationRanges_x3f___redArg___lam__2___closed__0(void){
_start:
{
lean_object* v___x_174_; lean_object* v___f_175_; 
v___x_174_ = l_Lean_builtinDeclRanges;
v___f_175_ = lean_alloc_closure((void*)(l_Lean_findDeclarationRanges_x3f___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_175_, 0, v___x_174_);
return v___f_175_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__2(lean_object* v_inst_176_, lean_object* v_toBind_177_, lean_object* v___f_178_, lean_object* v_toPure_179_, lean_object* v_ranges_180_){
_start:
{
if (!lean_is_scalar(v_ranges_180_))
{
lean_object* v___x_184_; 
lean_dec(v___f_178_);
lean_dec(v_toBind_177_);
lean_dec(v_inst_176_);
v___x_184_ = lean_apply_2(v_toPure_179_, lean_box(0), v_ranges_180_);
return v___x_184_;
}
else
{
lean_object* v___f_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
lean_dec(v_toPure_179_);
v___f_181_ = lean_obj_once(&l_Lean_findDeclarationRanges_x3f___redArg___lam__2___closed__0, &l_Lean_findDeclarationRanges_x3f___redArg___lam__2___closed__0_once, _init_l_Lean_findDeclarationRanges_x3f___redArg___lam__2___closed__0);
v___x_182_ = lean_apply_2(v_inst_176_, lean_box(0), v___f_181_);
v___x_183_ = lean_apply_4(v_toBind_177_, lean_box(0), lean_box(0), v___x_182_, v___f_178_);
return v___x_183_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__3(lean_object* v___f_185_, lean_object* v_ranges_186_){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = lean_apply_1(v___f_185_, v_ranges_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__5(lean_object* v_declName_188_, lean_object* v_inst_189_, lean_object* v_inst_190_, lean_object* v_toBind_191_, lean_object* v___f_192_, lean_object* v_env_193_, lean_object* v___f_194_, uint8_t v_____do__lift_195_){
_start:
{
uint8_t v___x_200_; 
lean_inc(v_declName_188_);
v___x_200_ = l_Lean_isAuxRecursor(v_env_193_, v_declName_188_);
if (v___x_200_ == 0)
{
uint8_t v___x_201_; 
lean_inc(v_declName_188_);
v___x_201_ = l_Lean_isNoConfusion(v_env_193_, v_declName_188_);
if (v___x_201_ == 0)
{
if (v_____do__lift_195_ == 0)
{
lean_object* v___x_202_; lean_object* v___x_203_; 
lean_dec(v___f_192_);
v___x_202_ = l_Lean_findDeclarationRangesCore_x3f___redArg(v_inst_189_, v_inst_190_, v_declName_188_);
v___x_203_ = lean_apply_4(v_toBind_191_, lean_box(0), lean_box(0), v___x_202_, v___f_194_);
return v___x_203_;
}
else
{
lean_dec(v___f_194_);
goto v___jp_196_;
}
}
else
{
lean_dec(v___f_194_);
goto v___jp_196_;
}
}
else
{
lean_dec(v___f_194_);
goto v___jp_196_;
}
v___jp_196_:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_197_ = l_Lean_Name_getPrefix(v_declName_188_);
lean_dec(v_declName_188_);
v___x_198_ = l_Lean_findDeclarationRangesCore_x3f___redArg(v_inst_189_, v_inst_190_, v___x_197_);
v___x_199_ = lean_apply_4(v_toBind_191_, lean_box(0), lean_box(0), v___x_198_, v___f_192_);
return v___x_199_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__5___boxed(lean_object* v_declName_204_, lean_object* v_inst_205_, lean_object* v_inst_206_, lean_object* v_toBind_207_, lean_object* v___f_208_, lean_object* v_env_209_, lean_object* v___f_210_, lean_object* v_____do__lift_211_){
_start:
{
uint8_t v_____do__lift_252__boxed_212_; lean_object* v_res_213_; 
v_____do__lift_252__boxed_212_ = lean_unbox(v_____do__lift_211_);
v_res_213_ = l_Lean_findDeclarationRanges_x3f___redArg___lam__5(v_declName_204_, v_inst_205_, v_inst_206_, v_toBind_207_, v___f_208_, v_env_209_, v___f_210_, v_____do__lift_252__boxed_212_);
lean_dec_ref(v_env_209_);
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg___lam__4(lean_object* v_declName_214_, lean_object* v_inst_215_, lean_object* v_inst_216_, lean_object* v_toBind_217_, lean_object* v___f_218_, lean_object* v___f_219_, lean_object* v_env_220_){
_start:
{
lean_object* v___f_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
lean_inc(v_toBind_217_);
lean_inc_ref(v_inst_216_);
lean_inc_ref(v_inst_215_);
lean_inc(v_declName_214_);
v___f_221_ = lean_alloc_closure((void*)(l_Lean_findDeclarationRanges_x3f___redArg___lam__5___boxed), 8, 7);
lean_closure_set(v___f_221_, 0, v_declName_214_);
lean_closure_set(v___f_221_, 1, v_inst_215_);
lean_closure_set(v___f_221_, 2, v_inst_216_);
lean_closure_set(v___f_221_, 3, v_toBind_217_);
lean_closure_set(v___f_221_, 4, v___f_218_);
lean_closure_set(v___f_221_, 5, v_env_220_);
lean_closure_set(v___f_221_, 6, v___f_219_);
v___x_222_ = l_Lean_isRec___redArg(v_inst_215_, v_inst_216_, v_declName_214_);
v___x_223_ = lean_apply_4(v_toBind_217_, lean_box(0), lean_box(0), v___x_222_, v___f_221_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___redArg(lean_object* v_inst_224_, lean_object* v_inst_225_, lean_object* v_inst_226_, lean_object* v_declName_227_){
_start:
{
lean_object* v_toApplicative_228_; lean_object* v_toBind_229_; lean_object* v_getEnv_230_; lean_object* v_toPure_231_; lean_object* v___f_232_; lean_object* v___f_233_; lean_object* v___f_234_; lean_object* v___f_235_; lean_object* v___x_236_; 
v_toApplicative_228_ = lean_ctor_get(v_inst_224_, 0);
v_toBind_229_ = lean_ctor_get(v_inst_224_, 1);
lean_inc_n(v_toBind_229_, 3);
v_getEnv_230_ = lean_ctor_get(v_inst_225_, 0);
lean_inc(v_getEnv_230_);
v_toPure_231_ = lean_ctor_get(v_toApplicative_228_, 1);
lean_inc_n(v_toPure_231_, 2);
lean_inc(v_declName_227_);
v___f_232_ = lean_alloc_closure((void*)(l_Lean_findDeclarationRanges_x3f___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_232_, 0, v_declName_227_);
lean_closure_set(v___f_232_, 1, v_toPure_231_);
v___f_233_ = lean_alloc_closure((void*)(l_Lean_findDeclarationRanges_x3f___redArg___lam__2), 5, 4);
lean_closure_set(v___f_233_, 0, v_inst_226_);
lean_closure_set(v___f_233_, 1, v_toBind_229_);
lean_closure_set(v___f_233_, 2, v___f_232_);
lean_closure_set(v___f_233_, 3, v_toPure_231_);
v___f_234_ = lean_alloc_closure((void*)(l_Lean_findDeclarationRanges_x3f___redArg___lam__3), 2, 1);
lean_closure_set(v___f_234_, 0, v___f_233_);
lean_inc_ref(v___f_234_);
v___f_235_ = lean_alloc_closure((void*)(l_Lean_findDeclarationRanges_x3f___redArg___lam__4), 7, 6);
lean_closure_set(v___f_235_, 0, v_declName_227_);
lean_closure_set(v___f_235_, 1, v_inst_224_);
lean_closure_set(v___f_235_, 2, v_inst_225_);
lean_closure_set(v___f_235_, 3, v_toBind_229_);
lean_closure_set(v___f_235_, 4, v___f_234_);
lean_closure_set(v___f_235_, 5, v___f_234_);
v___x_236_ = lean_apply_4(v_toBind_229_, lean_box(0), lean_box(0), v_getEnv_230_, v___f_235_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f(lean_object* v_m_237_, lean_object* v_inst_238_, lean_object* v_inst_239_, lean_object* v_inst_240_, lean_object* v_declName_241_){
_start:
{
lean_object* v___x_242_; 
v___x_242_ = l_Lean_findDeclarationRanges_x3f___redArg(v_inst_238_, v_inst_239_, v_inst_240_, v_declName_241_);
return v___x_242_;
}
}
lean_object* runtime_initialize_Lean_MonadEnv(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_DeclarationRange(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_MonadEnv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_3757377111____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_builtinDeclRanges = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_builtinDeclRanges);
lean_dec_ref(res);
res = l___private_Lean_DeclarationRange_0__Lean_initFn_00___x40_Lean_DeclarationRange_1764327334____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_declRangeExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_declRangeExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_DeclarationRange(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_MonadEnv(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_DeclarationRange(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_MonadEnv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DeclarationRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_DeclarationRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_DeclarationRange(builtin);
}
#ifdef __cplusplus
}
#endif
