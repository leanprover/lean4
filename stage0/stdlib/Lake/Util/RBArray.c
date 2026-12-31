// Lean compiler output
// Module: Lake.Util.RBArray
// Imports: public import Std.Data.TreeMap.Basic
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
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___redArg(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_RBArray_empty___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_RBArray_empty___redArg___closed__0 = (const lean_object*)&l_Lake_RBArray_empty___redArg___closed__0_value;
static const lean_ctor_object l_Lake_RBArray_empty___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l_Lake_RBArray_empty___redArg___closed__0_value)}};
static const lean_object* l_Lake_RBArray_empty___redArg___closed__1 = (const lean_object*)&l_Lake_RBArray_empty___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_RBArray_empty___redArg();
LEAN_EXPORT lean_object* l_Lake_RBArray_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lake_RBArray_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_RBArray_empty___closed__0;
LEAN_EXPORT lean_object* l_Lake_RBArray_empty(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_empty___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instEmptyCollection___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instEmptyCollection(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instEmptyCollection___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_mkEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_mkEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_mkEmpty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_mkEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_RBArray_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_RBArray_isEmpty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_isEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_find_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_RBArray_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_contains___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_RBArray_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_RBArray_insert_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_RBArray_insert_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_RBArray_all___redArg___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_all___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_RBArray_all___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_RBArray_all___redArg___closed__0 = (const lean_object*)&l_Lake_RBArray_all___redArg___closed__0_value;
static const lean_closure_object l_Lake_RBArray_all___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_RBArray_all___redArg___closed__1 = (const lean_object*)&l_Lake_RBArray_all___redArg___closed__1_value;
static const lean_closure_object l_Lake_RBArray_all___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_RBArray_all___redArg___closed__2 = (const lean_object*)&l_Lake_RBArray_all___redArg___closed__2_value;
static const lean_closure_object l_Lake_RBArray_all___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_RBArray_all___redArg___closed__3 = (const lean_object*)&l_Lake_RBArray_all___redArg___closed__3_value;
static const lean_closure_object l_Lake_RBArray_all___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_RBArray_all___redArg___closed__4 = (const lean_object*)&l_Lake_RBArray_all___redArg___closed__4_value;
static const lean_closure_object l_Lake_RBArray_all___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_RBArray_all___redArg___closed__5 = (const lean_object*)&l_Lake_RBArray_all___redArg___closed__5_value;
static const lean_closure_object l_Lake_RBArray_all___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_RBArray_all___redArg___closed__6 = (const lean_object*)&l_Lake_RBArray_all___redArg___closed__6_value;
static const lean_ctor_object l_Lake_RBArray_all___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_RBArray_all___redArg___closed__0_value),((lean_object*)&l_Lake_RBArray_all___redArg___closed__1_value)}};
static const lean_object* l_Lake_RBArray_all___redArg___closed__7 = (const lean_object*)&l_Lake_RBArray_all___redArg___closed__7_value;
static const lean_ctor_object l_Lake_RBArray_all___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_RBArray_all___redArg___closed__7_value),((lean_object*)&l_Lake_RBArray_all___redArg___closed__2_value),((lean_object*)&l_Lake_RBArray_all___redArg___closed__3_value),((lean_object*)&l_Lake_RBArray_all___redArg___closed__4_value),((lean_object*)&l_Lake_RBArray_all___redArg___closed__5_value)}};
static const lean_object* l_Lake_RBArray_all___redArg___closed__8 = (const lean_object*)&l_Lake_RBArray_all___redArg___closed__8_value;
static const lean_ctor_object l_Lake_RBArray_all___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_RBArray_all___redArg___closed__8_value),((lean_object*)&l_Lake_RBArray_all___redArg___closed__6_value)}};
static const lean_object* l_Lake_RBArray_all___redArg___closed__9 = (const lean_object*)&l_Lake_RBArray_all___redArg___closed__9_value;
LEAN_EXPORT uint8_t l_Lake_RBArray_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_RBArray_all(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_RBArray_any___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_any___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_RBArray_any___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_any___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_RBArray_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldl___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldlM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldrM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_foldrM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_forM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_forIn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_forIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkRBArray___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkRBArray___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkRBArray(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_RBArray_empty___redArg(){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = ((lean_object*)(l_Lake_RBArray_empty___redArg___closed__1));
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_empty___redArg___boxed(lean_object* v___dummy_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lake_RBArray_empty___redArg();
return v_res_9_;
}
}
static lean_object* _init_l_Lake_RBArray_empty___closed__0(void){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = l_Lake_RBArray_empty___redArg();
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_empty(lean_object* v_00_u03b1_11_, lean_object* v_00_u03b2_12_, lean_object* v_cmp_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = lean_obj_once(&l_Lake_RBArray_empty___closed__0, &l_Lake_RBArray_empty___closed__0_once, _init_l_Lake_RBArray_empty___closed__0);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_empty___boxed(lean_object* v_00_u03b1_15_, lean_object* v_00_u03b2_16_, lean_object* v_cmp_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Lake_RBArray_empty(v_00_u03b1_15_, v_00_u03b2_16_, v_cmp_17_);
lean_dec_ref(v_cmp_17_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = lean_obj_once(&l_Lake_RBArray_empty___closed__0, &l_Lake_RBArray_empty___closed__0_once, _init_l_Lake_RBArray_empty___closed__0);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instEmptyCollection___redArg___boxed(lean_object* v___dummy_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l___private_Lake_Util_RBArray_0__Lake_RBArray_instEmptyCollection___redArg();
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instEmptyCollection(lean_object* v_00_u03b1_23_, lean_object* v_00_u03b2_24_, lean_object* v_cmp_25_){
_start:
{
lean_object* v___x_26_; 
v___x_26_ = lean_obj_once(&l_Lake_RBArray_empty___closed__0, &l_Lake_RBArray_empty___closed__0_once, _init_l_Lake_RBArray_empty___closed__0);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instEmptyCollection___boxed(lean_object* v_00_u03b1_27_, lean_object* v_00_u03b2_28_, lean_object* v_cmp_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l___private_Lake_Util_RBArray_0__Lake_RBArray_instEmptyCollection(v_00_u03b1_27_, v_00_u03b2_28_, v_cmp_29_);
lean_dec_ref(v_cmp_29_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_mkEmpty___redArg(lean_object* v_size_31_){
_start:
{
lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_32_ = lean_box(1);
v___x_33_ = lean_mk_empty_array_with_capacity(v_size_31_);
v___x_34_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_34_, 0, v___x_32_);
lean_ctor_set(v___x_34_, 1, v___x_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_mkEmpty___redArg___boxed(lean_object* v_size_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l_Lake_RBArray_mkEmpty___redArg(v_size_35_);
lean_dec(v_size_35_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_mkEmpty(lean_object* v_00_u03b1_37_, lean_object* v_00_u03b2_38_, lean_object* v_cmp_39_, lean_object* v_size_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lake_RBArray_mkEmpty___redArg(v_size_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_mkEmpty___boxed(lean_object* v_00_u03b1_42_, lean_object* v_00_u03b2_43_, lean_object* v_cmp_44_, lean_object* v_size_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Lake_RBArray_mkEmpty(v_00_u03b1_42_, v_00_u03b2_43_, v_cmp_44_, v_size_45_);
lean_dec(v_size_45_);
lean_dec_ref(v_cmp_44_);
return v_res_46_;
}
}
LEAN_EXPORT uint8_t l_Lake_RBArray_isEmpty___redArg(lean_object* v_self_47_){
_start:
{
lean_object* v_toArray_48_; lean_object* v___x_49_; lean_object* v___x_50_; uint8_t v___x_51_; 
v_toArray_48_ = lean_ctor_get(v_self_47_, 1);
v___x_49_ = lean_array_get_size(v_toArray_48_);
v___x_50_ = lean_unsigned_to_nat(0u);
v___x_51_ = lean_nat_dec_eq(v___x_49_, v___x_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_isEmpty___redArg___boxed(lean_object* v_self_52_){
_start:
{
uint8_t v_res_53_; lean_object* v_r_54_; 
v_res_53_ = l_Lake_RBArray_isEmpty___redArg(v_self_52_);
lean_dec_ref(v_self_52_);
v_r_54_ = lean_box(v_res_53_);
return v_r_54_;
}
}
LEAN_EXPORT uint8_t l_Lake_RBArray_isEmpty(lean_object* v_00_u03b1_55_, lean_object* v_00_u03b2_56_, lean_object* v_cmp_57_, lean_object* v_self_58_){
_start:
{
lean_object* v_toArray_59_; lean_object* v___x_60_; lean_object* v___x_61_; uint8_t v___x_62_; 
v_toArray_59_ = lean_ctor_get(v_self_58_, 1);
v___x_60_ = lean_array_get_size(v_toArray_59_);
v___x_61_ = lean_unsigned_to_nat(0u);
v___x_62_ = lean_nat_dec_eq(v___x_60_, v___x_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_isEmpty___boxed(lean_object* v_00_u03b1_63_, lean_object* v_00_u03b2_64_, lean_object* v_cmp_65_, lean_object* v_self_66_){
_start:
{
uint8_t v_res_67_; lean_object* v_r_68_; 
v_res_67_ = l_Lake_RBArray_isEmpty(v_00_u03b1_63_, v_00_u03b2_64_, v_cmp_65_, v_self_66_);
lean_dec_ref(v_self_66_);
lean_dec_ref(v_cmp_65_);
v_r_68_ = lean_box(v_res_67_);
return v_r_68_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_find_x3f___redArg(lean_object* v_cmp_69_, lean_object* v_self_70_, lean_object* v_a_71_){
_start:
{
lean_object* v_toTreeMap_72_; lean_object* v___x_73_; 
v_toTreeMap_72_ = lean_ctor_get(v_self_70_, 0);
lean_inc(v_toTreeMap_72_);
lean_dec_ref(v_self_70_);
v___x_73_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v_cmp_69_, v_toTreeMap_72_, v_a_71_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_find_x3f(lean_object* v_00_u03b1_74_, lean_object* v_00_u03b2_75_, lean_object* v_cmp_76_, lean_object* v_self_77_, lean_object* v_a_78_){
_start:
{
lean_object* v_toTreeMap_79_; lean_object* v___x_80_; 
v_toTreeMap_79_ = lean_ctor_get(v_self_77_, 0);
lean_inc(v_toTreeMap_79_);
lean_dec_ref(v_self_77_);
v___x_80_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v_cmp_76_, v_toTreeMap_79_, v_a_78_);
return v___x_80_;
}
}
LEAN_EXPORT uint8_t l_Lake_RBArray_contains___redArg(lean_object* v_cmp_81_, lean_object* v_self_82_, lean_object* v_a_83_){
_start:
{
lean_object* v_toTreeMap_84_; uint8_t v___x_85_; 
v_toTreeMap_84_ = lean_ctor_get(v_self_82_, 0);
lean_inc(v_toTreeMap_84_);
lean_dec_ref(v_self_82_);
v___x_85_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_81_, v_a_83_, v_toTreeMap_84_);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_contains___redArg___boxed(lean_object* v_cmp_86_, lean_object* v_self_87_, lean_object* v_a_88_){
_start:
{
uint8_t v_res_89_; lean_object* v_r_90_; 
v_res_89_ = l_Lake_RBArray_contains___redArg(v_cmp_86_, v_self_87_, v_a_88_);
v_r_90_ = lean_box(v_res_89_);
return v_r_90_;
}
}
LEAN_EXPORT uint8_t l_Lake_RBArray_contains(lean_object* v_00_u03b1_91_, lean_object* v_00_u03b2_92_, lean_object* v_cmp_93_, lean_object* v_self_94_, lean_object* v_a_95_){
_start:
{
lean_object* v_toTreeMap_96_; uint8_t v___x_97_; 
v_toTreeMap_96_ = lean_ctor_get(v_self_94_, 0);
lean_inc(v_toTreeMap_96_);
lean_dec_ref(v_self_94_);
v___x_97_ = l_Std_DTreeMap_Internal_Impl_contains___redArg(v_cmp_93_, v_a_95_, v_toTreeMap_96_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_contains___boxed(lean_object* v_00_u03b1_98_, lean_object* v_00_u03b2_99_, lean_object* v_cmp_100_, lean_object* v_self_101_, lean_object* v_a_102_){
_start:
{
uint8_t v_res_103_; lean_object* v_r_104_; 
v_res_103_ = l_Lake_RBArray_contains(v_00_u03b1_98_, v_00_u03b2_99_, v_cmp_100_, v_self_101_, v_a_102_);
v_r_104_ = lean_box(v_res_103_);
return v_r_104_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_RBArray_insert_spec__1___redArg(lean_object* v_cmp_105_, lean_object* v_k_106_, lean_object* v_v_107_, lean_object* v_t_108_){
_start:
{
if (!lean_is_scalar(v_t_108_))
{
lean_object* v_size_109_; lean_object* v_k_110_; lean_object* v_v_111_; lean_object* v_l_112_; lean_object* v_r_113_; lean_object* v___x_115_; uint8_t v_isShared_116_; uint8_t v_isSharedCheck_376_; 
v_size_109_ = lean_ctor_get(v_t_108_, 0);
v_k_110_ = lean_ctor_get(v_t_108_, 1);
v_v_111_ = lean_ctor_get(v_t_108_, 2);
v_l_112_ = lean_ctor_get(v_t_108_, 3);
v_r_113_ = lean_ctor_get(v_t_108_, 4);
v_isSharedCheck_376_ = !lean_is_exclusive(v_t_108_);
if (v_isSharedCheck_376_ == 0)
{
v___x_115_ = v_t_108_;
v_isShared_116_ = v_isSharedCheck_376_;
goto v_resetjp_114_;
}
else
{
lean_inc(v_r_113_);
lean_inc(v_l_112_);
lean_inc(v_v_111_);
lean_inc(v_k_110_);
lean_inc(v_size_109_);
lean_dec(v_t_108_);
v___x_115_ = lean_box(0);
v_isShared_116_ = v_isSharedCheck_376_;
goto v_resetjp_114_;
}
v_resetjp_114_:
{
lean_object* v___x_117_; uint8_t v___x_118_; 
lean_inc_ref(v_cmp_105_);
lean_inc(v_k_110_);
lean_inc(v_k_106_);
v___x_117_ = lean_apply_2(v_cmp_105_, v_k_106_, v_k_110_);
v___x_118_ = lean_unbox(v___x_117_);
switch(v___x_118_)
{
case 0:
{
lean_object* v_impl_119_; lean_object* v___x_120_; 
lean_dec(v_size_109_);
v_impl_119_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_RBArray_insert_spec__1___redArg(v_cmp_105_, v_k_106_, v_v_107_, v_l_112_);
v___x_120_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_113_))
{
lean_object* v_size_121_; lean_object* v_size_122_; lean_object* v_k_123_; lean_object* v_v_124_; lean_object* v_l_125_; lean_object* v_r_126_; lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v_size_121_ = lean_ctor_get(v_r_113_, 0);
v_size_122_ = lean_ctor_get(v_impl_119_, 0);
v_k_123_ = lean_ctor_get(v_impl_119_, 1);
v_v_124_ = lean_ctor_get(v_impl_119_, 2);
v_l_125_ = lean_ctor_get(v_impl_119_, 3);
v_r_126_ = lean_ctor_get(v_impl_119_, 4);
lean_inc(v_r_126_);
v___x_127_ = lean_unsigned_to_nat(3u);
v___x_128_ = lean_nat_mul(v___x_127_, v_size_121_);
v___x_129_ = lean_nat_dec_lt(v___x_128_, v_size_122_);
lean_dec(v___x_128_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_133_; 
lean_dec(v_r_126_);
v___x_130_ = lean_nat_add(v___x_120_, v_size_122_);
v___x_131_ = lean_nat_add(v___x_130_, v_size_121_);
lean_dec(v___x_130_);
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 3, v_impl_119_);
lean_ctor_set(v___x_115_, 0, v___x_131_);
v___x_133_ = v___x_115_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_131_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v_impl_119_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v_r_113_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
else
{
lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_191_; 
lean_inc(v_l_125_);
lean_inc(v_v_124_);
lean_inc(v_k_123_);
lean_inc(v_size_122_);
v_isSharedCheck_191_ = !lean_is_exclusive(v_impl_119_);
if (v_isSharedCheck_191_ == 0)
{
lean_object* v_unused_192_; lean_object* v_unused_193_; lean_object* v_unused_194_; lean_object* v_unused_195_; lean_object* v_unused_196_; 
v_unused_192_ = lean_ctor_get(v_impl_119_, 4);
lean_dec(v_unused_192_);
v_unused_193_ = lean_ctor_get(v_impl_119_, 3);
lean_dec(v_unused_193_);
v_unused_194_ = lean_ctor_get(v_impl_119_, 2);
lean_dec(v_unused_194_);
v_unused_195_ = lean_ctor_get(v_impl_119_, 1);
lean_dec(v_unused_195_);
v_unused_196_ = lean_ctor_get(v_impl_119_, 0);
lean_dec(v_unused_196_);
v___x_136_ = v_impl_119_;
v_isShared_137_ = v_isSharedCheck_191_;
goto v_resetjp_135_;
}
else
{
lean_dec(v_impl_119_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_191_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v_size_138_; lean_object* v_size_139_; lean_object* v_k_140_; lean_object* v_v_141_; lean_object* v_l_142_; lean_object* v_r_143_; lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v_size_138_ = lean_ctor_get(v_l_125_, 0);
v_size_139_ = lean_ctor_get(v_r_126_, 0);
v_k_140_ = lean_ctor_get(v_r_126_, 1);
v_v_141_ = lean_ctor_get(v_r_126_, 2);
v_l_142_ = lean_ctor_get(v_r_126_, 3);
v_r_143_ = lean_ctor_get(v_r_126_, 4);
v___x_144_ = lean_unsigned_to_nat(2u);
v___x_145_ = lean_nat_mul(v___x_144_, v_size_138_);
v___x_146_ = lean_nat_dec_lt(v_size_139_, v___x_145_);
lean_dec(v___x_145_);
if (v___x_146_ == 0)
{
lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_175_; 
lean_inc(v_r_143_);
lean_inc(v_l_142_);
lean_inc(v_v_141_);
lean_inc(v_k_140_);
v_isSharedCheck_175_ = !lean_is_exclusive(v_r_126_);
if (v_isSharedCheck_175_ == 0)
{
lean_object* v_unused_176_; lean_object* v_unused_177_; lean_object* v_unused_178_; lean_object* v_unused_179_; lean_object* v_unused_180_; 
v_unused_176_ = lean_ctor_get(v_r_126_, 4);
lean_dec(v_unused_176_);
v_unused_177_ = lean_ctor_get(v_r_126_, 3);
lean_dec(v_unused_177_);
v_unused_178_ = lean_ctor_get(v_r_126_, 2);
lean_dec(v_unused_178_);
v_unused_179_ = lean_ctor_get(v_r_126_, 1);
lean_dec(v_unused_179_);
v_unused_180_ = lean_ctor_get(v_r_126_, 0);
lean_dec(v_unused_180_);
v___x_148_ = v_r_126_;
v_isShared_149_ = v_isSharedCheck_175_;
goto v_resetjp_147_;
}
else
{
lean_dec(v_r_126_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_175_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___y_153_; lean_object* v___y_154_; lean_object* v___y_155_; lean_object* v___x_163_; lean_object* v___y_165_; 
v___x_150_ = lean_nat_add(v___x_120_, v_size_122_);
lean_dec(v_size_122_);
v___x_151_ = lean_nat_add(v___x_150_, v_size_121_);
lean_dec(v___x_150_);
v___x_163_ = lean_nat_add(v___x_120_, v_size_138_);
if (!lean_is_scalar(v_l_142_))
{
lean_object* v_size_173_; 
v_size_173_ = lean_ctor_get(v_l_142_, 0);
lean_inc(v_size_173_);
v___y_165_ = v_size_173_;
goto v___jp_164_;
}
else
{
lean_object* v___x_174_; 
v___x_174_ = lean_unsigned_to_nat(0u);
v___y_165_ = v___x_174_;
goto v___jp_164_;
}
v___jp_152_:
{
lean_object* v___x_156_; lean_object* v___x_158_; 
v___x_156_ = lean_nat_add(v___y_154_, v___y_155_);
lean_dec(v___y_155_);
lean_dec(v___y_154_);
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 4, v_r_113_);
lean_ctor_set(v___x_148_, 3, v_r_143_);
lean_ctor_set(v___x_148_, 2, v_v_111_);
lean_ctor_set(v___x_148_, 1, v_k_110_);
lean_ctor_set(v___x_148_, 0, v___x_156_);
v___x_158_ = v___x_148_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v___x_156_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_162_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_162_, 3, v_r_143_);
lean_ctor_set(v_reuseFailAlloc_162_, 4, v_r_113_);
v___x_158_ = v_reuseFailAlloc_162_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
lean_object* v___x_160_; 
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 4, v___x_158_);
lean_ctor_set(v___x_136_, 3, v___y_153_);
lean_ctor_set(v___x_136_, 2, v_v_141_);
lean_ctor_set(v___x_136_, 1, v_k_140_);
lean_ctor_set(v___x_136_, 0, v___x_151_);
v___x_160_ = v___x_136_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_151_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_k_140_);
lean_ctor_set(v_reuseFailAlloc_161_, 2, v_v_141_);
lean_ctor_set(v_reuseFailAlloc_161_, 3, v___y_153_);
lean_ctor_set(v_reuseFailAlloc_161_, 4, v___x_158_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
}
v___jp_164_:
{
lean_object* v___x_166_; lean_object* v___x_168_; 
v___x_166_ = lean_nat_add(v___x_163_, v___y_165_);
lean_dec(v___y_165_);
lean_dec(v___x_163_);
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 4, v_l_142_);
lean_ctor_set(v___x_115_, 3, v_l_125_);
lean_ctor_set(v___x_115_, 2, v_v_124_);
lean_ctor_set(v___x_115_, 1, v_k_123_);
lean_ctor_set(v___x_115_, 0, v___x_166_);
v___x_168_ = v___x_115_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v_k_123_);
lean_ctor_set(v_reuseFailAlloc_172_, 2, v_v_124_);
lean_ctor_set(v_reuseFailAlloc_172_, 3, v_l_125_);
lean_ctor_set(v_reuseFailAlloc_172_, 4, v_l_142_);
v___x_168_ = v_reuseFailAlloc_172_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
lean_object* v___x_169_; 
v___x_169_ = lean_nat_add(v___x_120_, v_size_121_);
if (!lean_is_scalar(v_r_143_))
{
lean_object* v_size_170_; 
v_size_170_ = lean_ctor_get(v_r_143_, 0);
lean_inc(v_size_170_);
v___y_153_ = v___x_168_;
v___y_154_ = v___x_169_;
v___y_155_ = v_size_170_;
goto v___jp_152_;
}
else
{
lean_object* v___x_171_; 
v___x_171_ = lean_unsigned_to_nat(0u);
v___y_153_ = v___x_168_;
v___y_154_ = v___x_169_;
v___y_155_ = v___x_171_;
goto v___jp_152_;
}
}
}
}
}
else
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_186_; 
v___x_181_ = lean_nat_add(v___x_120_, v_size_122_);
lean_dec(v_size_122_);
v___x_182_ = lean_nat_add(v___x_181_, v_size_121_);
lean_dec(v___x_181_);
v___x_183_ = lean_nat_add(v___x_120_, v_size_121_);
v___x_184_ = lean_nat_add(v___x_183_, v_size_139_);
lean_dec(v___x_183_);
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 4, v_r_113_);
lean_ctor_set(v___x_136_, 3, v_r_126_);
lean_ctor_set(v___x_136_, 2, v_v_111_);
lean_ctor_set(v___x_136_, 1, v_k_110_);
lean_ctor_set(v___x_136_, 0, v___x_184_);
v___x_186_ = v___x_136_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_184_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_190_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_190_, 3, v_r_126_);
lean_ctor_set(v_reuseFailAlloc_190_, 4, v_r_113_);
v___x_186_ = v_reuseFailAlloc_190_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
lean_object* v___x_188_; 
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 4, v___x_186_);
lean_ctor_set(v___x_115_, 3, v_l_125_);
lean_ctor_set(v___x_115_, 2, v_v_124_);
lean_ctor_set(v___x_115_, 1, v_k_123_);
lean_ctor_set(v___x_115_, 0, v___x_182_);
v___x_188_ = v___x_115_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_182_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v_k_123_);
lean_ctor_set(v_reuseFailAlloc_189_, 2, v_v_124_);
lean_ctor_set(v_reuseFailAlloc_189_, 3, v_l_125_);
lean_ctor_set(v_reuseFailAlloc_189_, 4, v___x_186_);
v___x_188_ = v_reuseFailAlloc_189_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
return v___x_188_;
}
}
}
}
}
}
else
{
lean_object* v_l_197_; 
v_l_197_ = lean_ctor_get(v_impl_119_, 3);
if (!lean_is_scalar(v_l_197_))
{
lean_object* v_r_198_; lean_object* v_k_199_; lean_object* v_v_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_211_; 
lean_inc_ref(v_l_197_);
v_r_198_ = lean_ctor_get(v_impl_119_, 4);
v_k_199_ = lean_ctor_get(v_impl_119_, 1);
v_v_200_ = lean_ctor_get(v_impl_119_, 2);
v_isSharedCheck_211_ = !lean_is_exclusive(v_impl_119_);
if (v_isSharedCheck_211_ == 0)
{
lean_object* v_unused_212_; lean_object* v_unused_213_; 
v_unused_212_ = lean_ctor_get(v_impl_119_, 3);
lean_dec(v_unused_212_);
v_unused_213_ = lean_ctor_get(v_impl_119_, 0);
lean_dec(v_unused_213_);
v___x_202_ = v_impl_119_;
v_isShared_203_ = v_isSharedCheck_211_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_r_198_);
lean_inc(v_v_200_);
lean_inc(v_k_199_);
lean_dec(v_impl_119_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_211_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v___x_204_; lean_object* v___x_206_; 
v___x_204_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_198_);
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 3, v_r_198_);
lean_ctor_set(v___x_202_, 2, v_v_111_);
lean_ctor_set(v___x_202_, 1, v_k_110_);
lean_ctor_set(v___x_202_, 0, v___x_120_);
v___x_206_ = v___x_202_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_210_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_210_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_210_, 3, v_r_198_);
lean_ctor_set(v_reuseFailAlloc_210_, 4, v_r_198_);
v___x_206_ = v_reuseFailAlloc_210_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
lean_object* v___x_208_; 
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 4, v___x_206_);
lean_ctor_set(v___x_115_, 3, v_l_197_);
lean_ctor_set(v___x_115_, 2, v_v_200_);
lean_ctor_set(v___x_115_, 1, v_k_199_);
lean_ctor_set(v___x_115_, 0, v___x_204_);
v___x_208_ = v___x_115_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v___x_204_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v_k_199_);
lean_ctor_set(v_reuseFailAlloc_209_, 2, v_v_200_);
lean_ctor_set(v_reuseFailAlloc_209_, 3, v_l_197_);
lean_ctor_set(v_reuseFailAlloc_209_, 4, v___x_206_);
v___x_208_ = v_reuseFailAlloc_209_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
return v___x_208_;
}
}
}
}
else
{
lean_object* v_r_214_; 
v_r_214_ = lean_ctor_get(v_impl_119_, 4);
lean_inc(v_r_214_);
if (!lean_is_scalar(v_r_214_))
{
lean_object* v_k_215_; lean_object* v_v_216_; lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_239_; 
lean_inc(v_l_197_);
v_k_215_ = lean_ctor_get(v_impl_119_, 1);
v_v_216_ = lean_ctor_get(v_impl_119_, 2);
v_isSharedCheck_239_ = !lean_is_exclusive(v_impl_119_);
if (v_isSharedCheck_239_ == 0)
{
lean_object* v_unused_240_; lean_object* v_unused_241_; lean_object* v_unused_242_; 
v_unused_240_ = lean_ctor_get(v_impl_119_, 4);
lean_dec(v_unused_240_);
v_unused_241_ = lean_ctor_get(v_impl_119_, 3);
lean_dec(v_unused_241_);
v_unused_242_ = lean_ctor_get(v_impl_119_, 0);
lean_dec(v_unused_242_);
v___x_218_ = v_impl_119_;
v_isShared_219_ = v_isSharedCheck_239_;
goto v_resetjp_217_;
}
else
{
lean_inc(v_v_216_);
lean_inc(v_k_215_);
lean_dec(v_impl_119_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_239_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v_k_220_; lean_object* v_v_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_235_; 
v_k_220_ = lean_ctor_get(v_r_214_, 1);
v_v_221_ = lean_ctor_get(v_r_214_, 2);
v_isSharedCheck_235_ = !lean_is_exclusive(v_r_214_);
if (v_isSharedCheck_235_ == 0)
{
lean_object* v_unused_236_; lean_object* v_unused_237_; lean_object* v_unused_238_; 
v_unused_236_ = lean_ctor_get(v_r_214_, 4);
lean_dec(v_unused_236_);
v_unused_237_ = lean_ctor_get(v_r_214_, 3);
lean_dec(v_unused_237_);
v_unused_238_ = lean_ctor_get(v_r_214_, 0);
lean_dec(v_unused_238_);
v___x_223_ = v_r_214_;
v_isShared_224_ = v_isSharedCheck_235_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_v_221_);
lean_inc(v_k_220_);
lean_dec(v_r_214_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_235_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___x_225_; lean_object* v___x_227_; 
v___x_225_ = lean_unsigned_to_nat(3u);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 4, v_l_197_);
lean_ctor_set(v___x_223_, 3, v_l_197_);
lean_ctor_set(v___x_223_, 2, v_v_216_);
lean_ctor_set(v___x_223_, 1, v_k_215_);
lean_ctor_set(v___x_223_, 0, v___x_120_);
v___x_227_ = v___x_223_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_k_215_);
lean_ctor_set(v_reuseFailAlloc_234_, 2, v_v_216_);
lean_ctor_set(v_reuseFailAlloc_234_, 3, v_l_197_);
lean_ctor_set(v_reuseFailAlloc_234_, 4, v_l_197_);
v___x_227_ = v_reuseFailAlloc_234_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
lean_object* v___x_229_; 
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 4, v_l_197_);
lean_ctor_set(v___x_218_, 2, v_v_111_);
lean_ctor_set(v___x_218_, 1, v_k_110_);
lean_ctor_set(v___x_218_, 0, v___x_120_);
v___x_229_ = v___x_218_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_233_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_233_, 3, v_l_197_);
lean_ctor_set(v_reuseFailAlloc_233_, 4, v_l_197_);
v___x_229_ = v_reuseFailAlloc_233_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
lean_object* v___x_231_; 
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 4, v___x_229_);
lean_ctor_set(v___x_115_, 3, v___x_227_);
lean_ctor_set(v___x_115_, 2, v_v_221_);
lean_ctor_set(v___x_115_, 1, v_k_220_);
lean_ctor_set(v___x_115_, 0, v___x_225_);
v___x_231_ = v___x_115_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_225_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_k_220_);
lean_ctor_set(v_reuseFailAlloc_232_, 2, v_v_221_);
lean_ctor_set(v_reuseFailAlloc_232_, 3, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_232_, 4, v___x_229_);
v___x_231_ = v_reuseFailAlloc_232_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
return v___x_231_;
}
}
}
}
}
}
else
{
lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_243_ = lean_unsigned_to_nat(2u);
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 4, v_r_214_);
lean_ctor_set(v___x_115_, 3, v_impl_119_);
lean_ctor_set(v___x_115_, 0, v___x_243_);
v___x_245_ = v___x_115_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_243_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_246_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_246_, 3, v_impl_119_);
lean_ctor_set(v_reuseFailAlloc_246_, 4, v_r_214_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
}
}
}
case 1:
{
lean_object* v___x_248_; 
lean_dec(v_v_111_);
lean_dec(v_k_110_);
lean_dec_ref(v_cmp_105_);
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 2, v_v_107_);
lean_ctor_set(v___x_115_, 1, v_k_106_);
v___x_248_ = v___x_115_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v_size_109_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v_k_106_);
lean_ctor_set(v_reuseFailAlloc_249_, 2, v_v_107_);
lean_ctor_set(v_reuseFailAlloc_249_, 3, v_l_112_);
lean_ctor_set(v_reuseFailAlloc_249_, 4, v_r_113_);
v___x_248_ = v_reuseFailAlloc_249_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
return v___x_248_;
}
}
case 2:
{
lean_object* v_impl_250_; lean_object* v___x_251_; 
lean_dec(v_size_109_);
v_impl_250_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_RBArray_insert_spec__1___redArg(v_cmp_105_, v_k_106_, v_v_107_, v_r_113_);
v___x_251_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_112_))
{
lean_object* v_size_252_; lean_object* v_size_253_; lean_object* v_k_254_; lean_object* v_v_255_; lean_object* v_l_256_; lean_object* v_r_257_; lean_object* v___x_258_; lean_object* v___x_259_; uint8_t v___x_260_; 
v_size_252_ = lean_ctor_get(v_l_112_, 0);
v_size_253_ = lean_ctor_get(v_impl_250_, 0);
v_k_254_ = lean_ctor_get(v_impl_250_, 1);
v_v_255_ = lean_ctor_get(v_impl_250_, 2);
v_l_256_ = lean_ctor_get(v_impl_250_, 3);
lean_inc(v_l_256_);
v_r_257_ = lean_ctor_get(v_impl_250_, 4);
v___x_258_ = lean_unsigned_to_nat(3u);
v___x_259_ = lean_nat_mul(v___x_258_, v_size_252_);
v___x_260_ = lean_nat_dec_lt(v___x_259_, v_size_253_);
lean_dec(v___x_259_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_264_; 
lean_dec(v_l_256_);
v___x_261_ = lean_nat_add(v___x_251_, v_size_252_);
v___x_262_ = lean_nat_add(v___x_261_, v_size_253_);
lean_dec(v___x_261_);
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 4, v_impl_250_);
lean_ctor_set(v___x_115_, 0, v___x_262_);
v___x_264_ = v___x_115_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_262_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_265_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_265_, 3, v_l_112_);
lean_ctor_set(v_reuseFailAlloc_265_, 4, v_impl_250_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
return v___x_264_;
}
}
else
{
lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_320_; 
lean_inc(v_r_257_);
lean_inc(v_v_255_);
lean_inc(v_k_254_);
lean_inc(v_size_253_);
v_isSharedCheck_320_ = !lean_is_exclusive(v_impl_250_);
if (v_isSharedCheck_320_ == 0)
{
lean_object* v_unused_321_; lean_object* v_unused_322_; lean_object* v_unused_323_; lean_object* v_unused_324_; lean_object* v_unused_325_; 
v_unused_321_ = lean_ctor_get(v_impl_250_, 4);
lean_dec(v_unused_321_);
v_unused_322_ = lean_ctor_get(v_impl_250_, 3);
lean_dec(v_unused_322_);
v_unused_323_ = lean_ctor_get(v_impl_250_, 2);
lean_dec(v_unused_323_);
v_unused_324_ = lean_ctor_get(v_impl_250_, 1);
lean_dec(v_unused_324_);
v_unused_325_ = lean_ctor_get(v_impl_250_, 0);
lean_dec(v_unused_325_);
v___x_267_ = v_impl_250_;
v_isShared_268_ = v_isSharedCheck_320_;
goto v_resetjp_266_;
}
else
{
lean_dec(v_impl_250_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_320_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
lean_object* v_size_269_; lean_object* v_k_270_; lean_object* v_v_271_; lean_object* v_l_272_; lean_object* v_r_273_; lean_object* v_size_274_; lean_object* v___x_275_; lean_object* v___x_276_; uint8_t v___x_277_; 
v_size_269_ = lean_ctor_get(v_l_256_, 0);
v_k_270_ = lean_ctor_get(v_l_256_, 1);
v_v_271_ = lean_ctor_get(v_l_256_, 2);
v_l_272_ = lean_ctor_get(v_l_256_, 3);
v_r_273_ = lean_ctor_get(v_l_256_, 4);
v_size_274_ = lean_ctor_get(v_r_257_, 0);
v___x_275_ = lean_unsigned_to_nat(2u);
v___x_276_ = lean_nat_mul(v___x_275_, v_size_274_);
v___x_277_ = lean_nat_dec_lt(v_size_269_, v___x_276_);
lean_dec(v___x_276_);
if (v___x_277_ == 0)
{
lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_305_; 
lean_inc(v_r_273_);
lean_inc(v_l_272_);
lean_inc(v_v_271_);
lean_inc(v_k_270_);
v_isSharedCheck_305_ = !lean_is_exclusive(v_l_256_);
if (v_isSharedCheck_305_ == 0)
{
lean_object* v_unused_306_; lean_object* v_unused_307_; lean_object* v_unused_308_; lean_object* v_unused_309_; lean_object* v_unused_310_; 
v_unused_306_ = lean_ctor_get(v_l_256_, 4);
lean_dec(v_unused_306_);
v_unused_307_ = lean_ctor_get(v_l_256_, 3);
lean_dec(v_unused_307_);
v_unused_308_ = lean_ctor_get(v_l_256_, 2);
lean_dec(v_unused_308_);
v_unused_309_ = lean_ctor_get(v_l_256_, 1);
lean_dec(v_unused_309_);
v_unused_310_ = lean_ctor_get(v_l_256_, 0);
lean_dec(v_unused_310_);
v___x_279_ = v_l_256_;
v_isShared_280_ = v_isSharedCheck_305_;
goto v_resetjp_278_;
}
else
{
lean_dec(v_l_256_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_305_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___y_284_; lean_object* v___y_285_; lean_object* v___y_286_; lean_object* v___y_295_; 
v___x_281_ = lean_nat_add(v___x_251_, v_size_252_);
v___x_282_ = lean_nat_add(v___x_281_, v_size_253_);
lean_dec(v_size_253_);
if (!lean_is_scalar(v_l_272_))
{
lean_object* v_size_303_; 
v_size_303_ = lean_ctor_get(v_l_272_, 0);
lean_inc(v_size_303_);
v___y_295_ = v_size_303_;
goto v___jp_294_;
}
else
{
lean_object* v___x_304_; 
v___x_304_ = lean_unsigned_to_nat(0u);
v___y_295_ = v___x_304_;
goto v___jp_294_;
}
v___jp_283_:
{
lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_287_ = lean_nat_add(v___y_285_, v___y_286_);
lean_dec(v___y_286_);
lean_dec(v___y_285_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 4, v_r_257_);
lean_ctor_set(v___x_279_, 3, v_r_273_);
lean_ctor_set(v___x_279_, 2, v_v_255_);
lean_ctor_set(v___x_279_, 1, v_k_254_);
lean_ctor_set(v___x_279_, 0, v___x_287_);
v___x_289_ = v___x_279_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_k_254_);
lean_ctor_set(v_reuseFailAlloc_293_, 2, v_v_255_);
lean_ctor_set(v_reuseFailAlloc_293_, 3, v_r_273_);
lean_ctor_set(v_reuseFailAlloc_293_, 4, v_r_257_);
v___x_289_ = v_reuseFailAlloc_293_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
lean_object* v___x_291_; 
if (v_isShared_268_ == 0)
{
lean_ctor_set(v___x_267_, 4, v___x_289_);
lean_ctor_set(v___x_267_, 3, v___y_284_);
lean_ctor_set(v___x_267_, 2, v_v_271_);
lean_ctor_set(v___x_267_, 1, v_k_270_);
lean_ctor_set(v___x_267_, 0, v___x_282_);
v___x_291_ = v___x_267_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v___x_282_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v_k_270_);
lean_ctor_set(v_reuseFailAlloc_292_, 2, v_v_271_);
lean_ctor_set(v_reuseFailAlloc_292_, 3, v___y_284_);
lean_ctor_set(v_reuseFailAlloc_292_, 4, v___x_289_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
return v___x_291_;
}
}
}
v___jp_294_:
{
lean_object* v___x_296_; lean_object* v___x_298_; 
v___x_296_ = lean_nat_add(v___x_281_, v___y_295_);
lean_dec(v___y_295_);
lean_dec(v___x_281_);
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 4, v_l_272_);
lean_ctor_set(v___x_115_, 0, v___x_296_);
v___x_298_ = v___x_115_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_296_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_302_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_302_, 3, v_l_112_);
lean_ctor_set(v_reuseFailAlloc_302_, 4, v_l_272_);
v___x_298_ = v_reuseFailAlloc_302_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
lean_object* v___x_299_; 
v___x_299_ = lean_nat_add(v___x_251_, v_size_274_);
if (!lean_is_scalar(v_r_273_))
{
lean_object* v_size_300_; 
v_size_300_ = lean_ctor_get(v_r_273_, 0);
lean_inc(v_size_300_);
v___y_284_ = v___x_298_;
v___y_285_ = v___x_299_;
v___y_286_ = v_size_300_;
goto v___jp_283_;
}
else
{
lean_object* v___x_301_; 
v___x_301_ = lean_unsigned_to_nat(0u);
v___y_284_ = v___x_298_;
v___y_285_ = v___x_299_;
v___y_286_ = v___x_301_;
goto v___jp_283_;
}
}
}
}
}
else
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_315_; 
v___x_311_ = lean_nat_add(v___x_251_, v_size_252_);
v___x_312_ = lean_nat_add(v___x_311_, v_size_253_);
lean_dec(v_size_253_);
v___x_313_ = lean_nat_add(v___x_311_, v_size_269_);
lean_dec(v___x_311_);
if (v_isShared_268_ == 0)
{
lean_ctor_set(v___x_267_, 4, v_l_256_);
lean_ctor_set(v___x_267_, 3, v_l_112_);
lean_ctor_set(v___x_267_, 2, v_v_111_);
lean_ctor_set(v___x_267_, 1, v_k_110_);
lean_ctor_set(v___x_267_, 0, v___x_313_);
v___x_315_ = v___x_267_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___x_313_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_319_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_319_, 3, v_l_112_);
lean_ctor_set(v_reuseFailAlloc_319_, 4, v_l_256_);
v___x_315_ = v_reuseFailAlloc_319_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
lean_object* v___x_317_; 
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 4, v_r_257_);
lean_ctor_set(v___x_115_, 3, v___x_315_);
lean_ctor_set(v___x_115_, 2, v_v_255_);
lean_ctor_set(v___x_115_, 1, v_k_254_);
lean_ctor_set(v___x_115_, 0, v___x_312_);
v___x_317_ = v___x_115_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v___x_312_);
lean_ctor_set(v_reuseFailAlloc_318_, 1, v_k_254_);
lean_ctor_set(v_reuseFailAlloc_318_, 2, v_v_255_);
lean_ctor_set(v_reuseFailAlloc_318_, 3, v___x_315_);
lean_ctor_set(v_reuseFailAlloc_318_, 4, v_r_257_);
v___x_317_ = v_reuseFailAlloc_318_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
return v___x_317_;
}
}
}
}
}
}
else
{
lean_object* v_l_326_; 
v_l_326_ = lean_ctor_get(v_impl_250_, 3);
lean_inc(v_l_326_);
if (!lean_is_scalar(v_l_326_))
{
lean_object* v_r_327_; lean_object* v_k_328_; lean_object* v_v_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_352_; 
v_r_327_ = lean_ctor_get(v_impl_250_, 4);
v_k_328_ = lean_ctor_get(v_impl_250_, 1);
v_v_329_ = lean_ctor_get(v_impl_250_, 2);
v_isSharedCheck_352_ = !lean_is_exclusive(v_impl_250_);
if (v_isSharedCheck_352_ == 0)
{
lean_object* v_unused_353_; lean_object* v_unused_354_; 
v_unused_353_ = lean_ctor_get(v_impl_250_, 3);
lean_dec(v_unused_353_);
v_unused_354_ = lean_ctor_get(v_impl_250_, 0);
lean_dec(v_unused_354_);
v___x_331_ = v_impl_250_;
v_isShared_332_ = v_isSharedCheck_352_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_r_327_);
lean_inc(v_v_329_);
lean_inc(v_k_328_);
lean_dec(v_impl_250_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_352_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v_k_333_; lean_object* v_v_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_348_; 
v_k_333_ = lean_ctor_get(v_l_326_, 1);
v_v_334_ = lean_ctor_get(v_l_326_, 2);
v_isSharedCheck_348_ = !lean_is_exclusive(v_l_326_);
if (v_isSharedCheck_348_ == 0)
{
lean_object* v_unused_349_; lean_object* v_unused_350_; lean_object* v_unused_351_; 
v_unused_349_ = lean_ctor_get(v_l_326_, 4);
lean_dec(v_unused_349_);
v_unused_350_ = lean_ctor_get(v_l_326_, 3);
lean_dec(v_unused_350_);
v_unused_351_ = lean_ctor_get(v_l_326_, 0);
lean_dec(v_unused_351_);
v___x_336_ = v_l_326_;
v_isShared_337_ = v_isSharedCheck_348_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_v_334_);
lean_inc(v_k_333_);
lean_dec(v_l_326_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_348_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_338_; lean_object* v___x_340_; 
v___x_338_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_327_, 2);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 4, v_r_327_);
lean_ctor_set(v___x_336_, 3, v_r_327_);
lean_ctor_set(v___x_336_, 2, v_v_111_);
lean_ctor_set(v___x_336_, 1, v_k_110_);
lean_ctor_set(v___x_336_, 0, v___x_251_);
v___x_340_ = v___x_336_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v___x_251_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_347_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_347_, 3, v_r_327_);
lean_ctor_set(v_reuseFailAlloc_347_, 4, v_r_327_);
v___x_340_ = v_reuseFailAlloc_347_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
lean_object* v___x_342_; 
lean_inc(v_r_327_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 3, v_r_327_);
lean_ctor_set(v___x_331_, 0, v___x_251_);
v___x_342_ = v___x_331_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_251_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v_k_328_);
lean_ctor_set(v_reuseFailAlloc_346_, 2, v_v_329_);
lean_ctor_set(v_reuseFailAlloc_346_, 3, v_r_327_);
lean_ctor_set(v_reuseFailAlloc_346_, 4, v_r_327_);
v___x_342_ = v_reuseFailAlloc_346_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
lean_object* v___x_344_; 
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 4, v___x_342_);
lean_ctor_set(v___x_115_, 3, v___x_340_);
lean_ctor_set(v___x_115_, 2, v_v_334_);
lean_ctor_set(v___x_115_, 1, v_k_333_);
lean_ctor_set(v___x_115_, 0, v___x_338_);
v___x_344_ = v___x_115_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_345_, 1, v_k_333_);
lean_ctor_set(v_reuseFailAlloc_345_, 2, v_v_334_);
lean_ctor_set(v_reuseFailAlloc_345_, 3, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_345_, 4, v___x_342_);
v___x_344_ = v_reuseFailAlloc_345_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
return v___x_344_;
}
}
}
}
}
}
else
{
lean_object* v_r_355_; 
v_r_355_ = lean_ctor_get(v_impl_250_, 4);
lean_inc(v_r_355_);
if (!lean_is_scalar(v_r_355_))
{
lean_object* v_k_356_; lean_object* v_v_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_368_; 
v_k_356_ = lean_ctor_get(v_impl_250_, 1);
v_v_357_ = lean_ctor_get(v_impl_250_, 2);
v_isSharedCheck_368_ = !lean_is_exclusive(v_impl_250_);
if (v_isSharedCheck_368_ == 0)
{
lean_object* v_unused_369_; lean_object* v_unused_370_; lean_object* v_unused_371_; 
v_unused_369_ = lean_ctor_get(v_impl_250_, 4);
lean_dec(v_unused_369_);
v_unused_370_ = lean_ctor_get(v_impl_250_, 3);
lean_dec(v_unused_370_);
v_unused_371_ = lean_ctor_get(v_impl_250_, 0);
lean_dec(v_unused_371_);
v___x_359_ = v_impl_250_;
v_isShared_360_ = v_isSharedCheck_368_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_v_357_);
lean_inc(v_k_356_);
lean_dec(v_impl_250_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_368_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_361_; lean_object* v___x_363_; 
v___x_361_ = lean_unsigned_to_nat(3u);
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 4, v_l_326_);
lean_ctor_set(v___x_359_, 2, v_v_111_);
lean_ctor_set(v___x_359_, 1, v_k_110_);
lean_ctor_set(v___x_359_, 0, v___x_251_);
v___x_363_ = v___x_359_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_251_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_367_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_367_, 3, v_l_326_);
lean_ctor_set(v_reuseFailAlloc_367_, 4, v_l_326_);
v___x_363_ = v_reuseFailAlloc_367_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
lean_object* v___x_365_; 
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 4, v_r_355_);
lean_ctor_set(v___x_115_, 3, v___x_363_);
lean_ctor_set(v___x_115_, 2, v_v_357_);
lean_ctor_set(v___x_115_, 1, v_k_356_);
lean_ctor_set(v___x_115_, 0, v___x_361_);
v___x_365_ = v___x_115_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_361_);
lean_ctor_set(v_reuseFailAlloc_366_, 1, v_k_356_);
lean_ctor_set(v_reuseFailAlloc_366_, 2, v_v_357_);
lean_ctor_set(v_reuseFailAlloc_366_, 3, v___x_363_);
lean_ctor_set(v_reuseFailAlloc_366_, 4, v_r_355_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
return v___x_365_;
}
}
}
}
else
{
lean_object* v___x_372_; lean_object* v___x_374_; 
v___x_372_ = lean_unsigned_to_nat(2u);
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 4, v_impl_250_);
lean_ctor_set(v___x_115_, 3, v_r_355_);
lean_ctor_set(v___x_115_, 0, v___x_372_);
v___x_374_ = v___x_115_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_372_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v_k_110_);
lean_ctor_set(v_reuseFailAlloc_375_, 2, v_v_111_);
lean_ctor_set(v_reuseFailAlloc_375_, 3, v_r_355_);
lean_ctor_set(v_reuseFailAlloc_375_, 4, v_impl_250_);
v___x_374_ = v_reuseFailAlloc_375_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
return v___x_374_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_377_; lean_object* v___x_378_; 
lean_dec_ref(v_cmp_105_);
v___x_377_ = lean_unsigned_to_nat(1u);
v___x_378_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_378_, 0, v___x_377_);
lean_ctor_set(v___x_378_, 1, v_k_106_);
lean_ctor_set(v___x_378_, 2, v_v_107_);
lean_ctor_set(v___x_378_, 3, v_t_108_);
lean_ctor_set(v___x_378_, 4, v_t_108_);
return v___x_378_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0___redArg(lean_object* v_cmp_379_, lean_object* v_k_380_, lean_object* v_t_381_){
_start:
{
if (!lean_is_scalar(v_t_381_))
{
lean_object* v_k_382_; lean_object* v_l_383_; lean_object* v_r_384_; lean_object* v___x_385_; uint8_t v___x_386_; 
v_k_382_ = lean_ctor_get(v_t_381_, 1);
lean_inc(v_k_382_);
v_l_383_ = lean_ctor_get(v_t_381_, 3);
lean_inc(v_l_383_);
v_r_384_ = lean_ctor_get(v_t_381_, 4);
lean_inc(v_r_384_);
lean_dec_ref_known(v_t_381_, 5);
lean_inc_ref(v_cmp_379_);
lean_inc(v_k_380_);
v___x_385_ = lean_apply_2(v_cmp_379_, v_k_380_, v_k_382_);
v___x_386_ = lean_unbox(v___x_385_);
switch(v___x_386_)
{
case 0:
{
lean_dec(v_r_384_);
v_t_381_ = v_l_383_;
goto _start;
}
case 1:
{
uint8_t v___x_388_; 
lean_dec(v_r_384_);
lean_dec(v_l_383_);
lean_dec(v_k_380_);
lean_dec_ref(v_cmp_379_);
v___x_388_ = 1;
return v___x_388_;
}
case 2:
{
lean_dec(v_l_383_);
v_t_381_ = v_r_384_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_390_; 
lean_dec(v_k_380_);
lean_dec_ref(v_cmp_379_);
v___x_390_ = 0;
return v___x_390_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0___redArg___boxed(lean_object* v_cmp_391_, lean_object* v_k_392_, lean_object* v_t_393_){
_start:
{
uint8_t v_res_394_; lean_object* v_r_395_; 
v_res_394_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0___redArg(v_cmp_391_, v_k_392_, v_t_393_);
v_r_395_ = lean_box(v_res_394_);
return v_r_395_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_insert___redArg(lean_object* v_cmp_396_, lean_object* v_self_397_, lean_object* v_a_398_, lean_object* v_b_399_){
_start:
{
lean_object* v_toTreeMap_400_; lean_object* v_toArray_401_; uint8_t v___x_402_; 
v_toTreeMap_400_ = lean_ctor_get(v_self_397_, 0);
v_toArray_401_ = lean_ctor_get(v_self_397_, 1);
lean_inc(v_toTreeMap_400_);
lean_inc(v_a_398_);
lean_inc_ref(v_cmp_396_);
v___x_402_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0___redArg(v_cmp_396_, v_a_398_, v_toTreeMap_400_);
if (v___x_402_ == 0)
{
lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_411_; 
lean_inc_ref(v_toArray_401_);
lean_inc(v_toTreeMap_400_);
v_isSharedCheck_411_ = !lean_is_exclusive(v_self_397_);
if (v_isSharedCheck_411_ == 0)
{
lean_object* v_unused_412_; lean_object* v_unused_413_; 
v_unused_412_ = lean_ctor_get(v_self_397_, 1);
lean_dec(v_unused_412_);
v_unused_413_ = lean_ctor_get(v_self_397_, 0);
lean_dec(v_unused_413_);
v___x_404_ = v_self_397_;
v_isShared_405_ = v_isSharedCheck_411_;
goto v_resetjp_403_;
}
else
{
lean_dec(v_self_397_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_411_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_409_; 
lean_inc(v_b_399_);
v___x_406_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_RBArray_insert_spec__1___redArg(v_cmp_396_, v_a_398_, v_b_399_, v_toTreeMap_400_);
v___x_407_ = lean_array_push(v_toArray_401_, v_b_399_);
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 1, v___x_407_);
lean_ctor_set(v___x_404_, 0, v___x_406_);
v___x_409_ = v___x_404_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v___x_406_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v___x_407_);
v___x_409_ = v_reuseFailAlloc_410_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
return v___x_409_;
}
}
}
else
{
lean_dec(v_b_399_);
lean_dec(v_a_398_);
lean_dec_ref(v_cmp_396_);
return v_self_397_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_insert(lean_object* v_00_u03b1_414_, lean_object* v_00_u03b2_415_, lean_object* v_cmp_416_, lean_object* v_self_417_, lean_object* v_a_418_, lean_object* v_b_419_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = l_Lake_RBArray_insert___redArg(v_cmp_416_, v_self_417_, v_a_418_, v_b_419_);
return v___x_420_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0(lean_object* v_00_u03b1_421_, lean_object* v_cmp_422_, lean_object* v_00_u03b2_423_, lean_object* v_k_424_, lean_object* v_t_425_){
_start:
{
uint8_t v___x_426_; 
v___x_426_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0___redArg(v_cmp_422_, v_k_424_, v_t_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0___boxed(lean_object* v_00_u03b1_427_, lean_object* v_cmp_428_, lean_object* v_00_u03b2_429_, lean_object* v_k_430_, lean_object* v_t_431_){
_start:
{
uint8_t v_res_432_; lean_object* v_r_433_; 
v_res_432_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lake_RBArray_insert_spec__0(v_00_u03b1_427_, v_cmp_428_, v_00_u03b2_429_, v_k_430_, v_t_431_);
v_r_433_ = lean_box(v_res_432_);
return v_r_433_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_RBArray_insert_spec__1(lean_object* v_00_u03b1_434_, lean_object* v_cmp_435_, lean_object* v_00_u03b2_436_, lean_object* v_k_437_, lean_object* v_v_438_, lean_object* v_t_439_, lean_object* v_hl_440_){
_start:
{
lean_object* v___x_441_; 
v___x_441_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_RBArray_insert_spec__1___redArg(v_cmp_435_, v_k_437_, v_v_438_, v_t_439_);
return v___x_441_;
}
}
LEAN_EXPORT uint8_t l_Lake_RBArray_all___redArg___lam__0(lean_object* v_f_442_, uint8_t v___x_443_, lean_object* v_v_444_){
_start:
{
lean_object* v___x_445_; uint8_t v___x_446_; 
v___x_445_ = lean_apply_1(v_f_442_, v_v_444_);
v___x_446_ = lean_unbox(v___x_445_);
if (v___x_446_ == 0)
{
return v___x_443_;
}
else
{
uint8_t v___x_447_; 
v___x_447_ = 0;
return v___x_447_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_all___redArg___lam__0___boxed(lean_object* v_f_448_, lean_object* v___x_449_, lean_object* v_v_450_){
_start:
{
uint8_t v___x_75__boxed_451_; uint8_t v_res_452_; lean_object* v_r_453_; 
v___x_75__boxed_451_ = lean_unbox(v___x_449_);
v_res_452_ = l_Lake_RBArray_all___redArg___lam__0(v_f_448_, v___x_75__boxed_451_, v_v_450_);
v_r_453_ = lean_box(v_res_452_);
return v_r_453_;
}
}
LEAN_EXPORT uint8_t l_Lake_RBArray_all___redArg(lean_object* v_f_473_, lean_object* v_self_474_){
_start:
{
lean_object* v_toArray_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; uint8_t v___x_479_; 
v_toArray_475_ = lean_ctor_get(v_self_474_, 1);
lean_inc_ref(v_toArray_475_);
lean_dec_ref(v_self_474_);
v___x_476_ = lean_unsigned_to_nat(0u);
v___x_477_ = lean_array_get_size(v_toArray_475_);
v___x_478_ = ((lean_object*)(l_Lake_RBArray_all___redArg___closed__9));
v___x_479_ = lean_nat_dec_lt(v___x_476_, v___x_477_);
if (v___x_479_ == 0)
{
uint8_t v___x_480_; 
lean_dec_ref(v_toArray_475_);
lean_dec_ref(v_f_473_);
v___x_480_ = 1;
return v___x_480_;
}
else
{
if (v___x_479_ == 0)
{
lean_dec_ref(v_toArray_475_);
lean_dec_ref(v_f_473_);
return v___x_479_;
}
else
{
lean_object* v___x_481_; lean_object* v___f_482_; size_t v___x_483_; size_t v___x_484_; lean_object* v___x_485_; uint8_t v___x_486_; 
v___x_481_ = lean_box(v___x_479_);
v___f_482_ = lean_alloc_closure((void*)(l_Lake_RBArray_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_482_, 0, v_f_473_);
lean_closure_set(v___f_482_, 1, v___x_481_);
v___x_483_ = ((size_t)0ULL);
v___x_484_ = lean_usize_of_nat(v___x_477_);
v___x_485_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_478_, v___f_482_, v_toArray_475_, v___x_483_, v___x_484_);
v___x_486_ = lean_unbox(v___x_485_);
lean_dec(v___x_485_);
if (v___x_486_ == 0)
{
return v___x_479_;
}
else
{
uint8_t v___x_487_; 
v___x_487_ = 0;
return v___x_487_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_all___redArg___boxed(lean_object* v_f_488_, lean_object* v_self_489_){
_start:
{
uint8_t v_res_490_; lean_object* v_r_491_; 
v_res_490_ = l_Lake_RBArray_all___redArg(v_f_488_, v_self_489_);
v_r_491_ = lean_box(v_res_490_);
return v_r_491_;
}
}
LEAN_EXPORT uint8_t l_Lake_RBArray_all(lean_object* v_00_u03b2_492_, lean_object* v_00_u03b1_493_, lean_object* v_cmp_494_, lean_object* v_f_495_, lean_object* v_self_496_){
_start:
{
lean_object* v_toArray_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; uint8_t v___x_501_; 
v_toArray_497_ = lean_ctor_get(v_self_496_, 1);
lean_inc_ref(v_toArray_497_);
lean_dec_ref(v_self_496_);
v___x_498_ = lean_unsigned_to_nat(0u);
v___x_499_ = lean_array_get_size(v_toArray_497_);
v___x_500_ = ((lean_object*)(l_Lake_RBArray_all___redArg___closed__9));
v___x_501_ = lean_nat_dec_lt(v___x_498_, v___x_499_);
if (v___x_501_ == 0)
{
uint8_t v___x_502_; 
lean_dec_ref(v_toArray_497_);
lean_dec_ref(v_f_495_);
v___x_502_ = 1;
return v___x_502_;
}
else
{
if (v___x_501_ == 0)
{
lean_dec_ref(v_toArray_497_);
lean_dec_ref(v_f_495_);
return v___x_501_;
}
else
{
lean_object* v___x_503_; lean_object* v___f_504_; size_t v___x_505_; size_t v___x_506_; lean_object* v___x_507_; uint8_t v___x_508_; 
v___x_503_ = lean_box(v___x_501_);
v___f_504_ = lean_alloc_closure((void*)(l_Lake_RBArray_all___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_504_, 0, v_f_495_);
lean_closure_set(v___f_504_, 1, v___x_503_);
v___x_505_ = ((size_t)0ULL);
v___x_506_ = lean_usize_of_nat(v___x_499_);
v___x_507_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_500_, v___f_504_, v_toArray_497_, v___x_505_, v___x_506_);
v___x_508_ = lean_unbox(v___x_507_);
lean_dec(v___x_507_);
if (v___x_508_ == 0)
{
return v___x_501_;
}
else
{
uint8_t v___x_509_; 
v___x_509_ = 0;
return v___x_509_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_all___boxed(lean_object* v_00_u03b2_510_, lean_object* v_00_u03b1_511_, lean_object* v_cmp_512_, lean_object* v_f_513_, lean_object* v_self_514_){
_start:
{
uint8_t v_res_515_; lean_object* v_r_516_; 
v_res_515_ = l_Lake_RBArray_all(v_00_u03b2_510_, v_00_u03b1_511_, v_cmp_512_, v_f_513_, v_self_514_);
lean_dec_ref(v_cmp_512_);
v_r_516_ = lean_box(v_res_515_);
return v_r_516_;
}
}
LEAN_EXPORT uint8_t l_Lake_RBArray_any___redArg___lam__0(lean_object* v_f_517_, lean_object* v_x_518_){
_start:
{
lean_object* v___x_519_; uint8_t v___x_520_; 
v___x_519_ = lean_apply_1(v_f_517_, v_x_518_);
v___x_520_ = lean_unbox(v___x_519_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_any___redArg___lam__0___boxed(lean_object* v_f_521_, lean_object* v_x_522_){
_start:
{
uint8_t v_res_523_; lean_object* v_r_524_; 
v_res_523_ = l_Lake_RBArray_any___redArg___lam__0(v_f_521_, v_x_522_);
v_r_524_ = lean_box(v_res_523_);
return v_r_524_;
}
}
LEAN_EXPORT uint8_t l_Lake_RBArray_any___redArg(lean_object* v_f_525_, lean_object* v_self_526_){
_start:
{
lean_object* v_toArray_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; uint8_t v___x_531_; 
v_toArray_527_ = lean_ctor_get(v_self_526_, 1);
lean_inc_ref(v_toArray_527_);
lean_dec_ref(v_self_526_);
v___x_528_ = lean_unsigned_to_nat(0u);
v___x_529_ = lean_array_get_size(v_toArray_527_);
v___x_530_ = ((lean_object*)(l_Lake_RBArray_all___redArg___closed__9));
v___x_531_ = lean_nat_dec_lt(v___x_528_, v___x_529_);
if (v___x_531_ == 0)
{
lean_dec_ref(v_toArray_527_);
lean_dec_ref(v_f_525_);
return v___x_531_;
}
else
{
if (v___x_531_ == 0)
{
lean_dec_ref(v_toArray_527_);
lean_dec_ref(v_f_525_);
return v___x_531_;
}
else
{
lean_object* v___f_532_; size_t v___x_533_; size_t v___x_534_; lean_object* v___x_535_; uint8_t v___x_536_; 
v___f_532_ = lean_alloc_closure((void*)(l_Lake_RBArray_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_532_, 0, v_f_525_);
v___x_533_ = ((size_t)0ULL);
v___x_534_ = lean_usize_of_nat(v___x_529_);
v___x_535_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_530_, v___f_532_, v_toArray_527_, v___x_533_, v___x_534_);
v___x_536_ = lean_unbox(v___x_535_);
lean_dec(v___x_535_);
return v___x_536_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_any___redArg___boxed(lean_object* v_f_537_, lean_object* v_self_538_){
_start:
{
uint8_t v_res_539_; lean_object* v_r_540_; 
v_res_539_ = l_Lake_RBArray_any___redArg(v_f_537_, v_self_538_);
v_r_540_ = lean_box(v_res_539_);
return v_r_540_;
}
}
LEAN_EXPORT uint8_t l_Lake_RBArray_any(lean_object* v_00_u03b2_541_, lean_object* v_00_u03b1_542_, lean_object* v_cmp_543_, lean_object* v_f_544_, lean_object* v_self_545_){
_start:
{
lean_object* v_toArray_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; uint8_t v___x_550_; 
v_toArray_546_ = lean_ctor_get(v_self_545_, 1);
lean_inc_ref(v_toArray_546_);
lean_dec_ref(v_self_545_);
v___x_547_ = lean_unsigned_to_nat(0u);
v___x_548_ = lean_array_get_size(v_toArray_546_);
v___x_549_ = ((lean_object*)(l_Lake_RBArray_all___redArg___closed__9));
v___x_550_ = lean_nat_dec_lt(v___x_547_, v___x_548_);
if (v___x_550_ == 0)
{
lean_dec_ref(v_toArray_546_);
lean_dec_ref(v_f_544_);
return v___x_550_;
}
else
{
if (v___x_550_ == 0)
{
lean_dec_ref(v_toArray_546_);
lean_dec_ref(v_f_544_);
return v___x_550_;
}
else
{
lean_object* v___f_551_; size_t v___x_552_; size_t v___x_553_; lean_object* v___x_554_; uint8_t v___x_555_; 
v___f_551_ = lean_alloc_closure((void*)(l_Lake_RBArray_any___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_551_, 0, v_f_544_);
v___x_552_ = ((size_t)0ULL);
v___x_553_ = lean_usize_of_nat(v___x_548_);
v___x_554_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_549_, v___f_551_, v_toArray_546_, v___x_552_, v___x_553_);
v___x_555_ = lean_unbox(v___x_554_);
lean_dec(v___x_554_);
return v___x_555_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_any___boxed(lean_object* v_00_u03b2_556_, lean_object* v_00_u03b1_557_, lean_object* v_cmp_558_, lean_object* v_f_559_, lean_object* v_self_560_){
_start:
{
uint8_t v_res_561_; lean_object* v_r_562_; 
v_res_561_ = l_Lake_RBArray_any(v_00_u03b2_556_, v_00_u03b1_557_, v_cmp_558_, v_f_559_, v_self_560_);
lean_dec_ref(v_cmp_558_);
v_r_562_ = lean_box(v_res_561_);
return v_r_562_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldl___redArg___lam__0(lean_object* v_f_563_, lean_object* v_x1_564_, lean_object* v_x2_565_){
_start:
{
lean_object* v___x_566_; 
v___x_566_ = lean_apply_2(v_f_563_, v_x1_564_, v_x2_565_);
return v___x_566_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldl___redArg(lean_object* v_f_567_, lean_object* v_init_568_, lean_object* v_self_569_){
_start:
{
lean_object* v_toArray_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; uint8_t v___x_574_; 
v_toArray_570_ = lean_ctor_get(v_self_569_, 1);
lean_inc_ref(v_toArray_570_);
lean_dec_ref(v_self_569_);
v___x_571_ = lean_unsigned_to_nat(0u);
v___x_572_ = lean_array_get_size(v_toArray_570_);
v___x_573_ = ((lean_object*)(l_Lake_RBArray_all___redArg___closed__9));
v___x_574_ = lean_nat_dec_lt(v___x_571_, v___x_572_);
if (v___x_574_ == 0)
{
lean_dec_ref(v_toArray_570_);
lean_dec(v_f_567_);
return v_init_568_;
}
else
{
lean_object* v___f_575_; size_t v___x_576_; size_t v___x_577_; lean_object* v___x_578_; 
v___f_575_ = lean_alloc_closure((void*)(l_Lake_RBArray_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_575_, 0, v_f_567_);
v___x_576_ = ((size_t)0ULL);
v___x_577_ = lean_usize_of_nat(v___x_572_);
v___x_578_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_573_, v___f_575_, v_toArray_570_, v___x_576_, v___x_577_, v_init_568_);
return v___x_578_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldl(lean_object* v_00_u03c3_579_, lean_object* v_00_u03b2_580_, lean_object* v_00_u03b1_581_, lean_object* v_cmp_582_, lean_object* v_f_583_, lean_object* v_init_584_, lean_object* v_self_585_){
_start:
{
lean_object* v_toArray_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; uint8_t v___x_590_; 
v_toArray_586_ = lean_ctor_get(v_self_585_, 1);
lean_inc_ref(v_toArray_586_);
lean_dec_ref(v_self_585_);
v___x_587_ = lean_unsigned_to_nat(0u);
v___x_588_ = lean_array_get_size(v_toArray_586_);
v___x_589_ = ((lean_object*)(l_Lake_RBArray_all___redArg___closed__9));
v___x_590_ = lean_nat_dec_lt(v___x_587_, v___x_588_);
if (v___x_590_ == 0)
{
lean_dec_ref(v_toArray_586_);
lean_dec(v_f_583_);
return v_init_584_;
}
else
{
lean_object* v___f_591_; size_t v___x_592_; size_t v___x_593_; lean_object* v___x_594_; 
v___f_591_ = lean_alloc_closure((void*)(l_Lake_RBArray_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_591_, 0, v_f_583_);
v___x_592_ = ((size_t)0ULL);
v___x_593_ = lean_usize_of_nat(v___x_588_);
v___x_594_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_589_, v___f_591_, v_toArray_586_, v___x_592_, v___x_593_, v_init_584_);
return v___x_594_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldl___boxed(lean_object* v_00_u03c3_595_, lean_object* v_00_u03b2_596_, lean_object* v_00_u03b1_597_, lean_object* v_cmp_598_, lean_object* v_f_599_, lean_object* v_init_600_, lean_object* v_self_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l_Lake_RBArray_foldl(v_00_u03c3_595_, v_00_u03b2_596_, v_00_u03b1_597_, v_cmp_598_, v_f_599_, v_init_600_, v_self_601_);
lean_dec_ref(v_cmp_598_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldlM___redArg(lean_object* v_inst_603_, lean_object* v_f_604_, lean_object* v_init_605_, lean_object* v_self_606_){
_start:
{
lean_object* v_toApplicative_607_; lean_object* v_toArray_608_; lean_object* v_toPure_609_; lean_object* v___x_610_; lean_object* v___x_611_; uint8_t v___x_612_; 
v_toApplicative_607_ = lean_ctor_get(v_inst_603_, 0);
v_toArray_608_ = lean_ctor_get(v_self_606_, 1);
lean_inc_ref(v_toArray_608_);
lean_dec_ref(v_self_606_);
v_toPure_609_ = lean_ctor_get(v_toApplicative_607_, 1);
v___x_610_ = lean_unsigned_to_nat(0u);
v___x_611_ = lean_array_get_size(v_toArray_608_);
v___x_612_ = lean_nat_dec_lt(v___x_610_, v___x_611_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; 
lean_inc(v_toPure_609_);
lean_dec_ref(v_toArray_608_);
lean_dec(v_f_604_);
lean_dec_ref(v_inst_603_);
v___x_613_ = lean_apply_2(v_toPure_609_, lean_box(0), v_init_605_);
return v___x_613_;
}
else
{
size_t v___x_614_; size_t v___x_615_; lean_object* v___x_616_; 
v___x_614_ = ((size_t)0ULL);
v___x_615_ = lean_usize_of_nat(v___x_611_);
v___x_616_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_603_, v_f_604_, v_toArray_608_, v___x_614_, v___x_615_, v_init_605_);
return v___x_616_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldlM(lean_object* v_m_617_, lean_object* v_00_u03c3_618_, lean_object* v_00_u03b2_619_, lean_object* v_00_u03b1_620_, lean_object* v_cmp_621_, lean_object* v_inst_622_, lean_object* v_f_623_, lean_object* v_init_624_, lean_object* v_self_625_){
_start:
{
lean_object* v_toApplicative_626_; lean_object* v_toArray_627_; lean_object* v_toPure_628_; lean_object* v___x_629_; lean_object* v___x_630_; uint8_t v___x_631_; 
v_toApplicative_626_ = lean_ctor_get(v_inst_622_, 0);
v_toArray_627_ = lean_ctor_get(v_self_625_, 1);
lean_inc_ref(v_toArray_627_);
lean_dec_ref(v_self_625_);
v_toPure_628_ = lean_ctor_get(v_toApplicative_626_, 1);
v___x_629_ = lean_unsigned_to_nat(0u);
v___x_630_ = lean_array_get_size(v_toArray_627_);
v___x_631_ = lean_nat_dec_lt(v___x_629_, v___x_630_);
if (v___x_631_ == 0)
{
lean_object* v___x_632_; 
lean_inc(v_toPure_628_);
lean_dec_ref(v_toArray_627_);
lean_dec(v_f_623_);
lean_dec_ref(v_inst_622_);
v___x_632_ = lean_apply_2(v_toPure_628_, lean_box(0), v_init_624_);
return v___x_632_;
}
else
{
size_t v___x_633_; size_t v___x_634_; lean_object* v___x_635_; 
v___x_633_ = ((size_t)0ULL);
v___x_634_ = lean_usize_of_nat(v___x_630_);
v___x_635_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_622_, v_f_623_, v_toArray_627_, v___x_633_, v___x_634_, v_init_624_);
return v___x_635_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldlM___boxed(lean_object* v_m_636_, lean_object* v_00_u03c3_637_, lean_object* v_00_u03b2_638_, lean_object* v_00_u03b1_639_, lean_object* v_cmp_640_, lean_object* v_inst_641_, lean_object* v_f_642_, lean_object* v_init_643_, lean_object* v_self_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l_Lake_RBArray_foldlM(v_m_636_, v_00_u03c3_637_, v_00_u03b2_638_, v_00_u03b1_639_, v_cmp_640_, v_inst_641_, v_f_642_, v_init_643_, v_self_644_);
lean_dec_ref(v_cmp_640_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldr___redArg(lean_object* v_f_646_, lean_object* v_init_647_, lean_object* v_self_648_){
_start:
{
lean_object* v_toArray_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; uint8_t v___x_653_; 
v_toArray_649_ = lean_ctor_get(v_self_648_, 1);
lean_inc_ref(v_toArray_649_);
lean_dec_ref(v_self_648_);
v___x_650_ = lean_array_get_size(v_toArray_649_);
v___x_651_ = lean_unsigned_to_nat(0u);
v___x_652_ = ((lean_object*)(l_Lake_RBArray_all___redArg___closed__9));
v___x_653_ = lean_nat_dec_lt(v___x_651_, v___x_650_);
if (v___x_653_ == 0)
{
lean_dec_ref(v_toArray_649_);
lean_dec(v_f_646_);
return v_init_647_;
}
else
{
lean_object* v___f_654_; size_t v___x_655_; size_t v___x_656_; lean_object* v___x_657_; 
v___f_654_ = lean_alloc_closure((void*)(l_Lake_RBArray_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_654_, 0, v_f_646_);
v___x_655_ = lean_usize_of_nat(v___x_650_);
v___x_656_ = ((size_t)0ULL);
v___x_657_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_652_, v___f_654_, v_toArray_649_, v___x_655_, v___x_656_, v_init_647_);
return v___x_657_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldr(lean_object* v_00_u03b2_658_, lean_object* v_00_u03c3_659_, lean_object* v_00_u03b1_660_, lean_object* v_cmp_661_, lean_object* v_f_662_, lean_object* v_init_663_, lean_object* v_self_664_){
_start:
{
lean_object* v_toArray_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; uint8_t v___x_669_; 
v_toArray_665_ = lean_ctor_get(v_self_664_, 1);
lean_inc_ref(v_toArray_665_);
lean_dec_ref(v_self_664_);
v___x_666_ = lean_array_get_size(v_toArray_665_);
v___x_667_ = lean_unsigned_to_nat(0u);
v___x_668_ = ((lean_object*)(l_Lake_RBArray_all___redArg___closed__9));
v___x_669_ = lean_nat_dec_lt(v___x_667_, v___x_666_);
if (v___x_669_ == 0)
{
lean_dec_ref(v_toArray_665_);
lean_dec(v_f_662_);
return v_init_663_;
}
else
{
lean_object* v___f_670_; size_t v___x_671_; size_t v___x_672_; lean_object* v___x_673_; 
v___f_670_ = lean_alloc_closure((void*)(l_Lake_RBArray_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_670_, 0, v_f_662_);
v___x_671_ = lean_usize_of_nat(v___x_666_);
v___x_672_ = ((size_t)0ULL);
v___x_673_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_668_, v___f_670_, v_toArray_665_, v___x_671_, v___x_672_, v_init_663_);
return v___x_673_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldr___boxed(lean_object* v_00_u03b2_674_, lean_object* v_00_u03c3_675_, lean_object* v_00_u03b1_676_, lean_object* v_cmp_677_, lean_object* v_f_678_, lean_object* v_init_679_, lean_object* v_self_680_){
_start:
{
lean_object* v_res_681_; 
v_res_681_ = l_Lake_RBArray_foldr(v_00_u03b2_674_, v_00_u03c3_675_, v_00_u03b1_676_, v_cmp_677_, v_f_678_, v_init_679_, v_self_680_);
lean_dec_ref(v_cmp_677_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldrM___redArg(lean_object* v_inst_682_, lean_object* v_f_683_, lean_object* v_init_684_, lean_object* v_self_685_){
_start:
{
lean_object* v_toApplicative_686_; lean_object* v_toArray_687_; lean_object* v_toPure_688_; lean_object* v___x_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
v_toApplicative_686_ = lean_ctor_get(v_inst_682_, 0);
v_toArray_687_ = lean_ctor_get(v_self_685_, 1);
lean_inc_ref(v_toArray_687_);
lean_dec_ref(v_self_685_);
v_toPure_688_ = lean_ctor_get(v_toApplicative_686_, 1);
v___x_689_ = lean_array_get_size(v_toArray_687_);
v___x_690_ = lean_unsigned_to_nat(0u);
v___x_691_ = lean_nat_dec_lt(v___x_690_, v___x_689_);
if (v___x_691_ == 0)
{
lean_object* v___x_692_; 
lean_inc(v_toPure_688_);
lean_dec_ref(v_toArray_687_);
lean_dec(v_f_683_);
lean_dec_ref(v_inst_682_);
v___x_692_ = lean_apply_2(v_toPure_688_, lean_box(0), v_init_684_);
return v___x_692_;
}
else
{
size_t v___x_693_; size_t v___x_694_; lean_object* v___x_695_; 
v___x_693_ = lean_usize_of_nat(v___x_689_);
v___x_694_ = ((size_t)0ULL);
v___x_695_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_682_, v_f_683_, v_toArray_687_, v___x_693_, v___x_694_, v_init_684_);
return v___x_695_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldrM(lean_object* v_m_696_, lean_object* v_00_u03b2_697_, lean_object* v_00_u03c3_698_, lean_object* v_00_u03b1_699_, lean_object* v_cmp_700_, lean_object* v_inst_701_, lean_object* v_f_702_, lean_object* v_init_703_, lean_object* v_self_704_){
_start:
{
lean_object* v_toApplicative_705_; lean_object* v_toArray_706_; lean_object* v_toPure_707_; lean_object* v___x_708_; lean_object* v___x_709_; uint8_t v___x_710_; 
v_toApplicative_705_ = lean_ctor_get(v_inst_701_, 0);
v_toArray_706_ = lean_ctor_get(v_self_704_, 1);
lean_inc_ref(v_toArray_706_);
lean_dec_ref(v_self_704_);
v_toPure_707_ = lean_ctor_get(v_toApplicative_705_, 1);
v___x_708_ = lean_array_get_size(v_toArray_706_);
v___x_709_ = lean_unsigned_to_nat(0u);
v___x_710_ = lean_nat_dec_lt(v___x_709_, v___x_708_);
if (v___x_710_ == 0)
{
lean_object* v___x_711_; 
lean_inc(v_toPure_707_);
lean_dec_ref(v_toArray_706_);
lean_dec(v_f_702_);
lean_dec_ref(v_inst_701_);
v___x_711_ = lean_apply_2(v_toPure_707_, lean_box(0), v_init_703_);
return v___x_711_;
}
else
{
size_t v___x_712_; size_t v___x_713_; lean_object* v___x_714_; 
v___x_712_ = lean_usize_of_nat(v___x_708_);
v___x_713_ = ((size_t)0ULL);
v___x_714_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_701_, v_f_702_, v_toArray_706_, v___x_712_, v___x_713_, v_init_703_);
return v___x_714_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_foldrM___boxed(lean_object* v_m_715_, lean_object* v_00_u03b2_716_, lean_object* v_00_u03c3_717_, lean_object* v_00_u03b1_718_, lean_object* v_cmp_719_, lean_object* v_inst_720_, lean_object* v_f_721_, lean_object* v_init_722_, lean_object* v_self_723_){
_start:
{
lean_object* v_res_724_; 
v_res_724_ = l_Lake_RBArray_foldrM(v_m_715_, v_00_u03b2_716_, v_00_u03c3_717_, v_00_u03b1_718_, v_cmp_719_, v_inst_720_, v_f_721_, v_init_722_, v_self_723_);
lean_dec_ref(v_cmp_719_);
return v_res_724_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_forM___redArg___lam__0(lean_object* v_f_725_, lean_object* v_x_726_, lean_object* v___y_727_){
_start:
{
lean_object* v___x_728_; 
v___x_728_ = lean_apply_1(v_f_725_, v___y_727_);
return v___x_728_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_forM___redArg(lean_object* v_inst_729_, lean_object* v_f_730_, lean_object* v_self_731_){
_start:
{
lean_object* v_toApplicative_732_; lean_object* v_toArray_733_; lean_object* v_toPure_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; uint8_t v___x_738_; 
v_toApplicative_732_ = lean_ctor_get(v_inst_729_, 0);
v_toArray_733_ = lean_ctor_get(v_self_731_, 1);
lean_inc_ref(v_toArray_733_);
lean_dec_ref(v_self_731_);
v_toPure_734_ = lean_ctor_get(v_toApplicative_732_, 1);
v___x_735_ = lean_unsigned_to_nat(0u);
v___x_736_ = lean_array_get_size(v_toArray_733_);
v___x_737_ = lean_box(0);
v___x_738_ = lean_nat_dec_lt(v___x_735_, v___x_736_);
if (v___x_738_ == 0)
{
lean_object* v___x_739_; 
lean_inc(v_toPure_734_);
lean_dec_ref(v_toArray_733_);
lean_dec(v_f_730_);
lean_dec_ref(v_inst_729_);
v___x_739_ = lean_apply_2(v_toPure_734_, lean_box(0), v___x_737_);
return v___x_739_;
}
else
{
lean_object* v___f_740_; size_t v___x_741_; size_t v___x_742_; lean_object* v___x_743_; 
v___f_740_ = lean_alloc_closure((void*)(l_Lake_RBArray_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_740_, 0, v_f_730_);
v___x_741_ = ((size_t)0ULL);
v___x_742_ = lean_usize_of_nat(v___x_736_);
v___x_743_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_729_, v___f_740_, v_toArray_733_, v___x_741_, v___x_742_, v___x_737_);
return v___x_743_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_forM(lean_object* v_m_744_, lean_object* v_00_u03b2_745_, lean_object* v_00_u03b1_746_, lean_object* v_cmp_747_, lean_object* v_inst_748_, lean_object* v_f_749_, lean_object* v_self_750_){
_start:
{
lean_object* v_toApplicative_751_; lean_object* v_toArray_752_; lean_object* v_toPure_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; uint8_t v___x_757_; 
v_toApplicative_751_ = lean_ctor_get(v_inst_748_, 0);
v_toArray_752_ = lean_ctor_get(v_self_750_, 1);
lean_inc_ref(v_toArray_752_);
lean_dec_ref(v_self_750_);
v_toPure_753_ = lean_ctor_get(v_toApplicative_751_, 1);
v___x_754_ = lean_unsigned_to_nat(0u);
v___x_755_ = lean_array_get_size(v_toArray_752_);
v___x_756_ = lean_box(0);
v___x_757_ = lean_nat_dec_lt(v___x_754_, v___x_755_);
if (v___x_757_ == 0)
{
lean_object* v___x_758_; 
lean_inc(v_toPure_753_);
lean_dec_ref(v_toArray_752_);
lean_dec(v_f_749_);
lean_dec_ref(v_inst_748_);
v___x_758_ = lean_apply_2(v_toPure_753_, lean_box(0), v___x_756_);
return v___x_758_;
}
else
{
lean_object* v___f_759_; size_t v___x_760_; size_t v___x_761_; lean_object* v___x_762_; 
v___f_759_ = lean_alloc_closure((void*)(l_Lake_RBArray_forM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_759_, 0, v_f_749_);
v___x_760_ = ((size_t)0ULL);
v___x_761_ = lean_usize_of_nat(v___x_755_);
v___x_762_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_748_, v___f_759_, v_toArray_752_, v___x_760_, v___x_761_, v___x_756_);
return v___x_762_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_forM___boxed(lean_object* v_m_763_, lean_object* v_00_u03b2_764_, lean_object* v_00_u03b1_765_, lean_object* v_cmp_766_, lean_object* v_inst_767_, lean_object* v_f_768_, lean_object* v_self_769_){
_start:
{
lean_object* v_res_770_; 
v_res_770_ = l_Lake_RBArray_forM(v_m_763_, v_00_u03b2_764_, v_00_u03b1_765_, v_cmp_766_, v_inst_767_, v_f_768_, v_self_769_);
lean_dec_ref(v_cmp_766_);
return v_res_770_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_forIn___redArg___lam__0(lean_object* v_f_771_, lean_object* v_a_772_, lean_object* v_x_773_, lean_object* v___y_774_){
_start:
{
lean_object* v___x_775_; 
v___x_775_ = lean_apply_2(v_f_771_, v_a_772_, v___y_774_);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_forIn___redArg(lean_object* v_inst_776_, lean_object* v_self_777_, lean_object* v_init_778_, lean_object* v_f_779_){
_start:
{
lean_object* v_toArray_780_; lean_object* v___f_781_; size_t v_sz_782_; size_t v___x_783_; lean_object* v___x_784_; 
v_toArray_780_ = lean_ctor_get(v_self_777_, 1);
lean_inc_ref(v_toArray_780_);
lean_dec_ref(v_self_777_);
v___f_781_ = lean_alloc_closure((void*)(l_Lake_RBArray_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_781_, 0, v_f_779_);
v_sz_782_ = lean_array_size(v_toArray_780_);
v___x_783_ = ((size_t)0ULL);
v___x_784_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_776_, v_toArray_780_, v___f_781_, v_sz_782_, v___x_783_, v_init_778_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_forIn(lean_object* v_m_785_, lean_object* v_00_u03b1_786_, lean_object* v_00_u03b2_787_, lean_object* v_cmp_788_, lean_object* v_00_u03c3_789_, lean_object* v_inst_790_, lean_object* v_self_791_, lean_object* v_init_792_, lean_object* v_f_793_){
_start:
{
lean_object* v_toArray_794_; lean_object* v___f_795_; size_t v_sz_796_; size_t v___x_797_; lean_object* v___x_798_; 
v_toArray_794_ = lean_ctor_get(v_self_791_, 1);
lean_inc_ref(v_toArray_794_);
lean_dec_ref(v_self_791_);
v___f_795_ = lean_alloc_closure((void*)(l_Lake_RBArray_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_795_, 0, v_f_793_);
v_sz_796_ = lean_array_size(v_toArray_794_);
v___x_797_ = ((size_t)0ULL);
v___x_798_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_790_, v_toArray_794_, v___f_795_, v_sz_796_, v___x_797_, v_init_792_);
return v___x_798_;
}
}
LEAN_EXPORT lean_object* l_Lake_RBArray_forIn___boxed(lean_object* v_m_799_, lean_object* v_00_u03b1_800_, lean_object* v_00_u03b2_801_, lean_object* v_cmp_802_, lean_object* v_00_u03c3_803_, lean_object* v_inst_804_, lean_object* v_self_805_, lean_object* v_init_806_, lean_object* v_f_807_){
_start:
{
lean_object* v_res_808_; 
v_res_808_ = l_Lake_RBArray_forIn(v_m_799_, v_00_u03b1_800_, v_00_u03b2_801_, v_cmp_802_, v_00_u03c3_803_, v_inst_804_, v_self_805_, v_init_806_, v_f_807_);
lean_dec_ref(v_cmp_802_);
return v_res_808_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___redArg___lam__0(lean_object* v___y_809_, lean_object* v_a_810_, lean_object* v_x_811_, lean_object* v___y_812_){
_start:
{
lean_object* v___x_813_; 
v___x_813_ = lean_apply_2(v___y_809_, v_a_810_, v___y_812_);
return v___x_813_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___redArg___lam__1(lean_object* v_inst_814_, lean_object* v_00_u03b2_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
lean_object* v_toArray_819_; lean_object* v___f_820_; size_t v_sz_821_; size_t v___x_822_; lean_object* v___x_823_; 
v_toArray_819_ = lean_ctor_get(v___y_816_, 1);
lean_inc_ref(v_toArray_819_);
lean_dec_ref(v___y_816_);
v___f_820_ = lean_alloc_closure((void*)(l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___redArg___lam__0), 4, 1);
lean_closure_set(v___f_820_, 0, v___y_818_);
v_sz_821_ = lean_array_size(v_toArray_819_);
v___x_822_ = ((size_t)0ULL);
v___x_823_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_814_, v_toArray_819_, v___f_820_, v_sz_821_, v___x_822_, v___y_817_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___redArg(lean_object* v_inst_824_){
_start:
{
lean_object* v___f_825_; 
v___f_825_ = lean_alloc_closure((void*)(l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_825_, 0, v_inst_824_);
return v___f_825_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad(lean_object* v_m_826_, lean_object* v_00_u03b1_827_, lean_object* v_00_u03b2_828_, lean_object* v_cmp_829_, lean_object* v_inst_830_){
_start:
{
lean_object* v___f_831_; 
v___f_831_ = lean_alloc_closure((void*)(l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_831_, 0, v_inst_830_);
return v___f_831_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad___boxed(lean_object* v_m_832_, lean_object* v_00_u03b1_833_, lean_object* v_00_u03b2_834_, lean_object* v_cmp_835_, lean_object* v_inst_836_){
_start:
{
lean_object* v_res_837_; 
v_res_837_ = l___private_Lake_Util_RBArray_0__Lake_RBArray_instForInOfMonad(v_m_832_, v_00_u03b1_833_, v_00_u03b2_834_, v_cmp_835_, v_inst_836_);
lean_dec_ref(v_cmp_835_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkRBArray___redArg___lam__0(lean_object* v_f_838_, lean_object* v_cmp_839_, lean_object* v_x1_840_, lean_object* v_x2_841_){
_start:
{
lean_object* v___x_842_; lean_object* v___x_843_; 
lean_inc(v_x2_841_);
v___x_842_ = lean_apply_1(v_f_838_, v_x2_841_);
v___x_843_ = l_Lake_RBArray_insert___redArg(v_cmp_839_, v_x1_840_, v___x_842_, v_x2_841_);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkRBArray___redArg(lean_object* v_cmp_844_, lean_object* v_f_845_, lean_object* v_vs_846_){
_start:
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_847_ = lean_array_get_size(v_vs_846_);
v___x_848_ = l_Lake_RBArray_mkEmpty___redArg(v___x_847_);
v___x_849_ = lean_unsigned_to_nat(0u);
v___x_850_ = ((lean_object*)(l_Lake_RBArray_all___redArg___closed__9));
v___x_851_ = lean_nat_dec_lt(v___x_849_, v___x_847_);
if (v___x_851_ == 0)
{
lean_dec_ref(v_vs_846_);
lean_dec(v_f_845_);
lean_dec_ref(v_cmp_844_);
return v___x_848_;
}
else
{
lean_object* v___f_852_; size_t v___x_853_; size_t v___x_854_; lean_object* v___x_855_; 
v___f_852_ = lean_alloc_closure((void*)(l_Lake_mkRBArray___redArg___lam__0), 4, 2);
lean_closure_set(v___f_852_, 0, v_f_845_);
lean_closure_set(v___f_852_, 1, v_cmp_844_);
v___x_853_ = ((size_t)0ULL);
v___x_854_ = lean_usize_of_nat(v___x_847_);
v___x_855_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_850_, v___f_852_, v_vs_846_, v___x_853_, v___x_854_, v___x_848_);
return v___x_855_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_mkRBArray(lean_object* v_00_u03b2_856_, lean_object* v_00_u03b1_857_, lean_object* v_cmp_858_, lean_object* v_f_859_, lean_object* v_vs_860_){
_start:
{
lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; uint8_t v___x_865_; 
v___x_861_ = lean_array_get_size(v_vs_860_);
v___x_862_ = l_Lake_RBArray_mkEmpty___redArg(v___x_861_);
v___x_863_ = lean_unsigned_to_nat(0u);
v___x_864_ = ((lean_object*)(l_Lake_RBArray_all___redArg___closed__9));
v___x_865_ = lean_nat_dec_lt(v___x_863_, v___x_861_);
if (v___x_865_ == 0)
{
lean_dec_ref(v_vs_860_);
lean_dec(v_f_859_);
lean_dec_ref(v_cmp_858_);
return v___x_862_;
}
else
{
lean_object* v___f_866_; size_t v___x_867_; size_t v___x_868_; lean_object* v___x_869_; 
v___f_866_ = lean_alloc_closure((void*)(l_Lake_mkRBArray___redArg___lam__0), 4, 2);
lean_closure_set(v___f_866_, 0, v_f_859_);
lean_closure_set(v___f_866_, 1, v_cmp_858_);
v___x_867_ = ((size_t)0ULL);
v___x_868_ = lean_usize_of_nat(v___x_861_);
v___x_869_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_864_, v___f_866_, v_vs_860_, v___x_867_, v___x_868_, v___x_862_);
return v___x_869_;
}
}
}
lean_object* runtime_initialize_Std_Data_TreeMap_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Util_RBArray(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_TreeMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Util_RBArray(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_TreeMap_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Util_RBArray(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_TreeMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_RBArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Util_RBArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Util_RBArray(builtin);
}
#ifdef __cplusplus
}
#endif
