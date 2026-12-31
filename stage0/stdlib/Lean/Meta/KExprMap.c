// Lean compiler output
// Module: Lean.Meta.KExprMap
// Imports: public import Lean.Data.AssocList public import Lean.HeadIndex public import Lean.Meta.Basic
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
uint64_t l_Lean_HeadIndex_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqHeadIndex_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Expr_toHeadIndex(lean_object*);
static lean_once_cell_t l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_instInhabitedKExprMap_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instInhabitedKExprMap_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_KExprMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_KExprMap_find_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_KExprMap_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_KExprMap_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_KExprMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_KExprMap_insert___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_KExprMap_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_KExprMap_insert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_obj_once(&l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__0, &l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__0_once, _init_l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__0);
v___x_3_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap_default___redArg(){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = lean_obj_once(&l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__1, &l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__1_once, _init_l_Lean_Meta_instInhabitedKExprMap_default___redArg___closed__1);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap_default___redArg___boxed(lean_object* v___dummy_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l_Lean_Meta_instInhabitedKExprMap_default___redArg();
return v_res_7_;
}
}
static lean_object* _init_l_Lean_Meta_instInhabitedKExprMap_default___closed__0(void){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l_Lean_Meta_instInhabitedKExprMap_default___redArg();
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap_default(lean_object* v_00_u03b1_9_){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = lean_obj_once(&l_Lean_Meta_instInhabitedKExprMap_default___closed__0, &l_Lean_Meta_instInhabitedKExprMap_default___closed__0_once, _init_l_Lean_Meta_instInhabitedKExprMap_default___closed__0);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap___redArg(){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = lean_obj_once(&l_Lean_Meta_instInhabitedKExprMap_default___closed__0, &l_Lean_Meta_instInhabitedKExprMap_default___closed__0_once, _init_l_Lean_Meta_instInhabitedKExprMap_default___closed__0);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap___redArg___boxed(lean_object* v___dummy_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Lean_Meta_instInhabitedKExprMap___redArg();
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instInhabitedKExprMap(lean_object* v_a_15_){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = lean_obj_once(&l_Lean_Meta_instInhabitedKExprMap_default___closed__0, &l_Lean_Meta_instInhabitedKExprMap_default___closed__0_once, _init_l_Lean_Meta_instInhabitedKExprMap_default___closed__0);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_17_, lean_object* v_vals_18_, lean_object* v_k_19_, lean_object* v_miss_20_, size_t v_i_21_){
_start:
{
size_t v___x_22_; uint8_t v___x_23_; 
v___x_22_ = lean_array_size(v_keys_17_);
v___x_23_ = lean_usize_dec_lt(v_i_21_, v___x_22_);
if (v___x_23_ == 0)
{
lean_inc(v_miss_20_);
return v_miss_20_;
}
else
{
lean_object* v_key_24_; uint8_t v___x_25_; 
v_key_24_ = lean_array_uget_borrowed(v_keys_17_, v_i_21_);
v___x_25_ = l_Lean_instBEqHeadIndex_beq(v_k_19_, v_key_24_);
if (v___x_25_ == 0)
{
size_t v___x_26_; size_t v___x_27_; 
v___x_26_ = ((size_t)1ULL);
v___x_27_ = lean_usize_add(v_i_21_, v___x_26_);
v_i_21_ = v___x_27_;
goto _start;
}
else
{
lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_29_ = lean_array_uget_borrowed(v_vals_18_, v_i_21_);
lean_inc(v___x_29_);
v___x_30_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_30_, 0, v___x_29_);
return v___x_30_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_31_, lean_object* v_vals_32_, lean_object* v_k_33_, lean_object* v_miss_34_, lean_object* v_i_35_){
_start:
{
size_t v_i_boxed_36_; lean_object* v_res_37_; 
v_i_boxed_36_ = lean_unbox_usize(v_i_35_);
lean_dec(v_i_35_);
v_res_37_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_31_, v_vals_32_, v_k_33_, v_miss_34_, v_i_boxed_36_);
lean_dec(v_miss_34_);
lean_dec(v_k_33_);
lean_dec_ref(v_vals_32_);
lean_dec_ref(v_keys_31_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0___redArg(lean_object* v_x_38_, size_t v_x_39_, lean_object* v_x_40_){
_start:
{
if (lean_ptr_tag(v_x_38_) == 0)
{
lean_object* v_es_41_; lean_object* v___x_42_; size_t v___x_43_; size_t v___x_44_; lean_object* v_j_45_; lean_object* v___x_46_; 
v_es_41_ = lean_ctor_get(v_x_38_, 0);
v___x_42_ = lean_box(2);
v___x_43_ = ((size_t)31ULL);
v___x_44_ = lean_usize_land(v_x_39_, v___x_43_);
v_j_45_ = lean_usize_to_nat(v___x_44_);
v___x_46_ = lean_array_get_borrowed(v___x_42_, v_es_41_, v_j_45_);
lean_dec(v_j_45_);
switch(lean_obj_tag(v___x_46_))
{
case 0:
{
lean_object* v_key_47_; lean_object* v_val_48_; uint8_t v___x_49_; 
v_key_47_ = lean_ctor_get(v___x_46_, 0);
v_val_48_ = lean_ctor_get(v___x_46_, 1);
v___x_49_ = l_Lean_instBEqHeadIndex_beq(v_x_40_, v_key_47_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; 
v___x_50_ = lean_box(0);
return v___x_50_;
}
else
{
lean_object* v___x_51_; 
lean_inc(v_val_48_);
v___x_51_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_51_, 0, v_val_48_);
return v___x_51_;
}
}
case 1:
{
lean_object* v_node_52_; size_t v___x_53_; size_t v___x_54_; 
v_node_52_ = lean_ctor_get(v___x_46_, 0);
v___x_53_ = ((size_t)5ULL);
v___x_54_ = lean_usize_shift_right(v_x_39_, v___x_53_);
v_x_38_ = v_node_52_;
v_x_39_ = v___x_54_;
goto _start;
}
case 2:
{
lean_object* v___x_56_; 
v___x_56_ = lean_box(0);
return v___x_56_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_57_; lean_object* v_vs_58_; lean_object* v___x_59_; size_t v_i_60_; lean_object* v___x_61_; 
v_ks_57_ = lean_ctor_get(v_x_38_, 0);
v_vs_58_ = lean_ctor_get(v_x_38_, 1);
v___x_59_ = lean_box(0);
v_i_60_ = ((size_t)0ULL);
v___x_61_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1___redArg(v_ks_57_, v_vs_58_, v_x_40_, v___x_59_, v_i_60_);
return v___x_61_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_62_, lean_object* v_x_63_, lean_object* v_x_64_){
_start:
{
size_t v_x_857__boxed_65_; lean_object* v_res_66_; 
v_x_857__boxed_65_ = lean_unbox_usize(v_x_63_);
lean_dec(v_x_63_);
v_res_66_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0___redArg(v_x_62_, v_x_857__boxed_65_, v_x_64_);
lean_dec(v_x_64_);
lean_dec_ref(v_x_62_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0___redArg(lean_object* v_x_67_, lean_object* v_x_68_){
_start:
{
uint64_t v___x_69_; size_t v___x_70_; lean_object* v___x_71_; 
v___x_69_ = l_Lean_HeadIndex_hash(v_x_68_);
v___x_70_ = lean_uint64_to_usize(v___x_69_);
v___x_71_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0___redArg(v_x_67_, v___x_70_, v_x_68_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0___redArg___boxed(lean_object* v_x_72_, lean_object* v_x_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0___redArg(v_x_72_, v_x_73_);
lean_dec(v_x_73_);
lean_dec_ref(v_x_72_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg(lean_object* v_e_78_, lean_object* v_x_79_, lean_object* v_x_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_){
_start:
{
if (!lean_is_scalar(v_x_80_))
{
lean_object* v_key_87_; lean_object* v_value_88_; lean_object* v_tail_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___y_92_; uint8_t v___y_93_; 
lean_dec_ref(v_x_79_);
v_key_87_ = lean_ctor_get(v_x_80_, 0);
lean_inc(v_key_87_);
v_value_88_ = lean_ctor_get(v_x_80_, 1);
lean_inc(v_value_88_);
v_tail_89_ = lean_ctor_get(v_x_80_, 2);
lean_inc(v_tail_89_);
lean_dec_ref_known(v_x_80_, 3);
v___x_90_ = lean_box(0);
v___x_91_ = ((lean_object*)(l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg___closed__0));
lean_inc_ref(v_e_78_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e_78_, v_key_87_, v___y_81_, v___y_82_, v___y_83_, v___y_84_);
v___y_92_ = _res.v0;
v___y_93_ = _res.v1;
}
if (v___y_93_ == 0)
{
uint8_t v___x_94_; 
v___x_94_ = lean_unbox(v___y_92_);
lean_dec(v___y_92_);
if (v___x_94_ == 0)
{
lean_dec(v_value_88_);
v_x_79_ = v___x_91_;
v_x_80_ = v_tail_89_;
goto _start;
}
else
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; uint8_t v_tag_100_; 
lean_dec(v_tail_89_);
lean_dec_ref(v_e_78_);
v___x_97_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_97_, 0, v_value_88_);
v___x_98_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v___x_90_);
v_tag_100_ = 0;
struct lean_results_1 _res = {v___x_99_, v_tag_100_};
return _res;
}
}
else
{
uint8_t v_tag_101_; 
lean_dec(v_tail_89_);
lean_dec(v_value_88_);
lean_dec_ref(v_e_78_);
v_tag_101_ = 1;
struct lean_results_1 _res = {v___y_92_, v_tag_101_};
return _res;
}
}
else
{
uint8_t v_tag_86_; 
lean_dec_ref(v_e_78_);
v_tag_86_ = 0;
struct lean_results_1 _res = {v_x_79_, v_tag_86_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg___boxed(lean_object* v_e_102_, lean_object* v_x_103_, lean_object* v_x_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
lean_object* v_res_110_; 
{
struct lean_results_1 _res = l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg(v_e_102_, v_x_103_, v_x_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
v_res_110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_110_, 0, _res.v0);
}
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
return v_res_110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_KExprMap_find_x3f___redArg(lean_object* v_m_111_, lean_object* v_e_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; 
lean_inc_ref(v_e_112_);
v___x_121_ = l_Lean_Expr_toHeadIndex(v_e_112_);
v___x_122_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0___redArg(v_m_111_, v___x_121_);
lean_dec(v___x_121_);
if (!lean_is_scalar(v___x_122_))
{
lean_object* v_val_123_; lean_object* v___x_124_; lean_object* v___y_125_; uint8_t v___y_126_; 
v_val_123_ = lean_ctor_get(v___x_122_, 0);
lean_inc(v_val_123_);
lean_dec_ref_known(v___x_122_, 1);
v___x_124_ = ((lean_object*)(l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg(v_e_112_, v___x_124_, v_val_123_, v_a_113_, v_a_114_, v_a_115_, v_a_116_);
v___y_125_ = _res.v0;
v___y_126_ = _res.v1;
}
if (v___y_126_ == 0)
{
lean_object* v_fst_127_; 
v_fst_127_ = lean_ctor_get(v___y_125_, 0);
lean_inc(v_fst_127_);
lean_dec(v___y_125_);
if (!lean_is_scalar(v_fst_127_))
{
lean_object* v_val_128_; uint8_t v_tag_129_; 
v_val_128_ = lean_ctor_get(v_fst_127_, 0);
lean_inc(v_val_128_);
lean_dec_ref_known(v_fst_127_, 1);
v_tag_129_ = 0;
struct lean_results_1 _res = {v_val_128_, v_tag_129_};
return _res;
}
else
{
goto v___jp_118_;
}
}
else
{
uint8_t v_tag_130_; 
v_tag_130_ = 1;
struct lean_results_1 _res = {v___y_125_, v_tag_130_};
return _res;
}
}
else
{
lean_dec_ref(v_e_112_);
goto v___jp_118_;
}
v___jp_118_:
{
lean_object* v___x_119_; uint8_t v_tag_120_; 
v___x_119_ = lean_box(0);
v_tag_120_ = 0;
struct lean_results_1 _res = {v___x_119_, v_tag_120_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_KExprMap_find_x3f___redArg___boxed(lean_object* v_m_131_, lean_object* v_e_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v_res_138_; 
{
struct lean_results_1 _res = l_Lean_Meta_KExprMap_find_x3f___redArg(v_m_131_, v_e_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v_res_138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_138_, 0, _res.v0);
}
lean_dec(v_a_136_);
lean_dec_ref(v_a_135_);
lean_dec(v_a_134_);
lean_dec_ref(v_a_133_);
lean_dec_ref(v_m_131_);
return v_res_138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_KExprMap_find_x3f(lean_object* v_00_u03b1_139_, lean_object* v_m_140_, lean_object* v_e_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
return l_Lean_Meta_KExprMap_find_x3f___redArg(v_m_140_, v_e_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_KExprMap_find_x3f___boxed(lean_object* v_00_u03b1_149_, lean_object* v_m_150_, lean_object* v_e_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_){
_start:
{
lean_object* v_res_157_; 
{
struct lean_results_1 _res = l_Lean_Meta_KExprMap_find_x3f(v_00_u03b1_149_, v_m_150_, v_e_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_);
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
lean_dec(v_a_155_);
lean_dec_ref(v_a_154_);
lean_dec(v_a_153_);
lean_dec_ref(v_a_152_);
lean_dec_ref(v_m_150_);
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0(lean_object* v_00_u03b2_158_, lean_object* v_x_159_, lean_object* v_x_160_){
_start:
{
lean_object* v___x_161_; 
v___x_161_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0___redArg(v_x_159_, v_x_160_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_162_, lean_object* v_x_163_, lean_object* v_x_164_){
_start:
{
lean_object* v_res_165_; 
v_res_165_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0(v_00_u03b2_162_, v_x_163_, v_x_164_);
lean_dec(v_x_164_);
lean_dec_ref(v_x_163_);
return v_res_165_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1(lean_object* v_00_u03b1_166_, lean_object* v_e_167_, lean_object* v_x_168_, lean_object* v_x_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_){
_start:
{
return l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___redArg(v_e_167_, v_x_168_, v_x_169_, v___y_170_, v___y_171_, v___y_172_, v___y_173_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1___boxed(lean_object* v_00_u03b1_177_, lean_object* v_e_178_, lean_object* v_x_179_, lean_object* v_x_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
lean_object* v_res_186_; 
{
struct lean_results_1 _res = l___private_Lean_Data_AssocList_0__Lean_AssocList_forIn_loop___at___00Lean_Meta_KExprMap_find_x3f_spec__1(v_00_u03b1_177_, v_e_178_, v_x_179_, v_x_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_);
v_res_186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_186_, 0, _res.v0);
}
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
return v_res_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_187_, lean_object* v_x_188_, size_t v_x_189_, lean_object* v_x_190_){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0___redArg(v_x_188_, v_x_189_, v_x_190_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_192_, lean_object* v_x_193_, lean_object* v_x_194_, lean_object* v_x_195_){
_start:
{
size_t v_x_1066__boxed_196_; lean_object* v_res_197_; 
v_x_1066__boxed_196_ = lean_unbox_usize(v_x_194_);
lean_dec(v_x_194_);
v_res_197_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0(v_00_u03b2_192_, v_x_193_, v_x_1066__boxed_196_, v_x_195_);
lean_dec(v_x_195_);
lean_dec_ref(v_x_193_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_198_, lean_object* v_keys_199_, lean_object* v_vals_200_, lean_object* v_heq_201_, lean_object* v_k_202_, lean_object* v_miss_203_, size_t v_i_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_199_, v_vals_200_, v_k_202_, v_miss_203_, v_i_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_206_, lean_object* v_keys_207_, lean_object* v_vals_208_, lean_object* v_heq_209_, lean_object* v_k_210_, lean_object* v_miss_211_, lean_object* v_i_212_){
_start:
{
size_t v_i_boxed_213_; lean_object* v_res_214_; 
v_i_boxed_213_ = lean_unbox_usize(v_i_212_);
lean_dec(v_i_212_);
v_res_214_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0_spec__0_spec__1(v_00_u03b2_206_, v_keys_207_, v_vals_208_, v_heq_209_, v_k_210_, v_miss_211_, v_i_boxed_213_);
lean_dec(v_miss_211_);
lean_dec(v_k_210_);
lean_dec_ref(v_vals_208_);
lean_dec_ref(v_keys_207_);
return v_res_214_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList___redArg(lean_object* v_ps_215_, lean_object* v_e_216_, lean_object* v_v_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
if (!lean_is_scalar(v_ps_215_))
{
lean_object* v_key_225_; lean_object* v_value_226_; lean_object* v_tail_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_245_; 
v_key_225_ = lean_ctor_get(v_ps_215_, 0);
v_value_226_ = lean_ctor_get(v_ps_215_, 1);
v_tail_227_ = lean_ctor_get(v_ps_215_, 2);
v_isSharedCheck_245_ = !lean_is_exclusive(v_ps_215_);
if (v_isSharedCheck_245_ == 0)
{
v___x_229_ = v_ps_215_;
v_isShared_230_ = v_isSharedCheck_245_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_tail_227_);
lean_inc(v_value_226_);
lean_inc(v_key_225_);
lean_dec(v_ps_215_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_245_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___y_231_; uint8_t v___y_232_; 
lean_inc(v_key_225_);
lean_inc_ref(v_e_216_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e_216_, v_key_225_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
v___y_231_ = _res.v0;
v___y_232_ = _res.v1;
}
if (v___y_232_ == 0)
{
uint8_t v___x_233_; 
v___x_233_ = lean_unbox(v___y_231_);
lean_dec(v___y_231_);
if (v___x_233_ == 0)
{
lean_object* v___y_234_; uint8_t v___y_235_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList___redArg(v_tail_227_, v_e_216_, v_v_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
v___y_234_ = _res.v0;
v___y_235_ = _res.v1;
}
if (v___y_235_ == 0)
{
lean_object* v___x_237_; 
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 2, v___y_234_);
v___x_237_ = v___x_229_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v_key_225_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_value_226_);
lean_ctor_set(v_reuseFailAlloc_239_, 2, v___y_234_);
v___x_237_ = v_reuseFailAlloc_239_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
uint8_t v_tag_238_; 
v_tag_238_ = 0;
struct lean_results_1 _res = {v___x_237_, v_tag_238_};
return _res;
}
}
else
{
lean_del_object(v___x_229_);
lean_dec(v_value_226_);
lean_dec(v_key_225_);
struct lean_results_1 _res = {v___y_234_, v___y_235_};
return _res;
}
}
else
{
lean_object* v___x_241_; 
lean_dec(v_value_226_);
lean_dec(v_key_225_);
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 1, v_v_217_);
lean_ctor_set(v___x_229_, 0, v_e_216_);
v___x_241_ = v___x_229_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v_e_216_);
lean_ctor_set(v_reuseFailAlloc_243_, 1, v_v_217_);
lean_ctor_set(v_reuseFailAlloc_243_, 2, v_tail_227_);
v___x_241_ = v_reuseFailAlloc_243_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
uint8_t v_tag_242_; 
v_tag_242_ = 0;
struct lean_results_1 _res = {v___x_241_, v_tag_242_};
return _res;
}
}
}
else
{
uint8_t v_tag_244_; 
lean_del_object(v___x_229_);
lean_dec(v_tail_227_);
lean_dec(v_value_226_);
lean_dec(v_key_225_);
lean_dec(v_v_217_);
lean_dec_ref(v_e_216_);
v_tag_244_ = 1;
struct lean_results_1 _res = {v___y_231_, v_tag_244_};
return _res;
}
}
}
else
{
lean_object* v___x_223_; uint8_t v_tag_224_; 
v___x_223_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_223_, 0, v_e_216_);
lean_ctor_set(v___x_223_, 1, v_v_217_);
lean_ctor_set(v___x_223_, 2, v_ps_215_);
v_tag_224_ = 0;
struct lean_results_1 _res = {v___x_223_, v_tag_224_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList___redArg___boxed(lean_object* v_ps_246_, lean_object* v_e_247_, lean_object* v_v_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_){
_start:
{
lean_object* v_res_254_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList___redArg(v_ps_246_, v_e_247_, v_v_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_);
v_res_254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_254_, 0, _res.v0);
}
lean_dec(v_a_252_);
lean_dec_ref(v_a_251_);
lean_dec(v_a_250_);
lean_dec_ref(v_a_249_);
return v_res_254_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList(lean_object* v_00_u03b1_255_, lean_object* v_ps_256_, lean_object* v_e_257_, lean_object* v_v_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_){
_start:
{
return l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList___redArg(v_ps_256_, v_e_257_, v_v_258_, v_a_259_, v_a_260_, v_a_261_, v_a_262_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList___boxed(lean_object* v_00_u03b1_266_, lean_object* v_ps_267_, lean_object* v_e_268_, lean_object* v_v_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_){
_start:
{
lean_object* v_res_275_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList(v_00_u03b1_266_, v_ps_267_, v_e_268_, v_v_269_, v_a_270_, v_a_271_, v_a_272_, v_a_273_);
v_res_275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_275_, 0, _res.v0);
}
lean_dec(v_a_273_);
lean_dec_ref(v_a_272_);
lean_dec(v_a_271_);
lean_dec_ref(v_a_270_);
return v_res_275_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_276_, lean_object* v_x_277_, lean_object* v_x_278_, lean_object* v_x_279_){
_start:
{
lean_object* v_ks_280_; lean_object* v_vs_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_305_; 
v_ks_280_ = lean_ctor_get(v_x_276_, 0);
v_vs_281_ = lean_ctor_get(v_x_276_, 1);
v_isSharedCheck_305_ = !lean_is_exclusive(v_x_276_);
if (v_isSharedCheck_305_ == 0)
{
v___x_283_ = v_x_276_;
v_isShared_284_ = v_isSharedCheck_305_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_vs_281_);
lean_inc(v_ks_280_);
lean_dec(v_x_276_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_305_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_285_ = lean_array_get_size(v_ks_280_);
v___x_286_ = lean_nat_dec_lt(v_x_277_, v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_290_; 
lean_dec(v_x_277_);
v___x_287_ = lean_array_push(v_ks_280_, v_x_278_);
v___x_288_ = lean_array_push(v_vs_281_, v_x_279_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 1, v___x_288_);
lean_ctor_set(v___x_283_, 0, v___x_287_);
v___x_290_ = v___x_283_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v___x_288_);
v___x_290_ = v_reuseFailAlloc_291_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
return v___x_290_;
}
}
else
{
lean_object* v_k_x27_292_; uint8_t v___x_293_; 
v_k_x27_292_ = lean_array_fget_borrowed(v_ks_280_, v_x_277_);
v___x_293_ = l_Lean_instBEqHeadIndex_beq(v_x_278_, v_k_x27_292_);
if (v___x_293_ == 0)
{
lean_object* v___x_295_; 
if (v_isShared_284_ == 0)
{
v___x_295_ = v___x_283_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_ks_280_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_vs_281_);
v___x_295_ = v_reuseFailAlloc_299_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = lean_unsigned_to_nat(1u);
v___x_297_ = lean_nat_add(v_x_277_, v___x_296_);
lean_dec(v_x_277_);
v_x_276_ = v___x_295_;
v_x_277_ = v___x_297_;
goto _start;
}
}
else
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_303_; 
v___x_300_ = lean_array_fset(v_ks_280_, v_x_277_, v_x_278_);
v___x_301_ = lean_array_fset(v_vs_281_, v_x_277_, v_x_279_);
lean_dec(v_x_277_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 1, v___x_301_);
lean_ctor_set(v___x_283_, 0, v___x_300_);
v___x_303_ = v___x_283_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v___x_300_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v___x_301_);
v___x_303_ = v_reuseFailAlloc_304_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
return v___x_303_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1___redArg(lean_object* v_n_306_, lean_object* v_k_307_, lean_object* v_v_308_){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_309_ = lean_unsigned_to_nat(0u);
v___x_310_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1_spec__2___redArg(v_n_306_, v___x_309_, v_k_307_, v_v_308_);
return v___x_310_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_311_; 
v___x_311_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_311_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg(lean_object* v_x_312_, size_t v_x_313_, size_t v_x_314_, lean_object* v_x_315_, lean_object* v_x_316_){
_start:
{
if (lean_ptr_tag(v_x_312_) == 0)
{
lean_object* v_es_317_; size_t v___x_318_; size_t v___x_319_; lean_object* v_j_320_; lean_object* v___x_321_; uint8_t v___x_322_; 
v_es_317_ = lean_ctor_get(v_x_312_, 0);
v___x_318_ = ((size_t)31ULL);
v___x_319_ = lean_usize_land(v_x_313_, v___x_318_);
v_j_320_ = lean_usize_to_nat(v___x_319_);
v___x_321_ = lean_array_get_size(v_es_317_);
v___x_322_ = lean_nat_dec_lt(v_j_320_, v___x_321_);
if (v___x_322_ == 0)
{
lean_dec(v_j_320_);
lean_dec(v_x_316_);
lean_dec(v_x_315_);
return v_x_312_;
}
else
{
lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_362_; 
lean_inc_ref(v_es_317_);
v_isSharedCheck_362_ = !lean_is_exclusive(v_x_312_);
if (v_isSharedCheck_362_ == 0)
{
lean_object* v_unused_363_; 
v_unused_363_ = lean_ctor_get(v_x_312_, 0);
lean_dec(v_unused_363_);
v___x_324_ = v_x_312_;
v_isShared_325_ = v_isSharedCheck_362_;
goto v_resetjp_323_;
}
else
{
lean_dec(v_x_312_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_362_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
lean_object* v_xs_326_; lean_object* v_v_327_; lean_object* v___x_328_; lean_object* v_xs_x27_329_; lean_object* v___y_331_; 
v_xs_326_ = lean_ensure_exclusive_array(v_es_317_);
v_v_327_ = lean_array_fget_borrowed(v_xs_326_, v_j_320_);
v___x_328_ = lean_box(0);
v_xs_x27_329_ = lean_array_fset_exclusive_no_dec(v_xs_326_, v_j_320_, v___x_328_);
switch(lean_obj_tag(v_v_327_))
{
case 0:
{
lean_object* v_key_336_; lean_object* v_val_337_; lean_object* v___x_339_; uint8_t v_isShared_340_; uint8_t v_isSharedCheck_347_; 
v_key_336_ = lean_ctor_get(v_v_327_, 0);
v_val_337_ = lean_ctor_get(v_v_327_, 1);
v_isSharedCheck_347_ = !lean_is_exclusive(v_v_327_);
if (v_isSharedCheck_347_ == 0)
{
v___x_339_ = v_v_327_;
v_isShared_340_ = v_isSharedCheck_347_;
goto v_resetjp_338_;
}
else
{
lean_inc(v_val_337_);
lean_inc(v_key_336_);
lean_dec(v_v_327_);
v___x_339_ = lean_box(0);
v_isShared_340_ = v_isSharedCheck_347_;
goto v_resetjp_338_;
}
v_resetjp_338_:
{
uint8_t v___x_341_; 
v___x_341_ = l_Lean_instBEqHeadIndex_beq(v_x_315_, v_key_336_);
if (v___x_341_ == 0)
{
lean_object* v___x_342_; lean_object* v___x_343_; 
lean_del_object(v___x_339_);
v___x_342_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_336_, v_val_337_, v_x_315_, v_x_316_);
v___x_343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_343_, 0, v___x_342_);
v___y_331_ = v___x_343_;
goto v___jp_330_;
}
else
{
lean_object* v___x_345_; 
lean_dec(v_val_337_);
lean_dec(v_key_336_);
if (v_isShared_340_ == 0)
{
lean_ctor_set(v___x_339_, 1, v_x_316_);
lean_ctor_set(v___x_339_, 0, v_x_315_);
v___x_345_ = v___x_339_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v_x_315_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v_x_316_);
v___x_345_ = v_reuseFailAlloc_346_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
v___y_331_ = v___x_345_;
goto v___jp_330_;
}
}
}
}
case 1:
{
lean_object* v_node_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_360_; 
v_node_348_ = lean_ctor_get(v_v_327_, 0);
v_isSharedCheck_360_ = !lean_is_exclusive(v_v_327_);
if (v_isSharedCheck_360_ == 0)
{
v___x_350_ = v_v_327_;
v_isShared_351_ = v_isSharedCheck_360_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_node_348_);
lean_dec(v_v_327_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_360_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
size_t v___x_352_; size_t v___x_353_; size_t v___x_354_; size_t v___x_355_; lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_352_ = ((size_t)5ULL);
v___x_353_ = lean_usize_shift_right(v_x_313_, v___x_352_);
v___x_354_ = ((size_t)1ULL);
v___x_355_ = lean_usize_add(v_x_314_, v___x_354_);
v___x_356_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg(v_node_348_, v___x_353_, v___x_355_, v_x_315_, v_x_316_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 0, v___x_356_);
v___x_358_ = v___x_350_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v___x_356_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
v___y_331_ = v___x_358_;
goto v___jp_330_;
}
}
}
case 2:
{
lean_object* v___x_361_; 
v___x_361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_361_, 0, v_x_315_);
lean_ctor_set(v___x_361_, 1, v_x_316_);
v___y_331_ = v___x_361_;
goto v___jp_330_;
}
default: LEAN_UNREACHABLE();
}
v___jp_330_:
{
lean_object* v___x_332_; lean_object* v___x_334_; 
v___x_332_ = lean_array_fset(v_xs_x27_329_, v_j_320_, v___y_331_);
lean_dec(v_j_320_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 0, v___x_332_);
v___x_334_ = v___x_324_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v___x_332_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
return v___x_334_;
}
}
}
}
}
else
{
lean_object* v_ks_364_; lean_object* v_vs_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_383_; 
v_ks_364_ = lean_ctor_get(v_x_312_, 0);
v_vs_365_ = lean_ctor_get(v_x_312_, 1);
v_isSharedCheck_383_ = !lean_is_exclusive(v_x_312_);
if (v_isSharedCheck_383_ == 0)
{
v___x_367_ = v_x_312_;
v_isShared_368_ = v_isSharedCheck_383_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_vs_365_);
lean_inc(v_ks_364_);
lean_dec(v_x_312_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_383_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
lean_object* v___x_370_; 
if (v_isShared_368_ == 0)
{
v___x_370_ = v___x_367_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v_ks_364_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v_vs_365_);
v___x_370_ = v_reuseFailAlloc_382_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
lean_object* v_newNode_371_; size_t v___x_372_; uint8_t v___x_373_; 
v_newNode_371_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1___redArg(v___x_370_, v_x_315_, v_x_316_);
v___x_372_ = ((size_t)7ULL);
v___x_373_ = lean_usize_dec_le(v___x_372_, v_x_314_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_374_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_371_);
v___x_375_ = lean_unsigned_to_nat(4u);
v___x_376_ = lean_nat_dec_lt(v___x_374_, v___x_375_);
lean_dec(v___x_374_);
if (v___x_376_ == 0)
{
lean_object* v_ks_377_; lean_object* v_vs_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v_ks_377_ = lean_ctor_get(v_newNode_371_, 0);
lean_inc_ref(v_ks_377_);
v_vs_378_ = lean_ctor_get(v_newNode_371_, 1);
lean_inc_ref(v_vs_378_);
lean_dec_ref(v_newNode_371_);
v___x_379_ = lean_unsigned_to_nat(0u);
v___x_380_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg___closed__0);
v___x_381_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2___redArg(v_x_314_, v_ks_377_, v_vs_378_, v___x_379_, v___x_380_);
lean_dec_ref(v_vs_378_);
lean_dec_ref(v_ks_377_);
return v___x_381_;
}
else
{
return v_newNode_371_;
}
}
else
{
return v_newNode_371_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2___redArg(size_t v_depth_384_, lean_object* v_keys_385_, lean_object* v_vals_386_, lean_object* v_i_387_, lean_object* v_entries_388_){
_start:
{
lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_389_ = lean_array_get_size(v_keys_385_);
v___x_390_ = lean_nat_dec_lt(v_i_387_, v___x_389_);
if (v___x_390_ == 0)
{
lean_dec(v_i_387_);
return v_entries_388_;
}
else
{
lean_object* v_k_391_; lean_object* v_v_392_; uint64_t v___x_393_; size_t v_h_394_; size_t v___x_395_; lean_object* v___x_396_; size_t v___x_397_; size_t v___x_398_; size_t v___x_399_; size_t v_h_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v_k_391_ = lean_array_fget_borrowed(v_keys_385_, v_i_387_);
v_v_392_ = lean_array_fget_borrowed(v_vals_386_, v_i_387_);
v___x_393_ = l_Lean_HeadIndex_hash(v_k_391_);
v_h_394_ = lean_uint64_to_usize(v___x_393_);
v___x_395_ = ((size_t)5ULL);
v___x_396_ = lean_unsigned_to_nat(1u);
v___x_397_ = ((size_t)1ULL);
v___x_398_ = lean_usize_sub(v_depth_384_, v___x_397_);
v___x_399_ = lean_usize_mul(v___x_395_, v___x_398_);
v_h_400_ = lean_usize_shift_right(v_h_394_, v___x_399_);
v___x_401_ = lean_nat_add(v_i_387_, v___x_396_);
lean_dec(v_i_387_);
lean_inc(v_v_392_);
lean_inc(v_k_391_);
v___x_402_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg(v_entries_388_, v_h_400_, v_depth_384_, v_k_391_, v_v_392_);
v_i_387_ = v___x_401_;
v_entries_388_ = v___x_402_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_404_, lean_object* v_keys_405_, lean_object* v_vals_406_, lean_object* v_i_407_, lean_object* v_entries_408_){
_start:
{
size_t v_depth_boxed_409_; lean_object* v_res_410_; 
v_depth_boxed_409_ = lean_unbox_usize(v_depth_404_);
lean_dec(v_depth_404_);
v_res_410_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2___redArg(v_depth_boxed_409_, v_keys_405_, v_vals_406_, v_i_407_, v_entries_408_);
lean_dec_ref(v_vals_406_);
lean_dec_ref(v_keys_405_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg___boxed(lean_object* v_x_411_, lean_object* v_x_412_, lean_object* v_x_413_, lean_object* v_x_414_, lean_object* v_x_415_){
_start:
{
size_t v_x_576__boxed_416_; size_t v_x_577__boxed_417_; lean_object* v_res_418_; 
v_x_576__boxed_416_ = lean_unbox_usize(v_x_412_);
lean_dec(v_x_412_);
v_x_577__boxed_417_ = lean_unbox_usize(v_x_413_);
lean_dec(v_x_413_);
v_res_418_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg(v_x_411_, v_x_576__boxed_416_, v_x_577__boxed_417_, v_x_414_, v_x_415_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0___redArg(lean_object* v_x_419_, lean_object* v_x_420_, lean_object* v_x_421_){
_start:
{
uint64_t v___x_422_; size_t v___x_423_; size_t v___x_424_; lean_object* v___x_425_; 
v___x_422_ = l_Lean_HeadIndex_hash(v_x_420_);
v___x_423_ = lean_uint64_to_usize(v___x_422_);
v___x_424_ = ((size_t)1ULL);
v___x_425_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg(v_x_419_, v___x_423_, v___x_424_, v_x_420_, v_x_421_);
return v___x_425_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_KExprMap_insert___redArg(lean_object* v_m_426_, lean_object* v_e_427_, lean_object* v_v_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_){
_start:
{
lean_object* v_k_434_; lean_object* v___x_435_; 
lean_inc_ref(v_e_427_);
v_k_434_ = l_Lean_Expr_toHeadIndex(v_e_427_);
v___x_435_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_KExprMap_find_x3f_spec__0___redArg(v_m_426_, v_k_434_);
if (!lean_is_scalar(v___x_435_))
{
lean_object* v_val_440_; lean_object* v___y_441_; uint8_t v___y_442_; 
v_val_440_ = lean_ctor_get(v___x_435_, 0);
lean_inc(v_val_440_);
lean_dec_ref_known(v___x_435_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_KExprMap_0__Lean_Meta_updateList___redArg(v_val_440_, v_e_427_, v_v_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_);
v___y_441_ = _res.v0;
v___y_442_ = _res.v1;
}
if (v___y_442_ == 0)
{
lean_object* v___x_443_; uint8_t v_tag_444_; 
v___x_443_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0___redArg(v_m_426_, v_k_434_, v___y_441_);
v_tag_444_ = 0;
struct lean_results_1 _res = {v___x_443_, v_tag_444_};
return _res;
}
else
{
uint8_t v_tag_445_; 
lean_dec(v_k_434_);
lean_dec_ref(v_m_426_);
v_tag_445_ = 1;
struct lean_results_1 _res = {v___y_441_, v_tag_445_};
return _res;
}
}
else
{
lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; uint8_t v_tag_439_; 
v___x_436_ = lean_box(0);
v___x_437_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_437_, 0, v_e_427_);
lean_ctor_set(v___x_437_, 1, v_v_428_);
lean_ctor_set(v___x_437_, 2, v___x_436_);
v___x_438_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0___redArg(v_m_426_, v_k_434_, v___x_437_);
v_tag_439_ = 0;
struct lean_results_1 _res = {v___x_438_, v_tag_439_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_KExprMap_insert___redArg___boxed(lean_object* v_m_446_, lean_object* v_e_447_, lean_object* v_v_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_){
_start:
{
lean_object* v_res_454_; 
{
struct lean_results_1 _res = l_Lean_Meta_KExprMap_insert___redArg(v_m_446_, v_e_447_, v_v_448_, v_a_449_, v_a_450_, v_a_451_, v_a_452_);
v_res_454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_454_, 0, _res.v0);
}
lean_dec(v_a_452_);
lean_dec_ref(v_a_451_);
lean_dec(v_a_450_);
lean_dec_ref(v_a_449_);
return v_res_454_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_KExprMap_insert(lean_object* v_00_u03b1_455_, lean_object* v_m_456_, lean_object* v_e_457_, lean_object* v_v_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
return l_Lean_Meta_KExprMap_insert___redArg(v_m_456_, v_e_457_, v_v_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_KExprMap_insert___boxed(lean_object* v_00_u03b1_466_, lean_object* v_m_467_, lean_object* v_e_468_, lean_object* v_v_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_){
_start:
{
lean_object* v_res_475_; 
{
struct lean_results_1 _res = l_Lean_Meta_KExprMap_insert(v_00_u03b1_466_, v_m_467_, v_e_468_, v_v_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_);
v_res_475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_475_, 0, _res.v0);
}
lean_dec(v_a_473_);
lean_dec_ref(v_a_472_);
lean_dec(v_a_471_);
lean_dec_ref(v_a_470_);
return v_res_475_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0(lean_object* v_00_u03b2_476_, lean_object* v_x_477_, lean_object* v_x_478_, lean_object* v_x_479_){
_start:
{
lean_object* v___x_480_; 
v___x_480_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0___redArg(v_x_477_, v_x_478_, v_x_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0(lean_object* v_00_u03b2_481_, lean_object* v_x_482_, size_t v_x_483_, size_t v_x_484_, lean_object* v_x_485_, lean_object* v_x_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___redArg(v_x_482_, v_x_483_, v_x_484_, v_x_485_, v_x_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_488_, lean_object* v_x_489_, lean_object* v_x_490_, lean_object* v_x_491_, lean_object* v_x_492_, lean_object* v_x_493_){
_start:
{
size_t v_x_791__boxed_494_; size_t v_x_792__boxed_495_; lean_object* v_res_496_; 
v_x_791__boxed_494_ = lean_unbox_usize(v_x_490_);
lean_dec(v_x_490_);
v_x_792__boxed_495_ = lean_unbox_usize(v_x_491_);
lean_dec(v_x_491_);
v_res_496_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0(v_00_u03b2_488_, v_x_489_, v_x_791__boxed_494_, v_x_792__boxed_495_, v_x_492_, v_x_493_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_497_, lean_object* v_n_498_, lean_object* v_k_499_, lean_object* v_v_500_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1___redArg(v_n_498_, v_k_499_, v_v_500_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_502_, size_t v_depth_503_, lean_object* v_keys_504_, lean_object* v_vals_505_, lean_object* v_heq_506_, lean_object* v_i_507_, lean_object* v_entries_508_){
_start:
{
lean_object* v___x_509_; 
v___x_509_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2___redArg(v_depth_503_, v_keys_504_, v_vals_505_, v_i_507_, v_entries_508_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_510_, lean_object* v_depth_511_, lean_object* v_keys_512_, lean_object* v_vals_513_, lean_object* v_heq_514_, lean_object* v_i_515_, lean_object* v_entries_516_){
_start:
{
size_t v_depth_boxed_517_; lean_object* v_res_518_; 
v_depth_boxed_517_ = lean_unbox_usize(v_depth_511_);
lean_dec(v_depth_511_);
v_res_518_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__2(v_00_u03b2_510_, v_depth_boxed_517_, v_keys_512_, v_vals_513_, v_heq_514_, v_i_515_, v_entries_516_);
lean_dec_ref(v_vals_513_);
lean_dec_ref(v_keys_512_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_519_, lean_object* v_x_520_, lean_object* v_x_521_, lean_object* v_x_522_, lean_object* v_x_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_KExprMap_insert_spec__0_spec__0_spec__1_spec__2___redArg(v_x_520_, v_x_521_, v_x_522_, v_x_523_);
return v___x_524_;
}
}
lean_object* runtime_initialize_Lean_Data_AssocList(uint8_t builtin);
lean_object* runtime_initialize_Lean_HeadIndex(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_KExprMap(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_AssocList(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_HeadIndex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_KExprMap(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_AssocList(uint8_t builtin);
lean_object* initialize_Lean_HeadIndex(uint8_t builtin);
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_KExprMap(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_AssocList(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_HeadIndex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_KExprMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_KExprMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_KExprMap(builtin);
}
#ifdef __cplusplus
}
#endif
