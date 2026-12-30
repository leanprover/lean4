// Lean compiler output
// Module: Lean.Meta.Sym.InferType
// Imports: public import Lean.Meta.Sym.SymM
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
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_inferTypeWithoutCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_inferTypeWithoutCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_getLevelWithoutCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_getLevelWithoutCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getLevel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_mkEqRefl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Sym_mkEqRefl___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_mkEqRefl___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_mkEqRefl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l_Lean_Meta_Sym_mkEqRefl___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_mkEqRefl___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_mkEqRefl___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_mkEqRefl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_Sym_mkEqRefl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_mkEqRefl___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_mkEqRefl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l_Lean_Meta_Sym_mkEqRefl___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_mkEqRefl___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkEqRefl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_inferTypeWithoutCache(lean_object* v_e_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_){
_start:
{
lean_object* v_keyedConfig_7_; uint8_t v_trackZetaDelta_8_; lean_object* v_zetaDeltaSet_9_; lean_object* v_lctx_10_; lean_object* v_localInstances_11_; lean_object* v_defEqCtx_x3f_12_; lean_object* v_synthPendingDepth_13_; lean_object* v_customCanUnfoldPredicate_x3f_14_; uint8_t v_univApprox_15_; uint8_t v_inTypeClassResolution_16_; uint8_t v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; 
v_keyedConfig_7_ = lean_ctor_get(v_a_2_, 0);
v_trackZetaDelta_8_ = lean_ctor_get_uint8(v_a_2_, sizeof(void*)*7);
v_zetaDeltaSet_9_ = lean_ctor_get(v_a_2_, 1);
v_lctx_10_ = lean_ctor_get(v_a_2_, 2);
v_localInstances_11_ = lean_ctor_get(v_a_2_, 3);
v_defEqCtx_x3f_12_ = lean_ctor_get(v_a_2_, 4);
v_synthPendingDepth_13_ = lean_ctor_get(v_a_2_, 5);
v_customCanUnfoldPredicate_x3f_14_ = lean_ctor_get(v_a_2_, 6);
v_univApprox_15_ = lean_ctor_get_uint8(v_a_2_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_16_ = lean_ctor_get_uint8(v_a_2_, sizeof(void*)*7 + 2);
v___x_17_ = 0;
lean_inc(v_customCanUnfoldPredicate_x3f_14_);
lean_inc(v_synthPendingDepth_13_);
lean_inc(v_defEqCtx_x3f_12_);
lean_inc_ref(v_localInstances_11_);
lean_inc_ref(v_lctx_10_);
lean_inc(v_zetaDeltaSet_9_);
lean_inc_ref(v_keyedConfig_7_);
v___x_18_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_18_, 0, v_keyedConfig_7_);
lean_ctor_set(v___x_18_, 1, v_zetaDeltaSet_9_);
lean_ctor_set(v___x_18_, 2, v_lctx_10_);
lean_ctor_set(v___x_18_, 3, v_localInstances_11_);
lean_ctor_set(v___x_18_, 4, v_defEqCtx_x3f_12_);
lean_ctor_set(v___x_18_, 5, v_synthPendingDepth_13_);
lean_ctor_set(v___x_18_, 6, v_customCanUnfoldPredicate_x3f_14_);
lean_ctor_set_uint8(v___x_18_, sizeof(void*)*7, v_trackZetaDelta_8_);
lean_ctor_set_uint8(v___x_18_, sizeof(void*)*7 + 1, v_univApprox_15_);
lean_ctor_set_uint8(v___x_18_, sizeof(void*)*7 + 2, v_inTypeClassResolution_16_);
lean_ctor_set_uint8(v___x_18_, sizeof(void*)*7 + 3, v___x_17_);
v___x_19_ = lean_infer_type(v_e_1_, v___x_18_, v_a_3_, v_a_4_, v_a_5_);
lean_dec_ref_known(v___x_18_, 7);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_19_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_19_);
lean_dec_ref(v___x_19_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_inferTypeWithoutCache___boxed(lean_object* v_e_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_){
_start:
{
lean_object* v_res_26_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_inferTypeWithoutCache(v_e_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_);
v_res_26_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_26_, 0, _res.v0);
}
lean_dec(v_a_24_);
lean_dec_ref(v_a_23_);
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
return v_res_26_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_getLevelWithoutCache(lean_object* v_type_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_){
_start:
{
lean_object* v_keyedConfig_33_; uint8_t v_trackZetaDelta_34_; lean_object* v_zetaDeltaSet_35_; lean_object* v_lctx_36_; lean_object* v_localInstances_37_; lean_object* v_defEqCtx_x3f_38_; lean_object* v_synthPendingDepth_39_; lean_object* v_customCanUnfoldPredicate_x3f_40_; uint8_t v_univApprox_41_; uint8_t v_inTypeClassResolution_42_; uint8_t v___x_43_; lean_object* v___x_44_; lean_object* v___y_45_; uint8_t v___y_46_; 
v_keyedConfig_33_ = lean_ctor_get(v_a_28_, 0);
v_trackZetaDelta_34_ = lean_ctor_get_uint8(v_a_28_, sizeof(void*)*7);
v_zetaDeltaSet_35_ = lean_ctor_get(v_a_28_, 1);
v_lctx_36_ = lean_ctor_get(v_a_28_, 2);
v_localInstances_37_ = lean_ctor_get(v_a_28_, 3);
v_defEqCtx_x3f_38_ = lean_ctor_get(v_a_28_, 4);
v_synthPendingDepth_39_ = lean_ctor_get(v_a_28_, 5);
v_customCanUnfoldPredicate_x3f_40_ = lean_ctor_get(v_a_28_, 6);
v_univApprox_41_ = lean_ctor_get_uint8(v_a_28_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_42_ = lean_ctor_get_uint8(v_a_28_, sizeof(void*)*7 + 2);
v___x_43_ = 0;
lean_inc(v_customCanUnfoldPredicate_x3f_40_);
lean_inc(v_synthPendingDepth_39_);
lean_inc(v_defEqCtx_x3f_38_);
lean_inc_ref(v_localInstances_37_);
lean_inc_ref(v_lctx_36_);
lean_inc(v_zetaDeltaSet_35_);
lean_inc_ref(v_keyedConfig_33_);
v___x_44_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_44_, 0, v_keyedConfig_33_);
lean_ctor_set(v___x_44_, 1, v_zetaDeltaSet_35_);
lean_ctor_set(v___x_44_, 2, v_lctx_36_);
lean_ctor_set(v___x_44_, 3, v_localInstances_37_);
lean_ctor_set(v___x_44_, 4, v_defEqCtx_x3f_38_);
lean_ctor_set(v___x_44_, 5, v_synthPendingDepth_39_);
lean_ctor_set(v___x_44_, 6, v_customCanUnfoldPredicate_x3f_40_);
lean_ctor_set_uint8(v___x_44_, sizeof(void*)*7, v_trackZetaDelta_34_);
lean_ctor_set_uint8(v___x_44_, sizeof(void*)*7 + 1, v_univApprox_41_);
lean_ctor_set_uint8(v___x_44_, sizeof(void*)*7 + 2, v_inTypeClassResolution_42_);
lean_ctor_set_uint8(v___x_44_, sizeof(void*)*7 + 3, v___x_43_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_type_27_, v___x_44_, v_a_29_, v_a_30_, v_a_31_);
v___y_45_ = _res.v0;
v___y_46_ = _res.v1;
}
lean_dec_ref_known(v___x_44_, 7);
struct lean_results_1 _res = {v___y_45_, v___y_46_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_getLevelWithoutCache___boxed(lean_object* v_type_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v_res_53_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_getLevelWithoutCache(v_type_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_);
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
lean_dec(v_a_51_);
lean_dec_ref(v_a_50_);
lean_dec(v_a_49_);
lean_dec_ref(v_a_48_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_54_, lean_object* v_vals_55_, lean_object* v_k_56_, lean_object* v_miss_57_, size_t v_i_58_){
_start:
{
size_t v___x_59_; uint8_t v___x_60_; 
v___x_59_ = lean_array_size(v_keys_54_);
v___x_60_ = lean_usize_dec_lt(v_i_58_, v___x_59_);
if (v___x_60_ == 0)
{
lean_inc(v_miss_57_);
return v_miss_57_;
}
else
{
lean_object* v_key_61_; size_t v___x_62_; size_t v___x_63_; uint8_t v___x_64_; 
v_key_61_ = lean_array_uget_borrowed(v_keys_54_, v_i_58_);
v___x_62_ = lean_ptr_addr(v_k_56_);
v___x_63_ = lean_ptr_addr(v_key_61_);
v___x_64_ = lean_usize_dec_eq(v___x_62_, v___x_63_);
if (v___x_64_ == 0)
{
size_t v___x_65_; size_t v___x_66_; 
v___x_65_ = ((size_t)1ULL);
v___x_66_ = lean_usize_add(v_i_58_, v___x_65_);
v_i_58_ = v___x_66_;
goto _start;
}
else
{
lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_68_ = lean_array_uget_borrowed(v_vals_55_, v_i_58_);
lean_inc(v___x_68_);
v___x_69_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_69_, 0, v___x_68_);
return v___x_69_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_70_, lean_object* v_vals_71_, lean_object* v_k_72_, lean_object* v_miss_73_, lean_object* v_i_74_){
_start:
{
size_t v_i_boxed_75_; lean_object* v_res_76_; 
v_i_boxed_75_ = lean_unbox_usize(v_i_74_);
lean_dec(v_i_74_);
v_res_76_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1___redArg(v_keys_70_, v_vals_71_, v_k_72_, v_miss_73_, v_i_boxed_75_);
lean_dec(v_miss_73_);
lean_dec_ref(v_k_72_);
lean_dec_ref(v_vals_71_);
lean_dec_ref(v_keys_70_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0___redArg(lean_object* v_x_77_, size_t v_x_78_, lean_object* v_x_79_){
_start:
{
if (lean_ptr_tag(v_x_77_) == 0)
{
lean_object* v_es_80_; lean_object* v___x_81_; size_t v___x_82_; size_t v___x_83_; lean_object* v_j_84_; lean_object* v___x_85_; 
v_es_80_ = lean_ctor_get(v_x_77_, 0);
v___x_81_ = lean_box(2);
v___x_82_ = ((size_t)31ULL);
v___x_83_ = lean_usize_land(v_x_78_, v___x_82_);
v_j_84_ = lean_usize_to_nat(v___x_83_);
v___x_85_ = lean_array_get_borrowed(v___x_81_, v_es_80_, v_j_84_);
lean_dec(v_j_84_);
switch(lean_obj_tag(v___x_85_))
{
case 0:
{
lean_object* v_key_86_; lean_object* v_val_87_; size_t v___x_88_; size_t v___x_89_; uint8_t v___x_90_; 
v_key_86_ = lean_ctor_get(v___x_85_, 0);
v_val_87_ = lean_ctor_get(v___x_85_, 1);
v___x_88_ = lean_ptr_addr(v_x_79_);
v___x_89_ = lean_ptr_addr(v_key_86_);
v___x_90_ = lean_usize_dec_eq(v___x_88_, v___x_89_);
if (v___x_90_ == 0)
{
lean_object* v___x_91_; 
v___x_91_ = lean_box(0);
return v___x_91_;
}
else
{
lean_object* v___x_92_; 
lean_inc(v_val_87_);
v___x_92_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_92_, 0, v_val_87_);
return v___x_92_;
}
}
case 1:
{
lean_object* v_node_93_; size_t v___x_94_; size_t v___x_95_; 
v_node_93_ = lean_ctor_get(v___x_85_, 0);
v___x_94_ = ((size_t)5ULL);
v___x_95_ = lean_usize_shift_right(v_x_78_, v___x_94_);
v_x_77_ = v_node_93_;
v_x_78_ = v___x_95_;
goto _start;
}
case 2:
{
lean_object* v___x_97_; 
v___x_97_ = lean_box(0);
return v___x_97_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_98_; lean_object* v_vs_99_; lean_object* v___x_100_; size_t v_i_101_; lean_object* v___x_102_; 
v_ks_98_ = lean_ctor_get(v_x_77_, 0);
v_vs_99_ = lean_ctor_get(v_x_77_, 1);
v___x_100_ = lean_box(0);
v_i_101_ = ((size_t)0ULL);
v___x_102_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1___redArg(v_ks_98_, v_vs_99_, v_x_79_, v___x_100_, v_i_101_);
return v___x_102_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0___redArg___boxed(lean_object* v_x_103_, lean_object* v_x_104_, lean_object* v_x_105_){
_start:
{
size_t v_x_2748__boxed_106_; lean_object* v_res_107_; 
v_x_2748__boxed_106_ = lean_unbox_usize(v_x_104_);
lean_dec(v_x_104_);
v_res_107_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0___redArg(v_x_103_, v_x_2748__boxed_106_, v_x_105_);
lean_dec_ref(v_x_105_);
lean_dec_ref(v_x_103_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0___redArg(lean_object* v_x_108_, lean_object* v_x_109_){
_start:
{
size_t v___x_110_; size_t v___x_111_; size_t v___x_112_; uint64_t v___x_113_; size_t v___x_114_; lean_object* v___x_115_; 
v___x_110_ = lean_ptr_addr(v_x_109_);
v___x_111_ = ((size_t)3ULL);
v___x_112_ = lean_usize_shift_right(v___x_110_, v___x_111_);
v___x_113_ = lean_usize_to_uint64(v___x_112_);
v___x_114_ = lean_uint64_to_usize(v___x_113_);
v___x_115_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0___redArg(v_x_108_, v___x_114_, v_x_109_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0___redArg___boxed(lean_object* v_x_116_, lean_object* v_x_117_){
_start:
{
lean_object* v_res_118_; 
v_res_118_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0___redArg(v_x_116_, v_x_117_);
lean_dec_ref(v_x_117_);
lean_dec_ref(v_x_116_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_119_, lean_object* v_x_120_, lean_object* v_x_121_, lean_object* v_x_122_){
_start:
{
lean_object* v_ks_123_; lean_object* v_vs_124_; lean_object* v___x_126_; uint8_t v_isShared_127_; uint8_t v_isSharedCheck_150_; 
v_ks_123_ = lean_ctor_get(v_x_119_, 0);
v_vs_124_ = lean_ctor_get(v_x_119_, 1);
v_isSharedCheck_150_ = !lean_is_exclusive(v_x_119_);
if (v_isSharedCheck_150_ == 0)
{
v___x_126_ = v_x_119_;
v_isShared_127_ = v_isSharedCheck_150_;
goto v_resetjp_125_;
}
else
{
lean_inc(v_vs_124_);
lean_inc(v_ks_123_);
lean_dec(v_x_119_);
v___x_126_ = lean_box(0);
v_isShared_127_ = v_isSharedCheck_150_;
goto v_resetjp_125_;
}
v_resetjp_125_:
{
lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_128_ = lean_array_get_size(v_ks_123_);
v___x_129_ = lean_nat_dec_lt(v_x_120_, v___x_128_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_133_; 
lean_dec(v_x_120_);
v___x_130_ = lean_array_push(v_ks_123_, v_x_121_);
v___x_131_ = lean_array_push(v_vs_124_, v_x_122_);
if (v_isShared_127_ == 0)
{
lean_ctor_set(v___x_126_, 1, v___x_131_);
lean_ctor_set(v___x_126_, 0, v___x_130_);
v___x_133_ = v___x_126_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_130_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v___x_131_);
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
lean_object* v_k_x27_135_; size_t v___x_136_; size_t v___x_137_; uint8_t v___x_138_; 
v_k_x27_135_ = lean_array_fget_borrowed(v_ks_123_, v_x_120_);
v___x_136_ = lean_ptr_addr(v_x_121_);
v___x_137_ = lean_ptr_addr(v_k_x27_135_);
v___x_138_ = lean_usize_dec_eq(v___x_136_, v___x_137_);
if (v___x_138_ == 0)
{
lean_object* v___x_140_; 
if (v_isShared_127_ == 0)
{
v___x_140_ = v___x_126_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v_ks_123_);
lean_ctor_set(v_reuseFailAlloc_144_, 1, v_vs_124_);
v___x_140_ = v_reuseFailAlloc_144_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_141_ = lean_unsigned_to_nat(1u);
v___x_142_ = lean_nat_add(v_x_120_, v___x_141_);
lean_dec(v_x_120_);
v_x_119_ = v___x_140_;
v_x_120_ = v___x_142_;
goto _start;
}
}
else
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_148_; 
v___x_145_ = lean_array_fset(v_ks_123_, v_x_120_, v_x_121_);
v___x_146_ = lean_array_fset(v_vs_124_, v_x_120_, v_x_122_);
lean_dec(v_x_120_);
if (v_isShared_127_ == 0)
{
lean_ctor_set(v___x_126_, 1, v___x_146_);
lean_ctor_set(v___x_126_, 0, v___x_145_);
v___x_148_ = v___x_126_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v___x_145_);
lean_ctor_set(v_reuseFailAlloc_149_, 1, v___x_146_);
v___x_148_ = v_reuseFailAlloc_149_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
return v___x_148_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4___redArg(lean_object* v_n_151_, lean_object* v_k_152_, lean_object* v_v_153_){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_154_ = lean_unsigned_to_nat(0u);
v___x_155_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4_spec__5___redArg(v_n_151_, v___x_154_, v_k_152_, v_v_153_);
return v___x_155_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_156_; 
v___x_156_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg(lean_object* v_x_157_, size_t v_x_158_, size_t v_x_159_, lean_object* v_x_160_, lean_object* v_x_161_){
_start:
{
if (lean_ptr_tag(v_x_157_) == 0)
{
lean_object* v_es_162_; size_t v___x_163_; size_t v___x_164_; lean_object* v_j_165_; lean_object* v___x_166_; uint8_t v___x_167_; 
v_es_162_ = lean_ctor_get(v_x_157_, 0);
v___x_163_ = ((size_t)31ULL);
v___x_164_ = lean_usize_land(v_x_158_, v___x_163_);
v_j_165_ = lean_usize_to_nat(v___x_164_);
v___x_166_ = lean_array_get_size(v_es_162_);
v___x_167_ = lean_nat_dec_lt(v_j_165_, v___x_166_);
if (v___x_167_ == 0)
{
lean_dec(v_j_165_);
lean_dec(v_x_161_);
lean_dec_ref(v_x_160_);
return v_x_157_;
}
else
{
lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_209_; 
lean_inc_ref(v_es_162_);
v_isSharedCheck_209_ = !lean_is_exclusive(v_x_157_);
if (v_isSharedCheck_209_ == 0)
{
lean_object* v_unused_210_; 
v_unused_210_ = lean_ctor_get(v_x_157_, 0);
lean_dec(v_unused_210_);
v___x_169_ = v_x_157_;
v_isShared_170_ = v_isSharedCheck_209_;
goto v_resetjp_168_;
}
else
{
lean_dec(v_x_157_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_209_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v_xs_171_; lean_object* v_v_172_; lean_object* v___x_173_; lean_object* v_xs_x27_174_; lean_object* v___y_176_; 
v_xs_171_ = lean_ensure_exclusive_array(v_es_162_);
v_v_172_ = lean_array_fget_borrowed(v_xs_171_, v_j_165_);
v___x_173_ = lean_box(0);
v_xs_x27_174_ = lean_array_fset_exclusive_no_dec(v_xs_171_, v_j_165_, v___x_173_);
switch(lean_obj_tag(v_v_172_))
{
case 0:
{
lean_object* v_key_181_; lean_object* v_val_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_194_; 
v_key_181_ = lean_ctor_get(v_v_172_, 0);
v_val_182_ = lean_ctor_get(v_v_172_, 1);
v_isSharedCheck_194_ = !lean_is_exclusive(v_v_172_);
if (v_isSharedCheck_194_ == 0)
{
v___x_184_ = v_v_172_;
v_isShared_185_ = v_isSharedCheck_194_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_val_182_);
lean_inc(v_key_181_);
lean_dec(v_v_172_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_194_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
size_t v___x_186_; size_t v___x_187_; uint8_t v___x_188_; 
v___x_186_ = lean_ptr_addr(v_x_160_);
v___x_187_ = lean_ptr_addr(v_key_181_);
v___x_188_ = lean_usize_dec_eq(v___x_186_, v___x_187_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; lean_object* v___x_190_; 
lean_del_object(v___x_184_);
v___x_189_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_181_, v_val_182_, v_x_160_, v_x_161_);
v___x_190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_190_, 0, v___x_189_);
v___y_176_ = v___x_190_;
goto v___jp_175_;
}
else
{
lean_object* v___x_192_; 
lean_dec(v_val_182_);
lean_dec(v_key_181_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 1, v_x_161_);
lean_ctor_set(v___x_184_, 0, v_x_160_);
v___x_192_ = v___x_184_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_x_160_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_x_161_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
v___y_176_ = v___x_192_;
goto v___jp_175_;
}
}
}
}
case 1:
{
lean_object* v_node_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_207_; 
v_node_195_ = lean_ctor_get(v_v_172_, 0);
v_isSharedCheck_207_ = !lean_is_exclusive(v_v_172_);
if (v_isSharedCheck_207_ == 0)
{
v___x_197_ = v_v_172_;
v_isShared_198_ = v_isSharedCheck_207_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_node_195_);
lean_dec(v_v_172_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_207_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
size_t v___x_199_; size_t v___x_200_; size_t v___x_201_; size_t v___x_202_; lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_199_ = ((size_t)5ULL);
v___x_200_ = lean_usize_shift_right(v_x_158_, v___x_199_);
v___x_201_ = ((size_t)1ULL);
v___x_202_ = lean_usize_add(v_x_159_, v___x_201_);
v___x_203_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg(v_node_195_, v___x_200_, v___x_202_, v_x_160_, v_x_161_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 0, v___x_203_);
v___x_205_ = v___x_197_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
v___y_176_ = v___x_205_;
goto v___jp_175_;
}
}
}
case 2:
{
lean_object* v___x_208_; 
v___x_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_208_, 0, v_x_160_);
lean_ctor_set(v___x_208_, 1, v_x_161_);
v___y_176_ = v___x_208_;
goto v___jp_175_;
}
default: LEAN_UNREACHABLE();
}
v___jp_175_:
{
lean_object* v___x_177_; lean_object* v___x_179_; 
v___x_177_ = lean_array_fset(v_xs_x27_174_, v_j_165_, v___y_176_);
lean_dec(v_j_165_);
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 0, v___x_177_);
v___x_179_ = v___x_169_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_180_; 
v_reuseFailAlloc_180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_180_, 0, v___x_177_);
v___x_179_ = v_reuseFailAlloc_180_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
return v___x_179_;
}
}
}
}
}
else
{
lean_object* v_ks_211_; lean_object* v_vs_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_230_; 
v_ks_211_ = lean_ctor_get(v_x_157_, 0);
v_vs_212_ = lean_ctor_get(v_x_157_, 1);
v_isSharedCheck_230_ = !lean_is_exclusive(v_x_157_);
if (v_isSharedCheck_230_ == 0)
{
v___x_214_ = v_x_157_;
v_isShared_215_ = v_isSharedCheck_230_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_vs_212_);
lean_inc(v_ks_211_);
lean_dec(v_x_157_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_230_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___x_217_; 
if (v_isShared_215_ == 0)
{
v___x_217_ = v___x_214_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v_ks_211_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v_vs_212_);
v___x_217_ = v_reuseFailAlloc_229_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v_newNode_218_; size_t v___x_219_; uint8_t v___x_220_; 
v_newNode_218_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4___redArg(v___x_217_, v_x_160_, v_x_161_);
v___x_219_ = ((size_t)7ULL);
v___x_220_ = lean_usize_dec_le(v___x_219_, v_x_159_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_221_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_218_);
v___x_222_ = lean_unsigned_to_nat(4u);
v___x_223_ = lean_nat_dec_lt(v___x_221_, v___x_222_);
lean_dec(v___x_221_);
if (v___x_223_ == 0)
{
lean_object* v_ks_224_; lean_object* v_vs_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v_ks_224_ = lean_ctor_get(v_newNode_218_, 0);
lean_inc_ref(v_ks_224_);
v_vs_225_ = lean_ctor_get(v_newNode_218_, 1);
lean_inc_ref(v_vs_225_);
lean_dec_ref(v_newNode_218_);
v___x_226_ = lean_unsigned_to_nat(0u);
v___x_227_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg___closed__0);
v___x_228_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5___redArg(v_x_159_, v_ks_224_, v_vs_225_, v___x_226_, v___x_227_);
lean_dec_ref(v_vs_225_);
lean_dec_ref(v_ks_224_);
return v___x_228_;
}
else
{
return v_newNode_218_;
}
}
else
{
return v_newNode_218_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5___redArg(size_t v_depth_231_, lean_object* v_keys_232_, lean_object* v_vals_233_, lean_object* v_i_234_, lean_object* v_entries_235_){
_start:
{
lean_object* v___x_236_; uint8_t v___x_237_; 
v___x_236_ = lean_array_get_size(v_keys_232_);
v___x_237_ = lean_nat_dec_lt(v_i_234_, v___x_236_);
if (v___x_237_ == 0)
{
lean_dec(v_i_234_);
return v_entries_235_;
}
else
{
lean_object* v_k_238_; lean_object* v_v_239_; size_t v___x_240_; size_t v___x_241_; size_t v___x_242_; uint64_t v___x_243_; size_t v_h_244_; size_t v___x_245_; lean_object* v___x_246_; size_t v___x_247_; size_t v___x_248_; size_t v___x_249_; size_t v_h_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v_k_238_ = lean_array_fget_borrowed(v_keys_232_, v_i_234_);
v_v_239_ = lean_array_fget_borrowed(v_vals_233_, v_i_234_);
v___x_240_ = lean_ptr_addr(v_k_238_);
v___x_241_ = ((size_t)3ULL);
v___x_242_ = lean_usize_shift_right(v___x_240_, v___x_241_);
v___x_243_ = lean_usize_to_uint64(v___x_242_);
v_h_244_ = lean_uint64_to_usize(v___x_243_);
v___x_245_ = ((size_t)5ULL);
v___x_246_ = lean_unsigned_to_nat(1u);
v___x_247_ = ((size_t)1ULL);
v___x_248_ = lean_usize_sub(v_depth_231_, v___x_247_);
v___x_249_ = lean_usize_mul(v___x_245_, v___x_248_);
v_h_250_ = lean_usize_shift_right(v_h_244_, v___x_249_);
v___x_251_ = lean_nat_add(v_i_234_, v___x_246_);
lean_dec(v_i_234_);
lean_inc(v_v_239_);
lean_inc(v_k_238_);
v___x_252_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg(v_entries_235_, v_h_250_, v_depth_231_, v_k_238_, v_v_239_);
v_i_234_ = v___x_251_;
v_entries_235_ = v___x_252_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_254_, lean_object* v_keys_255_, lean_object* v_vals_256_, lean_object* v_i_257_, lean_object* v_entries_258_){
_start:
{
size_t v_depth_boxed_259_; lean_object* v_res_260_; 
v_depth_boxed_259_ = lean_unbox_usize(v_depth_254_);
lean_dec(v_depth_254_);
v_res_260_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5___redArg(v_depth_boxed_259_, v_keys_255_, v_vals_256_, v_i_257_, v_entries_258_);
lean_dec_ref(v_vals_256_);
lean_dec_ref(v_keys_255_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg___boxed(lean_object* v_x_261_, lean_object* v_x_262_, lean_object* v_x_263_, lean_object* v_x_264_, lean_object* v_x_265_){
_start:
{
size_t v_x_2900__boxed_266_; size_t v_x_2901__boxed_267_; lean_object* v_res_268_; 
v_x_2900__boxed_266_ = lean_unbox_usize(v_x_262_);
lean_dec(v_x_262_);
v_x_2901__boxed_267_ = lean_unbox_usize(v_x_263_);
lean_dec(v_x_263_);
v_res_268_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg(v_x_261_, v_x_2900__boxed_266_, v_x_2901__boxed_267_, v_x_264_, v_x_265_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1___redArg(lean_object* v_x_269_, lean_object* v_x_270_, lean_object* v_x_271_){
_start:
{
size_t v___x_272_; size_t v___x_273_; size_t v___x_274_; uint64_t v___x_275_; size_t v___x_276_; size_t v___x_277_; lean_object* v___x_278_; 
v___x_272_ = lean_ptr_addr(v_x_270_);
v___x_273_ = ((size_t)3ULL);
v___x_274_ = lean_usize_shift_right(v___x_272_, v___x_273_);
v___x_275_ = lean_usize_to_uint64(v___x_274_);
v___x_276_ = lean_uint64_to_usize(v___x_275_);
v___x_277_ = ((size_t)1ULL);
v___x_278_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg(v_x_269_, v___x_276_, v___x_277_, v_x_270_, v_x_271_);
return v___x_278_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_inferType(lean_object* v_e_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_){
_start:
{
lean_object* v___x_287_; lean_object* v_inferType_288_; lean_object* v___x_289_; 
v___x_287_ = lean_st_ref_get(v_a_281_);
v_inferType_288_ = lean_ctor_get(v___x_287_, 5);
lean_inc_ref(v_inferType_288_);
lean_dec(v___x_287_);
v___x_289_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0___redArg(v_inferType_288_, v_e_279_);
lean_dec_ref(v_inferType_288_);
if (lean_obj_tag(v___x_289_) == 1)
{
lean_object* v_val_290_; uint8_t v_tag_291_; 
lean_dec_ref(v_e_279_);
v_val_290_ = lean_ctor_get(v___x_289_, 0);
lean_inc(v_val_290_);
lean_dec_ref_known(v___x_289_, 1);
v_tag_291_ = 0;
struct lean_results_1 _res = {v_val_290_, v_tag_291_};
return _res;
}
else
{
lean_object* v___y_292_; uint8_t v___y_293_; 
lean_dec(v___x_289_);
lean_inc_ref(v_e_279_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_inferTypeWithoutCache(v_e_279_, v_a_282_, v_a_283_, v_a_284_, v_a_285_);
v___y_292_ = _res.v0;
v___y_293_ = _res.v1;
}
if (v___y_293_ == 0)
{
lean_object* v___y_294_; uint8_t v___y_295_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___y_292_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_);
v___y_294_ = _res.v0;
v___y_295_ = _res.v1;
}
if (v___y_295_ == 0)
{
lean_object* v___x_296_; lean_object* v_share_297_; lean_object* v_maxFVar_298_; lean_object* v_proofInstInfo_299_; lean_object* v_proofInstInfoFVar_300_; lean_object* v_letValue_301_; lean_object* v_inferType_302_; lean_object* v_getLevel_303_; lean_object* v_congrInfo_304_; lean_object* v_defEqI_305_; lean_object* v_extensions_306_; lean_object* v_issues_307_; lean_object* v_canon_308_; lean_object* v_instanceOverrides_309_; uint8_t v_debug_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_320_; 
v___x_296_ = lean_st_ref_take(v_a_281_);
v_share_297_ = lean_ctor_get(v___x_296_, 0);
v_maxFVar_298_ = lean_ctor_get(v___x_296_, 1);
v_proofInstInfo_299_ = lean_ctor_get(v___x_296_, 2);
v_proofInstInfoFVar_300_ = lean_ctor_get(v___x_296_, 3);
v_letValue_301_ = lean_ctor_get(v___x_296_, 4);
v_inferType_302_ = lean_ctor_get(v___x_296_, 5);
v_getLevel_303_ = lean_ctor_get(v___x_296_, 6);
v_congrInfo_304_ = lean_ctor_get(v___x_296_, 7);
v_defEqI_305_ = lean_ctor_get(v___x_296_, 8);
v_extensions_306_ = lean_ctor_get(v___x_296_, 9);
v_issues_307_ = lean_ctor_get(v___x_296_, 10);
v_canon_308_ = lean_ctor_get(v___x_296_, 11);
v_instanceOverrides_309_ = lean_ctor_get(v___x_296_, 12);
v_debug_310_ = lean_ctor_get_uint8(v___x_296_, sizeof(void*)*13);
v_isSharedCheck_320_ = !lean_is_exclusive(v___x_296_);
if (v_isSharedCheck_320_ == 0)
{
v___x_312_ = v___x_296_;
v_isShared_313_ = v_isSharedCheck_320_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_instanceOverrides_309_);
lean_inc(v_canon_308_);
lean_inc(v_issues_307_);
lean_inc(v_extensions_306_);
lean_inc(v_defEqI_305_);
lean_inc(v_congrInfo_304_);
lean_inc(v_getLevel_303_);
lean_inc(v_inferType_302_);
lean_inc(v_letValue_301_);
lean_inc(v_proofInstInfoFVar_300_);
lean_inc(v_proofInstInfo_299_);
lean_inc(v_maxFVar_298_);
lean_inc(v_share_297_);
lean_dec(v___x_296_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_320_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
lean_object* v___x_314_; lean_object* v___x_316_; 
lean_inc(v___y_294_);
v___x_314_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1___redArg(v_inferType_302_, v_e_279_, v___y_294_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 5, v___x_314_);
v___x_316_ = v___x_312_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v_share_297_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v_maxFVar_298_);
lean_ctor_set(v_reuseFailAlloc_319_, 2, v_proofInstInfo_299_);
lean_ctor_set(v_reuseFailAlloc_319_, 3, v_proofInstInfoFVar_300_);
lean_ctor_set(v_reuseFailAlloc_319_, 4, v_letValue_301_);
lean_ctor_set(v_reuseFailAlloc_319_, 5, v___x_314_);
lean_ctor_set(v_reuseFailAlloc_319_, 6, v_getLevel_303_);
lean_ctor_set(v_reuseFailAlloc_319_, 7, v_congrInfo_304_);
lean_ctor_set(v_reuseFailAlloc_319_, 8, v_defEqI_305_);
lean_ctor_set(v_reuseFailAlloc_319_, 9, v_extensions_306_);
lean_ctor_set(v_reuseFailAlloc_319_, 10, v_issues_307_);
lean_ctor_set(v_reuseFailAlloc_319_, 11, v_canon_308_);
lean_ctor_set(v_reuseFailAlloc_319_, 12, v_instanceOverrides_309_);
lean_ctor_set_uint8(v_reuseFailAlloc_319_, sizeof(void*)*13, v_debug_310_);
v___x_316_ = v_reuseFailAlloc_319_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
lean_object* v___x_317_; uint8_t v_tag_318_; 
v___x_317_ = lean_st_ref_put(v_a_281_, v___x_316_);
v_tag_318_ = 0;
struct lean_results_1 _res = {v___y_294_, v_tag_318_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_279_);
struct lean_results_1 _res = {v___y_294_, v___y_295_};
return _res;
}
}
else
{
lean_dec_ref(v_e_279_);
struct lean_results_1 _res = {v___y_292_, v___y_293_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_inferType___boxed(lean_object* v_e_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_){
_start:
{
lean_object* v_res_329_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_321_, v_a_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_);
v_res_329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_329_, 0, _res.v0);
}
lean_dec(v_a_327_);
lean_dec_ref(v_a_326_);
lean_dec(v_a_325_);
lean_dec_ref(v_a_324_);
lean_dec(v_a_323_);
lean_dec_ref(v_a_322_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0(lean_object* v_00_u03b2_330_, lean_object* v_x_331_, lean_object* v_x_332_){
_start:
{
lean_object* v___x_333_; 
v___x_333_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0___redArg(v_x_331_, v_x_332_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0___boxed(lean_object* v_00_u03b2_334_, lean_object* v_x_335_, lean_object* v_x_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0(v_00_u03b2_334_, v_x_335_, v_x_336_);
lean_dec_ref(v_x_336_);
lean_dec_ref(v_x_335_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1(lean_object* v_00_u03b2_338_, lean_object* v_x_339_, lean_object* v_x_340_, lean_object* v_x_341_){
_start:
{
lean_object* v___x_342_; 
v___x_342_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1___redArg(v_x_339_, v_x_340_, v_x_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0(lean_object* v_00_u03b2_343_, lean_object* v_x_344_, size_t v_x_345_, lean_object* v_x_346_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0___redArg(v_x_344_, v_x_345_, v_x_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0___boxed(lean_object* v_00_u03b2_348_, lean_object* v_x_349_, lean_object* v_x_350_, lean_object* v_x_351_){
_start:
{
size_t v_x_3144__boxed_352_; lean_object* v_res_353_; 
v_x_3144__boxed_352_ = lean_unbox_usize(v_x_350_);
lean_dec(v_x_350_);
v_res_353_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0(v_00_u03b2_348_, v_x_349_, v_x_3144__boxed_352_, v_x_351_);
lean_dec_ref(v_x_351_);
lean_dec_ref(v_x_349_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2(lean_object* v_00_u03b2_354_, lean_object* v_x_355_, size_t v_x_356_, size_t v_x_357_, lean_object* v_x_358_, lean_object* v_x_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___redArg(v_x_355_, v_x_356_, v_x_357_, v_x_358_, v_x_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2___boxed(lean_object* v_00_u03b2_361_, lean_object* v_x_362_, lean_object* v_x_363_, lean_object* v_x_364_, lean_object* v_x_365_, lean_object* v_x_366_){
_start:
{
size_t v_x_3155__boxed_367_; size_t v_x_3156__boxed_368_; lean_object* v_res_369_; 
v_x_3155__boxed_367_ = lean_unbox_usize(v_x_363_);
lean_dec(v_x_363_);
v_x_3156__boxed_368_ = lean_unbox_usize(v_x_364_);
lean_dec(v_x_364_);
v_res_369_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2(v_00_u03b2_361_, v_x_362_, v_x_3155__boxed_367_, v_x_3156__boxed_368_, v_x_365_, v_x_366_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_370_, lean_object* v_keys_371_, lean_object* v_vals_372_, lean_object* v_heq_373_, lean_object* v_k_374_, lean_object* v_miss_375_, size_t v_i_376_){
_start:
{
lean_object* v___x_377_; 
v___x_377_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1___redArg(v_keys_371_, v_vals_372_, v_k_374_, v_miss_375_, v_i_376_);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_378_, lean_object* v_keys_379_, lean_object* v_vals_380_, lean_object* v_heq_381_, lean_object* v_k_382_, lean_object* v_miss_383_, lean_object* v_i_384_){
_start:
{
size_t v_i_boxed_385_; lean_object* v_res_386_; 
v_i_boxed_385_ = lean_unbox_usize(v_i_384_);
lean_dec(v_i_384_);
v_res_386_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0_spec__0_spec__1(v_00_u03b2_378_, v_keys_379_, v_vals_380_, v_heq_381_, v_k_382_, v_miss_383_, v_i_boxed_385_);
lean_dec(v_miss_383_);
lean_dec_ref(v_k_382_);
lean_dec_ref(v_vals_380_);
lean_dec_ref(v_keys_379_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_387_, lean_object* v_n_388_, lean_object* v_k_389_, lean_object* v_v_390_){
_start:
{
lean_object* v___x_391_; 
v___x_391_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4___redArg(v_n_388_, v_k_389_, v_v_390_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_392_, size_t v_depth_393_, lean_object* v_keys_394_, lean_object* v_vals_395_, lean_object* v_heq_396_, lean_object* v_i_397_, lean_object* v_entries_398_){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5___redArg(v_depth_393_, v_keys_394_, v_vals_395_, v_i_397_, v_entries_398_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_400_, lean_object* v_depth_401_, lean_object* v_keys_402_, lean_object* v_vals_403_, lean_object* v_heq_404_, lean_object* v_i_405_, lean_object* v_entries_406_){
_start:
{
size_t v_depth_boxed_407_; lean_object* v_res_408_; 
v_depth_boxed_407_ = lean_unbox_usize(v_depth_401_);
lean_dec(v_depth_401_);
v_res_408_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__5(v_00_u03b2_400_, v_depth_boxed_407_, v_keys_402_, v_vals_403_, v_heq_404_, v_i_405_, v_entries_406_);
lean_dec_ref(v_vals_403_);
lean_dec_ref(v_keys_402_);
return v_res_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_409_, lean_object* v_x_410_, lean_object* v_x_411_, lean_object* v_x_412_, lean_object* v_x_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1_spec__2_spec__4_spec__5___redArg(v_x_410_, v_x_411_, v_x_412_, v_x_413_);
return v___x_414_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getLevel___redArg(lean_object* v_type_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v___x_422_; lean_object* v_getLevel_423_; lean_object* v___x_424_; 
v___x_422_ = lean_st_ref_get(v_a_416_);
v_getLevel_423_ = lean_ctor_get(v___x_422_, 6);
lean_inc_ref(v_getLevel_423_);
lean_dec(v___x_422_);
v___x_424_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_inferType_spec__0___redArg(v_getLevel_423_, v_type_415_);
lean_dec_ref(v_getLevel_423_);
if (lean_obj_tag(v___x_424_) == 1)
{
lean_object* v_val_425_; uint8_t v_tag_426_; 
lean_dec_ref(v_type_415_);
v_val_425_ = lean_ctor_get(v___x_424_, 0);
lean_inc(v_val_425_);
lean_dec_ref_known(v___x_424_, 1);
v_tag_426_ = 0;
struct lean_results_1 _res = {v_val_425_, v_tag_426_};
return _res;
}
else
{
lean_object* v___y_427_; uint8_t v___y_428_; 
lean_dec(v___x_424_);
lean_inc_ref(v_type_415_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_InferType_0__Lean_Meta_Sym_getLevelWithoutCache(v_type_415_, v_a_417_, v_a_418_, v_a_419_, v_a_420_);
v___y_427_ = _res.v0;
v___y_428_ = _res.v1;
}
if (v___y_428_ == 0)
{
lean_object* v___x_429_; lean_object* v_share_430_; lean_object* v_maxFVar_431_; lean_object* v_proofInstInfo_432_; lean_object* v_proofInstInfoFVar_433_; lean_object* v_letValue_434_; lean_object* v_inferType_435_; lean_object* v_getLevel_436_; lean_object* v_congrInfo_437_; lean_object* v_defEqI_438_; lean_object* v_extensions_439_; lean_object* v_issues_440_; lean_object* v_canon_441_; lean_object* v_instanceOverrides_442_; uint8_t v_debug_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_453_; 
v___x_429_ = lean_st_ref_take(v_a_416_);
v_share_430_ = lean_ctor_get(v___x_429_, 0);
v_maxFVar_431_ = lean_ctor_get(v___x_429_, 1);
v_proofInstInfo_432_ = lean_ctor_get(v___x_429_, 2);
v_proofInstInfoFVar_433_ = lean_ctor_get(v___x_429_, 3);
v_letValue_434_ = lean_ctor_get(v___x_429_, 4);
v_inferType_435_ = lean_ctor_get(v___x_429_, 5);
v_getLevel_436_ = lean_ctor_get(v___x_429_, 6);
v_congrInfo_437_ = lean_ctor_get(v___x_429_, 7);
v_defEqI_438_ = lean_ctor_get(v___x_429_, 8);
v_extensions_439_ = lean_ctor_get(v___x_429_, 9);
v_issues_440_ = lean_ctor_get(v___x_429_, 10);
v_canon_441_ = lean_ctor_get(v___x_429_, 11);
v_instanceOverrides_442_ = lean_ctor_get(v___x_429_, 12);
v_debug_443_ = lean_ctor_get_uint8(v___x_429_, sizeof(void*)*13);
v_isSharedCheck_453_ = !lean_is_exclusive(v___x_429_);
if (v_isSharedCheck_453_ == 0)
{
v___x_445_ = v___x_429_;
v_isShared_446_ = v_isSharedCheck_453_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_instanceOverrides_442_);
lean_inc(v_canon_441_);
lean_inc(v_issues_440_);
lean_inc(v_extensions_439_);
lean_inc(v_defEqI_438_);
lean_inc(v_congrInfo_437_);
lean_inc(v_getLevel_436_);
lean_inc(v_inferType_435_);
lean_inc(v_letValue_434_);
lean_inc(v_proofInstInfoFVar_433_);
lean_inc(v_proofInstInfo_432_);
lean_inc(v_maxFVar_431_);
lean_inc(v_share_430_);
lean_dec(v___x_429_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_453_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v___x_447_; lean_object* v___x_449_; 
lean_inc(v___y_427_);
v___x_447_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_inferType_spec__1___redArg(v_getLevel_436_, v_type_415_, v___y_427_);
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 6, v___x_447_);
v___x_449_ = v___x_445_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v_share_430_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v_maxFVar_431_);
lean_ctor_set(v_reuseFailAlloc_452_, 2, v_proofInstInfo_432_);
lean_ctor_set(v_reuseFailAlloc_452_, 3, v_proofInstInfoFVar_433_);
lean_ctor_set(v_reuseFailAlloc_452_, 4, v_letValue_434_);
lean_ctor_set(v_reuseFailAlloc_452_, 5, v_inferType_435_);
lean_ctor_set(v_reuseFailAlloc_452_, 6, v___x_447_);
lean_ctor_set(v_reuseFailAlloc_452_, 7, v_congrInfo_437_);
lean_ctor_set(v_reuseFailAlloc_452_, 8, v_defEqI_438_);
lean_ctor_set(v_reuseFailAlloc_452_, 9, v_extensions_439_);
lean_ctor_set(v_reuseFailAlloc_452_, 10, v_issues_440_);
lean_ctor_set(v_reuseFailAlloc_452_, 11, v_canon_441_);
lean_ctor_set(v_reuseFailAlloc_452_, 12, v_instanceOverrides_442_);
lean_ctor_set_uint8(v_reuseFailAlloc_452_, sizeof(void*)*13, v_debug_443_);
v___x_449_ = v_reuseFailAlloc_452_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_450_; uint8_t v_tag_451_; 
v___x_450_ = lean_st_ref_put(v_a_416_, v___x_449_);
v_tag_451_ = 0;
struct lean_results_1 _res = {v___y_427_, v_tag_451_};
return _res;
}
}
}
else
{
lean_dec_ref(v_type_415_);
struct lean_results_1 _res = {v___y_427_, v___y_428_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getLevel___redArg___boxed(lean_object* v_type_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v_type_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v_res_461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_461_, 0, _res.v0);
}
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_a_457_);
lean_dec_ref(v_a_456_);
lean_dec(v_a_455_);
return v_res_461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getLevel(lean_object* v_type_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_){
_start:
{
return l_Lean_Meta_Sym_getLevel___redArg(v_type_462_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getLevel___boxed(lean_object* v_type_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
lean_object* v_res_480_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel(v_type_472_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_);
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
lean_dec(v_a_478_);
lean_dec_ref(v_a_477_);
lean_dec(v_a_476_);
lean_dec_ref(v_a_475_);
lean_dec(v_a_474_);
lean_dec_ref(v_a_473_);
return v_res_480_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkEqRefl(lean_object* v_e_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_){
_start:
{
lean_object* v___y_494_; uint8_t v___y_495_; 
lean_inc_ref(v_e_486_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_e_486_, v_a_487_, v_a_488_, v_a_489_, v_a_490_, v_a_491_, v_a_492_);
v___y_494_ = _res.v0;
v___y_495_ = _res.v1;
}
if (v___y_495_ == 0)
{
lean_object* v___y_496_; uint8_t v___y_497_; 
lean_inc(v___y_494_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLevel___redArg(v___y_494_, v_a_488_, v_a_489_, v_a_490_, v_a_491_, v_a_492_);
v___y_496_ = _res.v0;
v___y_497_ = _res.v1;
}
if (v___y_497_ == 0)
{
lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; uint8_t v_tag_503_; 
v___x_498_ = ((lean_object*)(l_Lean_Meta_Sym_mkEqRefl___closed__2));
v___x_499_ = lean_box(0);
v___x_500_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_500_, 0, v___y_496_);
lean_ctor_set(v___x_500_, 1, v___x_499_);
v___x_501_ = l_Lean_mkConst(v___x_498_, v___x_500_);
v___x_502_ = l_Lean_mkAppB(v___x_501_, v___y_494_, v_e_486_);
v_tag_503_ = 0;
struct lean_results_1 _res = {v___x_502_, v_tag_503_};
return _res;
}
else
{
uint8_t v_tag_504_; 
lean_dec(v___y_494_);
lean_dec_ref(v_e_486_);
v_tag_504_ = 1;
struct lean_results_1 _res = {v___y_496_, v_tag_504_};
return _res;
}
}
else
{
lean_dec_ref(v_e_486_);
struct lean_results_1 _res = {v___y_494_, v___y_495_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkEqRefl___boxed(lean_object* v_e_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_){
_start:
{
lean_object* v_res_513_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v_e_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_);
v_res_513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_513_, 0, _res.v0);
}
lean_dec(v_a_511_);
lean_dec_ref(v_a_510_);
lean_dec(v_a_509_);
lean_dec_ref(v_a_508_);
lean_dec(v_a_507_);
lean_dec_ref(v_a_506_);
return v_res_513_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_InferType(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_InferType(builtin);
}
#ifdef __cplusplus
}
#endif
