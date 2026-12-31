// Lean compiler output
// Module: Lean.Meta.Tactic.Rename
// Imports: public import Lean.Meta.Tactic.Util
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_setUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_rename___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_rename___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_rename___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "rename"};
static const lean_object* l_Lean_MVarId_rename___closed__0 = (const lean_object*)&l_Lean_MVarId_rename___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_rename___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_rename___closed__0_value),LEAN_SCALAR_PTR_LITERAL(238, 15, 65, 59, 222, 175, 136, 225)}};
static const lean_object* l_Lean_MVarId_rename___closed__1 = (const lean_object*)&l_Lean_MVarId_rename___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_rename(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_rename___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1___redArg(lean_object* v_mvarId_1_, lean_object* v_x_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___y_8_; uint8_t v___y_9_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1_, v_x_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_);
v___y_8_ = _res.v0;
v___y_9_ = _res.v1;
}
if (v___y_9_ == 0)
{
uint8_t v_tag_10_; 
v_tag_10_ = 0;
struct lean_results_1 _res = {v___y_8_, v_tag_10_};
return _res;
}
else
{
uint8_t v_tag_11_; 
v_tag_11_ = 1;
struct lean_results_1 _res = {v___y_8_, v_tag_11_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1___redArg___boxed(lean_object* v_mvarId_12_, lean_object* v_x_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1___redArg(v_mvarId_12_, v_x_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
return v_res_19_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1(lean_object* v_00_u03b1_20_, lean_object* v_mvarId_21_, lean_object* v_x_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1___redArg(v_mvarId_21_, v_x_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1___boxed(lean_object* v_00_u03b1_30_, lean_object* v_mvarId_31_, lean_object* v_x_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1(v_00_u03b1_30_, v_mvarId_31_, v_x_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_x_39_, lean_object* v_x_40_, lean_object* v_x_41_, lean_object* v_x_42_){
_start:
{
lean_object* v_ks_43_; lean_object* v_vs_44_; lean_object* v___x_46_; uint8_t v_isShared_47_; uint8_t v_isSharedCheck_68_; 
v_ks_43_ = lean_ctor_get(v_x_39_, 0);
v_vs_44_ = lean_ctor_get(v_x_39_, 1);
v_isSharedCheck_68_ = !lean_is_exclusive(v_x_39_);
if (v_isSharedCheck_68_ == 0)
{
v___x_46_ = v_x_39_;
v_isShared_47_ = v_isSharedCheck_68_;
goto v_resetjp_45_;
}
else
{
lean_inc(v_vs_44_);
lean_inc(v_ks_43_);
lean_dec(v_x_39_);
v___x_46_ = lean_box(0);
v_isShared_47_ = v_isSharedCheck_68_;
goto v_resetjp_45_;
}
v_resetjp_45_:
{
lean_object* v___x_48_; uint8_t v___x_49_; 
v___x_48_ = lean_array_get_size(v_ks_43_);
v___x_49_ = lean_nat_dec_lt(v_x_40_, v___x_48_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_53_; 
lean_dec(v_x_40_);
v___x_50_ = lean_array_push(v_ks_43_, v_x_41_);
v___x_51_ = lean_array_push(v_vs_44_, v_x_42_);
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 1, v___x_51_);
lean_ctor_set(v___x_46_, 0, v___x_50_);
v___x_53_ = v___x_46_;
goto v_reusejp_52_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v___x_50_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v___x_51_);
v___x_53_ = v_reuseFailAlloc_54_;
goto v_reusejp_52_;
}
v_reusejp_52_:
{
return v___x_53_;
}
}
else
{
lean_object* v_k_x27_55_; uint8_t v___x_56_; 
v_k_x27_55_ = lean_array_fget_borrowed(v_ks_43_, v_x_40_);
v___x_56_ = l_Lean_instBEqMVarId_beq(v_x_41_, v_k_x27_55_);
if (v___x_56_ == 0)
{
lean_object* v___x_58_; 
if (v_isShared_47_ == 0)
{
v___x_58_ = v___x_46_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_ks_43_);
lean_ctor_set(v_reuseFailAlloc_62_, 1, v_vs_44_);
v___x_58_ = v_reuseFailAlloc_62_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = lean_unsigned_to_nat(1u);
v___x_60_ = lean_nat_add(v_x_40_, v___x_59_);
lean_dec(v_x_40_);
v_x_39_ = v___x_58_;
v_x_40_ = v___x_60_;
goto _start;
}
}
else
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_66_; 
v___x_63_ = lean_array_fset(v_ks_43_, v_x_40_, v_x_41_);
v___x_64_ = lean_array_fset(v_vs_44_, v_x_40_, v_x_42_);
lean_dec(v_x_40_);
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 1, v___x_64_);
lean_ctor_set(v___x_46_, 0, v___x_63_);
v___x_66_ = v___x_46_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v___x_63_);
lean_ctor_set(v_reuseFailAlloc_67_, 1, v___x_64_);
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
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_n_69_, lean_object* v_k_70_, lean_object* v_v_71_){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_unsigned_to_nat(0u);
v___x_73_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_n_69_, v___x_72_, v_k_70_, v_v_71_);
return v___x_73_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg(lean_object* v_x_75_, size_t v_x_76_, size_t v_x_77_, lean_object* v_x_78_, lean_object* v_x_79_){
_start:
{
if (lean_ptr_tag(v_x_75_) == 0)
{
lean_object* v_es_80_; size_t v___x_81_; size_t v___x_82_; lean_object* v_j_83_; lean_object* v___x_84_; uint8_t v___x_85_; 
v_es_80_ = lean_ctor_get(v_x_75_, 0);
v___x_81_ = ((size_t)31ULL);
v___x_82_ = lean_usize_land(v_x_76_, v___x_81_);
v_j_83_ = lean_usize_to_nat(v___x_82_);
v___x_84_ = lean_array_get_size(v_es_80_);
v___x_85_ = lean_nat_dec_lt(v_j_83_, v___x_84_);
if (v___x_85_ == 0)
{
lean_dec(v_j_83_);
lean_dec(v_x_79_);
lean_dec(v_x_78_);
return v_x_75_;
}
else
{
lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_125_; 
lean_inc_ref(v_es_80_);
v_isSharedCheck_125_ = !lean_is_exclusive(v_x_75_);
if (v_isSharedCheck_125_ == 0)
{
lean_object* v_unused_126_; 
v_unused_126_ = lean_ctor_get(v_x_75_, 0);
lean_dec(v_unused_126_);
v___x_87_ = v_x_75_;
v_isShared_88_ = v_isSharedCheck_125_;
goto v_resetjp_86_;
}
else
{
lean_dec(v_x_75_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_125_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v_xs_89_; lean_object* v_v_90_; lean_object* v___x_91_; lean_object* v_xs_x27_92_; lean_object* v___y_94_; 
v_xs_89_ = lean_ensure_exclusive_array(v_es_80_);
v_v_90_ = lean_array_fget_borrowed(v_xs_89_, v_j_83_);
v___x_91_ = lean_box(0);
v_xs_x27_92_ = lean_array_fset_exclusive_no_dec(v_xs_89_, v_j_83_, v___x_91_);
switch(lean_obj_tag(v_v_90_))
{
case 0:
{
lean_object* v_key_99_; lean_object* v_val_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_110_; 
v_key_99_ = lean_ctor_get(v_v_90_, 0);
v_val_100_ = lean_ctor_get(v_v_90_, 1);
v_isSharedCheck_110_ = !lean_is_exclusive(v_v_90_);
if (v_isSharedCheck_110_ == 0)
{
v___x_102_ = v_v_90_;
v_isShared_103_ = v_isSharedCheck_110_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_val_100_);
lean_inc(v_key_99_);
lean_dec(v_v_90_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_110_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
uint8_t v___x_104_; 
v___x_104_ = l_Lean_instBEqMVarId_beq(v_x_78_, v_key_99_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; lean_object* v___x_106_; 
lean_del_object(v___x_102_);
v___x_105_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_99_, v_val_100_, v_x_78_, v_x_79_);
v___x_106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
v___y_94_ = v___x_106_;
goto v___jp_93_;
}
else
{
lean_object* v___x_108_; 
lean_dec(v_val_100_);
lean_dec(v_key_99_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 1, v_x_79_);
lean_ctor_set(v___x_102_, 0, v_x_78_);
v___x_108_ = v___x_102_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v_x_78_);
lean_ctor_set(v_reuseFailAlloc_109_, 1, v_x_79_);
v___x_108_ = v_reuseFailAlloc_109_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
v___y_94_ = v___x_108_;
goto v___jp_93_;
}
}
}
}
case 1:
{
lean_object* v_node_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_123_; 
v_node_111_ = lean_ctor_get(v_v_90_, 0);
v_isSharedCheck_123_ = !lean_is_exclusive(v_v_90_);
if (v_isSharedCheck_123_ == 0)
{
v___x_113_ = v_v_90_;
v_isShared_114_ = v_isSharedCheck_123_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_node_111_);
lean_dec(v_v_90_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_123_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
size_t v___x_115_; size_t v___x_116_; size_t v___x_117_; size_t v___x_118_; lean_object* v___x_119_; lean_object* v___x_121_; 
v___x_115_ = ((size_t)5ULL);
v___x_116_ = lean_usize_shift_right(v_x_76_, v___x_115_);
v___x_117_ = ((size_t)1ULL);
v___x_118_ = lean_usize_add(v_x_77_, v___x_117_);
v___x_119_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg(v_node_111_, v___x_116_, v___x_118_, v_x_78_, v_x_79_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 0, v___x_119_);
v___x_121_ = v___x_113_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v___x_119_);
v___x_121_ = v_reuseFailAlloc_122_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
v___y_94_ = v___x_121_;
goto v___jp_93_;
}
}
}
case 2:
{
lean_object* v___x_124_; 
v___x_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_124_, 0, v_x_78_);
lean_ctor_set(v___x_124_, 1, v_x_79_);
v___y_94_ = v___x_124_;
goto v___jp_93_;
}
default: LEAN_UNREACHABLE();
}
v___jp_93_:
{
lean_object* v___x_95_; lean_object* v___x_97_; 
v___x_95_ = lean_array_fset(v_xs_x27_92_, v_j_83_, v___y_94_);
lean_dec(v_j_83_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v___x_95_);
v___x_97_ = v___x_87_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v___x_95_);
v___x_97_ = v_reuseFailAlloc_98_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return v___x_97_;
}
}
}
}
}
else
{
lean_object* v_ks_127_; lean_object* v_vs_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_146_; 
v_ks_127_ = lean_ctor_get(v_x_75_, 0);
v_vs_128_ = lean_ctor_get(v_x_75_, 1);
v_isSharedCheck_146_ = !lean_is_exclusive(v_x_75_);
if (v_isSharedCheck_146_ == 0)
{
v___x_130_ = v_x_75_;
v_isShared_131_ = v_isSharedCheck_146_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_vs_128_);
lean_inc(v_ks_127_);
lean_dec(v_x_75_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_146_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_133_; 
if (v_isShared_131_ == 0)
{
v___x_133_ = v___x_130_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v_ks_127_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_vs_128_);
v___x_133_ = v_reuseFailAlloc_145_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
lean_object* v_newNode_134_; size_t v___x_135_; uint8_t v___x_136_; 
v_newNode_134_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3___redArg(v___x_133_, v_x_78_, v_x_79_);
v___x_135_ = ((size_t)7ULL);
v___x_136_ = lean_usize_dec_le(v___x_135_, v_x_77_);
if (v___x_136_ == 0)
{
lean_object* v___x_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v___x_137_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_134_);
v___x_138_ = lean_unsigned_to_nat(4u);
v___x_139_ = lean_nat_dec_lt(v___x_137_, v___x_138_);
lean_dec(v___x_137_);
if (v___x_139_ == 0)
{
lean_object* v_ks_140_; lean_object* v_vs_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v_ks_140_ = lean_ctor_get(v_newNode_134_, 0);
lean_inc_ref(v_ks_140_);
v_vs_141_ = lean_ctor_get(v_newNode_134_, 1);
lean_inc_ref(v_vs_141_);
lean_dec_ref(v_newNode_134_);
v___x_142_ = lean_unsigned_to_nat(0u);
v___x_143_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_144_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4___redArg(v_x_77_, v_ks_140_, v_vs_141_, v___x_142_, v___x_143_);
lean_dec_ref(v_vs_141_);
lean_dec_ref(v_ks_140_);
return v___x_144_;
}
else
{
return v_newNode_134_;
}
}
else
{
return v_newNode_134_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4___redArg(size_t v_depth_147_, lean_object* v_keys_148_, lean_object* v_vals_149_, lean_object* v_i_150_, lean_object* v_entries_151_){
_start:
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = lean_array_get_size(v_keys_148_);
v___x_153_ = lean_nat_dec_lt(v_i_150_, v___x_152_);
if (v___x_153_ == 0)
{
lean_dec(v_i_150_);
return v_entries_151_;
}
else
{
lean_object* v_k_154_; lean_object* v_v_155_; uint64_t v___x_156_; size_t v_h_157_; size_t v___x_158_; lean_object* v___x_159_; size_t v___x_160_; size_t v___x_161_; size_t v___x_162_; size_t v_h_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v_k_154_ = lean_array_fget_borrowed(v_keys_148_, v_i_150_);
v_v_155_ = lean_array_fget_borrowed(v_vals_149_, v_i_150_);
v___x_156_ = l_Lean_instHashableMVarId_hash(v_k_154_);
v_h_157_ = lean_uint64_to_usize(v___x_156_);
v___x_158_ = ((size_t)5ULL);
v___x_159_ = lean_unsigned_to_nat(1u);
v___x_160_ = ((size_t)1ULL);
v___x_161_ = lean_usize_sub(v_depth_147_, v___x_160_);
v___x_162_ = lean_usize_mul(v___x_158_, v___x_161_);
v_h_163_ = lean_usize_shift_right(v_h_157_, v___x_162_);
v___x_164_ = lean_nat_add(v_i_150_, v___x_159_);
lean_dec(v_i_150_);
lean_inc(v_v_155_);
lean_inc(v_k_154_);
v___x_165_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg(v_entries_151_, v_h_163_, v_depth_147_, v_k_154_, v_v_155_);
v_i_150_ = v___x_164_;
v_entries_151_ = v___x_165_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_depth_167_, lean_object* v_keys_168_, lean_object* v_vals_169_, lean_object* v_i_170_, lean_object* v_entries_171_){
_start:
{
size_t v_depth_boxed_172_; lean_object* v_res_173_; 
v_depth_boxed_172_ = lean_unbox_usize(v_depth_167_);
lean_dec(v_depth_167_);
v_res_173_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_boxed_172_, v_keys_168_, v_vals_169_, v_i_170_, v_entries_171_);
lean_dec_ref(v_vals_169_);
lean_dec_ref(v_keys_168_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_174_, lean_object* v_x_175_, lean_object* v_x_176_, lean_object* v_x_177_, lean_object* v_x_178_){
_start:
{
size_t v_x_1298__boxed_179_; size_t v_x_1299__boxed_180_; lean_object* v_res_181_; 
v_x_1298__boxed_179_ = lean_unbox_usize(v_x_175_);
lean_dec(v_x_175_);
v_x_1299__boxed_180_ = lean_unbox_usize(v_x_176_);
lean_dec(v_x_176_);
v_res_181_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg(v_x_174_, v_x_1298__boxed_179_, v_x_1299__boxed_180_, v_x_177_, v_x_178_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0___redArg(lean_object* v_x_182_, lean_object* v_x_183_, lean_object* v_x_184_){
_start:
{
uint64_t v___x_185_; size_t v___x_186_; size_t v___x_187_; lean_object* v___x_188_; 
v___x_185_ = l_Lean_instHashableMVarId_hash(v_x_183_);
v___x_186_ = lean_uint64_to_usize(v___x_185_);
v___x_187_ = ((size_t)1ULL);
v___x_188_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg(v_x_182_, v___x_186_, v___x_187_, v_x_183_, v_x_184_);
return v___x_188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0___redArg(lean_object* v_mvarId_189_, lean_object* v_val_190_, lean_object* v___y_191_){
_start:
{
lean_object* v___x_193_; lean_object* v_mctx_194_; lean_object* v_cache_195_; lean_object* v_zetaDeltaFVarIds_196_; lean_object* v_postponed_197_; lean_object* v_diag_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_227_; 
v___x_193_ = lean_st_ref_take(v___y_191_);
v_mctx_194_ = lean_ctor_get(v___x_193_, 0);
v_cache_195_ = lean_ctor_get(v___x_193_, 1);
v_zetaDeltaFVarIds_196_ = lean_ctor_get(v___x_193_, 2);
v_postponed_197_ = lean_ctor_get(v___x_193_, 3);
v_diag_198_ = lean_ctor_get(v___x_193_, 4);
v_isSharedCheck_227_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_227_ == 0)
{
v___x_200_ = v___x_193_;
v_isShared_201_ = v_isSharedCheck_227_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_diag_198_);
lean_inc(v_postponed_197_);
lean_inc(v_zetaDeltaFVarIds_196_);
lean_inc(v_cache_195_);
lean_inc(v_mctx_194_);
lean_dec(v___x_193_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_227_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v_depth_202_; lean_object* v_levelAssignDepth_203_; lean_object* v_lmvarCounter_204_; lean_object* v_mvarCounter_205_; lean_object* v_lDecls_206_; lean_object* v_decls_207_; lean_object* v_userNames_208_; lean_object* v_lAssignment_209_; lean_object* v_eAssignment_210_; lean_object* v_dAssignment_211_; lean_object* v_instanceTypedMVars_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_226_; 
v_depth_202_ = lean_ctor_get(v_mctx_194_, 0);
v_levelAssignDepth_203_ = lean_ctor_get(v_mctx_194_, 1);
v_lmvarCounter_204_ = lean_ctor_get(v_mctx_194_, 2);
v_mvarCounter_205_ = lean_ctor_get(v_mctx_194_, 3);
v_lDecls_206_ = lean_ctor_get(v_mctx_194_, 4);
v_decls_207_ = lean_ctor_get(v_mctx_194_, 5);
v_userNames_208_ = lean_ctor_get(v_mctx_194_, 6);
v_lAssignment_209_ = lean_ctor_get(v_mctx_194_, 7);
v_eAssignment_210_ = lean_ctor_get(v_mctx_194_, 8);
v_dAssignment_211_ = lean_ctor_get(v_mctx_194_, 9);
v_instanceTypedMVars_212_ = lean_ctor_get(v_mctx_194_, 10);
v_isSharedCheck_226_ = !lean_is_exclusive(v_mctx_194_);
if (v_isSharedCheck_226_ == 0)
{
v___x_214_ = v_mctx_194_;
v_isShared_215_ = v_isSharedCheck_226_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_instanceTypedMVars_212_);
lean_inc(v_dAssignment_211_);
lean_inc(v_eAssignment_210_);
lean_inc(v_lAssignment_209_);
lean_inc(v_userNames_208_);
lean_inc(v_decls_207_);
lean_inc(v_lDecls_206_);
lean_inc(v_mvarCounter_205_);
lean_inc(v_lmvarCounter_204_);
lean_inc(v_levelAssignDepth_203_);
lean_inc(v_depth_202_);
lean_dec(v_mctx_194_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_226_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_219_; 
v___x_216_ = lean_box(0);
v___x_217_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0___redArg(v_eAssignment_210_, v_mvarId_189_, v_val_190_);
if (v_isShared_215_ == 0)
{
lean_ctor_set(v___x_214_, 8, v___x_217_);
v___x_219_ = v___x_214_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_depth_202_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v_levelAssignDepth_203_);
lean_ctor_set(v_reuseFailAlloc_225_, 2, v_lmvarCounter_204_);
lean_ctor_set(v_reuseFailAlloc_225_, 3, v_mvarCounter_205_);
lean_ctor_set(v_reuseFailAlloc_225_, 4, v_lDecls_206_);
lean_ctor_set(v_reuseFailAlloc_225_, 5, v_decls_207_);
lean_ctor_set(v_reuseFailAlloc_225_, 6, v_userNames_208_);
lean_ctor_set(v_reuseFailAlloc_225_, 7, v_lAssignment_209_);
lean_ctor_set(v_reuseFailAlloc_225_, 8, v___x_217_);
lean_ctor_set(v_reuseFailAlloc_225_, 9, v_dAssignment_211_);
lean_ctor_set(v_reuseFailAlloc_225_, 10, v_instanceTypedMVars_212_);
v___x_219_ = v_reuseFailAlloc_225_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
lean_object* v___x_221_; 
if (v_isShared_201_ == 0)
{
lean_ctor_set(v___x_200_, 0, v___x_219_);
v___x_221_ = v___x_200_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v_cache_195_);
lean_ctor_set(v_reuseFailAlloc_224_, 2, v_zetaDeltaFVarIds_196_);
lean_ctor_set(v_reuseFailAlloc_224_, 3, v_postponed_197_);
lean_ctor_set(v_reuseFailAlloc_224_, 4, v_diag_198_);
v___x_221_ = v_reuseFailAlloc_224_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
lean_object* v___x_222_; uint8_t v_tag_223_; 
v___x_222_ = lean_st_ref_put(v___y_191_, v___x_221_);
v_tag_223_ = 0;
struct lean_results_1 _res = {v___x_216_, v_tag_223_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0___redArg___boxed(lean_object* v_mvarId_228_, lean_object* v_val_229_, lean_object* v___y_230_, lean_object* v___y_231_){
_start:
{
lean_object* v_res_232_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0___redArg(v_mvarId_228_, v_val_229_, v___y_230_);
v_res_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_232_, 0, _res.v0);
}
lean_dec(v___y_230_);
return v_res_232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_rename___lam__0(lean_object* v_mvarId_233_, lean_object* v___x_234_, lean_object* v_fvarId_235_, lean_object* v_userNameNew_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_){
_start:
{
lean_object* v___y_242_; uint8_t v___y_243_; 
lean_inc(v_mvarId_233_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_233_, v___x_234_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
v___y_242_ = _res.v0;
v___y_243_ = _res.v1;
}
if (v___y_243_ == 0)
{
lean_object* v_lctx_244_; lean_object* v_localInstances_245_; lean_object* v___x_246_; lean_object* v___y_247_; uint8_t v___y_248_; 
lean_dec(v___y_242_);
v_lctx_244_ = lean_ctor_get(v___y_237_, 2);
v_localInstances_245_ = lean_ctor_get(v___y_237_, 3);
lean_inc_ref(v_localInstances_245_);
lean_inc_ref(v_lctx_244_);
v___x_246_ = l_Lean_LocalContext_setUserName(v_lctx_244_, v_fvarId_235_, v_userNameNew_236_);
lean_inc(v_mvarId_233_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_233_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
v___y_247_ = _res.v0;
v___y_248_ = _res.v1;
}
if (v___y_248_ == 0)
{
lean_object* v___y_249_; uint8_t v___y_250_; 
lean_inc(v_mvarId_233_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_233_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
uint8_t v___x_251_; lean_object* v___x_252_; lean_object* v___y_253_; uint8_t v___y_254_; 
v___x_251_ = 2;
v___x_252_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v___x_246_, v_localInstances_245_, v___y_247_, v___x_251_, v___y_249_, v___x_252_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
v___y_253_ = _res.v0;
v___y_254_ = _res.v1;
}
lean_dec_ref(v___y_237_);
if (v___y_254_ == 0)
{
lean_object* v___y_255_; uint8_t v___y_256_; lean_object* v___x_257_; uint8_t v_tag_258_; 
lean_inc(v___y_253_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0___redArg(v_mvarId_233_, v___y_253_, v___y_238_);
v___y_255_ = _res.v0;
v___y_256_ = _res.v1;
}
lean_dec(v___y_255_);
v___x_257_ = l_Lean_Expr_mvarId_x21(v___y_253_);
lean_dec(v___y_253_);
v_tag_258_ = 0;
struct lean_results_1 _res = {v___x_257_, v_tag_258_};
return _res;
}
else
{
uint8_t v_tag_259_; 
lean_dec(v_mvarId_233_);
v_tag_259_ = 1;
struct lean_results_1 _res = {v___y_253_, v_tag_259_};
return _res;
}
}
else
{
uint8_t v_tag_260_; 
lean_dec(v___y_247_);
lean_dec_ref(v___x_246_);
lean_dec_ref(v_localInstances_245_);
lean_dec_ref(v___y_237_);
lean_dec(v_mvarId_233_);
v_tag_260_ = 1;
struct lean_results_1 _res = {v___y_249_, v_tag_260_};
return _res;
}
}
else
{
uint8_t v_tag_261_; 
lean_dec_ref(v___x_246_);
lean_dec_ref(v_localInstances_245_);
lean_dec_ref(v___y_237_);
lean_dec(v_mvarId_233_);
v_tag_261_ = 1;
struct lean_results_1 _res = {v___y_247_, v_tag_261_};
return _res;
}
}
else
{
uint8_t v_tag_262_; 
lean_dec_ref(v___y_237_);
lean_dec(v_userNameNew_236_);
lean_dec(v_mvarId_233_);
v_tag_262_ = 1;
struct lean_results_1 _res = {v___y_242_, v_tag_262_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_rename___lam__0___boxed(lean_object* v_mvarId_263_, lean_object* v___x_264_, lean_object* v_fvarId_265_, lean_object* v_userNameNew_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_){
_start:
{
lean_object* v_res_272_; 
{
struct lean_results_1 _res = l_Lean_MVarId_rename___lam__0(v_mvarId_263_, v___x_264_, v_fvarId_265_, v_userNameNew_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_);
v_res_272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_272_, 0, _res.v0);
}
lean_dec(v___y_270_);
lean_dec_ref(v___y_269_);
lean_dec(v___y_268_);
lean_dec(v_fvarId_265_);
return v_res_272_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_rename(lean_object* v_mvarId_276_, lean_object* v_fvarId_277_, lean_object* v_userNameNew_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_){
_start:
{
lean_object* v___x_284_; lean_object* v___f_285_; 
v___x_284_ = ((lean_object*)(l_Lean_MVarId_rename___closed__1));
lean_inc(v_mvarId_276_);
v___f_285_ = lean_alloc_closure((void*)(l_Lean_MVarId_rename___lam__0___boxed), 9, 4);
lean_closure_set(v___f_285_, 0, v_mvarId_276_);
lean_closure_set(v___f_285_, 1, v___x_284_);
lean_closure_set(v___f_285_, 2, v_fvarId_277_);
lean_closure_set(v___f_285_, 3, v_userNameNew_278_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_rename_spec__1___redArg(v_mvarId_276_, v___f_285_, v_a_279_, v_a_280_, v_a_281_, v_a_282_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_rename___boxed(lean_object* v_mvarId_288_, lean_object* v_fvarId_289_, lean_object* v_userNameNew_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_){
_start:
{
lean_object* v_res_296_; 
{
struct lean_results_1 _res = l_Lean_MVarId_rename(v_mvarId_288_, v_fvarId_289_, v_userNameNew_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_);
v_res_296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_296_, 0, _res.v0);
}
lean_dec(v_a_294_);
lean_dec_ref(v_a_293_);
lean_dec(v_a_292_);
lean_dec_ref(v_a_291_);
return v_res_296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0(lean_object* v_mvarId_297_, lean_object* v_val_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0___redArg(v_mvarId_297_, v_val_298_, v___y_300_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0___boxed(lean_object* v_mvarId_306_, lean_object* v_val_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_){
_start:
{
lean_object* v_res_313_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0(v_mvarId_306_, v_val_307_, v___y_308_, v___y_309_, v___y_310_, v___y_311_);
v_res_313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_313_, 0, _res.v0);
}
lean_dec(v___y_311_);
lean_dec_ref(v___y_310_);
lean_dec(v___y_309_);
lean_dec_ref(v___y_308_);
return v_res_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0(lean_object* v_00_u03b2_314_, lean_object* v_x_315_, lean_object* v_x_316_, lean_object* v_x_317_){
_start:
{
lean_object* v___x_318_; 
v___x_318_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0___redArg(v_x_315_, v_x_316_, v_x_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_319_, lean_object* v_x_320_, size_t v_x_321_, size_t v_x_322_, lean_object* v_x_323_, lean_object* v_x_324_){
_start:
{
lean_object* v___x_325_; 
v___x_325_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___redArg(v_x_320_, v_x_321_, v_x_322_, v_x_323_, v_x_324_);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_326_, lean_object* v_x_327_, lean_object* v_x_328_, lean_object* v_x_329_, lean_object* v_x_330_, lean_object* v_x_331_){
_start:
{
size_t v_x_1633__boxed_332_; size_t v_x_1634__boxed_333_; lean_object* v_res_334_; 
v_x_1633__boxed_332_ = lean_unbox_usize(v_x_328_);
lean_dec(v_x_328_);
v_x_1634__boxed_333_ = lean_unbox_usize(v_x_329_);
lean_dec(v_x_329_);
v_res_334_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2(v_00_u03b2_326_, v_x_327_, v_x_1633__boxed_332_, v_x_1634__boxed_333_, v_x_330_, v_x_331_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_335_, lean_object* v_n_336_, lean_object* v_k_337_, lean_object* v_v_338_){
_start:
{
lean_object* v___x_339_; 
v___x_339_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3___redArg(v_n_336_, v_k_337_, v_v_338_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_340_, size_t v_depth_341_, lean_object* v_keys_342_, lean_object* v_vals_343_, lean_object* v_heq_344_, lean_object* v_i_345_, lean_object* v_entries_346_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_341_, v_keys_342_, v_vals_343_, v_i_345_, v_entries_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_00_u03b2_348_, lean_object* v_depth_349_, lean_object* v_keys_350_, lean_object* v_vals_351_, lean_object* v_heq_352_, lean_object* v_i_353_, lean_object* v_entries_354_){
_start:
{
size_t v_depth_boxed_355_; lean_object* v_res_356_; 
v_depth_boxed_355_ = lean_unbox_usize(v_depth_349_);
lean_dec(v_depth_349_);
v_res_356_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__4(v_00_u03b2_348_, v_depth_boxed_355_, v_keys_350_, v_vals_351_, v_heq_352_, v_i_353_, v_entries_354_);
lean_dec_ref(v_vals_351_);
lean_dec_ref(v_keys_350_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_357_, lean_object* v_x_358_, lean_object* v_x_359_, lean_object* v_x_360_, lean_object* v_x_361_){
_start:
{
lean_object* v___x_362_; 
v___x_362_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_rename_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_x_358_, v_x_359_, v_x_360_, v_x_361_);
return v___x_362_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Rename(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Rename(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Rename(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Rename(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Rename(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Rename(builtin);
}
#ifdef __cplusplus
}
#endif
