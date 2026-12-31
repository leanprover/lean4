// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.MarkAccessible
// Imports: public import Lean.Meta.Tactic.Revert import Init.Data.Range.Polymorphic.Iterators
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_local_ctx_num_indices(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_getAt_x3f(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_LocalContext_setUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MarkAccessible_0__Lean_Meta_Grind_grindMark___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "__grind_mark"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MarkAccessible_0__Lean_Meta_Grind_grindMark___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MarkAccessible_0__Lean_Meta_Grind_grindMark___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Tactic_Grind_MarkAccessible_0__Lean_Meta_Grind_grindMark = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MarkAccessible_0__Lean_Meta_Grind_grindMark___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getOriginalName_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getOriginalName_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_markGrindName(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_markAccessible___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_markAccessible___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_markAccessible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_markAccessible___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getOriginalName_x3f(lean_object* v_name_3_){
_start:
{
if (lean_obj_tag(v_name_3_) == 1)
{
lean_object* v_pre_4_; lean_object* v_str_5_; lean_object* v___x_6_; uint8_t v___x_7_; 
v_pre_4_ = lean_ctor_get(v_name_3_, 0);
v_str_5_ = lean_ctor_get(v_name_3_, 1);
v___x_6_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MarkAccessible_0__Lean_Meta_Grind_grindMark___closed__0));
v___x_7_ = lean_string_dec_eq(v_str_5_, v___x_6_);
if (v___x_7_ == 0)
{
lean_object* v___x_8_; 
v___x_8_ = lean_box(0);
return v___x_8_;
}
else
{
lean_object* v___x_9_; 
lean_inc(v_pre_4_);
v___x_9_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_9_, 0, v_pre_4_);
return v___x_9_;
}
}
else
{
lean_object* v___x_10_; 
v___x_10_ = lean_box(0);
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getOriginalName_x3f___boxed(lean_object* v_name_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Lean_Meta_Grind_getOriginalName_x3f(v_name_11_);
lean_dec(v_name_11_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_markGrindName(lean_object* v_userName_13_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_14_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MarkAccessible_0__Lean_Meta_Grind_grindMark___closed__0));
v___x_15_ = l_Lean_Name_str___override(v_userName_13_, v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2___redArg(lean_object* v_mvarId_16_, lean_object* v_x_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_){
_start:
{
lean_object* v___y_23_; uint8_t v___y_24_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_16_, v_x_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_);
v___y_23_ = _res.v0;
v___y_24_ = _res.v1;
}
if (v___y_24_ == 0)
{
uint8_t v_tag_25_; 
v_tag_25_ = 0;
struct lean_results_1 _res = {v___y_23_, v_tag_25_};
return _res;
}
else
{
uint8_t v_tag_26_; 
v_tag_26_ = 1;
struct lean_results_1 _res = {v___y_23_, v_tag_26_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2___redArg___boxed(lean_object* v_mvarId_27_, lean_object* v_x_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_){
_start:
{
lean_object* v_res_34_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2___redArg(v_mvarId_27_, v_x_28_, v___y_29_, v___y_30_, v___y_31_, v___y_32_);
v_res_34_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_34_, 0, _res.v0);
}
lean_dec(v___y_32_);
lean_dec_ref(v___y_31_);
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
return v_res_34_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2(lean_object* v_00_u03b1_35_, lean_object* v_mvarId_36_, lean_object* v_x_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2___redArg(v_mvarId_36_, v_x_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2___boxed(lean_object* v_00_u03b1_45_, lean_object* v_mvarId_46_, lean_object* v_x_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_){
_start:
{
lean_object* v_res_53_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2(v_00_u03b1_45_, v_mvarId_46_, v_x_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_);
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
lean_dec(v___y_51_);
lean_dec_ref(v___y_50_);
lean_dec(v___y_49_);
lean_dec_ref(v___y_48_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object* v_x_54_, lean_object* v_x_55_, lean_object* v_x_56_, lean_object* v_x_57_){
_start:
{
lean_object* v_ks_58_; lean_object* v_vs_59_; lean_object* v___x_61_; uint8_t v_isShared_62_; uint8_t v_isSharedCheck_83_; 
v_ks_58_ = lean_ctor_get(v_x_54_, 0);
v_vs_59_ = lean_ctor_get(v_x_54_, 1);
v_isSharedCheck_83_ = !lean_is_exclusive(v_x_54_);
if (v_isSharedCheck_83_ == 0)
{
v___x_61_ = v_x_54_;
v_isShared_62_ = v_isSharedCheck_83_;
goto v_resetjp_60_;
}
else
{
lean_inc(v_vs_59_);
lean_inc(v_ks_58_);
lean_dec(v_x_54_);
v___x_61_ = lean_box(0);
v_isShared_62_ = v_isSharedCheck_83_;
goto v_resetjp_60_;
}
v_resetjp_60_:
{
lean_object* v___x_63_; uint8_t v___x_64_; 
v___x_63_ = lean_array_get_size(v_ks_58_);
v___x_64_ = lean_nat_dec_lt(v_x_55_, v___x_63_);
if (v___x_64_ == 0)
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_68_; 
lean_dec(v_x_55_);
v___x_65_ = lean_array_push(v_ks_58_, v_x_56_);
v___x_66_ = lean_array_push(v_vs_59_, v_x_57_);
if (v_isShared_62_ == 0)
{
lean_ctor_set(v___x_61_, 1, v___x_66_);
lean_ctor_set(v___x_61_, 0, v___x_65_);
v___x_68_ = v___x_61_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_69_; 
v_reuseFailAlloc_69_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_69_, 0, v___x_65_);
lean_ctor_set(v_reuseFailAlloc_69_, 1, v___x_66_);
v___x_68_ = v_reuseFailAlloc_69_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
return v___x_68_;
}
}
else
{
lean_object* v_k_x27_70_; uint8_t v___x_71_; 
v_k_x27_70_ = lean_array_fget_borrowed(v_ks_58_, v_x_55_);
v___x_71_ = l_Lean_instBEqMVarId_beq(v_x_56_, v_k_x27_70_);
if (v___x_71_ == 0)
{
lean_object* v___x_73_; 
if (v_isShared_62_ == 0)
{
v___x_73_ = v___x_61_;
goto v_reusejp_72_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v_ks_58_);
lean_ctor_set(v_reuseFailAlloc_77_, 1, v_vs_59_);
v___x_73_ = v_reuseFailAlloc_77_;
goto v_reusejp_72_;
}
v_reusejp_72_:
{
lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_74_ = lean_unsigned_to_nat(1u);
v___x_75_ = lean_nat_add(v_x_55_, v___x_74_);
lean_dec(v_x_55_);
v_x_54_ = v___x_73_;
v_x_55_ = v___x_75_;
goto _start;
}
}
else
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_81_; 
v___x_78_ = lean_array_fset(v_ks_58_, v_x_55_, v_x_56_);
v___x_79_ = lean_array_fset(v_vs_59_, v_x_55_, v_x_57_);
lean_dec(v_x_55_);
if (v_isShared_62_ == 0)
{
lean_ctor_set(v___x_61_, 1, v___x_79_);
lean_ctor_set(v___x_61_, 0, v___x_78_);
v___x_81_ = v___x_61_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v___x_78_);
lean_ctor_set(v_reuseFailAlloc_82_, 1, v___x_79_);
v___x_81_ = v_reuseFailAlloc_82_;
goto v_reusejp_80_;
}
v_reusejp_80_:
{
return v___x_81_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_n_84_, lean_object* v_k_85_, lean_object* v_v_86_){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = lean_unsigned_to_nat(0u);
v___x_88_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_n_84_, v___x_87_, v_k_85_, v_v_86_);
return v___x_88_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg(lean_object* v_x_90_, size_t v_x_91_, size_t v_x_92_, lean_object* v_x_93_, lean_object* v_x_94_){
_start:
{
if (lean_ptr_tag(v_x_90_) == 0)
{
lean_object* v_es_95_; size_t v___x_96_; size_t v___x_97_; lean_object* v_j_98_; lean_object* v___x_99_; uint8_t v___x_100_; 
v_es_95_ = lean_ctor_get(v_x_90_, 0);
v___x_96_ = ((size_t)31ULL);
v___x_97_ = lean_usize_land(v_x_91_, v___x_96_);
v_j_98_ = lean_usize_to_nat(v___x_97_);
v___x_99_ = lean_array_get_size(v_es_95_);
v___x_100_ = lean_nat_dec_lt(v_j_98_, v___x_99_);
if (v___x_100_ == 0)
{
lean_dec(v_j_98_);
lean_dec(v_x_94_);
lean_dec(v_x_93_);
return v_x_90_;
}
else
{
lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_140_; 
lean_inc_ref(v_es_95_);
v_isSharedCheck_140_ = !lean_is_exclusive(v_x_90_);
if (v_isSharedCheck_140_ == 0)
{
lean_object* v_unused_141_; 
v_unused_141_ = lean_ctor_get(v_x_90_, 0);
lean_dec(v_unused_141_);
v___x_102_ = v_x_90_;
v_isShared_103_ = v_isSharedCheck_140_;
goto v_resetjp_101_;
}
else
{
lean_dec(v_x_90_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_140_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v_xs_104_; lean_object* v_v_105_; lean_object* v___x_106_; lean_object* v_xs_x27_107_; lean_object* v___y_109_; 
v_xs_104_ = lean_ensure_exclusive_array(v_es_95_);
v_v_105_ = lean_array_fget_borrowed(v_xs_104_, v_j_98_);
v___x_106_ = lean_box(0);
v_xs_x27_107_ = lean_array_fset_exclusive_no_dec(v_xs_104_, v_j_98_, v___x_106_);
switch(lean_obj_tag(v_v_105_))
{
case 0:
{
lean_object* v_key_114_; lean_object* v_val_115_; lean_object* v___x_117_; uint8_t v_isShared_118_; uint8_t v_isSharedCheck_125_; 
v_key_114_ = lean_ctor_get(v_v_105_, 0);
v_val_115_ = lean_ctor_get(v_v_105_, 1);
v_isSharedCheck_125_ = !lean_is_exclusive(v_v_105_);
if (v_isSharedCheck_125_ == 0)
{
v___x_117_ = v_v_105_;
v_isShared_118_ = v_isSharedCheck_125_;
goto v_resetjp_116_;
}
else
{
lean_inc(v_val_115_);
lean_inc(v_key_114_);
lean_dec(v_v_105_);
v___x_117_ = lean_box(0);
v_isShared_118_ = v_isSharedCheck_125_;
goto v_resetjp_116_;
}
v_resetjp_116_:
{
uint8_t v___x_119_; 
v___x_119_ = l_Lean_instBEqMVarId_beq(v_x_93_, v_key_114_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; lean_object* v___x_121_; 
lean_del_object(v___x_117_);
v___x_120_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_114_, v_val_115_, v_x_93_, v_x_94_);
v___x_121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
v___y_109_ = v___x_121_;
goto v___jp_108_;
}
else
{
lean_object* v___x_123_; 
lean_dec(v_val_115_);
lean_dec(v_key_114_);
if (v_isShared_118_ == 0)
{
lean_ctor_set(v___x_117_, 1, v_x_94_);
lean_ctor_set(v___x_117_, 0, v_x_93_);
v___x_123_ = v___x_117_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v_x_93_);
lean_ctor_set(v_reuseFailAlloc_124_, 1, v_x_94_);
v___x_123_ = v_reuseFailAlloc_124_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
v___y_109_ = v___x_123_;
goto v___jp_108_;
}
}
}
}
case 1:
{
lean_object* v_node_126_; lean_object* v___x_128_; uint8_t v_isShared_129_; uint8_t v_isSharedCheck_138_; 
v_node_126_ = lean_ctor_get(v_v_105_, 0);
v_isSharedCheck_138_ = !lean_is_exclusive(v_v_105_);
if (v_isSharedCheck_138_ == 0)
{
v___x_128_ = v_v_105_;
v_isShared_129_ = v_isSharedCheck_138_;
goto v_resetjp_127_;
}
else
{
lean_inc(v_node_126_);
lean_dec(v_v_105_);
v___x_128_ = lean_box(0);
v_isShared_129_ = v_isSharedCheck_138_;
goto v_resetjp_127_;
}
v_resetjp_127_:
{
size_t v___x_130_; size_t v___x_131_; size_t v___x_132_; size_t v___x_133_; lean_object* v___x_134_; lean_object* v___x_136_; 
v___x_130_ = ((size_t)5ULL);
v___x_131_ = lean_usize_shift_right(v_x_91_, v___x_130_);
v___x_132_ = ((size_t)1ULL);
v___x_133_ = lean_usize_add(v_x_92_, v___x_132_);
v___x_134_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg(v_node_126_, v___x_131_, v___x_133_, v_x_93_, v_x_94_);
if (v_isShared_129_ == 0)
{
lean_ctor_set(v___x_128_, 0, v___x_134_);
v___x_136_ = v___x_128_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_137_; 
v_reuseFailAlloc_137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_137_, 0, v___x_134_);
v___x_136_ = v_reuseFailAlloc_137_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
v___y_109_ = v___x_136_;
goto v___jp_108_;
}
}
}
case 2:
{
lean_object* v___x_139_; 
v___x_139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_139_, 0, v_x_93_);
lean_ctor_set(v___x_139_, 1, v_x_94_);
v___y_109_ = v___x_139_;
goto v___jp_108_;
}
default: LEAN_UNREACHABLE();
}
v___jp_108_:
{
lean_object* v___x_110_; lean_object* v___x_112_; 
v___x_110_ = lean_array_fset(v_xs_x27_107_, v_j_98_, v___y_109_);
lean_dec(v_j_98_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 0, v___x_110_);
v___x_112_ = v___x_102_;
goto v_reusejp_111_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v___x_110_);
v___x_112_ = v_reuseFailAlloc_113_;
goto v_reusejp_111_;
}
v_reusejp_111_:
{
return v___x_112_;
}
}
}
}
}
else
{
lean_object* v_ks_142_; lean_object* v_vs_143_; lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_161_; 
v_ks_142_ = lean_ctor_get(v_x_90_, 0);
v_vs_143_ = lean_ctor_get(v_x_90_, 1);
v_isSharedCheck_161_ = !lean_is_exclusive(v_x_90_);
if (v_isSharedCheck_161_ == 0)
{
v___x_145_ = v_x_90_;
v_isShared_146_ = v_isSharedCheck_161_;
goto v_resetjp_144_;
}
else
{
lean_inc(v_vs_143_);
lean_inc(v_ks_142_);
lean_dec(v_x_90_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_161_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
lean_object* v___x_148_; 
if (v_isShared_146_ == 0)
{
v___x_148_ = v___x_145_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v_ks_142_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_vs_143_);
v___x_148_ = v_reuseFailAlloc_160_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
lean_object* v_newNode_149_; size_t v___x_150_; uint8_t v___x_151_; 
v_newNode_149_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4___redArg(v___x_148_, v_x_93_, v_x_94_);
v___x_150_ = ((size_t)7ULL);
v___x_151_ = lean_usize_dec_le(v___x_150_, v_x_92_);
if (v___x_151_ == 0)
{
lean_object* v___x_152_; lean_object* v___x_153_; uint8_t v___x_154_; 
v___x_152_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_149_);
v___x_153_ = lean_unsigned_to_nat(4u);
v___x_154_ = lean_nat_dec_lt(v___x_152_, v___x_153_);
lean_dec(v___x_152_);
if (v___x_154_ == 0)
{
lean_object* v_ks_155_; lean_object* v_vs_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v_ks_155_ = lean_ctor_get(v_newNode_149_, 0);
lean_inc_ref(v_ks_155_);
v_vs_156_ = lean_ctor_get(v_newNode_149_, 1);
lean_inc_ref(v_vs_156_);
lean_dec_ref(v_newNode_149_);
v___x_157_ = lean_unsigned_to_nat(0u);
v___x_158_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_159_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5___redArg(v_x_92_, v_ks_155_, v_vs_156_, v___x_157_, v___x_158_);
lean_dec_ref(v_vs_156_);
lean_dec_ref(v_ks_155_);
return v___x_159_;
}
else
{
return v_newNode_149_;
}
}
else
{
return v_newNode_149_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5___redArg(size_t v_depth_162_, lean_object* v_keys_163_, lean_object* v_vals_164_, lean_object* v_i_165_, lean_object* v_entries_166_){
_start:
{
lean_object* v___x_167_; uint8_t v___x_168_; 
v___x_167_ = lean_array_get_size(v_keys_163_);
v___x_168_ = lean_nat_dec_lt(v_i_165_, v___x_167_);
if (v___x_168_ == 0)
{
lean_dec(v_i_165_);
return v_entries_166_;
}
else
{
lean_object* v_k_169_; lean_object* v_v_170_; uint64_t v___x_171_; size_t v_h_172_; size_t v___x_173_; lean_object* v___x_174_; size_t v___x_175_; size_t v___x_176_; size_t v___x_177_; size_t v_h_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v_k_169_ = lean_array_fget_borrowed(v_keys_163_, v_i_165_);
v_v_170_ = lean_array_fget_borrowed(v_vals_164_, v_i_165_);
v___x_171_ = l_Lean_instHashableMVarId_hash(v_k_169_);
v_h_172_ = lean_uint64_to_usize(v___x_171_);
v___x_173_ = ((size_t)5ULL);
v___x_174_ = lean_unsigned_to_nat(1u);
v___x_175_ = ((size_t)1ULL);
v___x_176_ = lean_usize_sub(v_depth_162_, v___x_175_);
v___x_177_ = lean_usize_mul(v___x_173_, v___x_176_);
v_h_178_ = lean_usize_shift_right(v_h_172_, v___x_177_);
v___x_179_ = lean_nat_add(v_i_165_, v___x_174_);
lean_dec(v_i_165_);
lean_inc(v_v_170_);
lean_inc(v_k_169_);
v___x_180_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg(v_entries_166_, v_h_178_, v_depth_162_, v_k_169_, v_v_170_);
v_i_165_ = v___x_179_;
v_entries_166_ = v___x_180_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_depth_182_, lean_object* v_keys_183_, lean_object* v_vals_184_, lean_object* v_i_185_, lean_object* v_entries_186_){
_start:
{
size_t v_depth_boxed_187_; lean_object* v_res_188_; 
v_depth_boxed_187_ = lean_unbox_usize(v_depth_182_);
lean_dec(v_depth_182_);
v_res_188_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_boxed_187_, v_keys_183_, v_vals_184_, v_i_185_, v_entries_186_);
lean_dec_ref(v_vals_184_);
lean_dec_ref(v_keys_183_);
return v_res_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_189_, lean_object* v_x_190_, lean_object* v_x_191_, lean_object* v_x_192_, lean_object* v_x_193_){
_start:
{
size_t v_x_2159__boxed_194_; size_t v_x_2160__boxed_195_; lean_object* v_res_196_; 
v_x_2159__boxed_194_ = lean_unbox_usize(v_x_190_);
lean_dec(v_x_190_);
v_x_2160__boxed_195_ = lean_unbox_usize(v_x_191_);
lean_dec(v_x_191_);
v_res_196_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg(v_x_189_, v_x_2159__boxed_194_, v_x_2160__boxed_195_, v_x_192_, v_x_193_);
return v_res_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0___redArg(lean_object* v_x_197_, lean_object* v_x_198_, lean_object* v_x_199_){
_start:
{
uint64_t v___x_200_; size_t v___x_201_; size_t v___x_202_; lean_object* v___x_203_; 
v___x_200_ = l_Lean_instHashableMVarId_hash(v_x_198_);
v___x_201_ = lean_uint64_to_usize(v___x_200_);
v___x_202_ = ((size_t)1ULL);
v___x_203_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg(v_x_197_, v___x_201_, v___x_202_, v_x_198_, v_x_199_);
return v___x_203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0___redArg(lean_object* v_mvarId_204_, lean_object* v_val_205_, lean_object* v___y_206_){
_start:
{
lean_object* v___x_208_; lean_object* v_mctx_209_; lean_object* v_cache_210_; lean_object* v_zetaDeltaFVarIds_211_; lean_object* v_postponed_212_; lean_object* v_diag_213_; lean_object* v___x_215_; uint8_t v_isShared_216_; uint8_t v_isSharedCheck_242_; 
v___x_208_ = lean_st_ref_take(v___y_206_);
v_mctx_209_ = lean_ctor_get(v___x_208_, 0);
v_cache_210_ = lean_ctor_get(v___x_208_, 1);
v_zetaDeltaFVarIds_211_ = lean_ctor_get(v___x_208_, 2);
v_postponed_212_ = lean_ctor_get(v___x_208_, 3);
v_diag_213_ = lean_ctor_get(v___x_208_, 4);
v_isSharedCheck_242_ = !lean_is_exclusive(v___x_208_);
if (v_isSharedCheck_242_ == 0)
{
v___x_215_ = v___x_208_;
v_isShared_216_ = v_isSharedCheck_242_;
goto v_resetjp_214_;
}
else
{
lean_inc(v_diag_213_);
lean_inc(v_postponed_212_);
lean_inc(v_zetaDeltaFVarIds_211_);
lean_inc(v_cache_210_);
lean_inc(v_mctx_209_);
lean_dec(v___x_208_);
v___x_215_ = lean_box(0);
v_isShared_216_ = v_isSharedCheck_242_;
goto v_resetjp_214_;
}
v_resetjp_214_:
{
lean_object* v_depth_217_; lean_object* v_levelAssignDepth_218_; lean_object* v_lmvarCounter_219_; lean_object* v_mvarCounter_220_; lean_object* v_lDecls_221_; lean_object* v_decls_222_; lean_object* v_userNames_223_; lean_object* v_lAssignment_224_; lean_object* v_eAssignment_225_; lean_object* v_dAssignment_226_; lean_object* v_instanceTypedMVars_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_241_; 
v_depth_217_ = lean_ctor_get(v_mctx_209_, 0);
v_levelAssignDepth_218_ = lean_ctor_get(v_mctx_209_, 1);
v_lmvarCounter_219_ = lean_ctor_get(v_mctx_209_, 2);
v_mvarCounter_220_ = lean_ctor_get(v_mctx_209_, 3);
v_lDecls_221_ = lean_ctor_get(v_mctx_209_, 4);
v_decls_222_ = lean_ctor_get(v_mctx_209_, 5);
v_userNames_223_ = lean_ctor_get(v_mctx_209_, 6);
v_lAssignment_224_ = lean_ctor_get(v_mctx_209_, 7);
v_eAssignment_225_ = lean_ctor_get(v_mctx_209_, 8);
v_dAssignment_226_ = lean_ctor_get(v_mctx_209_, 9);
v_instanceTypedMVars_227_ = lean_ctor_get(v_mctx_209_, 10);
v_isSharedCheck_241_ = !lean_is_exclusive(v_mctx_209_);
if (v_isSharedCheck_241_ == 0)
{
v___x_229_ = v_mctx_209_;
v_isShared_230_ = v_isSharedCheck_241_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_instanceTypedMVars_227_);
lean_inc(v_dAssignment_226_);
lean_inc(v_eAssignment_225_);
lean_inc(v_lAssignment_224_);
lean_inc(v_userNames_223_);
lean_inc(v_decls_222_);
lean_inc(v_lDecls_221_);
lean_inc(v_mvarCounter_220_);
lean_inc(v_lmvarCounter_219_);
lean_inc(v_levelAssignDepth_218_);
lean_inc(v_depth_217_);
lean_dec(v_mctx_209_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_241_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_234_; 
v___x_231_ = lean_box(0);
v___x_232_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0___redArg(v_eAssignment_225_, v_mvarId_204_, v_val_205_);
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 8, v___x_232_);
v___x_234_ = v___x_229_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v_depth_217_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v_levelAssignDepth_218_);
lean_ctor_set(v_reuseFailAlloc_240_, 2, v_lmvarCounter_219_);
lean_ctor_set(v_reuseFailAlloc_240_, 3, v_mvarCounter_220_);
lean_ctor_set(v_reuseFailAlloc_240_, 4, v_lDecls_221_);
lean_ctor_set(v_reuseFailAlloc_240_, 5, v_decls_222_);
lean_ctor_set(v_reuseFailAlloc_240_, 6, v_userNames_223_);
lean_ctor_set(v_reuseFailAlloc_240_, 7, v_lAssignment_224_);
lean_ctor_set(v_reuseFailAlloc_240_, 8, v___x_232_);
lean_ctor_set(v_reuseFailAlloc_240_, 9, v_dAssignment_226_);
lean_ctor_set(v_reuseFailAlloc_240_, 10, v_instanceTypedMVars_227_);
v___x_234_ = v_reuseFailAlloc_240_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
lean_object* v___x_236_; 
if (v_isShared_216_ == 0)
{
lean_ctor_set(v___x_215_, 0, v___x_234_);
v___x_236_ = v___x_215_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_cache_210_);
lean_ctor_set(v_reuseFailAlloc_239_, 2, v_zetaDeltaFVarIds_211_);
lean_ctor_set(v_reuseFailAlloc_239_, 3, v_postponed_212_);
lean_ctor_set(v_reuseFailAlloc_239_, 4, v_diag_213_);
v___x_236_ = v_reuseFailAlloc_239_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
lean_object* v___x_237_; uint8_t v_tag_238_; 
v___x_237_ = lean_st_ref_put(v___y_206_, v___x_236_);
v_tag_238_ = 0;
struct lean_results_1 _res = {v___x_231_, v_tag_238_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0___redArg___boxed(lean_object* v_mvarId_243_, lean_object* v_val_244_, lean_object* v___y_245_, lean_object* v___y_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0___redArg(v_mvarId_243_, v_val_244_, v___y_245_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
lean_dec(v___y_245_);
return v_res_247_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1___redArg(lean_object* v_upperBound_248_, lean_object* v___x_249_, lean_object* v_a_250_, lean_object* v_b_251_){
_start:
{
lean_object* v_a_254_; uint8_t v___x_259_; 
v___x_259_ = lean_nat_dec_lt(v_a_250_, v_upperBound_248_);
if (v___x_259_ == 0)
{
uint8_t v_tag_260_; 
lean_dec(v_a_250_);
v_tag_260_ = 0;
struct lean_results_1 _res = {v_b_251_, v_tag_260_};
return _res;
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
v___x_261_ = lean_nat_sub(v___x_249_, v_a_250_);
v___x_262_ = lean_unsigned_to_nat(1u);
v___x_263_ = lean_nat_sub(v___x_261_, v___x_262_);
lean_dec(v___x_261_);
v___x_264_ = l_Lean_LocalContext_getAt_x3f(v_b_251_, v___x_263_);
lean_dec(v___x_263_);
if (!lean_is_scalar(v___x_264_))
{
lean_object* v_val_265_; uint8_t v___x_266_; 
v_val_265_ = lean_ctor_get(v___x_264_, 0);
lean_inc(v_val_265_);
lean_dec_ref_known(v___x_264_, 1);
v___x_266_ = l_Lean_LocalDecl_isImplementationDetail(v_val_265_);
if (v___x_266_ == 0)
{
lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_267_ = l_Lean_LocalDecl_userName(v_val_265_);
v___x_268_ = l_Lean_Name_hasMacroScopes(v___x_267_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_269_ = l_Lean_Meta_Grind_markGrindName(v___x_267_);
v___x_270_ = l_Lean_LocalDecl_fvarId(v_val_265_);
lean_dec(v_val_265_);
v___x_271_ = l_Lean_LocalContext_setUserName(v_b_251_, v___x_270_, v___x_269_);
lean_dec(v___x_270_);
v_a_254_ = v___x_271_;
goto v___jp_253_;
}
else
{
lean_dec(v___x_267_);
lean_dec(v_val_265_);
v_a_254_ = v_b_251_;
goto v___jp_253_;
}
}
else
{
lean_dec(v_val_265_);
v_a_254_ = v_b_251_;
goto v___jp_253_;
}
}
else
{
v_a_254_ = v_b_251_;
goto v___jp_253_;
}
}
v___jp_253_:
{
lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_255_ = lean_unsigned_to_nat(1u);
v___x_256_ = lean_nat_add(v_a_250_, v___x_255_);
lean_dec(v_a_250_);
v_a_250_ = v___x_256_;
v_b_251_ = v_a_254_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1___redArg___boxed(lean_object* v_upperBound_272_, lean_object* v___x_273_, lean_object* v_a_274_, lean_object* v_b_275_, lean_object* v___y_276_){
_start:
{
lean_object* v_res_277_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1___redArg(v_upperBound_272_, v___x_273_, v_a_274_, v_b_275_);
v_res_277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_277_, 0, _res.v0);
}
lean_dec(v___x_273_);
lean_dec(v_upperBound_272_);
return v_res_277_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_markAccessible___lam__0(lean_object* v_mvarId_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_){
_start:
{
lean_object* v___y_284_; uint8_t v___y_285_; 
lean_inc(v_mvarId_278_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
v___y_284_ = _res.v0;
v___y_285_ = _res.v1;
}
if (v___y_285_ == 0)
{
lean_object* v_userName_286_; lean_object* v_lctx_287_; lean_object* v_type_288_; lean_object* v_localInstances_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___y_292_; uint8_t v___y_293_; 
v_userName_286_ = lean_ctor_get(v___y_284_, 0);
lean_inc(v_userName_286_);
v_lctx_287_ = lean_ctor_get(v___y_284_, 1);
lean_inc_ref(v_lctx_287_);
v_type_288_ = lean_ctor_get(v___y_284_, 2);
lean_inc_ref(v_type_288_);
v_localInstances_289_ = lean_ctor_get(v___y_284_, 4);
lean_inc_ref(v_localInstances_289_);
lean_dec(v___y_284_);
v___x_290_ = lean_local_ctx_num_indices(v_lctx_287_);
v___x_291_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1___redArg(v___x_290_, v___x_290_, v___x_291_, v_lctx_287_);
v___y_292_ = _res.v0;
v___y_293_ = _res.v1;
}
lean_dec(v___x_290_);
if (v___y_293_ == 0)
{
uint8_t v___x_294_; lean_object* v___y_295_; uint8_t v___y_296_; 
v___x_294_ = 2;
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v___y_292_, v_localInstances_289_, v_type_288_, v___x_294_, v_userName_286_, v___x_291_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
v___y_295_ = _res.v0;
v___y_296_ = _res.v1;
}
if (v___y_296_ == 0)
{
lean_object* v___y_297_; uint8_t v___y_298_; lean_object* v___x_299_; uint8_t v_tag_300_; 
lean_inc(v___y_295_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0___redArg(v_mvarId_278_, v___y_295_, v___y_280_);
v___y_297_ = _res.v0;
v___y_298_ = _res.v1;
}
lean_dec(v___y_297_);
v___x_299_ = l_Lean_Expr_mvarId_x21(v___y_295_);
lean_dec(v___y_295_);
v_tag_300_ = 0;
struct lean_results_1 _res = {v___x_299_, v_tag_300_};
return _res;
}
else
{
uint8_t v_tag_301_; 
lean_dec(v_mvarId_278_);
v_tag_301_ = 1;
struct lean_results_1 _res = {v___y_295_, v_tag_301_};
return _res;
}
}
else
{
uint8_t v_tag_302_; 
lean_dec_ref(v_localInstances_289_);
lean_dec_ref(v_type_288_);
lean_dec(v_userName_286_);
lean_dec(v_mvarId_278_);
v_tag_302_ = 1;
struct lean_results_1 _res = {v___y_292_, v_tag_302_};
return _res;
}
}
else
{
uint8_t v_tag_303_; 
lean_dec(v_mvarId_278_);
v_tag_303_ = 1;
struct lean_results_1 _res = {v___y_284_, v_tag_303_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_markAccessible___lam__0___boxed(lean_object* v_mvarId_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_){
_start:
{
lean_object* v_res_310_; 
{
struct lean_results_1 _res = l_Lean_MVarId_markAccessible___lam__0(v_mvarId_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
v_res_310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_310_, 0, _res.v0);
}
lean_dec(v___y_308_);
lean_dec_ref(v___y_307_);
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
return v_res_310_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_markAccessible(lean_object* v_mvarId_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_){
_start:
{
lean_object* v___f_317_; 
lean_inc(v_mvarId_311_);
v___f_317_ = lean_alloc_closure((void*)(l_Lean_MVarId_markAccessible___lam__0___boxed), 6, 1);
lean_closure_set(v___f_317_, 0, v_mvarId_311_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_markAccessible_spec__2___redArg(v_mvarId_311_, v___f_317_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_markAccessible___boxed(lean_object* v_mvarId_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lean_MVarId_markAccessible(v_mvarId_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
lean_dec(v_a_324_);
lean_dec_ref(v_a_323_);
lean_dec(v_a_322_);
lean_dec_ref(v_a_321_);
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0(lean_object* v_mvarId_327_, lean_object* v_val_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0___redArg(v_mvarId_327_, v_val_328_, v___y_330_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0___boxed(lean_object* v_mvarId_336_, lean_object* v_val_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v_res_343_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0(v_mvarId_336_, v_val_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_);
v_res_343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_343_, 0, _res.v0);
}
lean_dec(v___y_341_);
lean_dec_ref(v___y_340_);
lean_dec(v___y_339_);
lean_dec_ref(v___y_338_);
return v_res_343_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1(lean_object* v_upperBound_344_, lean_object* v___x_345_, lean_object* v_inst_346_, lean_object* v_R_347_, lean_object* v_a_348_, lean_object* v_b_349_, lean_object* v_c_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1___redArg(v_upperBound_344_, v___x_345_, v_a_348_, v_b_349_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1___boxed(lean_object* v_upperBound_358_, lean_object* v___x_359_, lean_object* v_inst_360_, lean_object* v_R_361_, lean_object* v_a_362_, lean_object* v_b_363_, lean_object* v_c_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_){
_start:
{
lean_object* v_res_370_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_MVarId_markAccessible_spec__1(v_upperBound_358_, v___x_359_, v_inst_360_, v_R_361_, v_a_362_, v_b_363_, v_c_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_);
v_res_370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_370_, 0, _res.v0);
}
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
lean_dec(v___x_359_);
lean_dec(v_upperBound_358_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0(lean_object* v_00_u03b2_371_, lean_object* v_x_372_, lean_object* v_x_373_, lean_object* v_x_374_){
_start:
{
lean_object* v___x_375_; 
v___x_375_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0___redArg(v_x_372_, v_x_373_, v_x_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_376_, lean_object* v_x_377_, size_t v_x_378_, size_t v_x_379_, lean_object* v_x_380_, lean_object* v_x_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___redArg(v_x_377_, v_x_378_, v_x_379_, v_x_380_, v_x_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_383_, lean_object* v_x_384_, lean_object* v_x_385_, lean_object* v_x_386_, lean_object* v_x_387_, lean_object* v_x_388_){
_start:
{
size_t v_x_2551__boxed_389_; size_t v_x_2552__boxed_390_; lean_object* v_res_391_; 
v_x_2551__boxed_389_ = lean_unbox_usize(v_x_385_);
lean_dec(v_x_385_);
v_x_2552__boxed_390_ = lean_unbox_usize(v_x_386_);
lean_dec(v_x_386_);
v_res_391_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2(v_00_u03b2_383_, v_x_384_, v_x_2551__boxed_389_, v_x_2552__boxed_390_, v_x_387_, v_x_388_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_392_, lean_object* v_n_393_, lean_object* v_k_394_, lean_object* v_v_395_){
_start:
{
lean_object* v___x_396_; 
v___x_396_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4___redArg(v_n_393_, v_k_394_, v_v_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_397_, size_t v_depth_398_, lean_object* v_keys_399_, lean_object* v_vals_400_, lean_object* v_heq_401_, lean_object* v_i_402_, lean_object* v_entries_403_){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_398_, v_keys_399_, v_vals_400_, v_i_402_, v_entries_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_405_, lean_object* v_depth_406_, lean_object* v_keys_407_, lean_object* v_vals_408_, lean_object* v_heq_409_, lean_object* v_i_410_, lean_object* v_entries_411_){
_start:
{
size_t v_depth_boxed_412_; lean_object* v_res_413_; 
v_depth_boxed_412_ = lean_unbox_usize(v_depth_406_);
lean_dec(v_depth_406_);
v_res_413_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__5(v_00_u03b2_405_, v_depth_boxed_412_, v_keys_407_, v_vals_408_, v_heq_409_, v_i_410_, v_entries_411_);
lean_dec_ref(v_vals_408_);
lean_dec_ref(v_keys_407_);
return v_res_413_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_414_, lean_object* v_x_415_, lean_object* v_x_416_, lean_object* v_x_417_, lean_object* v_x_418_){
_start:
{
lean_object* v___x_419_; 
v___x_419_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_markAccessible_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_x_415_, v_x_416_, v_x_417_, v_x_418_);
return v___x_419_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Revert(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_MarkAccessible(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_MarkAccessible(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Revert(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_MarkAccessible(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_MarkAccessible(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_MarkAccessible(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_MarkAccessible(builtin);
}
#ifdef __cplusplus
}
#endif
