// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Linear.Var
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Linear.LinearM import Lean.Meta.Tactic.Grind.Arith.Linear.Util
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
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_linearExt;
lean_object* l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_1_, lean_object* v_x_2_, lean_object* v_x_3_, lean_object* v_x_4_){
_start:
{
lean_object* v_ks_5_; lean_object* v_vs_6_; lean_object* v___x_8_; uint8_t v_isShared_9_; uint8_t v_isSharedCheck_32_; 
v_ks_5_ = lean_ctor_get(v_x_1_, 0);
v_vs_6_ = lean_ctor_get(v_x_1_, 1);
v_isSharedCheck_32_ = !lean_is_exclusive(v_x_1_);
if (v_isSharedCheck_32_ == 0)
{
v___x_8_ = v_x_1_;
v_isShared_9_ = v_isSharedCheck_32_;
goto v_resetjp_7_;
}
else
{
lean_inc(v_vs_6_);
lean_inc(v_ks_5_);
lean_dec(v_x_1_);
v___x_8_ = lean_box(0);
v_isShared_9_ = v_isSharedCheck_32_;
goto v_resetjp_7_;
}
v_resetjp_7_:
{
lean_object* v___x_10_; uint8_t v___x_11_; 
v___x_10_ = lean_array_get_size(v_ks_5_);
v___x_11_ = lean_nat_dec_lt(v_x_2_, v___x_10_);
if (v___x_11_ == 0)
{
lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_15_; 
lean_dec(v_x_2_);
v___x_12_ = lean_array_push(v_ks_5_, v_x_3_);
v___x_13_ = lean_array_push(v_vs_6_, v_x_4_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 1, v___x_13_);
lean_ctor_set(v___x_8_, 0, v___x_12_);
v___x_15_ = v___x_8_;
goto v_reusejp_14_;
}
else
{
lean_object* v_reuseFailAlloc_16_; 
v_reuseFailAlloc_16_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_16_, 0, v___x_12_);
lean_ctor_set(v_reuseFailAlloc_16_, 1, v___x_13_);
v___x_15_ = v_reuseFailAlloc_16_;
goto v_reusejp_14_;
}
v_reusejp_14_:
{
return v___x_15_;
}
}
else
{
lean_object* v_k_x27_17_; size_t v___x_18_; size_t v___x_19_; uint8_t v___x_20_; 
v_k_x27_17_ = lean_array_fget_borrowed(v_ks_5_, v_x_2_);
v___x_18_ = lean_ptr_addr(v_x_3_);
v___x_19_ = lean_ptr_addr(v_k_x27_17_);
v___x_20_ = lean_usize_dec_eq(v___x_18_, v___x_19_);
if (v___x_20_ == 0)
{
lean_object* v___x_22_; 
if (v_isShared_9_ == 0)
{
v___x_22_ = v___x_8_;
goto v_reusejp_21_;
}
else
{
lean_object* v_reuseFailAlloc_26_; 
v_reuseFailAlloc_26_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_26_, 0, v_ks_5_);
lean_ctor_set(v_reuseFailAlloc_26_, 1, v_vs_6_);
v___x_22_ = v_reuseFailAlloc_26_;
goto v_reusejp_21_;
}
v_reusejp_21_:
{
lean_object* v___x_23_; lean_object* v___x_24_; 
v___x_23_ = lean_unsigned_to_nat(1u);
v___x_24_ = lean_nat_add(v_x_2_, v___x_23_);
lean_dec(v_x_2_);
v_x_1_ = v___x_22_;
v_x_2_ = v___x_24_;
goto _start;
}
}
else
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_30_; 
v___x_27_ = lean_array_fset(v_ks_5_, v_x_2_, v_x_3_);
v___x_28_ = lean_array_fset(v_vs_6_, v_x_2_, v_x_4_);
lean_dec(v_x_2_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 1, v___x_28_);
lean_ctor_set(v___x_8_, 0, v___x_27_);
v___x_30_ = v___x_8_;
goto v_reusejp_29_;
}
else
{
lean_object* v_reuseFailAlloc_31_; 
v_reuseFailAlloc_31_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_31_, 0, v___x_27_);
lean_ctor_set(v_reuseFailAlloc_31_, 1, v___x_28_);
v___x_30_ = v_reuseFailAlloc_31_;
goto v_reusejp_29_;
}
v_reusejp_29_:
{
return v___x_30_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4___redArg(lean_object* v_n_33_, lean_object* v_k_34_, lean_object* v_v_35_){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_36_ = lean_unsigned_to_nat(0u);
v___x_37_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4_spec__5___redArg(v_n_33_, v___x_36_, v_k_34_, v_v_35_);
return v___x_37_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg(lean_object* v_x_39_, size_t v_x_40_, size_t v_x_41_, lean_object* v_x_42_, lean_object* v_x_43_){
_start:
{
if (lean_ptr_tag(v_x_39_) == 0)
{
lean_object* v_es_44_; size_t v___x_45_; size_t v___x_46_; lean_object* v_j_47_; lean_object* v___x_48_; uint8_t v___x_49_; 
v_es_44_ = lean_ctor_get(v_x_39_, 0);
v___x_45_ = ((size_t)31ULL);
v___x_46_ = lean_usize_land(v_x_40_, v___x_45_);
v_j_47_ = lean_usize_to_nat(v___x_46_);
v___x_48_ = lean_array_get_size(v_es_44_);
v___x_49_ = lean_nat_dec_lt(v_j_47_, v___x_48_);
if (v___x_49_ == 0)
{
lean_dec(v_j_47_);
lean_dec(v_x_43_);
lean_dec_ref(v_x_42_);
return v_x_39_;
}
else
{
lean_object* v___x_51_; uint8_t v_isShared_52_; uint8_t v_isSharedCheck_91_; 
lean_inc_ref(v_es_44_);
v_isSharedCheck_91_ = !lean_is_exclusive(v_x_39_);
if (v_isSharedCheck_91_ == 0)
{
lean_object* v_unused_92_; 
v_unused_92_ = lean_ctor_get(v_x_39_, 0);
lean_dec(v_unused_92_);
v___x_51_ = v_x_39_;
v_isShared_52_ = v_isSharedCheck_91_;
goto v_resetjp_50_;
}
else
{
lean_dec(v_x_39_);
v___x_51_ = lean_box(0);
v_isShared_52_ = v_isSharedCheck_91_;
goto v_resetjp_50_;
}
v_resetjp_50_:
{
lean_object* v_xs_53_; lean_object* v_v_54_; lean_object* v___x_55_; lean_object* v_xs_x27_56_; lean_object* v___y_58_; 
v_xs_53_ = lean_ensure_exclusive_array(v_es_44_);
v_v_54_ = lean_array_fget_borrowed(v_xs_53_, v_j_47_);
v___x_55_ = lean_box(0);
v_xs_x27_56_ = lean_array_fset_exclusive_no_dec(v_xs_53_, v_j_47_, v___x_55_);
switch(lean_obj_tag(v_v_54_))
{
case 0:
{
lean_object* v_key_63_; lean_object* v_val_64_; lean_object* v___x_66_; uint8_t v_isShared_67_; uint8_t v_isSharedCheck_76_; 
v_key_63_ = lean_ctor_get(v_v_54_, 0);
v_val_64_ = lean_ctor_get(v_v_54_, 1);
v_isSharedCheck_76_ = !lean_is_exclusive(v_v_54_);
if (v_isSharedCheck_76_ == 0)
{
v___x_66_ = v_v_54_;
v_isShared_67_ = v_isSharedCheck_76_;
goto v_resetjp_65_;
}
else
{
lean_inc(v_val_64_);
lean_inc(v_key_63_);
lean_dec(v_v_54_);
v___x_66_ = lean_box(0);
v_isShared_67_ = v_isSharedCheck_76_;
goto v_resetjp_65_;
}
v_resetjp_65_:
{
size_t v___x_68_; size_t v___x_69_; uint8_t v___x_70_; 
v___x_68_ = lean_ptr_addr(v_x_42_);
v___x_69_ = lean_ptr_addr(v_key_63_);
v___x_70_ = lean_usize_dec_eq(v___x_68_, v___x_69_);
if (v___x_70_ == 0)
{
lean_object* v___x_71_; lean_object* v___x_72_; 
lean_del_object(v___x_66_);
v___x_71_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_63_, v_val_64_, v_x_42_, v_x_43_);
v___x_72_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_72_, 0, v___x_71_);
v___y_58_ = v___x_72_;
goto v___jp_57_;
}
else
{
lean_object* v___x_74_; 
lean_dec(v_val_64_);
lean_dec(v_key_63_);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 1, v_x_43_);
lean_ctor_set(v___x_66_, 0, v_x_42_);
v___x_74_ = v___x_66_;
goto v_reusejp_73_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v_x_42_);
lean_ctor_set(v_reuseFailAlloc_75_, 1, v_x_43_);
v___x_74_ = v_reuseFailAlloc_75_;
goto v_reusejp_73_;
}
v_reusejp_73_:
{
v___y_58_ = v___x_74_;
goto v___jp_57_;
}
}
}
}
case 1:
{
lean_object* v_node_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_89_; 
v_node_77_ = lean_ctor_get(v_v_54_, 0);
v_isSharedCheck_89_ = !lean_is_exclusive(v_v_54_);
if (v_isSharedCheck_89_ == 0)
{
v___x_79_ = v_v_54_;
v_isShared_80_ = v_isSharedCheck_89_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_node_77_);
lean_dec(v_v_54_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_89_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
size_t v___x_81_; size_t v___x_82_; size_t v___x_83_; size_t v___x_84_; lean_object* v___x_85_; lean_object* v___x_87_; 
v___x_81_ = ((size_t)5ULL);
v___x_82_ = lean_usize_shift_right(v_x_40_, v___x_81_);
v___x_83_ = ((size_t)1ULL);
v___x_84_ = lean_usize_add(v_x_41_, v___x_83_);
v___x_85_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg(v_node_77_, v___x_82_, v___x_84_, v_x_42_, v_x_43_);
if (v_isShared_80_ == 0)
{
lean_ctor_set(v___x_79_, 0, v___x_85_);
v___x_87_ = v___x_79_;
goto v_reusejp_86_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v___x_85_);
v___x_87_ = v_reuseFailAlloc_88_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
v___y_58_ = v___x_87_;
goto v___jp_57_;
}
}
}
case 2:
{
lean_object* v___x_90_; 
v___x_90_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_90_, 0, v_x_42_);
lean_ctor_set(v___x_90_, 1, v_x_43_);
v___y_58_ = v___x_90_;
goto v___jp_57_;
}
default: LEAN_UNREACHABLE();
}
v___jp_57_:
{
lean_object* v___x_59_; lean_object* v___x_61_; 
v___x_59_ = lean_array_fset(v_xs_x27_56_, v_j_47_, v___y_58_);
lean_dec(v_j_47_);
if (v_isShared_52_ == 0)
{
lean_ctor_set(v___x_51_, 0, v___x_59_);
v___x_61_ = v___x_51_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v___x_59_);
v___x_61_ = v_reuseFailAlloc_62_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
return v___x_61_;
}
}
}
}
}
else
{
lean_object* v_ks_93_; lean_object* v_vs_94_; lean_object* v___x_96_; uint8_t v_isShared_97_; uint8_t v_isSharedCheck_112_; 
v_ks_93_ = lean_ctor_get(v_x_39_, 0);
v_vs_94_ = lean_ctor_get(v_x_39_, 1);
v_isSharedCheck_112_ = !lean_is_exclusive(v_x_39_);
if (v_isSharedCheck_112_ == 0)
{
v___x_96_ = v_x_39_;
v_isShared_97_ = v_isSharedCheck_112_;
goto v_resetjp_95_;
}
else
{
lean_inc(v_vs_94_);
lean_inc(v_ks_93_);
lean_dec(v_x_39_);
v___x_96_ = lean_box(0);
v_isShared_97_ = v_isSharedCheck_112_;
goto v_resetjp_95_;
}
v_resetjp_95_:
{
lean_object* v___x_99_; 
if (v_isShared_97_ == 0)
{
v___x_99_ = v___x_96_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_111_; 
v_reuseFailAlloc_111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_111_, 0, v_ks_93_);
lean_ctor_set(v_reuseFailAlloc_111_, 1, v_vs_94_);
v___x_99_ = v_reuseFailAlloc_111_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
lean_object* v_newNode_100_; size_t v___x_101_; uint8_t v___x_102_; 
v_newNode_100_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4___redArg(v___x_99_, v_x_42_, v_x_43_);
v___x_101_ = ((size_t)7ULL);
v___x_102_ = lean_usize_dec_le(v___x_101_, v_x_41_);
if (v___x_102_ == 0)
{
lean_object* v___x_103_; lean_object* v___x_104_; uint8_t v___x_105_; 
v___x_103_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_100_);
v___x_104_ = lean_unsigned_to_nat(4u);
v___x_105_ = lean_nat_dec_lt(v___x_103_, v___x_104_);
lean_dec(v___x_103_);
if (v___x_105_ == 0)
{
lean_object* v_ks_106_; lean_object* v_vs_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v_ks_106_ = lean_ctor_get(v_newNode_100_, 0);
lean_inc_ref(v_ks_106_);
v_vs_107_ = lean_ctor_get(v_newNode_100_, 1);
lean_inc_ref(v_vs_107_);
lean_dec_ref(v_newNode_100_);
v___x_108_ = lean_unsigned_to_nat(0u);
v___x_109_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg___closed__0);
v___x_110_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5___redArg(v_x_41_, v_ks_106_, v_vs_107_, v___x_108_, v___x_109_);
lean_dec_ref(v_vs_107_);
lean_dec_ref(v_ks_106_);
return v___x_110_;
}
else
{
return v_newNode_100_;
}
}
else
{
return v_newNode_100_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5___redArg(size_t v_depth_113_, lean_object* v_keys_114_, lean_object* v_vals_115_, lean_object* v_i_116_, lean_object* v_entries_117_){
_start:
{
lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_118_ = lean_array_get_size(v_keys_114_);
v___x_119_ = lean_nat_dec_lt(v_i_116_, v___x_118_);
if (v___x_119_ == 0)
{
lean_dec(v_i_116_);
return v_entries_117_;
}
else
{
lean_object* v_k_120_; lean_object* v_v_121_; size_t v___x_122_; size_t v___x_123_; size_t v___x_124_; uint64_t v___x_125_; size_t v_h_126_; size_t v___x_127_; lean_object* v___x_128_; size_t v___x_129_; size_t v___x_130_; size_t v___x_131_; size_t v_h_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
v_k_120_ = lean_array_fget_borrowed(v_keys_114_, v_i_116_);
v_v_121_ = lean_array_fget_borrowed(v_vals_115_, v_i_116_);
v___x_122_ = lean_ptr_addr(v_k_120_);
v___x_123_ = ((size_t)3ULL);
v___x_124_ = lean_usize_shift_right(v___x_122_, v___x_123_);
v___x_125_ = lean_usize_to_uint64(v___x_124_);
v_h_126_ = lean_uint64_to_usize(v___x_125_);
v___x_127_ = ((size_t)5ULL);
v___x_128_ = lean_unsigned_to_nat(1u);
v___x_129_ = ((size_t)1ULL);
v___x_130_ = lean_usize_sub(v_depth_113_, v___x_129_);
v___x_131_ = lean_usize_mul(v___x_127_, v___x_130_);
v_h_132_ = lean_usize_shift_right(v_h_126_, v___x_131_);
v___x_133_ = lean_nat_add(v_i_116_, v___x_128_);
lean_dec(v_i_116_);
lean_inc(v_v_121_);
lean_inc(v_k_120_);
v___x_134_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg(v_entries_117_, v_h_132_, v_depth_113_, v_k_120_, v_v_121_);
v_i_116_ = v___x_133_;
v_entries_117_ = v___x_134_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_136_, lean_object* v_keys_137_, lean_object* v_vals_138_, lean_object* v_i_139_, lean_object* v_entries_140_){
_start:
{
size_t v_depth_boxed_141_; lean_object* v_res_142_; 
v_depth_boxed_141_ = lean_unbox_usize(v_depth_136_);
lean_dec(v_depth_136_);
v_res_142_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5___redArg(v_depth_boxed_141_, v_keys_137_, v_vals_138_, v_i_139_, v_entries_140_);
lean_dec_ref(v_vals_138_);
lean_dec_ref(v_keys_137_);
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg___boxed(lean_object* v_x_143_, lean_object* v_x_144_, lean_object* v_x_145_, lean_object* v_x_146_, lean_object* v_x_147_){
_start:
{
size_t v_x_6788__boxed_148_; size_t v_x_6789__boxed_149_; lean_object* v_res_150_; 
v_x_6788__boxed_148_ = lean_unbox_usize(v_x_144_);
lean_dec(v_x_144_);
v_x_6789__boxed_149_ = lean_unbox_usize(v_x_145_);
lean_dec(v_x_145_);
v_res_150_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg(v_x_143_, v_x_6788__boxed_148_, v_x_6789__boxed_149_, v_x_146_, v_x_147_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1___redArg(lean_object* v_x_151_, lean_object* v_x_152_, lean_object* v_x_153_){
_start:
{
size_t v___x_154_; size_t v___x_155_; size_t v___x_156_; uint64_t v___x_157_; size_t v___x_158_; size_t v___x_159_; lean_object* v___x_160_; 
v___x_154_ = lean_ptr_addr(v_x_152_);
v___x_155_ = ((size_t)3ULL);
v___x_156_ = lean_usize_shift_right(v___x_154_, v___x_155_);
v___x_157_ = lean_usize_to_uint64(v___x_156_);
v___x_158_ = lean_uint64_to_usize(v___x_157_);
v___x_159_ = ((size_t)1ULL);
v___x_160_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg(v_x_151_, v___x_158_, v___x_159_, v_x_152_, v_x_153_);
return v___x_160_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__0(void){
_start:
{
lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_161_ = lean_unsigned_to_nat(32u);
v___x_162_ = lean_mk_empty_array_with_capacity(v___x_161_);
v___x_163_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_163_, 0, v___x_162_);
return v___x_163_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__1(void){
_start:
{
size_t v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_164_ = ((size_t)5ULL);
v___x_165_ = lean_unsigned_to_nat(0u);
v___x_166_ = lean_unsigned_to_nat(32u);
v___x_167_ = lean_mk_empty_array_with_capacity(v___x_166_);
v___x_168_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__0, &l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__0);
v___x_169_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_169_, 0, v___x_168_);
lean_ctor_set(v___x_169_, 1, v___x_167_);
lean_ctor_set(v___x_169_, 2, v___x_165_);
lean_ctor_set(v___x_169_, 3, v___x_165_);
lean_ctor_set_usize(v___x_169_, 4, v___x_164_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0(lean_object* v_a_170_, lean_object* v_e_171_, lean_object* v_size_172_, lean_object* v_s_173_){
_start:
{
lean_object* v_structs_174_; lean_object* v_typeIdOf_175_; lean_object* v_exprToStructId_176_; lean_object* v_exprToStructIdEntries_177_; lean_object* v_forbiddenNatModules_178_; lean_object* v_natStructs_179_; lean_object* v_natTypeIdOf_180_; lean_object* v_exprToNatStructId_181_; lean_object* v___x_182_; uint8_t v___x_183_; 
v_structs_174_ = lean_ctor_get(v_s_173_, 0);
v_typeIdOf_175_ = lean_ctor_get(v_s_173_, 1);
v_exprToStructId_176_ = lean_ctor_get(v_s_173_, 2);
v_exprToStructIdEntries_177_ = lean_ctor_get(v_s_173_, 3);
v_forbiddenNatModules_178_ = lean_ctor_get(v_s_173_, 4);
v_natStructs_179_ = lean_ctor_get(v_s_173_, 5);
v_natTypeIdOf_180_ = lean_ctor_get(v_s_173_, 6);
v_exprToNatStructId_181_ = lean_ctor_get(v_s_173_, 7);
v___x_182_ = lean_array_get_size(v_structs_174_);
v___x_183_ = lean_nat_dec_lt(v_a_170_, v___x_182_);
if (v___x_183_ == 0)
{
lean_dec(v_size_172_);
lean_dec_ref(v_e_171_);
return v_s_173_;
}
else
{
lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_254_; 
lean_inc_ref(v_exprToNatStructId_181_);
lean_inc_ref(v_natTypeIdOf_180_);
lean_inc_ref(v_natStructs_179_);
lean_inc_ref(v_forbiddenNatModules_178_);
lean_inc_ref(v_exprToStructIdEntries_177_);
lean_inc_ref(v_exprToStructId_176_);
lean_inc_ref(v_typeIdOf_175_);
lean_inc_ref(v_structs_174_);
v_isSharedCheck_254_ = !lean_is_exclusive(v_s_173_);
if (v_isSharedCheck_254_ == 0)
{
lean_object* v_unused_255_; lean_object* v_unused_256_; lean_object* v_unused_257_; lean_object* v_unused_258_; lean_object* v_unused_259_; lean_object* v_unused_260_; lean_object* v_unused_261_; lean_object* v_unused_262_; 
v_unused_255_ = lean_ctor_get(v_s_173_, 7);
lean_dec(v_unused_255_);
v_unused_256_ = lean_ctor_get(v_s_173_, 6);
lean_dec(v_unused_256_);
v_unused_257_ = lean_ctor_get(v_s_173_, 5);
lean_dec(v_unused_257_);
v_unused_258_ = lean_ctor_get(v_s_173_, 4);
lean_dec(v_unused_258_);
v_unused_259_ = lean_ctor_get(v_s_173_, 3);
lean_dec(v_unused_259_);
v_unused_260_ = lean_ctor_get(v_s_173_, 2);
lean_dec(v_unused_260_);
v_unused_261_ = lean_ctor_get(v_s_173_, 1);
lean_dec(v_unused_261_);
v_unused_262_ = lean_ctor_get(v_s_173_, 0);
lean_dec(v_unused_262_);
v___x_185_ = v_s_173_;
v_isShared_186_ = v_isSharedCheck_254_;
goto v_resetjp_184_;
}
else
{
lean_dec(v_s_173_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_254_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v_v_187_; lean_object* v_id_188_; lean_object* v_ringId_x3f_189_; lean_object* v_type_190_; lean_object* v_u_191_; lean_object* v_intModuleInst_192_; lean_object* v_leInst_x3f_193_; lean_object* v_ltInst_x3f_194_; lean_object* v_lawfulOrderLTInst_x3f_195_; lean_object* v_isPreorderInst_x3f_196_; lean_object* v_orderedAddInst_x3f_197_; lean_object* v_isLinearInst_x3f_198_; lean_object* v_noNatDivInst_x3f_199_; lean_object* v_ringInst_x3f_200_; lean_object* v_commRingInst_x3f_201_; lean_object* v_orderedRingInst_x3f_202_; lean_object* v_fieldInst_x3f_203_; lean_object* v_charInst_x3f_204_; lean_object* v_zero_205_; lean_object* v_ofNatZero_206_; lean_object* v_one_x3f_207_; lean_object* v_leFn_x3f_208_; lean_object* v_ltFn_x3f_209_; lean_object* v_addFn_210_; lean_object* v_zsmulFn_211_; lean_object* v_nsmulFn_212_; lean_object* v_zsmulFn_x3f_213_; lean_object* v_nsmulFn_x3f_214_; lean_object* v_homomulFn_x3f_215_; lean_object* v_subFn_216_; lean_object* v_negFn_217_; lean_object* v_vars_218_; lean_object* v_varMap_219_; lean_object* v_lowers_220_; lean_object* v_uppers_221_; lean_object* v_diseqs_222_; lean_object* v_assignment_223_; uint8_t v_caseSplits_224_; lean_object* v_conflict_x3f_225_; lean_object* v_diseqSplits_226_; lean_object* v_elimEqs_227_; lean_object* v_elimStack_228_; lean_object* v_occurs_229_; lean_object* v_ignored_230_; lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_253_; 
v_v_187_ = lean_array_fget(v_structs_174_, v_a_170_);
v_id_188_ = lean_ctor_get(v_v_187_, 0);
v_ringId_x3f_189_ = lean_ctor_get(v_v_187_, 1);
v_type_190_ = lean_ctor_get(v_v_187_, 2);
v_u_191_ = lean_ctor_get(v_v_187_, 3);
v_intModuleInst_192_ = lean_ctor_get(v_v_187_, 4);
v_leInst_x3f_193_ = lean_ctor_get(v_v_187_, 5);
v_ltInst_x3f_194_ = lean_ctor_get(v_v_187_, 6);
v_lawfulOrderLTInst_x3f_195_ = lean_ctor_get(v_v_187_, 7);
v_isPreorderInst_x3f_196_ = lean_ctor_get(v_v_187_, 8);
v_orderedAddInst_x3f_197_ = lean_ctor_get(v_v_187_, 9);
v_isLinearInst_x3f_198_ = lean_ctor_get(v_v_187_, 10);
v_noNatDivInst_x3f_199_ = lean_ctor_get(v_v_187_, 11);
v_ringInst_x3f_200_ = lean_ctor_get(v_v_187_, 12);
v_commRingInst_x3f_201_ = lean_ctor_get(v_v_187_, 13);
v_orderedRingInst_x3f_202_ = lean_ctor_get(v_v_187_, 14);
v_fieldInst_x3f_203_ = lean_ctor_get(v_v_187_, 15);
v_charInst_x3f_204_ = lean_ctor_get(v_v_187_, 16);
v_zero_205_ = lean_ctor_get(v_v_187_, 17);
v_ofNatZero_206_ = lean_ctor_get(v_v_187_, 18);
v_one_x3f_207_ = lean_ctor_get(v_v_187_, 19);
v_leFn_x3f_208_ = lean_ctor_get(v_v_187_, 20);
v_ltFn_x3f_209_ = lean_ctor_get(v_v_187_, 21);
v_addFn_210_ = lean_ctor_get(v_v_187_, 22);
v_zsmulFn_211_ = lean_ctor_get(v_v_187_, 23);
v_nsmulFn_212_ = lean_ctor_get(v_v_187_, 24);
v_zsmulFn_x3f_213_ = lean_ctor_get(v_v_187_, 25);
v_nsmulFn_x3f_214_ = lean_ctor_get(v_v_187_, 26);
v_homomulFn_x3f_215_ = lean_ctor_get(v_v_187_, 27);
v_subFn_216_ = lean_ctor_get(v_v_187_, 28);
v_negFn_217_ = lean_ctor_get(v_v_187_, 29);
v_vars_218_ = lean_ctor_get(v_v_187_, 30);
v_varMap_219_ = lean_ctor_get(v_v_187_, 31);
v_lowers_220_ = lean_ctor_get(v_v_187_, 32);
v_uppers_221_ = lean_ctor_get(v_v_187_, 33);
v_diseqs_222_ = lean_ctor_get(v_v_187_, 34);
v_assignment_223_ = lean_ctor_get(v_v_187_, 35);
v_caseSplits_224_ = lean_ctor_get_uint8(v_v_187_, sizeof(void*)*42);
v_conflict_x3f_225_ = lean_ctor_get(v_v_187_, 36);
v_diseqSplits_226_ = lean_ctor_get(v_v_187_, 37);
v_elimEqs_227_ = lean_ctor_get(v_v_187_, 38);
v_elimStack_228_ = lean_ctor_get(v_v_187_, 39);
v_occurs_229_ = lean_ctor_get(v_v_187_, 40);
v_ignored_230_ = lean_ctor_get(v_v_187_, 41);
v_isSharedCheck_253_ = !lean_is_exclusive(v_v_187_);
if (v_isSharedCheck_253_ == 0)
{
v___x_232_ = v_v_187_;
v_isShared_233_ = v_isSharedCheck_253_;
goto v_resetjp_231_;
}
else
{
lean_inc(v_ignored_230_);
lean_inc(v_occurs_229_);
lean_inc(v_elimStack_228_);
lean_inc(v_elimEqs_227_);
lean_inc(v_diseqSplits_226_);
lean_inc(v_conflict_x3f_225_);
lean_inc(v_assignment_223_);
lean_inc(v_diseqs_222_);
lean_inc(v_uppers_221_);
lean_inc(v_lowers_220_);
lean_inc(v_varMap_219_);
lean_inc(v_vars_218_);
lean_inc(v_negFn_217_);
lean_inc(v_subFn_216_);
lean_inc(v_homomulFn_x3f_215_);
lean_inc(v_nsmulFn_x3f_214_);
lean_inc(v_zsmulFn_x3f_213_);
lean_inc(v_nsmulFn_212_);
lean_inc(v_zsmulFn_211_);
lean_inc(v_addFn_210_);
lean_inc(v_ltFn_x3f_209_);
lean_inc(v_leFn_x3f_208_);
lean_inc(v_one_x3f_207_);
lean_inc(v_ofNatZero_206_);
lean_inc(v_zero_205_);
lean_inc(v_charInst_x3f_204_);
lean_inc(v_fieldInst_x3f_203_);
lean_inc(v_orderedRingInst_x3f_202_);
lean_inc(v_commRingInst_x3f_201_);
lean_inc(v_ringInst_x3f_200_);
lean_inc(v_noNatDivInst_x3f_199_);
lean_inc(v_isLinearInst_x3f_198_);
lean_inc(v_orderedAddInst_x3f_197_);
lean_inc(v_isPreorderInst_x3f_196_);
lean_inc(v_lawfulOrderLTInst_x3f_195_);
lean_inc(v_ltInst_x3f_194_);
lean_inc(v_leInst_x3f_193_);
lean_inc(v_intModuleInst_192_);
lean_inc(v_u_191_);
lean_inc(v_type_190_);
lean_inc(v_ringId_x3f_189_);
lean_inc(v_id_188_);
lean_dec(v_v_187_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_253_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
lean_object* v___x_234_; lean_object* v_xs_x27_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_247_; 
v___x_234_ = lean_box(0);
v_xs_x27_235_ = lean_array_fset(v_structs_174_, v_a_170_, v___x_234_);
lean_inc_ref(v_e_171_);
v___x_236_ = l_Lean_PersistentArray_push___redArg(v_vars_218_, v_e_171_);
v___x_237_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1___redArg(v_varMap_219_, v_e_171_, v_size_172_);
v___x_238_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__1, &l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___closed__1);
v___x_239_ = l_Lean_PersistentArray_push___redArg(v_lowers_220_, v___x_238_);
v___x_240_ = l_Lean_PersistentArray_push___redArg(v_uppers_221_, v___x_238_);
v___x_241_ = l_Lean_PersistentArray_push___redArg(v_diseqs_222_, v___x_238_);
v___x_242_ = lean_box(0);
v___x_243_ = l_Lean_PersistentArray_push___redArg(v_elimEqs_227_, v___x_242_);
v___x_244_ = lean_box(1);
v___x_245_ = l_Lean_PersistentArray_push___redArg(v_occurs_229_, v___x_244_);
if (v_isShared_233_ == 0)
{
lean_ctor_set(v___x_232_, 40, v___x_245_);
lean_ctor_set(v___x_232_, 38, v___x_243_);
lean_ctor_set(v___x_232_, 34, v___x_241_);
lean_ctor_set(v___x_232_, 33, v___x_240_);
lean_ctor_set(v___x_232_, 32, v___x_239_);
lean_ctor_set(v___x_232_, 31, v___x_237_);
lean_ctor_set(v___x_232_, 30, v___x_236_);
v___x_247_ = v___x_232_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_id_188_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v_ringId_x3f_189_);
lean_ctor_set(v_reuseFailAlloc_252_, 2, v_type_190_);
lean_ctor_set(v_reuseFailAlloc_252_, 3, v_u_191_);
lean_ctor_set(v_reuseFailAlloc_252_, 4, v_intModuleInst_192_);
lean_ctor_set(v_reuseFailAlloc_252_, 5, v_leInst_x3f_193_);
lean_ctor_set(v_reuseFailAlloc_252_, 6, v_ltInst_x3f_194_);
lean_ctor_set(v_reuseFailAlloc_252_, 7, v_lawfulOrderLTInst_x3f_195_);
lean_ctor_set(v_reuseFailAlloc_252_, 8, v_isPreorderInst_x3f_196_);
lean_ctor_set(v_reuseFailAlloc_252_, 9, v_orderedAddInst_x3f_197_);
lean_ctor_set(v_reuseFailAlloc_252_, 10, v_isLinearInst_x3f_198_);
lean_ctor_set(v_reuseFailAlloc_252_, 11, v_noNatDivInst_x3f_199_);
lean_ctor_set(v_reuseFailAlloc_252_, 12, v_ringInst_x3f_200_);
lean_ctor_set(v_reuseFailAlloc_252_, 13, v_commRingInst_x3f_201_);
lean_ctor_set(v_reuseFailAlloc_252_, 14, v_orderedRingInst_x3f_202_);
lean_ctor_set(v_reuseFailAlloc_252_, 15, v_fieldInst_x3f_203_);
lean_ctor_set(v_reuseFailAlloc_252_, 16, v_charInst_x3f_204_);
lean_ctor_set(v_reuseFailAlloc_252_, 17, v_zero_205_);
lean_ctor_set(v_reuseFailAlloc_252_, 18, v_ofNatZero_206_);
lean_ctor_set(v_reuseFailAlloc_252_, 19, v_one_x3f_207_);
lean_ctor_set(v_reuseFailAlloc_252_, 20, v_leFn_x3f_208_);
lean_ctor_set(v_reuseFailAlloc_252_, 21, v_ltFn_x3f_209_);
lean_ctor_set(v_reuseFailAlloc_252_, 22, v_addFn_210_);
lean_ctor_set(v_reuseFailAlloc_252_, 23, v_zsmulFn_211_);
lean_ctor_set(v_reuseFailAlloc_252_, 24, v_nsmulFn_212_);
lean_ctor_set(v_reuseFailAlloc_252_, 25, v_zsmulFn_x3f_213_);
lean_ctor_set(v_reuseFailAlloc_252_, 26, v_nsmulFn_x3f_214_);
lean_ctor_set(v_reuseFailAlloc_252_, 27, v_homomulFn_x3f_215_);
lean_ctor_set(v_reuseFailAlloc_252_, 28, v_subFn_216_);
lean_ctor_set(v_reuseFailAlloc_252_, 29, v_negFn_217_);
lean_ctor_set(v_reuseFailAlloc_252_, 30, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_252_, 31, v___x_237_);
lean_ctor_set(v_reuseFailAlloc_252_, 32, v___x_239_);
lean_ctor_set(v_reuseFailAlloc_252_, 33, v___x_240_);
lean_ctor_set(v_reuseFailAlloc_252_, 34, v___x_241_);
lean_ctor_set(v_reuseFailAlloc_252_, 35, v_assignment_223_);
lean_ctor_set(v_reuseFailAlloc_252_, 36, v_conflict_x3f_225_);
lean_ctor_set(v_reuseFailAlloc_252_, 37, v_diseqSplits_226_);
lean_ctor_set(v_reuseFailAlloc_252_, 38, v___x_243_);
lean_ctor_set(v_reuseFailAlloc_252_, 39, v_elimStack_228_);
lean_ctor_set(v_reuseFailAlloc_252_, 40, v___x_245_);
lean_ctor_set(v_reuseFailAlloc_252_, 41, v_ignored_230_);
lean_ctor_set_uint8(v_reuseFailAlloc_252_, sizeof(void*)*42, v_caseSplits_224_);
v___x_247_ = v_reuseFailAlloc_252_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
lean_object* v___x_248_; lean_object* v___x_250_; 
v___x_248_ = lean_array_fset(v_xs_x27_235_, v_a_170_, v___x_247_);
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 0, v___x_248_);
v___x_250_ = v___x_185_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v___x_248_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v_typeIdOf_175_);
lean_ctor_set(v_reuseFailAlloc_251_, 2, v_exprToStructId_176_);
lean_ctor_set(v_reuseFailAlloc_251_, 3, v_exprToStructIdEntries_177_);
lean_ctor_set(v_reuseFailAlloc_251_, 4, v_forbiddenNatModules_178_);
lean_ctor_set(v_reuseFailAlloc_251_, 5, v_natStructs_179_);
lean_ctor_set(v_reuseFailAlloc_251_, 6, v_natTypeIdOf_180_);
lean_ctor_set(v_reuseFailAlloc_251_, 7, v_exprToNatStructId_181_);
v___x_250_ = v_reuseFailAlloc_251_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
return v___x_250_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___boxed(lean_object* v_a_263_, lean_object* v_e_264_, lean_object* v_size_265_, lean_object* v_s_266_){
_start:
{
lean_object* v_res_267_; 
v_res_267_ = l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0(v_a_263_, v_e_264_, v_size_265_, v_s_266_);
lean_dec(v_a_263_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_268_, lean_object* v_vals_269_, lean_object* v_k_270_, lean_object* v_miss_271_, size_t v_i_272_){
_start:
{
size_t v___x_273_; uint8_t v___x_274_; 
v___x_273_ = lean_array_size(v_keys_268_);
v___x_274_ = lean_usize_dec_lt(v_i_272_, v___x_273_);
if (v___x_274_ == 0)
{
lean_inc(v_miss_271_);
return v_miss_271_;
}
else
{
lean_object* v_key_275_; size_t v___x_276_; size_t v___x_277_; uint8_t v___x_278_; 
v_key_275_ = lean_array_uget_borrowed(v_keys_268_, v_i_272_);
v___x_276_ = lean_ptr_addr(v_k_270_);
v___x_277_ = lean_ptr_addr(v_key_275_);
v___x_278_ = lean_usize_dec_eq(v___x_276_, v___x_277_);
if (v___x_278_ == 0)
{
size_t v___x_279_; size_t v___x_280_; 
v___x_279_ = ((size_t)1ULL);
v___x_280_ = lean_usize_add(v_i_272_, v___x_279_);
v_i_272_ = v___x_280_;
goto _start;
}
else
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = lean_array_uget_borrowed(v_vals_269_, v_i_272_);
lean_inc(v___x_282_);
v___x_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_283_, 0, v___x_282_);
return v___x_283_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_284_, lean_object* v_vals_285_, lean_object* v_k_286_, lean_object* v_miss_287_, lean_object* v_i_288_){
_start:
{
size_t v_i_boxed_289_; lean_object* v_res_290_; 
v_i_boxed_289_ = lean_unbox_usize(v_i_288_);
lean_dec(v_i_288_);
v_res_290_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg(v_keys_284_, v_vals_285_, v_k_286_, v_miss_287_, v_i_boxed_289_);
lean_dec(v_miss_287_);
lean_dec_ref(v_k_286_);
lean_dec_ref(v_vals_285_);
lean_dec_ref(v_keys_284_);
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg(lean_object* v_x_291_, size_t v_x_292_, lean_object* v_x_293_){
_start:
{
if (lean_ptr_tag(v_x_291_) == 0)
{
lean_object* v_es_294_; lean_object* v___x_295_; size_t v___x_296_; size_t v___x_297_; lean_object* v_j_298_; lean_object* v___x_299_; 
v_es_294_ = lean_ctor_get(v_x_291_, 0);
v___x_295_ = lean_box(2);
v___x_296_ = ((size_t)31ULL);
v___x_297_ = lean_usize_land(v_x_292_, v___x_296_);
v_j_298_ = lean_usize_to_nat(v___x_297_);
v___x_299_ = lean_array_get_borrowed(v___x_295_, v_es_294_, v_j_298_);
lean_dec(v_j_298_);
switch(lean_obj_tag(v___x_299_))
{
case 0:
{
lean_object* v_key_300_; lean_object* v_val_301_; size_t v___x_302_; size_t v___x_303_; uint8_t v___x_304_; 
v_key_300_ = lean_ctor_get(v___x_299_, 0);
v_val_301_ = lean_ctor_get(v___x_299_, 1);
v___x_302_ = lean_ptr_addr(v_x_293_);
v___x_303_ = lean_ptr_addr(v_key_300_);
v___x_304_ = lean_usize_dec_eq(v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; 
v___x_305_ = lean_box(0);
return v___x_305_;
}
else
{
lean_object* v___x_306_; 
lean_inc(v_val_301_);
v___x_306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_306_, 0, v_val_301_);
return v___x_306_;
}
}
case 1:
{
lean_object* v_node_307_; size_t v___x_308_; size_t v___x_309_; 
v_node_307_ = lean_ctor_get(v___x_299_, 0);
v___x_308_ = ((size_t)5ULL);
v___x_309_ = lean_usize_shift_right(v_x_292_, v___x_308_);
v_x_291_ = v_node_307_;
v_x_292_ = v___x_309_;
goto _start;
}
case 2:
{
lean_object* v___x_311_; 
v___x_311_ = lean_box(0);
return v___x_311_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_312_; lean_object* v_vs_313_; lean_object* v___x_314_; size_t v_i_315_; lean_object* v___x_316_; 
v_ks_312_ = lean_ctor_get(v_x_291_, 0);
v_vs_313_ = lean_ctor_get(v_x_291_, 1);
v___x_314_ = lean_box(0);
v_i_315_ = ((size_t)0ULL);
v___x_316_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg(v_ks_312_, v_vs_313_, v_x_293_, v___x_314_, v_i_315_);
return v___x_316_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg___boxed(lean_object* v_x_317_, lean_object* v_x_318_, lean_object* v_x_319_){
_start:
{
size_t v_x_7090__boxed_320_; lean_object* v_res_321_; 
v_x_7090__boxed_320_ = lean_unbox_usize(v_x_318_);
lean_dec(v_x_318_);
v_res_321_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg(v_x_317_, v_x_7090__boxed_320_, v_x_319_);
lean_dec_ref(v_x_319_);
lean_dec_ref(v_x_317_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg(lean_object* v_x_322_, lean_object* v_x_323_){
_start:
{
size_t v___x_324_; size_t v___x_325_; size_t v___x_326_; uint64_t v___x_327_; size_t v___x_328_; lean_object* v___x_329_; 
v___x_324_ = lean_ptr_addr(v_x_323_);
v___x_325_ = ((size_t)3ULL);
v___x_326_ = lean_usize_shift_right(v___x_324_, v___x_325_);
v___x_327_ = lean_usize_to_uint64(v___x_326_);
v___x_328_ = lean_uint64_to_usize(v___x_327_);
v___x_329_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg(v_x_322_, v___x_328_, v_x_323_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg___boxed(lean_object* v_x_330_, lean_object* v_x_331_){
_start:
{
lean_object* v_res_332_; 
v_res_332_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg(v_x_330_, v_x_331_);
lean_dec_ref(v_x_331_);
lean_dec_ref(v_x_330_);
return v_res_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar(lean_object* v_e_333_, uint8_t v_mark_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_);
if (lean_ptr_tag(v___x_347_) == 0)
{
lean_object* v_a_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_405_; 
v_a_348_ = lean_ctor_get(v___x_347_, 0);
v_isSharedCheck_405_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_405_ == 0)
{
v___x_350_ = v___x_347_;
v_isShared_351_ = v_isSharedCheck_405_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_a_348_);
lean_dec(v___x_347_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_405_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v_vars_352_; lean_object* v_varMap_353_; lean_object* v___x_354_; 
v_vars_352_ = lean_ctor_get(v_a_348_, 30);
lean_inc_ref(v_vars_352_);
v_varMap_353_ = lean_ctor_get(v_a_348_, 31);
lean_inc_ref(v_varMap_353_);
lean_dec(v_a_348_);
v___x_354_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg(v_varMap_353_, v_e_333_);
lean_dec_ref(v_varMap_353_);
if (lean_obj_tag(v___x_354_) == 1)
{
lean_object* v_val_355_; lean_object* v___x_357_; 
lean_dec_ref(v_vars_352_);
lean_dec_ref(v_e_333_);
v_val_355_ = lean_ctor_get(v___x_354_, 0);
lean_inc(v_val_355_);
lean_dec_ref_known(v___x_354_, 1);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 0, v_val_355_);
v___x_357_ = v___x_350_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_val_355_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
else
{
lean_object* v_size_359_; lean_object* v___f_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
lean_dec(v___x_354_);
lean_del_object(v___x_350_);
v_size_359_ = lean_ctor_get(v_vars_352_, 2);
lean_inc_n(v_size_359_, 2);
lean_dec_ref(v_vars_352_);
lean_inc_ref(v_e_333_);
lean_inc(v_a_335_);
v___f_360_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___boxed), 4, 3);
lean_closure_set(v___f_360_, 0, v_a_335_);
lean_closure_set(v___f_360_, 1, v_e_333_);
lean_closure_set(v___f_360_, 2, v_size_359_);
v___x_361_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_362_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_361_, v___f_360_, v_a_336_);
if (lean_ptr_tag(v___x_362_) == 0)
{
lean_object* v___x_363_; 
lean_dec_ref_known(v___x_362_, 1);
lean_inc_ref(v_e_333_);
v___x_363_ = l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(v_e_333_, v_a_335_, v_a_336_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_);
if (lean_ptr_tag(v___x_363_) == 0)
{
lean_object* v___x_365_; uint8_t v_isShared_366_; uint8_t v_isSharedCheck_387_; 
v_isSharedCheck_387_ = !lean_is_exclusive(v___x_363_);
if (v_isSharedCheck_387_ == 0)
{
lean_object* v_unused_388_; 
v_unused_388_ = lean_ctor_get(v___x_363_, 0);
lean_dec(v_unused_388_);
v___x_365_ = v___x_363_;
v_isShared_366_ = v_isSharedCheck_387_;
goto v_resetjp_364_;
}
else
{
lean_dec(v___x_363_);
v___x_365_ = lean_box(0);
v_isShared_366_ = v_isSharedCheck_387_;
goto v_resetjp_364_;
}
v_resetjp_364_:
{
if (v_mark_334_ == 0)
{
lean_object* v___x_368_; 
lean_dec_ref(v_e_333_);
if (v_isShared_366_ == 0)
{
lean_ctor_set(v___x_365_, 0, v_size_359_);
v___x_368_ = v___x_365_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v_size_359_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
return v___x_368_;
}
}
else
{
lean_object* v___x_370_; 
lean_del_object(v___x_365_);
v___x_370_ = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_361_, v_e_333_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_);
if (lean_ptr_tag(v___x_370_) == 0)
{
lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_377_; 
v_isSharedCheck_377_ = !lean_is_exclusive(v___x_370_);
if (v_isSharedCheck_377_ == 0)
{
lean_object* v_unused_378_; 
v_unused_378_ = lean_ctor_get(v___x_370_, 0);
lean_dec(v_unused_378_);
v___x_372_ = v___x_370_;
v_isShared_373_ = v_isSharedCheck_377_;
goto v_resetjp_371_;
}
else
{
lean_dec(v___x_370_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_377_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v___x_375_; 
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 0, v_size_359_);
v___x_375_ = v___x_372_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_376_; 
v_reuseFailAlloc_376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_376_, 0, v_size_359_);
v___x_375_ = v_reuseFailAlloc_376_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
return v___x_375_;
}
}
}
else
{
lean_object* v_a_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_386_; 
lean_dec(v_size_359_);
v_a_379_ = lean_ctor_get(v___x_370_, 0);
v_isSharedCheck_386_ = !lean_is_exclusive(v___x_370_);
if (v_isSharedCheck_386_ == 0)
{
v___x_381_ = v___x_370_;
v_isShared_382_ = v_isSharedCheck_386_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_a_379_);
lean_dec(v___x_370_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_386_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_384_; 
if (v_isShared_382_ == 0)
{
v___x_384_ = v___x_381_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v_a_379_);
v___x_384_ = v_reuseFailAlloc_385_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
return v___x_384_;
}
}
}
}
}
}
else
{
lean_object* v_a_389_; lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_396_; 
lean_dec(v_size_359_);
lean_dec_ref(v_e_333_);
v_a_389_ = lean_ctor_get(v___x_363_, 0);
v_isSharedCheck_396_ = !lean_is_exclusive(v___x_363_);
if (v_isSharedCheck_396_ == 0)
{
v___x_391_ = v___x_363_;
v_isShared_392_ = v_isSharedCheck_396_;
goto v_resetjp_390_;
}
else
{
lean_inc(v_a_389_);
lean_dec(v___x_363_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_396_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_394_; 
if (v_isShared_392_ == 0)
{
v___x_394_ = v___x_391_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v_a_389_);
v___x_394_ = v_reuseFailAlloc_395_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
return v___x_394_;
}
}
}
}
else
{
lean_object* v_a_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_404_; 
lean_dec(v_size_359_);
lean_dec_ref(v_e_333_);
v_a_397_ = lean_ctor_get(v___x_362_, 0);
v_isSharedCheck_404_ = !lean_is_exclusive(v___x_362_);
if (v_isSharedCheck_404_ == 0)
{
v___x_399_ = v___x_362_;
v_isShared_400_ = v_isSharedCheck_404_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_a_397_);
lean_dec(v___x_362_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_404_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___x_402_; 
if (v_isShared_400_ == 0)
{
v___x_402_ = v___x_399_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_a_397_);
v___x_402_ = v_reuseFailAlloc_403_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
return v___x_402_;
}
}
}
}
}
}
else
{
lean_object* v_a_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_413_; 
lean_dec_ref(v_e_333_);
v_a_406_ = lean_ctor_get(v___x_347_, 0);
v_isSharedCheck_413_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_413_ == 0)
{
v___x_408_ = v___x_347_;
v_isShared_409_ = v_isSharedCheck_413_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_a_406_);
lean_dec(v___x_347_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_413_;
goto v_resetjp_407_;
}
v_resetjp_407_:
{
lean_object* v___x_411_; 
if (v_isShared_409_ == 0)
{
v___x_411_ = v___x_408_;
goto v_reusejp_410_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v_a_406_);
v___x_411_ = v_reuseFailAlloc_412_;
goto v_reusejp_410_;
}
v_reusejp_410_:
{
return v___x_411_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar___boxed(lean_object* v_e_414_, lean_object* v_mark_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
uint8_t v_mark_boxed_428_; lean_object* v_res_429_; 
v_mark_boxed_428_ = lean_unbox(v_mark_415_);
v_res_429_ = l_Lean_Meta_Grind_Arith_Linear_mkVar(v_e_414_, v_mark_boxed_428_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_, v_a_425_, v_a_426_);
lean_dec(v_a_426_);
lean_dec_ref(v_a_425_);
lean_dec(v_a_424_);
lean_dec_ref(v_a_423_);
lean_dec(v_a_422_);
lean_dec_ref(v_a_421_);
lean_dec(v_a_420_);
lean_dec_ref(v_a_419_);
lean_dec(v_a_418_);
lean_dec(v_a_417_);
lean_dec(v_a_416_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0(lean_object* v_00_u03b2_430_, lean_object* v_x_431_, lean_object* v_x_432_){
_start:
{
lean_object* v___x_433_; 
v___x_433_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg(v_x_431_, v_x_432_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___boxed(lean_object* v_00_u03b2_434_, lean_object* v_x_435_, lean_object* v_x_436_){
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0(v_00_u03b2_434_, v_x_435_, v_x_436_);
lean_dec_ref(v_x_436_);
lean_dec_ref(v_x_435_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1(lean_object* v_00_u03b2_438_, lean_object* v_x_439_, lean_object* v_x_440_, lean_object* v_x_441_){
_start:
{
lean_object* v___x_442_; 
v___x_442_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1___redArg(v_x_439_, v_x_440_, v_x_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0(lean_object* v_00_u03b2_443_, lean_object* v_x_444_, size_t v_x_445_, lean_object* v_x_446_){
_start:
{
lean_object* v___x_447_; 
v___x_447_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg(v_x_444_, v_x_445_, v_x_446_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_448_, lean_object* v_x_449_, lean_object* v_x_450_, lean_object* v_x_451_){
_start:
{
size_t v_x_7308__boxed_452_; lean_object* v_res_453_; 
v_x_7308__boxed_452_ = lean_unbox_usize(v_x_450_);
lean_dec(v_x_450_);
v_res_453_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0(v_00_u03b2_448_, v_x_449_, v_x_7308__boxed_452_, v_x_451_);
lean_dec_ref(v_x_451_);
lean_dec_ref(v_x_449_);
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2(lean_object* v_00_u03b2_454_, lean_object* v_x_455_, size_t v_x_456_, size_t v_x_457_, lean_object* v_x_458_, lean_object* v_x_459_){
_start:
{
lean_object* v___x_460_; 
v___x_460_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg(v_x_455_, v_x_456_, v_x_457_, v_x_458_, v_x_459_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___boxed(lean_object* v_00_u03b2_461_, lean_object* v_x_462_, lean_object* v_x_463_, lean_object* v_x_464_, lean_object* v_x_465_, lean_object* v_x_466_){
_start:
{
size_t v_x_7319__boxed_467_; size_t v_x_7320__boxed_468_; lean_object* v_res_469_; 
v_x_7319__boxed_467_ = lean_unbox_usize(v_x_463_);
lean_dec(v_x_463_);
v_x_7320__boxed_468_ = lean_unbox_usize(v_x_464_);
lean_dec(v_x_464_);
v_res_469_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2(v_00_u03b2_461_, v_x_462_, v_x_7319__boxed_467_, v_x_7320__boxed_468_, v_x_465_, v_x_466_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_470_, lean_object* v_keys_471_, lean_object* v_vals_472_, lean_object* v_heq_473_, lean_object* v_k_474_, lean_object* v_miss_475_, size_t v_i_476_){
_start:
{
lean_object* v___x_477_; 
v___x_477_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg(v_keys_471_, v_vals_472_, v_k_474_, v_miss_475_, v_i_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_478_, lean_object* v_keys_479_, lean_object* v_vals_480_, lean_object* v_heq_481_, lean_object* v_k_482_, lean_object* v_miss_483_, lean_object* v_i_484_){
_start:
{
size_t v_i_boxed_485_; lean_object* v_res_486_; 
v_i_boxed_485_ = lean_unbox_usize(v_i_484_);
lean_dec(v_i_484_);
v_res_486_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1(v_00_u03b2_478_, v_keys_479_, v_vals_480_, v_heq_481_, v_k_482_, v_miss_483_, v_i_boxed_485_);
lean_dec(v_miss_483_);
lean_dec_ref(v_k_482_);
lean_dec_ref(v_vals_480_);
lean_dec_ref(v_keys_479_);
return v_res_486_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_487_, lean_object* v_n_488_, lean_object* v_k_489_, lean_object* v_v_490_){
_start:
{
lean_object* v___x_491_; 
v___x_491_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4___redArg(v_n_488_, v_k_489_, v_v_490_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_492_, size_t v_depth_493_, lean_object* v_keys_494_, lean_object* v_vals_495_, lean_object* v_heq_496_, lean_object* v_i_497_, lean_object* v_entries_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5___redArg(v_depth_493_, v_keys_494_, v_vals_495_, v_i_497_, v_entries_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_500_, lean_object* v_depth_501_, lean_object* v_keys_502_, lean_object* v_vals_503_, lean_object* v_heq_504_, lean_object* v_i_505_, lean_object* v_entries_506_){
_start:
{
size_t v_depth_boxed_507_; lean_object* v_res_508_; 
v_depth_boxed_507_ = lean_unbox_usize(v_depth_501_);
lean_dec(v_depth_501_);
v_res_508_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5(v_00_u03b2_500_, v_depth_boxed_507_, v_keys_502_, v_vals_503_, v_heq_504_, v_i_505_, v_entries_506_);
lean_dec_ref(v_vals_503_);
lean_dec_ref(v_keys_502_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_509_, lean_object* v_x_510_, lean_object* v_x_511_, lean_object* v_x_512_, lean_object* v_x_513_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4_spec__5___redArg(v_x_510_, v_x_511_, v_x_512_, v_x_513_);
return v___x_514_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Var(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Var(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Var(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Var(builtin);
}
#ifdef __cplusplus
}
#endif
