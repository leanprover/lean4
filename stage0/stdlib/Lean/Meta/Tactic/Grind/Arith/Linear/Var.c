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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
default: 
{
lean_object* v___x_90_; 
v___x_90_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_90_, 0, v_x_42_);
lean_ctor_set(v___x_90_, 1, v_x_43_);
v___y_58_ = v___x_90_;
goto v___jp_57_;
}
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
size_t v_x_6767__boxed_148_; size_t v_x_6768__boxed_149_; lean_object* v_res_150_; 
v_x_6767__boxed_148_ = lean_unbox_usize(v_x_144_);
lean_dec(v_x_144_);
v_x_6768__boxed_149_ = lean_unbox_usize(v_x_145_);
lean_dec(v_x_145_);
v_res_150_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg(v_x_143_, v_x_6767__boxed_148_, v_x_6768__boxed_149_, v_x_146_, v_x_147_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_268_, lean_object* v_vals_269_, lean_object* v_i_270_, lean_object* v_k_271_){
_start:
{
lean_object* v___x_272_; uint8_t v___x_273_; 
v___x_272_ = lean_array_get_size(v_keys_268_);
v___x_273_ = lean_nat_dec_lt(v_i_270_, v___x_272_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; 
lean_dec(v_i_270_);
v___x_274_ = lean_box(0);
return v___x_274_;
}
else
{
lean_object* v_k_x27_275_; size_t v___x_276_; size_t v___x_277_; uint8_t v___x_278_; 
v_k_x27_275_ = lean_array_fget_borrowed(v_keys_268_, v_i_270_);
v___x_276_ = lean_ptr_addr(v_k_271_);
v___x_277_ = lean_ptr_addr(v_k_x27_275_);
v___x_278_ = lean_usize_dec_eq(v___x_276_, v___x_277_);
if (v___x_278_ == 0)
{
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = lean_unsigned_to_nat(1u);
v___x_280_ = lean_nat_add(v_i_270_, v___x_279_);
lean_dec(v_i_270_);
v_i_270_ = v___x_280_;
goto _start;
}
else
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = lean_array_fget_borrowed(v_vals_269_, v_i_270_);
lean_dec(v_i_270_);
lean_inc(v___x_282_);
v___x_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_283_, 0, v___x_282_);
return v___x_283_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_284_, lean_object* v_vals_285_, lean_object* v_i_286_, lean_object* v_k_287_){
_start:
{
lean_object* v_res_288_; 
v_res_288_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg(v_keys_284_, v_vals_285_, v_i_286_, v_k_287_);
lean_dec_ref(v_k_287_);
lean_dec_ref(v_vals_285_);
lean_dec_ref(v_keys_284_);
return v_res_288_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg(lean_object* v_x_289_, size_t v_x_290_, lean_object* v_x_291_){
_start:
{
if (lean_ptr_tag(v_x_289_) == 0)
{
lean_object* v_es_292_; lean_object* v___x_293_; size_t v___x_294_; size_t v___x_295_; lean_object* v_j_296_; lean_object* v___x_297_; 
v_es_292_ = lean_ctor_get(v_x_289_, 0);
v___x_293_ = lean_box(2);
v___x_294_ = ((size_t)31ULL);
v___x_295_ = lean_usize_land(v_x_290_, v___x_294_);
v_j_296_ = lean_usize_to_nat(v___x_295_);
v___x_297_ = lean_array_get_borrowed(v___x_293_, v_es_292_, v_j_296_);
lean_dec(v_j_296_);
switch(lean_obj_tag(v___x_297_))
{
case 0:
{
lean_object* v_key_298_; lean_object* v_val_299_; size_t v___x_300_; size_t v___x_301_; uint8_t v___x_302_; 
v_key_298_ = lean_ctor_get(v___x_297_, 0);
v_val_299_ = lean_ctor_get(v___x_297_, 1);
v___x_300_ = lean_ptr_addr(v_x_291_);
v___x_301_ = lean_ptr_addr(v_key_298_);
v___x_302_ = lean_usize_dec_eq(v___x_300_, v___x_301_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; 
v___x_303_ = lean_box(0);
return v___x_303_;
}
else
{
lean_object* v___x_304_; 
lean_inc(v_val_299_);
v___x_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_304_, 0, v_val_299_);
return v___x_304_;
}
}
case 1:
{
lean_object* v_node_305_; size_t v___x_306_; size_t v___x_307_; 
v_node_305_ = lean_ctor_get(v___x_297_, 0);
v___x_306_ = ((size_t)5ULL);
v___x_307_ = lean_usize_shift_right(v_x_290_, v___x_306_);
v_x_289_ = v_node_305_;
v_x_290_ = v___x_307_;
goto _start;
}
default: 
{
lean_object* v___x_309_; 
v___x_309_ = lean_box(0);
return v___x_309_;
}
}
}
else
{
lean_object* v_ks_310_; lean_object* v_vs_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v_ks_310_ = lean_ctor_get(v_x_289_, 0);
v_vs_311_ = lean_ctor_get(v_x_289_, 1);
v___x_312_ = lean_unsigned_to_nat(0u);
v___x_313_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg(v_ks_310_, v_vs_311_, v___x_312_, v_x_291_);
return v___x_313_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg___boxed(lean_object* v_x_314_, lean_object* v_x_315_, lean_object* v_x_316_){
_start:
{
size_t v_x_7071__boxed_317_; lean_object* v_res_318_; 
v_x_7071__boxed_317_ = lean_unbox_usize(v_x_315_);
lean_dec(v_x_315_);
v_res_318_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg(v_x_314_, v_x_7071__boxed_317_, v_x_316_);
lean_dec_ref(v_x_316_);
lean_dec_ref(v_x_314_);
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg(lean_object* v_x_319_, lean_object* v_x_320_){
_start:
{
size_t v___x_321_; size_t v___x_322_; size_t v___x_323_; uint64_t v___x_324_; size_t v___x_325_; lean_object* v___x_326_; 
v___x_321_ = lean_ptr_addr(v_x_320_);
v___x_322_ = ((size_t)3ULL);
v___x_323_ = lean_usize_shift_right(v___x_321_, v___x_322_);
v___x_324_ = lean_usize_to_uint64(v___x_323_);
v___x_325_ = lean_uint64_to_usize(v___x_324_);
v___x_326_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg(v_x_319_, v___x_325_, v_x_320_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg___boxed(lean_object* v_x_327_, lean_object* v_x_328_){
_start:
{
lean_object* v_res_329_; 
v_res_329_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg(v_x_327_, v_x_328_);
lean_dec_ref(v_x_328_);
lean_dec_ref(v_x_327_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar(lean_object* v_e_330_, uint8_t v_mark_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
if (lean_ptr_tag(v___x_344_) == 0)
{
lean_object* v_a_345_; lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_402_; 
v_a_345_ = lean_ctor_get(v___x_344_, 0);
v_isSharedCheck_402_ = !lean_is_exclusive(v___x_344_);
if (v_isSharedCheck_402_ == 0)
{
v___x_347_ = v___x_344_;
v_isShared_348_ = v_isSharedCheck_402_;
goto v_resetjp_346_;
}
else
{
lean_inc(v_a_345_);
lean_dec(v___x_344_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_402_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
lean_object* v_vars_349_; lean_object* v_varMap_350_; lean_object* v___x_351_; 
v_vars_349_ = lean_ctor_get(v_a_345_, 30);
lean_inc_ref(v_vars_349_);
v_varMap_350_ = lean_ctor_get(v_a_345_, 31);
lean_inc_ref(v_varMap_350_);
lean_dec(v_a_345_);
v___x_351_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg(v_varMap_350_, v_e_330_);
lean_dec_ref(v_varMap_350_);
if (lean_obj_tag(v___x_351_) == 1)
{
lean_object* v_val_352_; lean_object* v___x_354_; 
lean_dec_ref(v_vars_349_);
lean_dec_ref(v_e_330_);
v_val_352_ = lean_ctor_get(v___x_351_, 0);
lean_inc(v_val_352_);
lean_dec_ref_known(v___x_351_, 1);
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 0, v_val_352_);
v___x_354_ = v___x_347_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_val_352_);
v___x_354_ = v_reuseFailAlloc_355_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
return v___x_354_;
}
}
else
{
lean_object* v_size_356_; lean_object* v___f_357_; lean_object* v___x_358_; lean_object* v___x_359_; 
lean_dec(v___x_351_);
lean_del_object(v___x_347_);
v_size_356_ = lean_ctor_get(v_vars_349_, 2);
lean_inc_n(v_size_356_, 2);
lean_dec_ref(v_vars_349_);
lean_inc_ref(v_e_330_);
lean_inc(v_a_332_);
v___f_357_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_mkVar___lam__0___boxed), 4, 3);
lean_closure_set(v___f_357_, 0, v_a_332_);
lean_closure_set(v___f_357_, 1, v_e_330_);
lean_closure_set(v___f_357_, 2, v_size_356_);
v___x_358_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_359_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_358_, v___f_357_, v_a_333_);
if (lean_ptr_tag(v___x_359_) == 0)
{
lean_object* v___x_360_; 
lean_dec_ref_known(v___x_359_, 1);
lean_inc_ref(v_e_330_);
v___x_360_ = l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(v_e_330_, v_a_332_, v_a_333_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
if (lean_ptr_tag(v___x_360_) == 0)
{
lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_384_; 
v_isSharedCheck_384_ = !lean_is_exclusive(v___x_360_);
if (v_isSharedCheck_384_ == 0)
{
lean_object* v_unused_385_; 
v_unused_385_ = lean_ctor_get(v___x_360_, 0);
lean_dec(v_unused_385_);
v___x_362_ = v___x_360_;
v_isShared_363_ = v_isSharedCheck_384_;
goto v_resetjp_361_;
}
else
{
lean_dec(v___x_360_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_384_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
if (v_mark_331_ == 0)
{
lean_object* v___x_365_; 
lean_dec_ref(v_e_330_);
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 0, v_size_356_);
v___x_365_ = v___x_362_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v_size_356_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
return v___x_365_;
}
}
else
{
lean_object* v___x_367_; 
lean_del_object(v___x_362_);
v___x_367_ = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_358_, v_e_330_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
if (lean_ptr_tag(v___x_367_) == 0)
{
lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_374_; 
v_isSharedCheck_374_ = !lean_is_exclusive(v___x_367_);
if (v_isSharedCheck_374_ == 0)
{
lean_object* v_unused_375_; 
v_unused_375_ = lean_ctor_get(v___x_367_, 0);
lean_dec(v_unused_375_);
v___x_369_ = v___x_367_;
v_isShared_370_ = v_isSharedCheck_374_;
goto v_resetjp_368_;
}
else
{
lean_dec(v___x_367_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_374_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v___x_372_; 
if (v_isShared_370_ == 0)
{
lean_ctor_set(v___x_369_, 0, v_size_356_);
v___x_372_ = v___x_369_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v_size_356_);
v___x_372_ = v_reuseFailAlloc_373_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
return v___x_372_;
}
}
}
else
{
lean_object* v_a_376_; lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_383_; 
lean_dec(v_size_356_);
v_a_376_ = lean_ctor_get(v___x_367_, 0);
v_isSharedCheck_383_ = !lean_is_exclusive(v___x_367_);
if (v_isSharedCheck_383_ == 0)
{
v___x_378_ = v___x_367_;
v_isShared_379_ = v_isSharedCheck_383_;
goto v_resetjp_377_;
}
else
{
lean_inc(v_a_376_);
lean_dec(v___x_367_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_383_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
lean_object* v___x_381_; 
if (v_isShared_379_ == 0)
{
v___x_381_ = v___x_378_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v_a_376_);
v___x_381_ = v_reuseFailAlloc_382_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
return v___x_381_;
}
}
}
}
}
}
else
{
lean_object* v_a_386_; lean_object* v___x_388_; uint8_t v_isShared_389_; uint8_t v_isSharedCheck_393_; 
lean_dec(v_size_356_);
lean_dec_ref(v_e_330_);
v_a_386_ = lean_ctor_get(v___x_360_, 0);
v_isSharedCheck_393_ = !lean_is_exclusive(v___x_360_);
if (v_isSharedCheck_393_ == 0)
{
v___x_388_ = v___x_360_;
v_isShared_389_ = v_isSharedCheck_393_;
goto v_resetjp_387_;
}
else
{
lean_inc(v_a_386_);
lean_dec(v___x_360_);
v___x_388_ = lean_box(0);
v_isShared_389_ = v_isSharedCheck_393_;
goto v_resetjp_387_;
}
v_resetjp_387_:
{
lean_object* v___x_391_; 
if (v_isShared_389_ == 0)
{
v___x_391_ = v___x_388_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v_a_386_);
v___x_391_ = v_reuseFailAlloc_392_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
return v___x_391_;
}
}
}
}
else
{
lean_object* v_a_394_; lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_401_; 
lean_dec(v_size_356_);
lean_dec_ref(v_e_330_);
v_a_394_ = lean_ctor_get(v___x_359_, 0);
v_isSharedCheck_401_ = !lean_is_exclusive(v___x_359_);
if (v_isSharedCheck_401_ == 0)
{
v___x_396_ = v___x_359_;
v_isShared_397_ = v_isSharedCheck_401_;
goto v_resetjp_395_;
}
else
{
lean_inc(v_a_394_);
lean_dec(v___x_359_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_401_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
lean_object* v___x_399_; 
if (v_isShared_397_ == 0)
{
v___x_399_ = v___x_396_;
goto v_reusejp_398_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v_a_394_);
v___x_399_ = v_reuseFailAlloc_400_;
goto v_reusejp_398_;
}
v_reusejp_398_:
{
return v___x_399_;
}
}
}
}
}
}
else
{
lean_object* v_a_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_410_; 
lean_dec_ref(v_e_330_);
v_a_403_ = lean_ctor_get(v___x_344_, 0);
v_isSharedCheck_410_ = !lean_is_exclusive(v___x_344_);
if (v_isSharedCheck_410_ == 0)
{
v___x_405_ = v___x_344_;
v_isShared_406_ = v_isSharedCheck_410_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_a_403_);
lean_dec(v___x_344_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_410_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v___x_408_; 
if (v_isShared_406_ == 0)
{
v___x_408_ = v___x_405_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v_a_403_);
v___x_408_ = v_reuseFailAlloc_409_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
return v___x_408_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkVar___boxed(lean_object* v_e_411_, lean_object* v_mark_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_){
_start:
{
uint8_t v_mark_boxed_425_; lean_object* v_res_426_; 
v_mark_boxed_425_ = lean_unbox(v_mark_412_);
v_res_426_ = l_Lean_Meta_Grind_Arith_Linear_mkVar(v_e_411_, v_mark_boxed_425_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
lean_dec(v_a_423_);
lean_dec_ref(v_a_422_);
lean_dec(v_a_421_);
lean_dec_ref(v_a_420_);
lean_dec(v_a_419_);
lean_dec_ref(v_a_418_);
lean_dec(v_a_417_);
lean_dec_ref(v_a_416_);
lean_dec(v_a_415_);
lean_dec(v_a_414_);
lean_dec(v_a_413_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0(lean_object* v_00_u03b2_427_, lean_object* v_x_428_, lean_object* v_x_429_){
_start:
{
lean_object* v___x_430_; 
v___x_430_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___redArg(v_x_428_, v_x_429_);
return v___x_430_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0___boxed(lean_object* v_00_u03b2_431_, lean_object* v_x_432_, lean_object* v_x_433_){
_start:
{
lean_object* v_res_434_; 
v_res_434_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0(v_00_u03b2_431_, v_x_432_, v_x_433_);
lean_dec_ref(v_x_433_);
lean_dec_ref(v_x_432_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1(lean_object* v_00_u03b2_435_, lean_object* v_x_436_, lean_object* v_x_437_, lean_object* v_x_438_){
_start:
{
lean_object* v___x_439_; 
v___x_439_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1___redArg(v_x_436_, v_x_437_, v_x_438_);
return v___x_439_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0(lean_object* v_00_u03b2_440_, lean_object* v_x_441_, size_t v_x_442_, lean_object* v_x_443_){
_start:
{
lean_object* v___x_444_; 
v___x_444_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___redArg(v_x_441_, v_x_442_, v_x_443_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_445_, lean_object* v_x_446_, lean_object* v_x_447_, lean_object* v_x_448_){
_start:
{
size_t v_x_7289__boxed_449_; lean_object* v_res_450_; 
v_x_7289__boxed_449_ = lean_unbox_usize(v_x_447_);
lean_dec(v_x_447_);
v_res_450_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0(v_00_u03b2_445_, v_x_446_, v_x_7289__boxed_449_, v_x_448_);
lean_dec_ref(v_x_448_);
lean_dec_ref(v_x_446_);
return v_res_450_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2(lean_object* v_00_u03b2_451_, lean_object* v_x_452_, size_t v_x_453_, size_t v_x_454_, lean_object* v_x_455_, lean_object* v_x_456_){
_start:
{
lean_object* v___x_457_; 
v___x_457_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___redArg(v_x_452_, v_x_453_, v_x_454_, v_x_455_, v_x_456_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2___boxed(lean_object* v_00_u03b2_458_, lean_object* v_x_459_, lean_object* v_x_460_, lean_object* v_x_461_, lean_object* v_x_462_, lean_object* v_x_463_){
_start:
{
size_t v_x_7300__boxed_464_; size_t v_x_7301__boxed_465_; lean_object* v_res_466_; 
v_x_7300__boxed_464_ = lean_unbox_usize(v_x_460_);
lean_dec(v_x_460_);
v_x_7301__boxed_465_ = lean_unbox_usize(v_x_461_);
lean_dec(v_x_461_);
v_res_466_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2(v_00_u03b2_458_, v_x_459_, v_x_7300__boxed_464_, v_x_7301__boxed_465_, v_x_462_, v_x_463_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_467_, lean_object* v_keys_468_, lean_object* v_vals_469_, lean_object* v_heq_470_, lean_object* v_i_471_, lean_object* v_k_472_){
_start:
{
lean_object* v___x_473_; 
v___x_473_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___redArg(v_keys_468_, v_vals_469_, v_i_471_, v_k_472_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_474_, lean_object* v_keys_475_, lean_object* v_vals_476_, lean_object* v_heq_477_, lean_object* v_i_478_, lean_object* v_k_479_){
_start:
{
lean_object* v_res_480_; 
v_res_480_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__0_spec__0_spec__1(v_00_u03b2_474_, v_keys_475_, v_vals_476_, v_heq_477_, v_i_478_, v_k_479_);
lean_dec_ref(v_k_479_);
lean_dec_ref(v_vals_476_);
lean_dec_ref(v_keys_475_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_481_, lean_object* v_n_482_, lean_object* v_k_483_, lean_object* v_v_484_){
_start:
{
lean_object* v___x_485_; 
v___x_485_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4___redArg(v_n_482_, v_k_483_, v_v_484_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_486_, size_t v_depth_487_, lean_object* v_keys_488_, lean_object* v_vals_489_, lean_object* v_heq_490_, lean_object* v_i_491_, lean_object* v_entries_492_){
_start:
{
lean_object* v___x_493_; 
v___x_493_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5___redArg(v_depth_487_, v_keys_488_, v_vals_489_, v_i_491_, v_entries_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_494_, lean_object* v_depth_495_, lean_object* v_keys_496_, lean_object* v_vals_497_, lean_object* v_heq_498_, lean_object* v_i_499_, lean_object* v_entries_500_){
_start:
{
size_t v_depth_boxed_501_; lean_object* v_res_502_; 
v_depth_boxed_501_ = lean_unbox_usize(v_depth_495_);
lean_dec(v_depth_495_);
v_res_502_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__5(v_00_u03b2_494_, v_depth_boxed_501_, v_keys_496_, v_vals_497_, v_heq_498_, v_i_499_, v_entries_500_);
lean_dec_ref(v_vals_497_);
lean_dec_ref(v_keys_496_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_503_, lean_object* v_x_504_, lean_object* v_x_505_, lean_object* v_x_506_, lean_object* v_x_507_){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_mkVar_spec__1_spec__2_spec__4_spec__5___redArg(v_x_504_, v_x_505_, v_x_506_, v_x_507_);
return v___x_508_;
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
