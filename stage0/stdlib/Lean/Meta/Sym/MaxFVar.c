// Lean compiler output
// Module: Lean.Meta.Sym.MaxFVar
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_index(lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
lean_object* l_Lean_LocalContext_lastDecl(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed(lean_object*);
lean_object* l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_getMaxFVar_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Meta.Sym.MaxFVar"};
static const lean_object* l_Lean_Meta_Sym_getMaxFVar_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_getMaxFVar_x3f___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_getMaxFVar_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Meta.Sym.getMaxFVar\?"};
static const lean_object* l_Lean_Meta_Sym_getMaxFVar_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_getMaxFVar_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_getMaxFVar_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Meta_Sym_getMaxFVar_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_getMaxFVar_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMaxFVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMaxFVar_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(lean_object* v_fvarId1_x3f_1_, lean_object* v_fvarId2_x3f_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_){
_start:
{
if (lean_obj_tag(v_fvarId1_x3f_1_) == 1)
{
if (lean_obj_tag(v_fvarId2_x3f_2_) == 1)
{
lean_object* v_val_7_; lean_object* v_val_8_; uint8_t v___x_9_; 
v_val_7_ = lean_ctor_get(v_fvarId1_x3f_1_, 0);
v_val_8_ = lean_ctor_get(v_fvarId2_x3f_2_, 0);
v___x_9_ = l_Lean_instBEqFVarId_beq(v_val_7_, v_val_8_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; 
lean_inc(v_val_7_);
v___x_10_ = l_Lean_FVarId_getDecl___redArg(v_val_7_, v_a_3_, v_a_4_, v_a_5_);
if (lean_ptr_tag(v___x_10_) == 0)
{
lean_object* v_a_11_; lean_object* v___x_12_; 
v_a_11_ = lean_ctor_get(v___x_10_, 0);
lean_inc(v_a_11_);
lean_dec_ref_known(v___x_10_, 1);
lean_inc(v_val_8_);
v___x_12_ = l_Lean_FVarId_getDecl___redArg(v_val_8_, v_a_3_, v_a_4_, v_a_5_);
if (lean_ptr_tag(v___x_12_) == 0)
{
lean_object* v_a_13_; lean_object* v___x_15_; uint8_t v_isShared_16_; uint8_t v_isSharedCheck_26_; 
v_a_13_ = lean_ctor_get(v___x_12_, 0);
v_isSharedCheck_26_ = !lean_is_exclusive(v___x_12_);
if (v_isSharedCheck_26_ == 0)
{
v___x_15_ = v___x_12_;
v_isShared_16_ = v_isSharedCheck_26_;
goto v_resetjp_14_;
}
else
{
lean_inc(v_a_13_);
lean_dec(v___x_12_);
v___x_15_ = lean_box(0);
v_isShared_16_ = v_isSharedCheck_26_;
goto v_resetjp_14_;
}
v_resetjp_14_:
{
lean_object* v___x_17_; lean_object* v___x_18_; uint8_t v___x_19_; 
v___x_17_ = l_Lean_LocalDecl_index(v_a_13_);
lean_dec(v_a_13_);
v___x_18_ = l_Lean_LocalDecl_index(v_a_11_);
lean_dec(v_a_11_);
v___x_19_ = lean_nat_dec_lt(v___x_17_, v___x_18_);
lean_dec(v___x_18_);
lean_dec(v___x_17_);
if (v___x_19_ == 0)
{
lean_object* v___x_21_; 
lean_dec_ref_known(v_fvarId1_x3f_1_, 1);
if (v_isShared_16_ == 0)
{
lean_ctor_set(v___x_15_, 0, v_fvarId2_x3f_2_);
v___x_21_ = v___x_15_;
goto v_reusejp_20_;
}
else
{
lean_object* v_reuseFailAlloc_22_; 
v_reuseFailAlloc_22_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_22_, 0, v_fvarId2_x3f_2_);
v___x_21_ = v_reuseFailAlloc_22_;
goto v_reusejp_20_;
}
v_reusejp_20_:
{
return v___x_21_;
}
}
else
{
lean_object* v___x_24_; 
lean_dec_ref_known(v_fvarId2_x3f_2_, 1);
if (v_isShared_16_ == 0)
{
lean_ctor_set(v___x_15_, 0, v_fvarId1_x3f_1_);
v___x_24_ = v___x_15_;
goto v_reusejp_23_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v_fvarId1_x3f_1_);
v___x_24_ = v_reuseFailAlloc_25_;
goto v_reusejp_23_;
}
v_reusejp_23_:
{
return v___x_24_;
}
}
}
}
else
{
lean_object* v_a_27_; lean_object* v___x_29_; uint8_t v_isShared_30_; uint8_t v_isSharedCheck_34_; 
lean_dec(v_a_11_);
lean_dec_ref_known(v_fvarId2_x3f_2_, 1);
lean_dec_ref_known(v_fvarId1_x3f_1_, 1);
v_a_27_ = lean_ctor_get(v___x_12_, 0);
v_isSharedCheck_34_ = !lean_is_exclusive(v___x_12_);
if (v_isSharedCheck_34_ == 0)
{
v___x_29_ = v___x_12_;
v_isShared_30_ = v_isSharedCheck_34_;
goto v_resetjp_28_;
}
else
{
lean_inc(v_a_27_);
lean_dec(v___x_12_);
v___x_29_ = lean_box(0);
v_isShared_30_ = v_isSharedCheck_34_;
goto v_resetjp_28_;
}
v_resetjp_28_:
{
lean_object* v___x_32_; 
if (v_isShared_30_ == 0)
{
v___x_32_ = v___x_29_;
goto v_reusejp_31_;
}
else
{
lean_object* v_reuseFailAlloc_33_; 
v_reuseFailAlloc_33_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_33_, 0, v_a_27_);
v___x_32_ = v_reuseFailAlloc_33_;
goto v_reusejp_31_;
}
v_reusejp_31_:
{
return v___x_32_;
}
}
}
}
else
{
lean_object* v_a_35_; lean_object* v___x_37_; uint8_t v_isShared_38_; uint8_t v_isSharedCheck_42_; 
lean_dec_ref_known(v_fvarId2_x3f_2_, 1);
lean_dec_ref_known(v_fvarId1_x3f_1_, 1);
v_a_35_ = lean_ctor_get(v___x_10_, 0);
v_isSharedCheck_42_ = !lean_is_exclusive(v___x_10_);
if (v_isSharedCheck_42_ == 0)
{
v___x_37_ = v___x_10_;
v_isShared_38_ = v_isSharedCheck_42_;
goto v_resetjp_36_;
}
else
{
lean_inc(v_a_35_);
lean_dec(v___x_10_);
v___x_37_ = lean_box(0);
v_isShared_38_ = v_isSharedCheck_42_;
goto v_resetjp_36_;
}
v_resetjp_36_:
{
lean_object* v___x_40_; 
if (v_isShared_38_ == 0)
{
v___x_40_ = v___x_37_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v_a_35_);
v___x_40_ = v_reuseFailAlloc_41_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
return v___x_40_;
}
}
}
}
else
{
lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_49_; 
v_isSharedCheck_49_ = !lean_is_exclusive(v_fvarId2_x3f_2_);
if (v_isSharedCheck_49_ == 0)
{
lean_object* v_unused_50_; 
v_unused_50_ = lean_ctor_get(v_fvarId2_x3f_2_, 0);
lean_dec(v_unused_50_);
v___x_44_ = v_fvarId2_x3f_2_;
v_isShared_45_ = v_isSharedCheck_49_;
goto v_resetjp_43_;
}
else
{
lean_dec(v_fvarId2_x3f_2_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_49_;
goto v_resetjp_43_;
}
v_resetjp_43_:
{
lean_object* v___x_47_; 
if (v_isShared_45_ == 0)
{
lean_ctor_set_tag(v___x_44_, 0);
lean_ctor_set(v___x_44_, 0, v_fvarId1_x3f_1_);
v___x_47_ = v___x_44_;
goto v_reusejp_46_;
}
else
{
lean_object* v_reuseFailAlloc_48_; 
v_reuseFailAlloc_48_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_48_, 0, v_fvarId1_x3f_1_);
v___x_47_ = v_reuseFailAlloc_48_;
goto v_reusejp_46_;
}
v_reusejp_46_:
{
return v___x_47_;
}
}
}
}
else
{
lean_object* v___x_51_; 
lean_dec(v_fvarId2_x3f_2_);
v___x_51_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_51_, 0, v_fvarId1_x3f_1_);
return v___x_51_;
}
}
else
{
lean_object* v___x_52_; 
lean_dec(v_fvarId1_x3f_1_);
v___x_52_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_52_, 0, v_fvarId2_x3f_2_);
return v___x_52_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg___boxed(lean_object* v_fvarId1_x3f_53_, lean_object* v_fvarId2_x3f_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_fvarId1_x3f_53_, v_fvarId2_x3f_54_, v_a_55_, v_a_56_, v_a_57_);
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec_ref(v_a_55_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max(lean_object* v_fvarId1_x3f_60_, lean_object* v_fvarId2_x3f_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_fvarId1_x3f_60_, v_fvarId2_x3f_61_, v_a_62_, v_a_64_, v_a_65_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___boxed(lean_object* v_fvarId1_x3f_68_, lean_object* v_fvarId2_x3f_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
lean_object* v_res_75_; 
v_res_75_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max(v_fvarId1_x3f_68_, v_fvarId2_x3f_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_);
lean_dec(v_a_73_);
lean_dec_ref(v_a_72_);
lean_dec(v_a_71_);
lean_dec_ref(v_a_70_);
return v_res_75_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check(lean_object* v_e_78_, lean_object* v_k_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v___f_87_; lean_object* v___f_88_; uint8_t v___x_134_; 
v___f_87_ = ((lean_object*)(l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__0));
v___f_88_ = ((lean_object*)(l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__1));
v___x_134_ = l_Lean_Expr_hasFVar(v_e_78_);
if (v___x_134_ == 0)
{
uint8_t v___x_135_; 
v___x_135_ = l_Lean_Expr_hasMVar(v_e_78_);
if (v___x_135_ == 0)
{
lean_object* v___x_136_; lean_object* v___x_137_; 
lean_dec_ref(v_k_79_);
lean_dec_ref(v_e_78_);
v___x_136_ = lean_box(0);
v___x_137_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_137_, 0, v___x_136_);
return v___x_137_;
}
else
{
goto v___jp_89_;
}
}
else
{
goto v___jp_89_;
}
v___jp_89_:
{
lean_object* v___x_90_; lean_object* v_maxFVar_91_; lean_object* v___x_92_; 
v___x_90_ = lean_st_ref_get(v_a_81_);
v_maxFVar_91_ = lean_ctor_get(v___x_90_, 1);
lean_inc_ref(v_maxFVar_91_);
lean_dec(v___x_90_);
lean_inc_ref(v_e_78_);
v___x_92_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_87_, v___f_88_, v_maxFVar_91_, v_e_78_);
lean_dec_ref(v_maxFVar_91_);
if (lean_obj_tag(v___x_92_) == 1)
{
lean_object* v_val_93_; lean_object* v___x_95_; uint8_t v_isShared_96_; uint8_t v_isSharedCheck_100_; 
lean_dec_ref(v_k_79_);
lean_dec_ref(v_e_78_);
v_val_93_ = lean_ctor_get(v___x_92_, 0);
v_isSharedCheck_100_ = !lean_is_exclusive(v___x_92_);
if (v_isSharedCheck_100_ == 0)
{
v___x_95_ = v___x_92_;
v_isShared_96_ = v_isSharedCheck_100_;
goto v_resetjp_94_;
}
else
{
lean_inc(v_val_93_);
lean_dec(v___x_92_);
v___x_95_ = lean_box(0);
v_isShared_96_ = v_isSharedCheck_100_;
goto v_resetjp_94_;
}
v_resetjp_94_:
{
lean_object* v___x_98_; 
if (v_isShared_96_ == 0)
{
lean_ctor_set_tag(v___x_95_, 0);
v___x_98_ = v___x_95_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_99_; 
v_reuseFailAlloc_99_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_99_, 0, v_val_93_);
v___x_98_ = v_reuseFailAlloc_99_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
return v___x_98_;
}
}
}
else
{
lean_object* v___x_101_; 
lean_dec(v___x_92_);
lean_inc(v_a_85_);
lean_inc_ref(v_a_84_);
lean_inc(v_a_83_);
lean_inc_ref(v_a_82_);
lean_inc(v_a_81_);
lean_inc_ref(v_a_80_);
v___x_101_ = lean_apply_7(v_k_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_, lean_box(0));
if (lean_ptr_tag(v___x_101_) == 0)
{
lean_object* v_a_102_; lean_object* v___x_104_; uint8_t v_isShared_105_; uint8_t v_isSharedCheck_133_; 
v_a_102_ = lean_ctor_get(v___x_101_, 0);
v_isSharedCheck_133_ = !lean_is_exclusive(v___x_101_);
if (v_isSharedCheck_133_ == 0)
{
v___x_104_ = v___x_101_;
v_isShared_105_ = v_isSharedCheck_133_;
goto v_resetjp_103_;
}
else
{
lean_inc(v_a_102_);
lean_dec(v___x_101_);
v___x_104_ = lean_box(0);
v_isShared_105_ = v_isSharedCheck_133_;
goto v_resetjp_103_;
}
v_resetjp_103_:
{
lean_object* v___x_106_; lean_object* v_share_107_; lean_object* v_maxFVar_108_; lean_object* v_proofInstInfo_109_; lean_object* v_proofInstInfoFVar_110_; lean_object* v_letValue_111_; lean_object* v_inferType_112_; lean_object* v_getLevel_113_; lean_object* v_congrInfo_114_; lean_object* v_defEqI_115_; lean_object* v_extensions_116_; lean_object* v_issues_117_; lean_object* v_canon_118_; lean_object* v_instanceOverrides_119_; uint8_t v_debug_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_132_; 
v___x_106_ = lean_st_ref_take(v_a_81_);
v_share_107_ = lean_ctor_get(v___x_106_, 0);
v_maxFVar_108_ = lean_ctor_get(v___x_106_, 1);
v_proofInstInfo_109_ = lean_ctor_get(v___x_106_, 2);
v_proofInstInfoFVar_110_ = lean_ctor_get(v___x_106_, 3);
v_letValue_111_ = lean_ctor_get(v___x_106_, 4);
v_inferType_112_ = lean_ctor_get(v___x_106_, 5);
v_getLevel_113_ = lean_ctor_get(v___x_106_, 6);
v_congrInfo_114_ = lean_ctor_get(v___x_106_, 7);
v_defEqI_115_ = lean_ctor_get(v___x_106_, 8);
v_extensions_116_ = lean_ctor_get(v___x_106_, 9);
v_issues_117_ = lean_ctor_get(v___x_106_, 10);
v_canon_118_ = lean_ctor_get(v___x_106_, 11);
v_instanceOverrides_119_ = lean_ctor_get(v___x_106_, 12);
v_debug_120_ = lean_ctor_get_uint8(v___x_106_, sizeof(void*)*13);
v_isSharedCheck_132_ = !lean_is_exclusive(v___x_106_);
if (v_isSharedCheck_132_ == 0)
{
v___x_122_ = v___x_106_;
v_isShared_123_ = v_isSharedCheck_132_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_instanceOverrides_119_);
lean_inc(v_canon_118_);
lean_inc(v_issues_117_);
lean_inc(v_extensions_116_);
lean_inc(v_defEqI_115_);
lean_inc(v_congrInfo_114_);
lean_inc(v_getLevel_113_);
lean_inc(v_inferType_112_);
lean_inc(v_letValue_111_);
lean_inc(v_proofInstInfoFVar_110_);
lean_inc(v_proofInstInfo_109_);
lean_inc(v_maxFVar_108_);
lean_inc(v_share_107_);
lean_dec(v___x_106_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_132_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v___x_124_; lean_object* v___x_126_; 
lean_inc(v_a_102_);
v___x_124_ = l_Lean_PersistentHashMap_insert___redArg(v___f_87_, v___f_88_, v_maxFVar_108_, v_e_78_, v_a_102_);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v___x_124_);
v___x_126_ = v___x_122_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v_share_107_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_131_, 2, v_proofInstInfo_109_);
lean_ctor_set(v_reuseFailAlloc_131_, 3, v_proofInstInfoFVar_110_);
lean_ctor_set(v_reuseFailAlloc_131_, 4, v_letValue_111_);
lean_ctor_set(v_reuseFailAlloc_131_, 5, v_inferType_112_);
lean_ctor_set(v_reuseFailAlloc_131_, 6, v_getLevel_113_);
lean_ctor_set(v_reuseFailAlloc_131_, 7, v_congrInfo_114_);
lean_ctor_set(v_reuseFailAlloc_131_, 8, v_defEqI_115_);
lean_ctor_set(v_reuseFailAlloc_131_, 9, v_extensions_116_);
lean_ctor_set(v_reuseFailAlloc_131_, 10, v_issues_117_);
lean_ctor_set(v_reuseFailAlloc_131_, 11, v_canon_118_);
lean_ctor_set(v_reuseFailAlloc_131_, 12, v_instanceOverrides_119_);
lean_ctor_set_uint8(v_reuseFailAlloc_131_, sizeof(void*)*13, v_debug_120_);
v___x_126_ = v_reuseFailAlloc_131_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
lean_object* v___x_127_; lean_object* v___x_129_; 
v___x_127_ = lean_st_ref_put(v_a_81_, v___x_126_);
if (v_isShared_105_ == 0)
{
v___x_129_ = v___x_104_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v_a_102_);
v___x_129_ = v_reuseFailAlloc_130_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
return v___x_129_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_78_);
return v___x_101_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___boxed(lean_object* v_e_138_, lean_object* v_k_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check(v_e_138_, v_k_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_);
lean_dec(v_a_145_);
lean_dec_ref(v_a_144_);
lean_dec(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
return v_res_147_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0(void){
_start:
{
lean_object* v___x_148_; 
v___x_148_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2(lean_object* v_msg_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_){
_start:
{
lean_object* v___x_157_; lean_object* v___x_3424__overap_158_; lean_object* v___x_159_; 
v___x_157_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0, &l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0);
v___x_3424__overap_158_ = lean_panic_fn_borrowed(v___x_157_, v_msg_149_);
lean_inc(v___y_155_);
lean_inc_ref(v___y_154_);
lean_inc(v___y_153_);
lean_inc_ref(v___y_152_);
lean_inc(v___y_151_);
lean_inc_ref(v___y_150_);
v___x_159_ = lean_apply_7(v___x_3424__overap_158_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, lean_box(0));
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___boxed(lean_object* v_msg_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2(v_msg_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
lean_dec(v___y_166_);
lean_dec_ref(v___y_165_);
lean_dec(v___y_164_);
lean_dec_ref(v___y_163_);
lean_dec(v___y_162_);
lean_dec_ref(v___y_161_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_169_, lean_object* v_vals_170_, lean_object* v_k_171_, lean_object* v_miss_172_, size_t v_i_173_){
_start:
{
size_t v___x_174_; uint8_t v___x_175_; 
v___x_174_ = lean_array_size(v_keys_169_);
v___x_175_ = lean_usize_dec_lt(v_i_173_, v___x_174_);
if (v___x_175_ == 0)
{
lean_inc(v_miss_172_);
return v_miss_172_;
}
else
{
lean_object* v_key_176_; size_t v___x_177_; size_t v___x_178_; uint8_t v___x_179_; 
v_key_176_ = lean_array_uget_borrowed(v_keys_169_, v_i_173_);
v___x_177_ = lean_ptr_addr(v_k_171_);
v___x_178_ = lean_ptr_addr(v_key_176_);
v___x_179_ = lean_usize_dec_eq(v___x_177_, v___x_178_);
if (v___x_179_ == 0)
{
size_t v___x_180_; size_t v___x_181_; 
v___x_180_ = ((size_t)1ULL);
v___x_181_ = lean_usize_add(v_i_173_, v___x_180_);
v_i_173_ = v___x_181_;
goto _start;
}
else
{
lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_183_ = lean_array_uget_borrowed(v_vals_170_, v_i_173_);
lean_inc(v___x_183_);
v___x_184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_184_, 0, v___x_183_);
return v___x_184_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_185_, lean_object* v_vals_186_, lean_object* v_k_187_, lean_object* v_miss_188_, lean_object* v_i_189_){
_start:
{
size_t v_i_boxed_190_; lean_object* v_res_191_; 
v_i_boxed_190_ = lean_unbox_usize(v_i_189_);
lean_dec(v_i_189_);
v_res_191_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(v_keys_185_, v_vals_186_, v_k_187_, v_miss_188_, v_i_boxed_190_);
lean_dec(v_miss_188_);
lean_dec_ref(v_k_187_);
lean_dec_ref(v_vals_186_);
lean_dec_ref(v_keys_185_);
return v_res_191_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(lean_object* v_x_192_, size_t v_x_193_, lean_object* v_x_194_){
_start:
{
if (lean_ptr_tag(v_x_192_) == 0)
{
lean_object* v_es_195_; lean_object* v___x_196_; size_t v___x_197_; size_t v___x_198_; lean_object* v_j_199_; lean_object* v___x_200_; 
v_es_195_ = lean_ctor_get(v_x_192_, 0);
v___x_196_ = lean_box(2);
v___x_197_ = ((size_t)31ULL);
v___x_198_ = lean_usize_land(v_x_193_, v___x_197_);
v_j_199_ = lean_usize_to_nat(v___x_198_);
v___x_200_ = lean_array_get_borrowed(v___x_196_, v_es_195_, v_j_199_);
lean_dec(v_j_199_);
switch(lean_obj_tag(v___x_200_))
{
case 0:
{
lean_object* v_key_201_; lean_object* v_val_202_; size_t v___x_203_; size_t v___x_204_; uint8_t v___x_205_; 
v_key_201_ = lean_ctor_get(v___x_200_, 0);
v_val_202_ = lean_ctor_get(v___x_200_, 1);
v___x_203_ = lean_ptr_addr(v_x_194_);
v___x_204_ = lean_ptr_addr(v_key_201_);
v___x_205_ = lean_usize_dec_eq(v___x_203_, v___x_204_);
if (v___x_205_ == 0)
{
lean_object* v___x_206_; 
v___x_206_ = lean_box(0);
return v___x_206_;
}
else
{
lean_object* v___x_207_; 
lean_inc(v_val_202_);
v___x_207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_207_, 0, v_val_202_);
return v___x_207_;
}
}
case 1:
{
lean_object* v_node_208_; size_t v___x_209_; size_t v___x_210_; 
v_node_208_ = lean_ctor_get(v___x_200_, 0);
v___x_209_ = ((size_t)5ULL);
v___x_210_ = lean_usize_shift_right(v_x_193_, v___x_209_);
v_x_192_ = v_node_208_;
v_x_193_ = v___x_210_;
goto _start;
}
case 2:
{
lean_object* v___x_212_; 
v___x_212_ = lean_box(0);
return v___x_212_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_213_; lean_object* v_vs_214_; lean_object* v___x_215_; size_t v_i_216_; lean_object* v___x_217_; 
v_ks_213_ = lean_ctor_get(v_x_192_, 0);
v_vs_214_ = lean_ctor_get(v_x_192_, 1);
v___x_215_ = lean_box(0);
v_i_216_ = ((size_t)0ULL);
v___x_217_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(v_ks_213_, v_vs_214_, v_x_194_, v___x_215_, v_i_216_);
return v___x_217_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_218_, lean_object* v_x_219_, lean_object* v_x_220_){
_start:
{
size_t v_x_3936__boxed_221_; lean_object* v_res_222_; 
v_x_3936__boxed_221_ = lean_unbox_usize(v_x_219_);
lean_dec(v_x_219_);
v_res_222_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(v_x_218_, v_x_3936__boxed_221_, v_x_220_);
lean_dec_ref(v_x_220_);
lean_dec_ref(v_x_218_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(lean_object* v_x_223_, lean_object* v_x_224_){
_start:
{
size_t v___x_225_; size_t v___x_226_; size_t v___x_227_; uint64_t v___x_228_; size_t v___x_229_; lean_object* v___x_230_; 
v___x_225_ = lean_ptr_addr(v_x_224_);
v___x_226_ = ((size_t)3ULL);
v___x_227_ = lean_usize_shift_right(v___x_225_, v___x_226_);
v___x_228_ = lean_usize_to_uint64(v___x_227_);
v___x_229_ = lean_uint64_to_usize(v___x_228_);
v___x_230_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(v_x_223_, v___x_229_, v_x_224_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg___boxed(lean_object* v_x_231_, lean_object* v_x_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_x_231_, v_x_232_);
lean_dec_ref(v_x_232_);
lean_dec_ref(v_x_231_);
return v_res_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6___redArg(lean_object* v_x_234_, lean_object* v_x_235_, lean_object* v_x_236_, lean_object* v_x_237_){
_start:
{
lean_object* v_ks_238_; lean_object* v_vs_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_265_; 
v_ks_238_ = lean_ctor_get(v_x_234_, 0);
v_vs_239_ = lean_ctor_get(v_x_234_, 1);
v_isSharedCheck_265_ = !lean_is_exclusive(v_x_234_);
if (v_isSharedCheck_265_ == 0)
{
v___x_241_ = v_x_234_;
v_isShared_242_ = v_isSharedCheck_265_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_vs_239_);
lean_inc(v_ks_238_);
lean_dec(v_x_234_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_265_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_243_; uint8_t v___x_244_; 
v___x_243_ = lean_array_get_size(v_ks_238_);
v___x_244_ = lean_nat_dec_lt(v_x_235_, v___x_243_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_248_; 
lean_dec(v_x_235_);
v___x_245_ = lean_array_push(v_ks_238_, v_x_236_);
v___x_246_ = lean_array_push(v_vs_239_, v_x_237_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 1, v___x_246_);
lean_ctor_set(v___x_241_, 0, v___x_245_);
v___x_248_ = v___x_241_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v___x_245_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v___x_246_);
v___x_248_ = v_reuseFailAlloc_249_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
return v___x_248_;
}
}
else
{
lean_object* v_k_x27_250_; size_t v___x_251_; size_t v___x_252_; uint8_t v___x_253_; 
v_k_x27_250_ = lean_array_fget_borrowed(v_ks_238_, v_x_235_);
v___x_251_ = lean_ptr_addr(v_x_236_);
v___x_252_ = lean_ptr_addr(v_k_x27_250_);
v___x_253_ = lean_usize_dec_eq(v___x_251_, v___x_252_);
if (v___x_253_ == 0)
{
lean_object* v___x_255_; 
if (v_isShared_242_ == 0)
{
v___x_255_ = v___x_241_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_ks_238_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_vs_239_);
v___x_255_ = v_reuseFailAlloc_259_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_256_ = lean_unsigned_to_nat(1u);
v___x_257_ = lean_nat_add(v_x_235_, v___x_256_);
lean_dec(v_x_235_);
v_x_234_ = v___x_255_;
v_x_235_ = v___x_257_;
goto _start;
}
}
else
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_260_ = lean_array_fset(v_ks_238_, v_x_235_, v_x_236_);
v___x_261_ = lean_array_fset(v_vs_239_, v_x_235_, v_x_237_);
lean_dec(v_x_235_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 1, v___x_261_);
lean_ctor_set(v___x_241_, 0, v___x_260_);
v___x_263_ = v___x_241_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v___x_261_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5___redArg(lean_object* v_n_266_, lean_object* v_k_267_, lean_object* v_v_268_){
_start:
{
lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_269_ = lean_unsigned_to_nat(0u);
v___x_270_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6___redArg(v_n_266_, v___x_269_, v_k_267_, v_v_268_);
return v___x_270_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_271_; 
v___x_271_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(lean_object* v_x_272_, size_t v_x_273_, size_t v_x_274_, lean_object* v_x_275_, lean_object* v_x_276_){
_start:
{
if (lean_ptr_tag(v_x_272_) == 0)
{
lean_object* v_es_277_; size_t v___x_278_; size_t v___x_279_; lean_object* v_j_280_; lean_object* v___x_281_; uint8_t v___x_282_; 
v_es_277_ = lean_ctor_get(v_x_272_, 0);
v___x_278_ = ((size_t)31ULL);
v___x_279_ = lean_usize_land(v_x_273_, v___x_278_);
v_j_280_ = lean_usize_to_nat(v___x_279_);
v___x_281_ = lean_array_get_size(v_es_277_);
v___x_282_ = lean_nat_dec_lt(v_j_280_, v___x_281_);
if (v___x_282_ == 0)
{
lean_dec(v_j_280_);
lean_dec(v_x_276_);
lean_dec_ref(v_x_275_);
return v_x_272_;
}
else
{
lean_object* v___x_284_; uint8_t v_isShared_285_; uint8_t v_isSharedCheck_324_; 
lean_inc_ref(v_es_277_);
v_isSharedCheck_324_ = !lean_is_exclusive(v_x_272_);
if (v_isSharedCheck_324_ == 0)
{
lean_object* v_unused_325_; 
v_unused_325_ = lean_ctor_get(v_x_272_, 0);
lean_dec(v_unused_325_);
v___x_284_ = v_x_272_;
v_isShared_285_ = v_isSharedCheck_324_;
goto v_resetjp_283_;
}
else
{
lean_dec(v_x_272_);
v___x_284_ = lean_box(0);
v_isShared_285_ = v_isSharedCheck_324_;
goto v_resetjp_283_;
}
v_resetjp_283_:
{
lean_object* v_xs_286_; lean_object* v_v_287_; lean_object* v___x_288_; lean_object* v_xs_x27_289_; lean_object* v___y_291_; 
v_xs_286_ = lean_ensure_exclusive_array(v_es_277_);
v_v_287_ = lean_array_fget_borrowed(v_xs_286_, v_j_280_);
v___x_288_ = lean_box(0);
v_xs_x27_289_ = lean_array_fset_exclusive_no_dec(v_xs_286_, v_j_280_, v___x_288_);
switch(lean_obj_tag(v_v_287_))
{
case 0:
{
lean_object* v_key_296_; lean_object* v_val_297_; lean_object* v___x_299_; uint8_t v_isShared_300_; uint8_t v_isSharedCheck_309_; 
v_key_296_ = lean_ctor_get(v_v_287_, 0);
v_val_297_ = lean_ctor_get(v_v_287_, 1);
v_isSharedCheck_309_ = !lean_is_exclusive(v_v_287_);
if (v_isSharedCheck_309_ == 0)
{
v___x_299_ = v_v_287_;
v_isShared_300_ = v_isSharedCheck_309_;
goto v_resetjp_298_;
}
else
{
lean_inc(v_val_297_);
lean_inc(v_key_296_);
lean_dec(v_v_287_);
v___x_299_ = lean_box(0);
v_isShared_300_ = v_isSharedCheck_309_;
goto v_resetjp_298_;
}
v_resetjp_298_:
{
size_t v___x_301_; size_t v___x_302_; uint8_t v___x_303_; 
v___x_301_ = lean_ptr_addr(v_x_275_);
v___x_302_ = lean_ptr_addr(v_key_296_);
v___x_303_ = lean_usize_dec_eq(v___x_301_, v___x_302_);
if (v___x_303_ == 0)
{
lean_object* v___x_304_; lean_object* v___x_305_; 
lean_del_object(v___x_299_);
v___x_304_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_296_, v_val_297_, v_x_275_, v_x_276_);
v___x_305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_305_, 0, v___x_304_);
v___y_291_ = v___x_305_;
goto v___jp_290_;
}
else
{
lean_object* v___x_307_; 
lean_dec(v_val_297_);
lean_dec(v_key_296_);
if (v_isShared_300_ == 0)
{
lean_ctor_set(v___x_299_, 1, v_x_276_);
lean_ctor_set(v___x_299_, 0, v_x_275_);
v___x_307_ = v___x_299_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v_x_275_);
lean_ctor_set(v_reuseFailAlloc_308_, 1, v_x_276_);
v___x_307_ = v_reuseFailAlloc_308_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
v___y_291_ = v___x_307_;
goto v___jp_290_;
}
}
}
}
case 1:
{
lean_object* v_node_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_322_; 
v_node_310_ = lean_ctor_get(v_v_287_, 0);
v_isSharedCheck_322_ = !lean_is_exclusive(v_v_287_);
if (v_isSharedCheck_322_ == 0)
{
v___x_312_ = v_v_287_;
v_isShared_313_ = v_isSharedCheck_322_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_node_310_);
lean_dec(v_v_287_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_322_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
size_t v___x_314_; size_t v___x_315_; size_t v___x_316_; size_t v___x_317_; lean_object* v___x_318_; lean_object* v___x_320_; 
v___x_314_ = ((size_t)5ULL);
v___x_315_ = lean_usize_shift_right(v_x_273_, v___x_314_);
v___x_316_ = ((size_t)1ULL);
v___x_317_ = lean_usize_add(v_x_274_, v___x_316_);
v___x_318_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_node_310_, v___x_315_, v___x_317_, v_x_275_, v_x_276_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 0, v___x_318_);
v___x_320_ = v___x_312_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v___x_318_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
v___y_291_ = v___x_320_;
goto v___jp_290_;
}
}
}
case 2:
{
lean_object* v___x_323_; 
v___x_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_323_, 0, v_x_275_);
lean_ctor_set(v___x_323_, 1, v_x_276_);
v___y_291_ = v___x_323_;
goto v___jp_290_;
}
default: LEAN_UNREACHABLE();
}
v___jp_290_:
{
lean_object* v___x_292_; lean_object* v___x_294_; 
v___x_292_ = lean_array_fset(v_xs_x27_289_, v_j_280_, v___y_291_);
lean_dec(v_j_280_);
if (v_isShared_285_ == 0)
{
lean_ctor_set(v___x_284_, 0, v___x_292_);
v___x_294_ = v___x_284_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_295_; 
v_reuseFailAlloc_295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_295_, 0, v___x_292_);
v___x_294_ = v_reuseFailAlloc_295_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
return v___x_294_;
}
}
}
}
}
else
{
lean_object* v_ks_326_; lean_object* v_vs_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_345_; 
v_ks_326_ = lean_ctor_get(v_x_272_, 0);
v_vs_327_ = lean_ctor_get(v_x_272_, 1);
v_isSharedCheck_345_ = !lean_is_exclusive(v_x_272_);
if (v_isSharedCheck_345_ == 0)
{
v___x_329_ = v_x_272_;
v_isShared_330_ = v_isSharedCheck_345_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_vs_327_);
lean_inc(v_ks_326_);
lean_dec(v_x_272_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_345_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_332_; 
if (v_isShared_330_ == 0)
{
v___x_332_ = v___x_329_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_344_; 
v_reuseFailAlloc_344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_344_, 0, v_ks_326_);
lean_ctor_set(v_reuseFailAlloc_344_, 1, v_vs_327_);
v___x_332_ = v_reuseFailAlloc_344_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
lean_object* v_newNode_333_; size_t v___x_334_; uint8_t v___x_335_; 
v_newNode_333_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5___redArg(v___x_332_, v_x_275_, v_x_276_);
v___x_334_ = ((size_t)7ULL);
v___x_335_ = lean_usize_dec_le(v___x_334_, v_x_274_);
if (v___x_335_ == 0)
{
lean_object* v___x_336_; lean_object* v___x_337_; uint8_t v___x_338_; 
v___x_336_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_333_);
v___x_337_ = lean_unsigned_to_nat(4u);
v___x_338_ = lean_nat_dec_lt(v___x_336_, v___x_337_);
lean_dec(v___x_336_);
if (v___x_338_ == 0)
{
lean_object* v_ks_339_; lean_object* v_vs_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v_ks_339_ = lean_ctor_get(v_newNode_333_, 0);
lean_inc_ref(v_ks_339_);
v_vs_340_ = lean_ctor_get(v_newNode_333_, 1);
lean_inc_ref(v_vs_340_);
lean_dec_ref(v_newNode_333_);
v___x_341_ = lean_unsigned_to_nat(0u);
v___x_342_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0);
v___x_343_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(v_x_274_, v_ks_339_, v_vs_340_, v___x_341_, v___x_342_);
lean_dec_ref(v_vs_340_);
lean_dec_ref(v_ks_339_);
return v___x_343_;
}
else
{
return v_newNode_333_;
}
}
else
{
return v_newNode_333_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(size_t v_depth_346_, lean_object* v_keys_347_, lean_object* v_vals_348_, lean_object* v_i_349_, lean_object* v_entries_350_){
_start:
{
lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_351_ = lean_array_get_size(v_keys_347_);
v___x_352_ = lean_nat_dec_lt(v_i_349_, v___x_351_);
if (v___x_352_ == 0)
{
lean_dec(v_i_349_);
return v_entries_350_;
}
else
{
lean_object* v_k_353_; lean_object* v_v_354_; size_t v___x_355_; size_t v___x_356_; size_t v___x_357_; uint64_t v___x_358_; size_t v_h_359_; size_t v___x_360_; lean_object* v___x_361_; size_t v___x_362_; size_t v___x_363_; size_t v___x_364_; size_t v_h_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v_k_353_ = lean_array_fget_borrowed(v_keys_347_, v_i_349_);
v_v_354_ = lean_array_fget_borrowed(v_vals_348_, v_i_349_);
v___x_355_ = lean_ptr_addr(v_k_353_);
v___x_356_ = ((size_t)3ULL);
v___x_357_ = lean_usize_shift_right(v___x_355_, v___x_356_);
v___x_358_ = lean_usize_to_uint64(v___x_357_);
v_h_359_ = lean_uint64_to_usize(v___x_358_);
v___x_360_ = ((size_t)5ULL);
v___x_361_ = lean_unsigned_to_nat(1u);
v___x_362_ = ((size_t)1ULL);
v___x_363_ = lean_usize_sub(v_depth_346_, v___x_362_);
v___x_364_ = lean_usize_mul(v___x_360_, v___x_363_);
v_h_365_ = lean_usize_shift_right(v_h_359_, v___x_364_);
v___x_366_ = lean_nat_add(v_i_349_, v___x_361_);
lean_dec(v_i_349_);
lean_inc(v_v_354_);
lean_inc(v_k_353_);
v___x_367_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_entries_350_, v_h_365_, v_depth_346_, v_k_353_, v_v_354_);
v_i_349_ = v___x_366_;
v_entries_350_ = v___x_367_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg___boxed(lean_object* v_depth_369_, lean_object* v_keys_370_, lean_object* v_vals_371_, lean_object* v_i_372_, lean_object* v_entries_373_){
_start:
{
size_t v_depth_boxed_374_; lean_object* v_res_375_; 
v_depth_boxed_374_ = lean_unbox_usize(v_depth_369_);
lean_dec(v_depth_369_);
v_res_375_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(v_depth_boxed_374_, v_keys_370_, v_vals_371_, v_i_372_, v_entries_373_);
lean_dec_ref(v_vals_371_);
lean_dec_ref(v_keys_370_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___boxed(lean_object* v_x_376_, lean_object* v_x_377_, lean_object* v_x_378_, lean_object* v_x_379_, lean_object* v_x_380_){
_start:
{
size_t v_x_4088__boxed_381_; size_t v_x_4089__boxed_382_; lean_object* v_res_383_; 
v_x_4088__boxed_381_ = lean_unbox_usize(v_x_377_);
lean_dec(v_x_377_);
v_x_4089__boxed_382_ = lean_unbox_usize(v_x_378_);
lean_dec(v_x_378_);
v_res_383_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_x_376_, v_x_4088__boxed_381_, v_x_4089__boxed_382_, v_x_379_, v_x_380_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(lean_object* v_x_384_, lean_object* v_x_385_, lean_object* v_x_386_){
_start:
{
size_t v___x_387_; size_t v___x_388_; size_t v___x_389_; uint64_t v___x_390_; size_t v___x_391_; size_t v___x_392_; lean_object* v___x_393_; 
v___x_387_ = lean_ptr_addr(v_x_385_);
v___x_388_ = ((size_t)3ULL);
v___x_389_ = lean_usize_shift_right(v___x_387_, v___x_388_);
v___x_390_ = lean_usize_to_uint64(v___x_389_);
v___x_391_ = lean_uint64_to_usize(v___x_390_);
v___x_392_ = ((size_t)1ULL);
v___x_393_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_x_384_, v___x_391_, v___x_392_, v_x_385_, v_x_386_);
return v___x_393_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3(void){
_start:
{
lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_397_ = ((lean_object*)(l_Lean_Meta_Sym_getMaxFVar_x3f___closed__2));
v___x_398_ = lean_unsigned_to_nat(37u);
v___x_399_ = lean_unsigned_to_nat(52u);
v___x_400_ = ((lean_object*)(l_Lean_Meta_Sym_getMaxFVar_x3f___closed__1));
v___x_401_ = ((lean_object*)(l_Lean_Meta_Sym_getMaxFVar_x3f___closed__0));
v___x_402_ = l_mkPanicMessageWithDecl(v___x_401_, v___x_400_, v___x_399_, v___x_398_, v___x_397_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMaxFVar_x3f(lean_object* v_e_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_){
_start:
{
lean_object* v_a_412_; lean_object* v___y_439_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v___y_442_; lean_object* v___y_443_; lean_object* v___y_444_; lean_object* v___y_445_; lean_object* v___y_446_; lean_object* v_d_496_; lean_object* v_b_497_; lean_object* v___y_498_; lean_object* v___y_499_; lean_object* v___y_500_; lean_object* v___y_501_; lean_object* v___y_502_; lean_object* v___y_503_; 
switch(lean_ptr_tag(v_e_403_))
{
case 1:
{
lean_object* v_fvarId_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v_fvarId_508_ = lean_ctor_get(v_e_403_, 0);
lean_inc(v_fvarId_508_);
lean_dec_ref_known(v_e_403_, 1);
v___x_509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_509_, 0, v_fvarId_508_);
v___x_510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_510_, 0, v___x_509_);
return v___x_510_;
}
case 2:
{
lean_object* v_mvarId_511_; uint8_t v___x_551_; 
v_mvarId_511_ = lean_ctor_get(v_e_403_, 0);
v___x_551_ = l_Lean_Expr_hasFVar(v_e_403_);
if (v___x_551_ == 0)
{
uint8_t v___x_552_; 
v___x_552_ = l_Lean_Expr_hasMVar(v_e_403_);
if (v___x_552_ == 0)
{
lean_object* v___x_553_; lean_object* v___x_554_; 
lean_dec_ref_known(v_e_403_, 1);
v___x_553_ = lean_box(0);
v___x_554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
return v___x_554_;
}
else
{
goto v___jp_512_;
}
}
else
{
goto v___jp_512_;
}
v___jp_512_:
{
lean_object* v___x_513_; lean_object* v_maxFVar_514_; lean_object* v___x_515_; 
v___x_513_ = lean_st_ref_get(v_a_405_);
v_maxFVar_514_ = lean_ctor_get(v___x_513_, 1);
lean_inc_ref(v_maxFVar_514_);
lean_dec(v___x_513_);
v___x_515_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_514_, v_e_403_);
lean_dec_ref(v_maxFVar_514_);
if (lean_obj_tag(v___x_515_) == 1)
{
lean_object* v_val_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_523_; 
lean_dec_ref_known(v_e_403_, 1);
v_val_516_ = lean_ctor_get(v___x_515_, 0);
v_isSharedCheck_523_ = !lean_is_exclusive(v___x_515_);
if (v_isSharedCheck_523_ == 0)
{
v___x_518_ = v___x_515_;
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_val_516_);
lean_dec(v___x_515_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_521_; 
if (v_isShared_519_ == 0)
{
lean_ctor_set_tag(v___x_518_, 0);
v___x_521_ = v___x_518_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_val_516_);
v___x_521_ = v_reuseFailAlloc_522_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
return v___x_521_;
}
}
}
else
{
lean_object* v___x_524_; 
lean_dec(v___x_515_);
lean_inc(v_mvarId_511_);
v___x_524_ = l_Lean_MVarId_getDecl(v_mvarId_511_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_524_) == 0)
{
lean_object* v_a_525_; lean_object* v_lctx_526_; lean_object* v_decls_527_; uint8_t v___x_528_; 
v_a_525_ = lean_ctor_get(v___x_524_, 0);
lean_inc(v_a_525_);
lean_dec_ref_known(v___x_524_, 1);
v_lctx_526_ = lean_ctor_get(v_a_525_, 1);
lean_inc_ref(v_lctx_526_);
lean_dec(v_a_525_);
v_decls_527_ = lean_ctor_get(v_lctx_526_, 1);
v___x_528_ = l_Lean_PersistentArray_isEmpty___redArg(v_decls_527_);
if (v___x_528_ == 0)
{
lean_object* v___x_529_; 
v___x_529_ = l_Lean_LocalContext_lastDecl(v_lctx_526_);
lean_dec_ref(v_lctx_526_);
if (lean_obj_tag(v___x_529_) == 1)
{
lean_object* v_val_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_538_; 
v_val_530_ = lean_ctor_get(v___x_529_, 0);
v_isSharedCheck_538_ = !lean_is_exclusive(v___x_529_);
if (v_isSharedCheck_538_ == 0)
{
v___x_532_ = v___x_529_;
v_isShared_533_ = v_isSharedCheck_538_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_val_530_);
lean_dec(v___x_529_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_538_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_534_; lean_object* v___x_536_; 
v___x_534_ = l_Lean_LocalDecl_fvarId(v_val_530_);
lean_dec(v_val_530_);
if (v_isShared_533_ == 0)
{
lean_ctor_set(v___x_532_, 0, v___x_534_);
v___x_536_ = v___x_532_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_537_; 
v_reuseFailAlloc_537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_537_, 0, v___x_534_);
v___x_536_ = v_reuseFailAlloc_537_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
v_a_412_ = v___x_536_;
goto v___jp_411_;
}
}
}
else
{
lean_object* v___x_539_; lean_object* v___x_540_; 
lean_dec(v___x_529_);
v___x_539_ = lean_obj_once(&l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3, &l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3_once, _init_l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3);
v___x_540_ = l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2(v___x_539_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_540_) == 0)
{
lean_object* v_a_541_; 
v_a_541_ = lean_ctor_get(v___x_540_, 0);
lean_inc(v_a_541_);
lean_dec_ref_known(v___x_540_, 1);
v_a_412_ = v_a_541_;
goto v___jp_411_;
}
else
{
lean_dec_ref_known(v_e_403_, 1);
return v___x_540_;
}
}
}
else
{
lean_object* v___x_542_; 
lean_dec_ref(v_lctx_526_);
v___x_542_ = lean_box(0);
v_a_412_ = v___x_542_;
goto v___jp_411_;
}
}
else
{
lean_object* v_a_543_; lean_object* v___x_545_; uint8_t v_isShared_546_; uint8_t v_isSharedCheck_550_; 
lean_dec_ref_known(v_e_403_, 1);
v_a_543_ = lean_ctor_get(v___x_524_, 0);
v_isSharedCheck_550_ = !lean_is_exclusive(v___x_524_);
if (v_isSharedCheck_550_ == 0)
{
v___x_545_ = v___x_524_;
v_isShared_546_ = v_isSharedCheck_550_;
goto v_resetjp_544_;
}
else
{
lean_inc(v_a_543_);
lean_dec(v___x_524_);
v___x_545_ = lean_box(0);
v_isShared_546_ = v_isSharedCheck_550_;
goto v_resetjp_544_;
}
v_resetjp_544_:
{
lean_object* v___x_548_; 
if (v_isShared_546_ == 0)
{
v___x_548_ = v___x_545_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_a_543_);
v___x_548_ = v_reuseFailAlloc_549_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
return v___x_548_;
}
}
}
}
}
}
case 5:
{
lean_object* v_fn_555_; lean_object* v_arg_556_; uint8_t v___x_606_; 
v_fn_555_ = lean_ctor_get(v_e_403_, 0);
v_arg_556_ = lean_ctor_get(v_e_403_, 1);
v___x_606_ = l_Lean_Expr_hasFVar(v_e_403_);
if (v___x_606_ == 0)
{
uint8_t v___x_607_; 
v___x_607_ = l_Lean_Expr_hasMVar(v_e_403_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; lean_object* v___x_609_; 
lean_dec_ref_known(v_e_403_, 2);
v___x_608_ = lean_box(0);
v___x_609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_609_, 0, v___x_608_);
return v___x_609_;
}
else
{
goto v___jp_557_;
}
}
else
{
goto v___jp_557_;
}
v___jp_557_:
{
lean_object* v___x_558_; lean_object* v_maxFVar_559_; lean_object* v___x_560_; 
v___x_558_ = lean_st_ref_get(v_a_405_);
v_maxFVar_559_ = lean_ctor_get(v___x_558_, 1);
lean_inc_ref(v_maxFVar_559_);
lean_dec(v___x_558_);
v___x_560_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_559_, v_e_403_);
lean_dec_ref(v_maxFVar_559_);
if (lean_obj_tag(v___x_560_) == 1)
{
lean_object* v_val_561_; lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_568_; 
lean_dec_ref_known(v_e_403_, 2);
v_val_561_ = lean_ctor_get(v___x_560_, 0);
v_isSharedCheck_568_ = !lean_is_exclusive(v___x_560_);
if (v_isSharedCheck_568_ == 0)
{
v___x_563_ = v___x_560_;
v_isShared_564_ = v_isSharedCheck_568_;
goto v_resetjp_562_;
}
else
{
lean_inc(v_val_561_);
lean_dec(v___x_560_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_568_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v___x_566_; 
if (v_isShared_564_ == 0)
{
lean_ctor_set_tag(v___x_563_, 0);
v___x_566_ = v___x_563_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v_val_561_);
v___x_566_ = v_reuseFailAlloc_567_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
return v___x_566_;
}
}
}
else
{
lean_object* v___x_569_; 
lean_dec(v___x_560_);
lean_inc_ref(v_fn_555_);
v___x_569_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_fn_555_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_569_) == 0)
{
lean_object* v_a_570_; lean_object* v___x_571_; 
v_a_570_ = lean_ctor_get(v___x_569_, 0);
lean_inc(v_a_570_);
lean_dec_ref_known(v___x_569_, 1);
lean_inc_ref(v_arg_556_);
v___x_571_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_arg_556_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_571_) == 0)
{
lean_object* v_a_572_; lean_object* v___x_573_; 
v_a_572_ = lean_ctor_get(v___x_571_, 0);
lean_inc(v_a_572_);
lean_dec_ref_known(v___x_571_, 1);
v___x_573_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_a_570_, v_a_572_, v_a_406_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_573_) == 0)
{
lean_object* v_a_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_605_; 
v_a_574_ = lean_ctor_get(v___x_573_, 0);
v_isSharedCheck_605_ = !lean_is_exclusive(v___x_573_);
if (v_isSharedCheck_605_ == 0)
{
v___x_576_ = v___x_573_;
v_isShared_577_ = v_isSharedCheck_605_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_a_574_);
lean_dec(v___x_573_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_605_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
lean_object* v___x_578_; lean_object* v_share_579_; lean_object* v_maxFVar_580_; lean_object* v_proofInstInfo_581_; lean_object* v_proofInstInfoFVar_582_; lean_object* v_letValue_583_; lean_object* v_inferType_584_; lean_object* v_getLevel_585_; lean_object* v_congrInfo_586_; lean_object* v_defEqI_587_; lean_object* v_extensions_588_; lean_object* v_issues_589_; lean_object* v_canon_590_; lean_object* v_instanceOverrides_591_; uint8_t v_debug_592_; lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_604_; 
v___x_578_ = lean_st_ref_take(v_a_405_);
v_share_579_ = lean_ctor_get(v___x_578_, 0);
v_maxFVar_580_ = lean_ctor_get(v___x_578_, 1);
v_proofInstInfo_581_ = lean_ctor_get(v___x_578_, 2);
v_proofInstInfoFVar_582_ = lean_ctor_get(v___x_578_, 3);
v_letValue_583_ = lean_ctor_get(v___x_578_, 4);
v_inferType_584_ = lean_ctor_get(v___x_578_, 5);
v_getLevel_585_ = lean_ctor_get(v___x_578_, 6);
v_congrInfo_586_ = lean_ctor_get(v___x_578_, 7);
v_defEqI_587_ = lean_ctor_get(v___x_578_, 8);
v_extensions_588_ = lean_ctor_get(v___x_578_, 9);
v_issues_589_ = lean_ctor_get(v___x_578_, 10);
v_canon_590_ = lean_ctor_get(v___x_578_, 11);
v_instanceOverrides_591_ = lean_ctor_get(v___x_578_, 12);
v_debug_592_ = lean_ctor_get_uint8(v___x_578_, sizeof(void*)*13);
v_isSharedCheck_604_ = !lean_is_exclusive(v___x_578_);
if (v_isSharedCheck_604_ == 0)
{
v___x_594_ = v___x_578_;
v_isShared_595_ = v_isSharedCheck_604_;
goto v_resetjp_593_;
}
else
{
lean_inc(v_instanceOverrides_591_);
lean_inc(v_canon_590_);
lean_inc(v_issues_589_);
lean_inc(v_extensions_588_);
lean_inc(v_defEqI_587_);
lean_inc(v_congrInfo_586_);
lean_inc(v_getLevel_585_);
lean_inc(v_inferType_584_);
lean_inc(v_letValue_583_);
lean_inc(v_proofInstInfoFVar_582_);
lean_inc(v_proofInstInfo_581_);
lean_inc(v_maxFVar_580_);
lean_inc(v_share_579_);
lean_dec(v___x_578_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_604_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
lean_object* v___x_596_; lean_object* v___x_598_; 
lean_inc(v_a_574_);
v___x_596_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_580_, v_e_403_, v_a_574_);
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 1, v___x_596_);
v___x_598_ = v___x_594_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v_share_579_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v___x_596_);
lean_ctor_set(v_reuseFailAlloc_603_, 2, v_proofInstInfo_581_);
lean_ctor_set(v_reuseFailAlloc_603_, 3, v_proofInstInfoFVar_582_);
lean_ctor_set(v_reuseFailAlloc_603_, 4, v_letValue_583_);
lean_ctor_set(v_reuseFailAlloc_603_, 5, v_inferType_584_);
lean_ctor_set(v_reuseFailAlloc_603_, 6, v_getLevel_585_);
lean_ctor_set(v_reuseFailAlloc_603_, 7, v_congrInfo_586_);
lean_ctor_set(v_reuseFailAlloc_603_, 8, v_defEqI_587_);
lean_ctor_set(v_reuseFailAlloc_603_, 9, v_extensions_588_);
lean_ctor_set(v_reuseFailAlloc_603_, 10, v_issues_589_);
lean_ctor_set(v_reuseFailAlloc_603_, 11, v_canon_590_);
lean_ctor_set(v_reuseFailAlloc_603_, 12, v_instanceOverrides_591_);
lean_ctor_set_uint8(v_reuseFailAlloc_603_, sizeof(void*)*13, v_debug_592_);
v___x_598_ = v_reuseFailAlloc_603_;
goto v_reusejp_597_;
}
v_reusejp_597_:
{
lean_object* v___x_599_; lean_object* v___x_601_; 
v___x_599_ = lean_st_ref_put(v_a_405_, v___x_598_);
if (v_isShared_577_ == 0)
{
v___x_601_ = v___x_576_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_a_574_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
return v___x_601_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_403_, 2);
return v___x_573_;
}
}
else
{
lean_dec(v_a_570_);
lean_dec_ref_known(v_e_403_, 2);
return v___x_571_;
}
}
else
{
lean_dec_ref_known(v_e_403_, 2);
return v___x_569_;
}
}
}
}
case 6:
{
lean_object* v_binderType_610_; lean_object* v_body_611_; 
v_binderType_610_ = lean_ctor_get(v_e_403_, 1);
v_body_611_ = lean_ctor_get(v_e_403_, 2);
lean_inc_ref(v_body_611_);
lean_inc_ref(v_binderType_610_);
v_d_496_ = v_binderType_610_;
v_b_497_ = v_body_611_;
v___y_498_ = v_a_404_;
v___y_499_ = v_a_405_;
v___y_500_ = v_a_406_;
v___y_501_ = v_a_407_;
v___y_502_ = v_a_408_;
v___y_503_ = v_a_409_;
goto v___jp_495_;
}
case 7:
{
lean_object* v_binderType_612_; lean_object* v_body_613_; 
v_binderType_612_ = lean_ctor_get(v_e_403_, 1);
v_body_613_ = lean_ctor_get(v_e_403_, 2);
lean_inc_ref(v_body_613_);
lean_inc_ref(v_binderType_612_);
v_d_496_ = v_binderType_612_;
v_b_497_ = v_body_613_;
v___y_498_ = v_a_404_;
v___y_499_ = v_a_405_;
v___y_500_ = v_a_406_;
v___y_501_ = v_a_407_;
v___y_502_ = v_a_408_;
v___y_503_ = v_a_409_;
goto v___jp_495_;
}
case 8:
{
lean_object* v_type_614_; lean_object* v_value_615_; lean_object* v_body_616_; uint8_t v___x_670_; 
v_type_614_ = lean_ctor_get(v_e_403_, 1);
v_value_615_ = lean_ctor_get(v_e_403_, 2);
v_body_616_ = lean_ctor_get(v_e_403_, 3);
v___x_670_ = l_Lean_Expr_hasFVar(v_e_403_);
if (v___x_670_ == 0)
{
uint8_t v___x_671_; 
v___x_671_ = l_Lean_Expr_hasMVar(v_e_403_);
if (v___x_671_ == 0)
{
lean_object* v___x_672_; lean_object* v___x_673_; 
lean_dec_ref_known(v_e_403_, 4);
v___x_672_ = lean_box(0);
v___x_673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_673_, 0, v___x_672_);
return v___x_673_;
}
else
{
goto v___jp_617_;
}
}
else
{
goto v___jp_617_;
}
v___jp_617_:
{
lean_object* v___x_618_; lean_object* v_maxFVar_619_; lean_object* v___x_620_; 
v___x_618_ = lean_st_ref_get(v_a_405_);
v_maxFVar_619_ = lean_ctor_get(v___x_618_, 1);
lean_inc_ref(v_maxFVar_619_);
lean_dec(v___x_618_);
v___x_620_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_619_, v_e_403_);
lean_dec_ref(v_maxFVar_619_);
if (lean_obj_tag(v___x_620_) == 1)
{
lean_object* v_val_621_; lean_object* v___x_623_; uint8_t v_isShared_624_; uint8_t v_isSharedCheck_628_; 
lean_dec_ref_known(v_e_403_, 4);
v_val_621_ = lean_ctor_get(v___x_620_, 0);
v_isSharedCheck_628_ = !lean_is_exclusive(v___x_620_);
if (v_isSharedCheck_628_ == 0)
{
v___x_623_ = v___x_620_;
v_isShared_624_ = v_isSharedCheck_628_;
goto v_resetjp_622_;
}
else
{
lean_inc(v_val_621_);
lean_dec(v___x_620_);
v___x_623_ = lean_box(0);
v_isShared_624_ = v_isSharedCheck_628_;
goto v_resetjp_622_;
}
v_resetjp_622_:
{
lean_object* v___x_626_; 
if (v_isShared_624_ == 0)
{
lean_ctor_set_tag(v___x_623_, 0);
v___x_626_ = v___x_623_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v_val_621_);
v___x_626_ = v_reuseFailAlloc_627_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
return v___x_626_;
}
}
}
else
{
lean_object* v___x_629_; 
lean_dec(v___x_620_);
lean_inc_ref(v_type_614_);
v___x_629_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_type_614_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_629_) == 0)
{
lean_object* v_a_630_; lean_object* v___x_631_; 
v_a_630_ = lean_ctor_get(v___x_629_, 0);
lean_inc(v_a_630_);
lean_dec_ref_known(v___x_629_, 1);
lean_inc_ref(v_value_615_);
v___x_631_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_value_615_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_631_) == 0)
{
lean_object* v_a_632_; lean_object* v___x_633_; 
v_a_632_ = lean_ctor_get(v___x_631_, 0);
lean_inc(v_a_632_);
lean_dec_ref_known(v___x_631_, 1);
v___x_633_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_a_630_, v_a_632_, v_a_406_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_633_) == 0)
{
lean_object* v_a_634_; lean_object* v___x_635_; 
v_a_634_ = lean_ctor_get(v___x_633_, 0);
lean_inc(v_a_634_);
lean_dec_ref_known(v___x_633_, 1);
lean_inc_ref(v_body_616_);
v___x_635_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_body_616_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_635_) == 0)
{
lean_object* v_a_636_; lean_object* v___x_637_; 
v_a_636_ = lean_ctor_get(v___x_635_, 0);
lean_inc(v_a_636_);
lean_dec_ref_known(v___x_635_, 1);
v___x_637_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_a_634_, v_a_636_, v_a_406_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_637_) == 0)
{
lean_object* v_a_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_669_; 
v_a_638_ = lean_ctor_get(v___x_637_, 0);
v_isSharedCheck_669_ = !lean_is_exclusive(v___x_637_);
if (v_isSharedCheck_669_ == 0)
{
v___x_640_ = v___x_637_;
v_isShared_641_ = v_isSharedCheck_669_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_a_638_);
lean_dec(v___x_637_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_669_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v___x_642_; lean_object* v_share_643_; lean_object* v_maxFVar_644_; lean_object* v_proofInstInfo_645_; lean_object* v_proofInstInfoFVar_646_; lean_object* v_letValue_647_; lean_object* v_inferType_648_; lean_object* v_getLevel_649_; lean_object* v_congrInfo_650_; lean_object* v_defEqI_651_; lean_object* v_extensions_652_; lean_object* v_issues_653_; lean_object* v_canon_654_; lean_object* v_instanceOverrides_655_; uint8_t v_debug_656_; lean_object* v___x_658_; uint8_t v_isShared_659_; uint8_t v_isSharedCheck_668_; 
v___x_642_ = lean_st_ref_take(v_a_405_);
v_share_643_ = lean_ctor_get(v___x_642_, 0);
v_maxFVar_644_ = lean_ctor_get(v___x_642_, 1);
v_proofInstInfo_645_ = lean_ctor_get(v___x_642_, 2);
v_proofInstInfoFVar_646_ = lean_ctor_get(v___x_642_, 3);
v_letValue_647_ = lean_ctor_get(v___x_642_, 4);
v_inferType_648_ = lean_ctor_get(v___x_642_, 5);
v_getLevel_649_ = lean_ctor_get(v___x_642_, 6);
v_congrInfo_650_ = lean_ctor_get(v___x_642_, 7);
v_defEqI_651_ = lean_ctor_get(v___x_642_, 8);
v_extensions_652_ = lean_ctor_get(v___x_642_, 9);
v_issues_653_ = lean_ctor_get(v___x_642_, 10);
v_canon_654_ = lean_ctor_get(v___x_642_, 11);
v_instanceOverrides_655_ = lean_ctor_get(v___x_642_, 12);
v_debug_656_ = lean_ctor_get_uint8(v___x_642_, sizeof(void*)*13);
v_isSharedCheck_668_ = !lean_is_exclusive(v___x_642_);
if (v_isSharedCheck_668_ == 0)
{
v___x_658_ = v___x_642_;
v_isShared_659_ = v_isSharedCheck_668_;
goto v_resetjp_657_;
}
else
{
lean_inc(v_instanceOverrides_655_);
lean_inc(v_canon_654_);
lean_inc(v_issues_653_);
lean_inc(v_extensions_652_);
lean_inc(v_defEqI_651_);
lean_inc(v_congrInfo_650_);
lean_inc(v_getLevel_649_);
lean_inc(v_inferType_648_);
lean_inc(v_letValue_647_);
lean_inc(v_proofInstInfoFVar_646_);
lean_inc(v_proofInstInfo_645_);
lean_inc(v_maxFVar_644_);
lean_inc(v_share_643_);
lean_dec(v___x_642_);
v___x_658_ = lean_box(0);
v_isShared_659_ = v_isSharedCheck_668_;
goto v_resetjp_657_;
}
v_resetjp_657_:
{
lean_object* v___x_660_; lean_object* v___x_662_; 
lean_inc(v_a_638_);
v___x_660_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_644_, v_e_403_, v_a_638_);
if (v_isShared_659_ == 0)
{
lean_ctor_set(v___x_658_, 1, v___x_660_);
v___x_662_ = v___x_658_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v_share_643_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v___x_660_);
lean_ctor_set(v_reuseFailAlloc_667_, 2, v_proofInstInfo_645_);
lean_ctor_set(v_reuseFailAlloc_667_, 3, v_proofInstInfoFVar_646_);
lean_ctor_set(v_reuseFailAlloc_667_, 4, v_letValue_647_);
lean_ctor_set(v_reuseFailAlloc_667_, 5, v_inferType_648_);
lean_ctor_set(v_reuseFailAlloc_667_, 6, v_getLevel_649_);
lean_ctor_set(v_reuseFailAlloc_667_, 7, v_congrInfo_650_);
lean_ctor_set(v_reuseFailAlloc_667_, 8, v_defEqI_651_);
lean_ctor_set(v_reuseFailAlloc_667_, 9, v_extensions_652_);
lean_ctor_set(v_reuseFailAlloc_667_, 10, v_issues_653_);
lean_ctor_set(v_reuseFailAlloc_667_, 11, v_canon_654_);
lean_ctor_set(v_reuseFailAlloc_667_, 12, v_instanceOverrides_655_);
lean_ctor_set_uint8(v_reuseFailAlloc_667_, sizeof(void*)*13, v_debug_656_);
v___x_662_ = v_reuseFailAlloc_667_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_663_; lean_object* v___x_665_; 
v___x_663_ = lean_st_ref_put(v_a_405_, v___x_662_);
if (v_isShared_641_ == 0)
{
v___x_665_ = v___x_640_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_a_638_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
return v___x_665_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_403_, 4);
return v___x_637_;
}
}
else
{
lean_dec(v_a_634_);
lean_dec_ref_known(v_e_403_, 4);
return v___x_635_;
}
}
else
{
lean_dec_ref_known(v_e_403_, 4);
return v___x_633_;
}
}
else
{
lean_dec(v_a_630_);
lean_dec_ref_known(v_e_403_, 4);
return v___x_631_;
}
}
else
{
lean_dec_ref_known(v_e_403_, 4);
return v___x_629_;
}
}
}
}
case 10:
{
lean_object* v_expr_674_; uint8_t v___x_720_; 
v_expr_674_ = lean_ctor_get(v_e_403_, 1);
lean_inc_ref(v_expr_674_);
lean_dec_ref_known(v_e_403_, 2);
v___x_720_ = l_Lean_Expr_hasFVar(v_expr_674_);
if (v___x_720_ == 0)
{
uint8_t v___x_721_; 
v___x_721_ = l_Lean_Expr_hasMVar(v_expr_674_);
if (v___x_721_ == 0)
{
lean_object* v___x_722_; lean_object* v___x_723_; 
lean_dec_ref(v_expr_674_);
v___x_722_ = lean_box(0);
v___x_723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_723_, 0, v___x_722_);
return v___x_723_;
}
else
{
goto v___jp_675_;
}
}
else
{
goto v___jp_675_;
}
v___jp_675_:
{
lean_object* v___x_676_; lean_object* v_maxFVar_677_; lean_object* v___x_678_; 
v___x_676_ = lean_st_ref_get(v_a_405_);
v_maxFVar_677_ = lean_ctor_get(v___x_676_, 1);
lean_inc_ref(v_maxFVar_677_);
lean_dec(v___x_676_);
v___x_678_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_677_, v_expr_674_);
lean_dec_ref(v_maxFVar_677_);
if (lean_obj_tag(v___x_678_) == 1)
{
lean_object* v_val_679_; lean_object* v___x_681_; uint8_t v_isShared_682_; uint8_t v_isSharedCheck_686_; 
lean_dec_ref(v_expr_674_);
v_val_679_ = lean_ctor_get(v___x_678_, 0);
v_isSharedCheck_686_ = !lean_is_exclusive(v___x_678_);
if (v_isSharedCheck_686_ == 0)
{
v___x_681_ = v___x_678_;
v_isShared_682_ = v_isSharedCheck_686_;
goto v_resetjp_680_;
}
else
{
lean_inc(v_val_679_);
lean_dec(v___x_678_);
v___x_681_ = lean_box(0);
v_isShared_682_ = v_isSharedCheck_686_;
goto v_resetjp_680_;
}
v_resetjp_680_:
{
lean_object* v___x_684_; 
if (v_isShared_682_ == 0)
{
lean_ctor_set_tag(v___x_681_, 0);
v___x_684_ = v___x_681_;
goto v_reusejp_683_;
}
else
{
lean_object* v_reuseFailAlloc_685_; 
v_reuseFailAlloc_685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_685_, 0, v_val_679_);
v___x_684_ = v_reuseFailAlloc_685_;
goto v_reusejp_683_;
}
v_reusejp_683_:
{
return v___x_684_;
}
}
}
else
{
lean_object* v___x_687_; 
lean_dec(v___x_678_);
lean_inc_ref(v_expr_674_);
v___x_687_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_expr_674_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_687_) == 0)
{
lean_object* v_a_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_719_; 
v_a_688_ = lean_ctor_get(v___x_687_, 0);
v_isSharedCheck_719_ = !lean_is_exclusive(v___x_687_);
if (v_isSharedCheck_719_ == 0)
{
v___x_690_ = v___x_687_;
v_isShared_691_ = v_isSharedCheck_719_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_a_688_);
lean_dec(v___x_687_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_719_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___x_692_; lean_object* v_share_693_; lean_object* v_maxFVar_694_; lean_object* v_proofInstInfo_695_; lean_object* v_proofInstInfoFVar_696_; lean_object* v_letValue_697_; lean_object* v_inferType_698_; lean_object* v_getLevel_699_; lean_object* v_congrInfo_700_; lean_object* v_defEqI_701_; lean_object* v_extensions_702_; lean_object* v_issues_703_; lean_object* v_canon_704_; lean_object* v_instanceOverrides_705_; uint8_t v_debug_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_718_; 
v___x_692_ = lean_st_ref_take(v_a_405_);
v_share_693_ = lean_ctor_get(v___x_692_, 0);
v_maxFVar_694_ = lean_ctor_get(v___x_692_, 1);
v_proofInstInfo_695_ = lean_ctor_get(v___x_692_, 2);
v_proofInstInfoFVar_696_ = lean_ctor_get(v___x_692_, 3);
v_letValue_697_ = lean_ctor_get(v___x_692_, 4);
v_inferType_698_ = lean_ctor_get(v___x_692_, 5);
v_getLevel_699_ = lean_ctor_get(v___x_692_, 6);
v_congrInfo_700_ = lean_ctor_get(v___x_692_, 7);
v_defEqI_701_ = lean_ctor_get(v___x_692_, 8);
v_extensions_702_ = lean_ctor_get(v___x_692_, 9);
v_issues_703_ = lean_ctor_get(v___x_692_, 10);
v_canon_704_ = lean_ctor_get(v___x_692_, 11);
v_instanceOverrides_705_ = lean_ctor_get(v___x_692_, 12);
v_debug_706_ = lean_ctor_get_uint8(v___x_692_, sizeof(void*)*13);
v_isSharedCheck_718_ = !lean_is_exclusive(v___x_692_);
if (v_isSharedCheck_718_ == 0)
{
v___x_708_ = v___x_692_;
v_isShared_709_ = v_isSharedCheck_718_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_instanceOverrides_705_);
lean_inc(v_canon_704_);
lean_inc(v_issues_703_);
lean_inc(v_extensions_702_);
lean_inc(v_defEqI_701_);
lean_inc(v_congrInfo_700_);
lean_inc(v_getLevel_699_);
lean_inc(v_inferType_698_);
lean_inc(v_letValue_697_);
lean_inc(v_proofInstInfoFVar_696_);
lean_inc(v_proofInstInfo_695_);
lean_inc(v_maxFVar_694_);
lean_inc(v_share_693_);
lean_dec(v___x_692_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_718_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_710_; lean_object* v___x_712_; 
lean_inc(v_a_688_);
v___x_710_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_694_, v_expr_674_, v_a_688_);
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 1, v___x_710_);
v___x_712_ = v___x_708_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_717_; 
v_reuseFailAlloc_717_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_717_, 0, v_share_693_);
lean_ctor_set(v_reuseFailAlloc_717_, 1, v___x_710_);
lean_ctor_set(v_reuseFailAlloc_717_, 2, v_proofInstInfo_695_);
lean_ctor_set(v_reuseFailAlloc_717_, 3, v_proofInstInfoFVar_696_);
lean_ctor_set(v_reuseFailAlloc_717_, 4, v_letValue_697_);
lean_ctor_set(v_reuseFailAlloc_717_, 5, v_inferType_698_);
lean_ctor_set(v_reuseFailAlloc_717_, 6, v_getLevel_699_);
lean_ctor_set(v_reuseFailAlloc_717_, 7, v_congrInfo_700_);
lean_ctor_set(v_reuseFailAlloc_717_, 8, v_defEqI_701_);
lean_ctor_set(v_reuseFailAlloc_717_, 9, v_extensions_702_);
lean_ctor_set(v_reuseFailAlloc_717_, 10, v_issues_703_);
lean_ctor_set(v_reuseFailAlloc_717_, 11, v_canon_704_);
lean_ctor_set(v_reuseFailAlloc_717_, 12, v_instanceOverrides_705_);
lean_ctor_set_uint8(v_reuseFailAlloc_717_, sizeof(void*)*13, v_debug_706_);
v___x_712_ = v_reuseFailAlloc_717_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
lean_object* v___x_713_; lean_object* v___x_715_; 
v___x_713_ = lean_st_ref_put(v_a_405_, v___x_712_);
if (v_isShared_691_ == 0)
{
v___x_715_ = v___x_690_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v_a_688_);
v___x_715_ = v_reuseFailAlloc_716_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
return v___x_715_;
}
}
}
}
}
else
{
lean_dec_ref(v_expr_674_);
return v___x_687_;
}
}
}
}
case 11:
{
lean_object* v_struct_724_; uint8_t v___x_770_; 
v_struct_724_ = lean_ctor_get(v_e_403_, 2);
v___x_770_ = l_Lean_Expr_hasFVar(v_e_403_);
if (v___x_770_ == 0)
{
uint8_t v___x_771_; 
v___x_771_ = l_Lean_Expr_hasMVar(v_e_403_);
if (v___x_771_ == 0)
{
lean_object* v___x_772_; lean_object* v___x_773_; 
lean_dec_ref_known(v_e_403_, 3);
v___x_772_ = lean_box(0);
v___x_773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_773_, 0, v___x_772_);
return v___x_773_;
}
else
{
goto v___jp_725_;
}
}
else
{
goto v___jp_725_;
}
v___jp_725_:
{
lean_object* v___x_726_; lean_object* v_maxFVar_727_; lean_object* v___x_728_; 
v___x_726_ = lean_st_ref_get(v_a_405_);
v_maxFVar_727_ = lean_ctor_get(v___x_726_, 1);
lean_inc_ref(v_maxFVar_727_);
lean_dec(v___x_726_);
v___x_728_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_727_, v_e_403_);
lean_dec_ref(v_maxFVar_727_);
if (lean_obj_tag(v___x_728_) == 1)
{
lean_object* v_val_729_; lean_object* v___x_731_; uint8_t v_isShared_732_; uint8_t v_isSharedCheck_736_; 
lean_dec_ref_known(v_e_403_, 3);
v_val_729_ = lean_ctor_get(v___x_728_, 0);
v_isSharedCheck_736_ = !lean_is_exclusive(v___x_728_);
if (v_isSharedCheck_736_ == 0)
{
v___x_731_ = v___x_728_;
v_isShared_732_ = v_isSharedCheck_736_;
goto v_resetjp_730_;
}
else
{
lean_inc(v_val_729_);
lean_dec(v___x_728_);
v___x_731_ = lean_box(0);
v_isShared_732_ = v_isSharedCheck_736_;
goto v_resetjp_730_;
}
v_resetjp_730_:
{
lean_object* v___x_734_; 
if (v_isShared_732_ == 0)
{
lean_ctor_set_tag(v___x_731_, 0);
v___x_734_ = v___x_731_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v_val_729_);
v___x_734_ = v_reuseFailAlloc_735_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
return v___x_734_;
}
}
}
else
{
lean_object* v___x_737_; 
lean_dec(v___x_728_);
lean_inc_ref(v_struct_724_);
v___x_737_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_struct_724_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
if (lean_ptr_tag(v___x_737_) == 0)
{
lean_object* v_a_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_769_; 
v_a_738_ = lean_ctor_get(v___x_737_, 0);
v_isSharedCheck_769_ = !lean_is_exclusive(v___x_737_);
if (v_isSharedCheck_769_ == 0)
{
v___x_740_ = v___x_737_;
v_isShared_741_ = v_isSharedCheck_769_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_a_738_);
lean_dec(v___x_737_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_769_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
lean_object* v___x_742_; lean_object* v_share_743_; lean_object* v_maxFVar_744_; lean_object* v_proofInstInfo_745_; lean_object* v_proofInstInfoFVar_746_; lean_object* v_letValue_747_; lean_object* v_inferType_748_; lean_object* v_getLevel_749_; lean_object* v_congrInfo_750_; lean_object* v_defEqI_751_; lean_object* v_extensions_752_; lean_object* v_issues_753_; lean_object* v_canon_754_; lean_object* v_instanceOverrides_755_; uint8_t v_debug_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_768_; 
v___x_742_ = lean_st_ref_take(v_a_405_);
v_share_743_ = lean_ctor_get(v___x_742_, 0);
v_maxFVar_744_ = lean_ctor_get(v___x_742_, 1);
v_proofInstInfo_745_ = lean_ctor_get(v___x_742_, 2);
v_proofInstInfoFVar_746_ = lean_ctor_get(v___x_742_, 3);
v_letValue_747_ = lean_ctor_get(v___x_742_, 4);
v_inferType_748_ = lean_ctor_get(v___x_742_, 5);
v_getLevel_749_ = lean_ctor_get(v___x_742_, 6);
v_congrInfo_750_ = lean_ctor_get(v___x_742_, 7);
v_defEqI_751_ = lean_ctor_get(v___x_742_, 8);
v_extensions_752_ = lean_ctor_get(v___x_742_, 9);
v_issues_753_ = lean_ctor_get(v___x_742_, 10);
v_canon_754_ = lean_ctor_get(v___x_742_, 11);
v_instanceOverrides_755_ = lean_ctor_get(v___x_742_, 12);
v_debug_756_ = lean_ctor_get_uint8(v___x_742_, sizeof(void*)*13);
v_isSharedCheck_768_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_768_ == 0)
{
v___x_758_ = v___x_742_;
v_isShared_759_ = v_isSharedCheck_768_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_instanceOverrides_755_);
lean_inc(v_canon_754_);
lean_inc(v_issues_753_);
lean_inc(v_extensions_752_);
lean_inc(v_defEqI_751_);
lean_inc(v_congrInfo_750_);
lean_inc(v_getLevel_749_);
lean_inc(v_inferType_748_);
lean_inc(v_letValue_747_);
lean_inc(v_proofInstInfoFVar_746_);
lean_inc(v_proofInstInfo_745_);
lean_inc(v_maxFVar_744_);
lean_inc(v_share_743_);
lean_dec(v___x_742_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_768_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_760_; lean_object* v___x_762_; 
lean_inc(v_a_738_);
v___x_760_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_744_, v_e_403_, v_a_738_);
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 1, v___x_760_);
v___x_762_ = v___x_758_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_share_743_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v___x_760_);
lean_ctor_set(v_reuseFailAlloc_767_, 2, v_proofInstInfo_745_);
lean_ctor_set(v_reuseFailAlloc_767_, 3, v_proofInstInfoFVar_746_);
lean_ctor_set(v_reuseFailAlloc_767_, 4, v_letValue_747_);
lean_ctor_set(v_reuseFailAlloc_767_, 5, v_inferType_748_);
lean_ctor_set(v_reuseFailAlloc_767_, 6, v_getLevel_749_);
lean_ctor_set(v_reuseFailAlloc_767_, 7, v_congrInfo_750_);
lean_ctor_set(v_reuseFailAlloc_767_, 8, v_defEqI_751_);
lean_ctor_set(v_reuseFailAlloc_767_, 9, v_extensions_752_);
lean_ctor_set(v_reuseFailAlloc_767_, 10, v_issues_753_);
lean_ctor_set(v_reuseFailAlloc_767_, 11, v_canon_754_);
lean_ctor_set(v_reuseFailAlloc_767_, 12, v_instanceOverrides_755_);
lean_ctor_set_uint8(v_reuseFailAlloc_767_, sizeof(void*)*13, v_debug_756_);
v___x_762_ = v_reuseFailAlloc_767_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
lean_object* v___x_763_; lean_object* v___x_765_; 
v___x_763_ = lean_st_ref_put(v_a_405_, v___x_762_);
if (v_isShared_741_ == 0)
{
v___x_765_ = v___x_740_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v_a_738_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_403_, 3);
return v___x_737_;
}
}
}
}
default: 
{
lean_object* v___x_774_; lean_object* v___x_775_; 
lean_dec_ref(v_e_403_);
v___x_774_ = lean_box(0);
v___x_775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_775_, 0, v___x_774_);
return v___x_775_;
}
}
v___jp_411_:
{
lean_object* v___x_413_; lean_object* v_share_414_; lean_object* v_maxFVar_415_; lean_object* v_proofInstInfo_416_; lean_object* v_proofInstInfoFVar_417_; lean_object* v_letValue_418_; lean_object* v_inferType_419_; lean_object* v_getLevel_420_; lean_object* v_congrInfo_421_; lean_object* v_defEqI_422_; lean_object* v_extensions_423_; lean_object* v_issues_424_; lean_object* v_canon_425_; lean_object* v_instanceOverrides_426_; uint8_t v_debug_427_; lean_object* v___x_429_; uint8_t v_isShared_430_; uint8_t v_isSharedCheck_437_; 
v___x_413_ = lean_st_ref_take(v_a_405_);
v_share_414_ = lean_ctor_get(v___x_413_, 0);
v_maxFVar_415_ = lean_ctor_get(v___x_413_, 1);
v_proofInstInfo_416_ = lean_ctor_get(v___x_413_, 2);
v_proofInstInfoFVar_417_ = lean_ctor_get(v___x_413_, 3);
v_letValue_418_ = lean_ctor_get(v___x_413_, 4);
v_inferType_419_ = lean_ctor_get(v___x_413_, 5);
v_getLevel_420_ = lean_ctor_get(v___x_413_, 6);
v_congrInfo_421_ = lean_ctor_get(v___x_413_, 7);
v_defEqI_422_ = lean_ctor_get(v___x_413_, 8);
v_extensions_423_ = lean_ctor_get(v___x_413_, 9);
v_issues_424_ = lean_ctor_get(v___x_413_, 10);
v_canon_425_ = lean_ctor_get(v___x_413_, 11);
v_instanceOverrides_426_ = lean_ctor_get(v___x_413_, 12);
v_debug_427_ = lean_ctor_get_uint8(v___x_413_, sizeof(void*)*13);
v_isSharedCheck_437_ = !lean_is_exclusive(v___x_413_);
if (v_isSharedCheck_437_ == 0)
{
v___x_429_ = v___x_413_;
v_isShared_430_ = v_isSharedCheck_437_;
goto v_resetjp_428_;
}
else
{
lean_inc(v_instanceOverrides_426_);
lean_inc(v_canon_425_);
lean_inc(v_issues_424_);
lean_inc(v_extensions_423_);
lean_inc(v_defEqI_422_);
lean_inc(v_congrInfo_421_);
lean_inc(v_getLevel_420_);
lean_inc(v_inferType_419_);
lean_inc(v_letValue_418_);
lean_inc(v_proofInstInfoFVar_417_);
lean_inc(v_proofInstInfo_416_);
lean_inc(v_maxFVar_415_);
lean_inc(v_share_414_);
lean_dec(v___x_413_);
v___x_429_ = lean_box(0);
v_isShared_430_ = v_isSharedCheck_437_;
goto v_resetjp_428_;
}
v_resetjp_428_:
{
lean_object* v___x_431_; lean_object* v___x_433_; 
lean_inc(v_a_412_);
v___x_431_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_415_, v_e_403_, v_a_412_);
if (v_isShared_430_ == 0)
{
lean_ctor_set(v___x_429_, 1, v___x_431_);
v___x_433_ = v___x_429_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v_share_414_);
lean_ctor_set(v_reuseFailAlloc_436_, 1, v___x_431_);
lean_ctor_set(v_reuseFailAlloc_436_, 2, v_proofInstInfo_416_);
lean_ctor_set(v_reuseFailAlloc_436_, 3, v_proofInstInfoFVar_417_);
lean_ctor_set(v_reuseFailAlloc_436_, 4, v_letValue_418_);
lean_ctor_set(v_reuseFailAlloc_436_, 5, v_inferType_419_);
lean_ctor_set(v_reuseFailAlloc_436_, 6, v_getLevel_420_);
lean_ctor_set(v_reuseFailAlloc_436_, 7, v_congrInfo_421_);
lean_ctor_set(v_reuseFailAlloc_436_, 8, v_defEqI_422_);
lean_ctor_set(v_reuseFailAlloc_436_, 9, v_extensions_423_);
lean_ctor_set(v_reuseFailAlloc_436_, 10, v_issues_424_);
lean_ctor_set(v_reuseFailAlloc_436_, 11, v_canon_425_);
lean_ctor_set(v_reuseFailAlloc_436_, 12, v_instanceOverrides_426_);
lean_ctor_set_uint8(v_reuseFailAlloc_436_, sizeof(void*)*13, v_debug_427_);
v___x_433_ = v_reuseFailAlloc_436_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_434_ = lean_st_ref_put(v_a_405_, v___x_433_);
v___x_435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_435_, 0, v_a_412_);
return v___x_435_;
}
}
}
v___jp_438_:
{
lean_object* v___x_447_; lean_object* v_maxFVar_448_; lean_object* v___x_449_; 
v___x_447_ = lean_st_ref_get(v___y_446_);
v_maxFVar_448_ = lean_ctor_get(v___x_447_, 1);
lean_inc_ref(v_maxFVar_448_);
lean_dec(v___x_447_);
v___x_449_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_448_, v_e_403_);
lean_dec_ref(v_maxFVar_448_);
if (lean_obj_tag(v___x_449_) == 1)
{
lean_object* v_val_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_457_; 
lean_dec_ref(v___y_444_);
lean_dec_ref(v___y_439_);
lean_dec_ref(v_e_403_);
v_val_450_ = lean_ctor_get(v___x_449_, 0);
v_isSharedCheck_457_ = !lean_is_exclusive(v___x_449_);
if (v_isSharedCheck_457_ == 0)
{
v___x_452_ = v___x_449_;
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_val_450_);
lean_dec(v___x_449_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_455_; 
if (v_isShared_453_ == 0)
{
lean_ctor_set_tag(v___x_452_, 0);
v___x_455_ = v___x_452_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_val_450_);
v___x_455_ = v_reuseFailAlloc_456_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
return v___x_455_;
}
}
}
else
{
lean_object* v___x_458_; 
lean_dec(v___x_449_);
v___x_458_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v___y_444_, v___y_443_, v___y_446_, v___y_442_, v___y_445_, v___y_441_, v___y_440_);
if (lean_ptr_tag(v___x_458_) == 0)
{
lean_object* v_a_459_; lean_object* v___x_460_; 
v_a_459_ = lean_ctor_get(v___x_458_, 0);
lean_inc(v_a_459_);
lean_dec_ref_known(v___x_458_, 1);
v___x_460_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v___y_439_, v___y_443_, v___y_446_, v___y_442_, v___y_445_, v___y_441_, v___y_440_);
if (lean_ptr_tag(v___x_460_) == 0)
{
lean_object* v_a_461_; lean_object* v___x_462_; 
v_a_461_ = lean_ctor_get(v___x_460_, 0);
lean_inc(v_a_461_);
lean_dec_ref_known(v___x_460_, 1);
v___x_462_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_a_459_, v_a_461_, v___y_442_, v___y_441_, v___y_440_);
if (lean_ptr_tag(v___x_462_) == 0)
{
lean_object* v_a_463_; lean_object* v___x_465_; uint8_t v_isShared_466_; uint8_t v_isSharedCheck_494_; 
v_a_463_ = lean_ctor_get(v___x_462_, 0);
v_isSharedCheck_494_ = !lean_is_exclusive(v___x_462_);
if (v_isSharedCheck_494_ == 0)
{
v___x_465_ = v___x_462_;
v_isShared_466_ = v_isSharedCheck_494_;
goto v_resetjp_464_;
}
else
{
lean_inc(v_a_463_);
lean_dec(v___x_462_);
v___x_465_ = lean_box(0);
v_isShared_466_ = v_isSharedCheck_494_;
goto v_resetjp_464_;
}
v_resetjp_464_:
{
lean_object* v___x_467_; lean_object* v_share_468_; lean_object* v_maxFVar_469_; lean_object* v_proofInstInfo_470_; lean_object* v_proofInstInfoFVar_471_; lean_object* v_letValue_472_; lean_object* v_inferType_473_; lean_object* v_getLevel_474_; lean_object* v_congrInfo_475_; lean_object* v_defEqI_476_; lean_object* v_extensions_477_; lean_object* v_issues_478_; lean_object* v_canon_479_; lean_object* v_instanceOverrides_480_; uint8_t v_debug_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_493_; 
v___x_467_ = lean_st_ref_take(v___y_446_);
v_share_468_ = lean_ctor_get(v___x_467_, 0);
v_maxFVar_469_ = lean_ctor_get(v___x_467_, 1);
v_proofInstInfo_470_ = lean_ctor_get(v___x_467_, 2);
v_proofInstInfoFVar_471_ = lean_ctor_get(v___x_467_, 3);
v_letValue_472_ = lean_ctor_get(v___x_467_, 4);
v_inferType_473_ = lean_ctor_get(v___x_467_, 5);
v_getLevel_474_ = lean_ctor_get(v___x_467_, 6);
v_congrInfo_475_ = lean_ctor_get(v___x_467_, 7);
v_defEqI_476_ = lean_ctor_get(v___x_467_, 8);
v_extensions_477_ = lean_ctor_get(v___x_467_, 9);
v_issues_478_ = lean_ctor_get(v___x_467_, 10);
v_canon_479_ = lean_ctor_get(v___x_467_, 11);
v_instanceOverrides_480_ = lean_ctor_get(v___x_467_, 12);
v_debug_481_ = lean_ctor_get_uint8(v___x_467_, sizeof(void*)*13);
v_isSharedCheck_493_ = !lean_is_exclusive(v___x_467_);
if (v_isSharedCheck_493_ == 0)
{
v___x_483_ = v___x_467_;
v_isShared_484_ = v_isSharedCheck_493_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_instanceOverrides_480_);
lean_inc(v_canon_479_);
lean_inc(v_issues_478_);
lean_inc(v_extensions_477_);
lean_inc(v_defEqI_476_);
lean_inc(v_congrInfo_475_);
lean_inc(v_getLevel_474_);
lean_inc(v_inferType_473_);
lean_inc(v_letValue_472_);
lean_inc(v_proofInstInfoFVar_471_);
lean_inc(v_proofInstInfo_470_);
lean_inc(v_maxFVar_469_);
lean_inc(v_share_468_);
lean_dec(v___x_467_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_493_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___x_485_; lean_object* v___x_487_; 
lean_inc(v_a_463_);
v___x_485_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_469_, v_e_403_, v_a_463_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 1, v___x_485_);
v___x_487_ = v___x_483_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_share_468_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_492_, 2, v_proofInstInfo_470_);
lean_ctor_set(v_reuseFailAlloc_492_, 3, v_proofInstInfoFVar_471_);
lean_ctor_set(v_reuseFailAlloc_492_, 4, v_letValue_472_);
lean_ctor_set(v_reuseFailAlloc_492_, 5, v_inferType_473_);
lean_ctor_set(v_reuseFailAlloc_492_, 6, v_getLevel_474_);
lean_ctor_set(v_reuseFailAlloc_492_, 7, v_congrInfo_475_);
lean_ctor_set(v_reuseFailAlloc_492_, 8, v_defEqI_476_);
lean_ctor_set(v_reuseFailAlloc_492_, 9, v_extensions_477_);
lean_ctor_set(v_reuseFailAlloc_492_, 10, v_issues_478_);
lean_ctor_set(v_reuseFailAlloc_492_, 11, v_canon_479_);
lean_ctor_set(v_reuseFailAlloc_492_, 12, v_instanceOverrides_480_);
lean_ctor_set_uint8(v_reuseFailAlloc_492_, sizeof(void*)*13, v_debug_481_);
v___x_487_ = v_reuseFailAlloc_492_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
lean_object* v___x_488_; lean_object* v___x_490_; 
v___x_488_ = lean_st_ref_put(v___y_446_, v___x_487_);
if (v_isShared_466_ == 0)
{
v___x_490_ = v___x_465_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v_a_463_);
v___x_490_ = v_reuseFailAlloc_491_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
return v___x_490_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_403_);
return v___x_462_;
}
}
else
{
lean_dec(v_a_459_);
lean_dec_ref(v_e_403_);
return v___x_460_;
}
}
else
{
lean_dec_ref(v___y_439_);
lean_dec_ref(v_e_403_);
return v___x_458_;
}
}
}
v___jp_495_:
{
uint8_t v___x_504_; 
v___x_504_ = l_Lean_Expr_hasFVar(v_e_403_);
if (v___x_504_ == 0)
{
uint8_t v___x_505_; 
v___x_505_ = l_Lean_Expr_hasMVar(v_e_403_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; lean_object* v___x_507_; 
lean_dec_ref(v_b_497_);
lean_dec_ref(v_d_496_);
lean_dec_ref(v_e_403_);
v___x_506_ = lean_box(0);
v___x_507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
return v___x_507_;
}
else
{
v___y_439_ = v_b_497_;
v___y_440_ = v___y_503_;
v___y_441_ = v___y_502_;
v___y_442_ = v___y_500_;
v___y_443_ = v___y_498_;
v___y_444_ = v_d_496_;
v___y_445_ = v___y_501_;
v___y_446_ = v___y_499_;
goto v___jp_438_;
}
}
else
{
v___y_439_ = v_b_497_;
v___y_440_ = v___y_503_;
v___y_441_ = v___y_502_;
v___y_442_ = v___y_500_;
v___y_443_ = v___y_498_;
v___y_444_ = v_d_496_;
v___y_445_ = v___y_501_;
v___y_446_ = v___y_499_;
goto v___jp_438_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMaxFVar_x3f___boxed(lean_object* v_e_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_e_776_, v_a_777_, v_a_778_, v_a_779_, v_a_780_, v_a_781_, v_a_782_);
lean_dec(v_a_782_);
lean_dec_ref(v_a_781_);
lean_dec(v_a_780_);
lean_dec_ref(v_a_779_);
lean_dec(v_a_778_);
lean_dec_ref(v_a_777_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0(lean_object* v_00_u03b2_785_, lean_object* v_x_786_, lean_object* v_x_787_){
_start:
{
lean_object* v___x_788_; 
v___x_788_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_x_786_, v_x_787_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___boxed(lean_object* v_00_u03b2_789_, lean_object* v_x_790_, lean_object* v_x_791_){
_start:
{
lean_object* v_res_792_; 
v_res_792_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0(v_00_u03b2_789_, v_x_790_, v_x_791_);
lean_dec_ref(v_x_791_);
lean_dec_ref(v_x_790_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1(lean_object* v_00_u03b2_793_, lean_object* v_x_794_, lean_object* v_x_795_, lean_object* v_x_796_){
_start:
{
lean_object* v___x_797_; 
v___x_797_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_x_794_, v_x_795_, v_x_796_);
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0(lean_object* v_00_u03b2_798_, lean_object* v_x_799_, size_t v_x_800_, lean_object* v_x_801_){
_start:
{
lean_object* v___x_802_; 
v___x_802_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(v_x_799_, v_x_800_, v_x_801_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_803_, lean_object* v_x_804_, lean_object* v_x_805_, lean_object* v_x_806_){
_start:
{
size_t v_x_4880__boxed_807_; lean_object* v_res_808_; 
v_x_4880__boxed_807_ = lean_unbox_usize(v_x_805_);
lean_dec(v_x_805_);
v_res_808_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0(v_00_u03b2_803_, v_x_804_, v_x_4880__boxed_807_, v_x_806_);
lean_dec_ref(v_x_806_);
lean_dec_ref(v_x_804_);
return v_res_808_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2(lean_object* v_00_u03b2_809_, lean_object* v_x_810_, size_t v_x_811_, size_t v_x_812_, lean_object* v_x_813_, lean_object* v_x_814_){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_x_810_, v_x_811_, v_x_812_, v_x_813_, v_x_814_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___boxed(lean_object* v_00_u03b2_816_, lean_object* v_x_817_, lean_object* v_x_818_, lean_object* v_x_819_, lean_object* v_x_820_, lean_object* v_x_821_){
_start:
{
size_t v_x_4891__boxed_822_; size_t v_x_4892__boxed_823_; lean_object* v_res_824_; 
v_x_4891__boxed_822_ = lean_unbox_usize(v_x_818_);
lean_dec(v_x_818_);
v_x_4892__boxed_823_ = lean_unbox_usize(v_x_819_);
lean_dec(v_x_819_);
v_res_824_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2(v_00_u03b2_816_, v_x_817_, v_x_4891__boxed_822_, v_x_4892__boxed_823_, v_x_820_, v_x_821_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_825_, lean_object* v_keys_826_, lean_object* v_vals_827_, lean_object* v_heq_828_, lean_object* v_k_829_, lean_object* v_miss_830_, size_t v_i_831_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(v_keys_826_, v_vals_827_, v_k_829_, v_miss_830_, v_i_831_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_833_, lean_object* v_keys_834_, lean_object* v_vals_835_, lean_object* v_heq_836_, lean_object* v_k_837_, lean_object* v_miss_838_, lean_object* v_i_839_){
_start:
{
size_t v_i_boxed_840_; lean_object* v_res_841_; 
v_i_boxed_840_ = lean_unbox_usize(v_i_839_);
lean_dec(v_i_839_);
v_res_841_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2(v_00_u03b2_833_, v_keys_834_, v_vals_835_, v_heq_836_, v_k_837_, v_miss_838_, v_i_boxed_840_);
lean_dec(v_miss_838_);
lean_dec_ref(v_k_837_);
lean_dec_ref(v_vals_835_);
lean_dec_ref(v_keys_834_);
return v_res_841_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_842_, lean_object* v_n_843_, lean_object* v_k_844_, lean_object* v_v_845_){
_start:
{
lean_object* v___x_846_; 
v___x_846_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5___redArg(v_n_843_, v_k_844_, v_v_845_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6(lean_object* v_00_u03b2_847_, size_t v_depth_848_, lean_object* v_keys_849_, lean_object* v_vals_850_, lean_object* v_heq_851_, lean_object* v_i_852_, lean_object* v_entries_853_){
_start:
{
lean_object* v___x_854_; 
v___x_854_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(v_depth_848_, v_keys_849_, v_vals_850_, v_i_852_, v_entries_853_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___boxed(lean_object* v_00_u03b2_855_, lean_object* v_depth_856_, lean_object* v_keys_857_, lean_object* v_vals_858_, lean_object* v_heq_859_, lean_object* v_i_860_, lean_object* v_entries_861_){
_start:
{
size_t v_depth_boxed_862_; lean_object* v_res_863_; 
v_depth_boxed_862_ = lean_unbox_usize(v_depth_856_);
lean_dec(v_depth_856_);
v_res_863_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6(v_00_u03b2_855_, v_depth_boxed_862_, v_keys_857_, v_vals_858_, v_heq_859_, v_i_860_, v_entries_861_);
lean_dec_ref(v_vals_858_);
lean_dec_ref(v_keys_857_);
return v_res_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6(lean_object* v_00_u03b2_864_, lean_object* v_x_865_, lean_object* v_x_866_, lean_object* v_x_867_, lean_object* v_x_868_){
_start:
{
lean_object* v___x_869_; 
v___x_869_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6___redArg(v_x_865_, v_x_866_, v_x_867_, v_x_868_);
return v___x_869_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_MaxFVar(uint8_t builtin) {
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
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_MaxFVar(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_MaxFVar(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_MaxFVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_MaxFVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_MaxFVar(builtin);
}
#ifdef __cplusplus
}
#endif
