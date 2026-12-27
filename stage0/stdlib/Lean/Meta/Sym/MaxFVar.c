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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_169_, lean_object* v_vals_170_, lean_object* v_i_171_, lean_object* v_k_172_){
_start:
{
lean_object* v___x_173_; uint8_t v___x_174_; 
v___x_173_ = lean_array_get_size(v_keys_169_);
v___x_174_ = lean_nat_dec_lt(v_i_171_, v___x_173_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; 
lean_dec(v_i_171_);
v___x_175_ = lean_box(0);
return v___x_175_;
}
else
{
lean_object* v_k_x27_176_; size_t v___x_177_; size_t v___x_178_; uint8_t v___x_179_; 
v_k_x27_176_ = lean_array_fget_borrowed(v_keys_169_, v_i_171_);
v___x_177_ = lean_ptr_addr(v_k_172_);
v___x_178_ = lean_ptr_addr(v_k_x27_176_);
v___x_179_ = lean_usize_dec_eq(v___x_177_, v___x_178_);
if (v___x_179_ == 0)
{
lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_180_ = lean_unsigned_to_nat(1u);
v___x_181_ = lean_nat_add(v_i_171_, v___x_180_);
lean_dec(v_i_171_);
v_i_171_ = v___x_181_;
goto _start;
}
else
{
lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_183_ = lean_array_fget_borrowed(v_vals_170_, v_i_171_);
lean_dec(v_i_171_);
lean_inc(v___x_183_);
v___x_184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_184_, 0, v___x_183_);
return v___x_184_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_185_, lean_object* v_vals_186_, lean_object* v_i_187_, lean_object* v_k_188_){
_start:
{
lean_object* v_res_189_; 
v_res_189_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(v_keys_185_, v_vals_186_, v_i_187_, v_k_188_);
lean_dec_ref(v_k_188_);
lean_dec_ref(v_vals_186_);
lean_dec_ref(v_keys_185_);
return v_res_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(lean_object* v_x_190_, size_t v_x_191_, lean_object* v_x_192_){
_start:
{
if (lean_ptr_tag(v_x_190_) == 0)
{
lean_object* v_es_193_; lean_object* v___x_194_; size_t v___x_195_; size_t v___x_196_; lean_object* v_j_197_; lean_object* v___x_198_; 
v_es_193_ = lean_ctor_get(v_x_190_, 0);
v___x_194_ = lean_box(2);
v___x_195_ = ((size_t)31ULL);
v___x_196_ = lean_usize_land(v_x_191_, v___x_195_);
v_j_197_ = lean_usize_to_nat(v___x_196_);
v___x_198_ = lean_array_get_borrowed(v___x_194_, v_es_193_, v_j_197_);
lean_dec(v_j_197_);
switch(lean_obj_tag(v___x_198_))
{
case 0:
{
lean_object* v_key_199_; lean_object* v_val_200_; size_t v___x_201_; size_t v___x_202_; uint8_t v___x_203_; 
v_key_199_ = lean_ctor_get(v___x_198_, 0);
v_val_200_ = lean_ctor_get(v___x_198_, 1);
v___x_201_ = lean_ptr_addr(v_x_192_);
v___x_202_ = lean_ptr_addr(v_key_199_);
v___x_203_ = lean_usize_dec_eq(v___x_201_, v___x_202_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; 
v___x_204_ = lean_box(0);
return v___x_204_;
}
else
{
lean_object* v___x_205_; 
lean_inc(v_val_200_);
v___x_205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_205_, 0, v_val_200_);
return v___x_205_;
}
}
case 1:
{
lean_object* v_node_206_; size_t v___x_207_; size_t v___x_208_; 
v_node_206_ = lean_ctor_get(v___x_198_, 0);
v___x_207_ = ((size_t)5ULL);
v___x_208_ = lean_usize_shift_right(v_x_191_, v___x_207_);
v_x_190_ = v_node_206_;
v_x_191_ = v___x_208_;
goto _start;
}
default: 
{
lean_object* v___x_210_; 
v___x_210_ = lean_box(0);
return v___x_210_;
}
}
}
else
{
lean_object* v_ks_211_; lean_object* v_vs_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v_ks_211_ = lean_ctor_get(v_x_190_, 0);
v_vs_212_ = lean_ctor_get(v_x_190_, 1);
v___x_213_ = lean_unsigned_to_nat(0u);
v___x_214_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(v_ks_211_, v_vs_212_, v___x_213_, v_x_192_);
return v___x_214_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_215_, lean_object* v_x_216_, lean_object* v_x_217_){
_start:
{
size_t v_x_3917__boxed_218_; lean_object* v_res_219_; 
v_x_3917__boxed_218_ = lean_unbox_usize(v_x_216_);
lean_dec(v_x_216_);
v_res_219_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(v_x_215_, v_x_3917__boxed_218_, v_x_217_);
lean_dec_ref(v_x_217_);
lean_dec_ref(v_x_215_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(lean_object* v_x_220_, lean_object* v_x_221_){
_start:
{
size_t v___x_222_; size_t v___x_223_; size_t v___x_224_; uint64_t v___x_225_; size_t v___x_226_; lean_object* v___x_227_; 
v___x_222_ = lean_ptr_addr(v_x_221_);
v___x_223_ = ((size_t)3ULL);
v___x_224_ = lean_usize_shift_right(v___x_222_, v___x_223_);
v___x_225_ = lean_usize_to_uint64(v___x_224_);
v___x_226_ = lean_uint64_to_usize(v___x_225_);
v___x_227_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(v_x_220_, v___x_226_, v_x_221_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg___boxed(lean_object* v_x_228_, lean_object* v_x_229_){
_start:
{
lean_object* v_res_230_; 
v_res_230_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_x_228_, v_x_229_);
lean_dec_ref(v_x_229_);
lean_dec_ref(v_x_228_);
return v_res_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6___redArg(lean_object* v_x_231_, lean_object* v_x_232_, lean_object* v_x_233_, lean_object* v_x_234_){
_start:
{
lean_object* v_ks_235_; lean_object* v_vs_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_262_; 
v_ks_235_ = lean_ctor_get(v_x_231_, 0);
v_vs_236_ = lean_ctor_get(v_x_231_, 1);
v_isSharedCheck_262_ = !lean_is_exclusive(v_x_231_);
if (v_isSharedCheck_262_ == 0)
{
v___x_238_ = v_x_231_;
v_isShared_239_ = v_isSharedCheck_262_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_vs_236_);
lean_inc(v_ks_235_);
lean_dec(v_x_231_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_262_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___x_240_; uint8_t v___x_241_; 
v___x_240_ = lean_array_get_size(v_ks_235_);
v___x_241_ = lean_nat_dec_lt(v_x_232_, v___x_240_);
if (v___x_241_ == 0)
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_245_; 
lean_dec(v_x_232_);
v___x_242_ = lean_array_push(v_ks_235_, v_x_233_);
v___x_243_ = lean_array_push(v_vs_236_, v_x_234_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 1, v___x_243_);
lean_ctor_set(v___x_238_, 0, v___x_242_);
v___x_245_ = v___x_238_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_242_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v___x_243_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
else
{
lean_object* v_k_x27_247_; size_t v___x_248_; size_t v___x_249_; uint8_t v___x_250_; 
v_k_x27_247_ = lean_array_fget_borrowed(v_ks_235_, v_x_232_);
v___x_248_ = lean_ptr_addr(v_x_233_);
v___x_249_ = lean_ptr_addr(v_k_x27_247_);
v___x_250_ = lean_usize_dec_eq(v___x_248_, v___x_249_);
if (v___x_250_ == 0)
{
lean_object* v___x_252_; 
if (v_isShared_239_ == 0)
{
v___x_252_ = v___x_238_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v_ks_235_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_vs_236_);
v___x_252_ = v_reuseFailAlloc_256_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_253_ = lean_unsigned_to_nat(1u);
v___x_254_ = lean_nat_add(v_x_232_, v___x_253_);
lean_dec(v_x_232_);
v_x_231_ = v___x_252_;
v_x_232_ = v___x_254_;
goto _start;
}
}
else
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_260_; 
v___x_257_ = lean_array_fset(v_ks_235_, v_x_232_, v_x_233_);
v___x_258_ = lean_array_fset(v_vs_236_, v_x_232_, v_x_234_);
lean_dec(v_x_232_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 1, v___x_258_);
lean_ctor_set(v___x_238_, 0, v___x_257_);
v___x_260_ = v___x_238_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_261_, 1, v___x_258_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
return v___x_260_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5___redArg(lean_object* v_n_263_, lean_object* v_k_264_, lean_object* v_v_265_){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_266_ = lean_unsigned_to_nat(0u);
v___x_267_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6___redArg(v_n_263_, v___x_266_, v_k_264_, v_v_265_);
return v___x_267_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_268_; 
v___x_268_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(lean_object* v_x_269_, size_t v_x_270_, size_t v_x_271_, lean_object* v_x_272_, lean_object* v_x_273_){
_start:
{
if (lean_ptr_tag(v_x_269_) == 0)
{
lean_object* v_es_274_; size_t v___x_275_; size_t v___x_276_; lean_object* v_j_277_; lean_object* v___x_278_; uint8_t v___x_279_; 
v_es_274_ = lean_ctor_get(v_x_269_, 0);
v___x_275_ = ((size_t)31ULL);
v___x_276_ = lean_usize_land(v_x_270_, v___x_275_);
v_j_277_ = lean_usize_to_nat(v___x_276_);
v___x_278_ = lean_array_get_size(v_es_274_);
v___x_279_ = lean_nat_dec_lt(v_j_277_, v___x_278_);
if (v___x_279_ == 0)
{
lean_dec(v_j_277_);
lean_dec(v_x_273_);
lean_dec_ref(v_x_272_);
return v_x_269_;
}
else
{
lean_object* v___x_281_; uint8_t v_isShared_282_; uint8_t v_isSharedCheck_321_; 
lean_inc_ref(v_es_274_);
v_isSharedCheck_321_ = !lean_is_exclusive(v_x_269_);
if (v_isSharedCheck_321_ == 0)
{
lean_object* v_unused_322_; 
v_unused_322_ = lean_ctor_get(v_x_269_, 0);
lean_dec(v_unused_322_);
v___x_281_ = v_x_269_;
v_isShared_282_ = v_isSharedCheck_321_;
goto v_resetjp_280_;
}
else
{
lean_dec(v_x_269_);
v___x_281_ = lean_box(0);
v_isShared_282_ = v_isSharedCheck_321_;
goto v_resetjp_280_;
}
v_resetjp_280_:
{
lean_object* v_xs_283_; lean_object* v_v_284_; lean_object* v___x_285_; lean_object* v_xs_x27_286_; lean_object* v___y_288_; 
v_xs_283_ = lean_ensure_exclusive_array(v_es_274_);
v_v_284_ = lean_array_fget_borrowed(v_xs_283_, v_j_277_);
v___x_285_ = lean_box(0);
v_xs_x27_286_ = lean_array_fset_exclusive_no_dec(v_xs_283_, v_j_277_, v___x_285_);
switch(lean_obj_tag(v_v_284_))
{
case 0:
{
lean_object* v_key_293_; lean_object* v_val_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_306_; 
v_key_293_ = lean_ctor_get(v_v_284_, 0);
v_val_294_ = lean_ctor_get(v_v_284_, 1);
v_isSharedCheck_306_ = !lean_is_exclusive(v_v_284_);
if (v_isSharedCheck_306_ == 0)
{
v___x_296_ = v_v_284_;
v_isShared_297_ = v_isSharedCheck_306_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_val_294_);
lean_inc(v_key_293_);
lean_dec(v_v_284_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_306_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
size_t v___x_298_; size_t v___x_299_; uint8_t v___x_300_; 
v___x_298_ = lean_ptr_addr(v_x_272_);
v___x_299_ = lean_ptr_addr(v_key_293_);
v___x_300_ = lean_usize_dec_eq(v___x_298_, v___x_299_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; lean_object* v___x_302_; 
lean_del_object(v___x_296_);
v___x_301_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_293_, v_val_294_, v_x_272_, v_x_273_);
v___x_302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_302_, 0, v___x_301_);
v___y_288_ = v___x_302_;
goto v___jp_287_;
}
else
{
lean_object* v___x_304_; 
lean_dec(v_val_294_);
lean_dec(v_key_293_);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 1, v_x_273_);
lean_ctor_set(v___x_296_, 0, v_x_272_);
v___x_304_ = v___x_296_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v_x_272_);
lean_ctor_set(v_reuseFailAlloc_305_, 1, v_x_273_);
v___x_304_ = v_reuseFailAlloc_305_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
v___y_288_ = v___x_304_;
goto v___jp_287_;
}
}
}
}
case 1:
{
lean_object* v_node_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_319_; 
v_node_307_ = lean_ctor_get(v_v_284_, 0);
v_isSharedCheck_319_ = !lean_is_exclusive(v_v_284_);
if (v_isSharedCheck_319_ == 0)
{
v___x_309_ = v_v_284_;
v_isShared_310_ = v_isSharedCheck_319_;
goto v_resetjp_308_;
}
else
{
lean_inc(v_node_307_);
lean_dec(v_v_284_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_319_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
size_t v___x_311_; size_t v___x_312_; size_t v___x_313_; size_t v___x_314_; lean_object* v___x_315_; lean_object* v___x_317_; 
v___x_311_ = ((size_t)5ULL);
v___x_312_ = lean_usize_shift_right(v_x_270_, v___x_311_);
v___x_313_ = ((size_t)1ULL);
v___x_314_ = lean_usize_add(v_x_271_, v___x_313_);
v___x_315_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_node_307_, v___x_312_, v___x_314_, v_x_272_, v_x_273_);
if (v_isShared_310_ == 0)
{
lean_ctor_set(v___x_309_, 0, v___x_315_);
v___x_317_ = v___x_309_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v___x_315_);
v___x_317_ = v_reuseFailAlloc_318_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
v___y_288_ = v___x_317_;
goto v___jp_287_;
}
}
}
default: 
{
lean_object* v___x_320_; 
v___x_320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_320_, 0, v_x_272_);
lean_ctor_set(v___x_320_, 1, v_x_273_);
v___y_288_ = v___x_320_;
goto v___jp_287_;
}
}
v___jp_287_:
{
lean_object* v___x_289_; lean_object* v___x_291_; 
v___x_289_ = lean_array_fset(v_xs_x27_286_, v_j_277_, v___y_288_);
lean_dec(v_j_277_);
if (v_isShared_282_ == 0)
{
lean_ctor_set(v___x_281_, 0, v___x_289_);
v___x_291_ = v___x_281_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v___x_289_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
return v___x_291_;
}
}
}
}
}
else
{
lean_object* v_ks_323_; lean_object* v_vs_324_; lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_342_; 
v_ks_323_ = lean_ctor_get(v_x_269_, 0);
v_vs_324_ = lean_ctor_get(v_x_269_, 1);
v_isSharedCheck_342_ = !lean_is_exclusive(v_x_269_);
if (v_isSharedCheck_342_ == 0)
{
v___x_326_ = v_x_269_;
v_isShared_327_ = v_isSharedCheck_342_;
goto v_resetjp_325_;
}
else
{
lean_inc(v_vs_324_);
lean_inc(v_ks_323_);
lean_dec(v_x_269_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_342_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v___x_329_; 
if (v_isShared_327_ == 0)
{
v___x_329_ = v___x_326_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_ks_323_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v_vs_324_);
v___x_329_ = v_reuseFailAlloc_341_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
lean_object* v_newNode_330_; size_t v___x_331_; uint8_t v___x_332_; 
v_newNode_330_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5___redArg(v___x_329_, v_x_272_, v_x_273_);
v___x_331_ = ((size_t)7ULL);
v___x_332_ = lean_usize_dec_le(v___x_331_, v_x_271_);
if (v___x_332_ == 0)
{
lean_object* v___x_333_; lean_object* v___x_334_; uint8_t v___x_335_; 
v___x_333_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_330_);
v___x_334_ = lean_unsigned_to_nat(4u);
v___x_335_ = lean_nat_dec_lt(v___x_333_, v___x_334_);
lean_dec(v___x_333_);
if (v___x_335_ == 0)
{
lean_object* v_ks_336_; lean_object* v_vs_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v_ks_336_ = lean_ctor_get(v_newNode_330_, 0);
lean_inc_ref(v_ks_336_);
v_vs_337_ = lean_ctor_get(v_newNode_330_, 1);
lean_inc_ref(v_vs_337_);
lean_dec_ref(v_newNode_330_);
v___x_338_ = lean_unsigned_to_nat(0u);
v___x_339_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0);
v___x_340_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(v_x_271_, v_ks_336_, v_vs_337_, v___x_338_, v___x_339_);
lean_dec_ref(v_vs_337_);
lean_dec_ref(v_ks_336_);
return v___x_340_;
}
else
{
return v_newNode_330_;
}
}
else
{
return v_newNode_330_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(size_t v_depth_343_, lean_object* v_keys_344_, lean_object* v_vals_345_, lean_object* v_i_346_, lean_object* v_entries_347_){
_start:
{
lean_object* v___x_348_; uint8_t v___x_349_; 
v___x_348_ = lean_array_get_size(v_keys_344_);
v___x_349_ = lean_nat_dec_lt(v_i_346_, v___x_348_);
if (v___x_349_ == 0)
{
lean_dec(v_i_346_);
return v_entries_347_;
}
else
{
lean_object* v_k_350_; lean_object* v_v_351_; size_t v___x_352_; size_t v___x_353_; size_t v___x_354_; uint64_t v___x_355_; size_t v_h_356_; size_t v___x_357_; lean_object* v___x_358_; size_t v___x_359_; size_t v___x_360_; size_t v___x_361_; size_t v_h_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v_k_350_ = lean_array_fget_borrowed(v_keys_344_, v_i_346_);
v_v_351_ = lean_array_fget_borrowed(v_vals_345_, v_i_346_);
v___x_352_ = lean_ptr_addr(v_k_350_);
v___x_353_ = ((size_t)3ULL);
v___x_354_ = lean_usize_shift_right(v___x_352_, v___x_353_);
v___x_355_ = lean_usize_to_uint64(v___x_354_);
v_h_356_ = lean_uint64_to_usize(v___x_355_);
v___x_357_ = ((size_t)5ULL);
v___x_358_ = lean_unsigned_to_nat(1u);
v___x_359_ = ((size_t)1ULL);
v___x_360_ = lean_usize_sub(v_depth_343_, v___x_359_);
v___x_361_ = lean_usize_mul(v___x_357_, v___x_360_);
v_h_362_ = lean_usize_shift_right(v_h_356_, v___x_361_);
v___x_363_ = lean_nat_add(v_i_346_, v___x_358_);
lean_dec(v_i_346_);
lean_inc(v_v_351_);
lean_inc(v_k_350_);
v___x_364_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_entries_347_, v_h_362_, v_depth_343_, v_k_350_, v_v_351_);
v_i_346_ = v___x_363_;
v_entries_347_ = v___x_364_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg___boxed(lean_object* v_depth_366_, lean_object* v_keys_367_, lean_object* v_vals_368_, lean_object* v_i_369_, lean_object* v_entries_370_){
_start:
{
size_t v_depth_boxed_371_; lean_object* v_res_372_; 
v_depth_boxed_371_ = lean_unbox_usize(v_depth_366_);
lean_dec(v_depth_366_);
v_res_372_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(v_depth_boxed_371_, v_keys_367_, v_vals_368_, v_i_369_, v_entries_370_);
lean_dec_ref(v_vals_368_);
lean_dec_ref(v_keys_367_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___boxed(lean_object* v_x_373_, lean_object* v_x_374_, lean_object* v_x_375_, lean_object* v_x_376_, lean_object* v_x_377_){
_start:
{
size_t v_x_4069__boxed_378_; size_t v_x_4070__boxed_379_; lean_object* v_res_380_; 
v_x_4069__boxed_378_ = lean_unbox_usize(v_x_374_);
lean_dec(v_x_374_);
v_x_4070__boxed_379_ = lean_unbox_usize(v_x_375_);
lean_dec(v_x_375_);
v_res_380_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_x_373_, v_x_4069__boxed_378_, v_x_4070__boxed_379_, v_x_376_, v_x_377_);
return v_res_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(lean_object* v_x_381_, lean_object* v_x_382_, lean_object* v_x_383_){
_start:
{
size_t v___x_384_; size_t v___x_385_; size_t v___x_386_; uint64_t v___x_387_; size_t v___x_388_; size_t v___x_389_; lean_object* v___x_390_; 
v___x_384_ = lean_ptr_addr(v_x_382_);
v___x_385_ = ((size_t)3ULL);
v___x_386_ = lean_usize_shift_right(v___x_384_, v___x_385_);
v___x_387_ = lean_usize_to_uint64(v___x_386_);
v___x_388_ = lean_uint64_to_usize(v___x_387_);
v___x_389_ = ((size_t)1ULL);
v___x_390_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_x_381_, v___x_388_, v___x_389_, v_x_382_, v_x_383_);
return v___x_390_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3(void){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; 
v___x_394_ = ((lean_object*)(l_Lean_Meta_Sym_getMaxFVar_x3f___closed__2));
v___x_395_ = lean_unsigned_to_nat(37u);
v___x_396_ = lean_unsigned_to_nat(52u);
v___x_397_ = ((lean_object*)(l_Lean_Meta_Sym_getMaxFVar_x3f___closed__1));
v___x_398_ = ((lean_object*)(l_Lean_Meta_Sym_getMaxFVar_x3f___closed__0));
v___x_399_ = l_mkPanicMessageWithDecl(v___x_398_, v___x_397_, v___x_396_, v___x_395_, v___x_394_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMaxFVar_x3f(lean_object* v_e_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
lean_object* v_a_409_; lean_object* v___y_436_; lean_object* v___y_437_; lean_object* v___y_438_; lean_object* v___y_439_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v___y_442_; lean_object* v___y_443_; lean_object* v_d_493_; lean_object* v_b_494_; lean_object* v___y_495_; lean_object* v___y_496_; lean_object* v___y_497_; lean_object* v___y_498_; lean_object* v___y_499_; lean_object* v___y_500_; 
switch(lean_ptr_tag(v_e_400_))
{
case 1:
{
lean_object* v_fvarId_505_; lean_object* v___x_506_; lean_object* v___x_507_; 
v_fvarId_505_ = lean_ctor_get(v_e_400_, 0);
lean_inc(v_fvarId_505_);
lean_dec_ref_known(v_e_400_, 1);
v___x_506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_506_, 0, v_fvarId_505_);
v___x_507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
return v___x_507_;
}
case 2:
{
lean_object* v_mvarId_508_; uint8_t v___x_548_; 
v_mvarId_508_ = lean_ctor_get(v_e_400_, 0);
v___x_548_ = l_Lean_Expr_hasFVar(v_e_400_);
if (v___x_548_ == 0)
{
uint8_t v___x_549_; 
v___x_549_ = l_Lean_Expr_hasMVar(v_e_400_);
if (v___x_549_ == 0)
{
lean_object* v___x_550_; lean_object* v___x_551_; 
lean_dec_ref_known(v_e_400_, 1);
v___x_550_ = lean_box(0);
v___x_551_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_551_, 0, v___x_550_);
return v___x_551_;
}
else
{
goto v___jp_509_;
}
}
else
{
goto v___jp_509_;
}
v___jp_509_:
{
lean_object* v___x_510_; lean_object* v_maxFVar_511_; lean_object* v___x_512_; 
v___x_510_ = lean_st_ref_get(v_a_402_);
v_maxFVar_511_ = lean_ctor_get(v___x_510_, 1);
lean_inc_ref(v_maxFVar_511_);
lean_dec(v___x_510_);
v___x_512_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_511_, v_e_400_);
lean_dec_ref(v_maxFVar_511_);
if (lean_obj_tag(v___x_512_) == 1)
{
lean_object* v_val_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_520_; 
lean_dec_ref_known(v_e_400_, 1);
v_val_513_ = lean_ctor_get(v___x_512_, 0);
v_isSharedCheck_520_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_520_ == 0)
{
v___x_515_ = v___x_512_;
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_val_513_);
lean_dec(v___x_512_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_518_; 
if (v_isShared_516_ == 0)
{
lean_ctor_set_tag(v___x_515_, 0);
v___x_518_ = v___x_515_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_val_513_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
}
else
{
lean_object* v___x_521_; 
lean_dec(v___x_512_);
lean_inc(v_mvarId_508_);
v___x_521_ = l_Lean_MVarId_getDecl(v_mvarId_508_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_521_) == 0)
{
lean_object* v_a_522_; lean_object* v_lctx_523_; lean_object* v_decls_524_; uint8_t v___x_525_; 
v_a_522_ = lean_ctor_get(v___x_521_, 0);
lean_inc(v_a_522_);
lean_dec_ref_known(v___x_521_, 1);
v_lctx_523_ = lean_ctor_get(v_a_522_, 1);
lean_inc_ref(v_lctx_523_);
lean_dec(v_a_522_);
v_decls_524_ = lean_ctor_get(v_lctx_523_, 1);
v___x_525_ = l_Lean_PersistentArray_isEmpty___redArg(v_decls_524_);
if (v___x_525_ == 0)
{
lean_object* v___x_526_; 
v___x_526_ = l_Lean_LocalContext_lastDecl(v_lctx_523_);
lean_dec_ref(v_lctx_523_);
if (lean_obj_tag(v___x_526_) == 1)
{
lean_object* v_val_527_; lean_object* v___x_529_; uint8_t v_isShared_530_; uint8_t v_isSharedCheck_535_; 
v_val_527_ = lean_ctor_get(v___x_526_, 0);
v_isSharedCheck_535_ = !lean_is_exclusive(v___x_526_);
if (v_isSharedCheck_535_ == 0)
{
v___x_529_ = v___x_526_;
v_isShared_530_ = v_isSharedCheck_535_;
goto v_resetjp_528_;
}
else
{
lean_inc(v_val_527_);
lean_dec(v___x_526_);
v___x_529_ = lean_box(0);
v_isShared_530_ = v_isSharedCheck_535_;
goto v_resetjp_528_;
}
v_resetjp_528_:
{
lean_object* v___x_531_; lean_object* v___x_533_; 
v___x_531_ = l_Lean_LocalDecl_fvarId(v_val_527_);
lean_dec(v_val_527_);
if (v_isShared_530_ == 0)
{
lean_ctor_set(v___x_529_, 0, v___x_531_);
v___x_533_ = v___x_529_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___x_531_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
v_a_409_ = v___x_533_;
goto v___jp_408_;
}
}
}
else
{
lean_object* v___x_536_; lean_object* v___x_537_; 
lean_dec(v___x_526_);
v___x_536_ = lean_obj_once(&l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3, &l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3_once, _init_l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3);
v___x_537_ = l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2(v___x_536_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_537_) == 0)
{
lean_object* v_a_538_; 
v_a_538_ = lean_ctor_get(v___x_537_, 0);
lean_inc(v_a_538_);
lean_dec_ref_known(v___x_537_, 1);
v_a_409_ = v_a_538_;
goto v___jp_408_;
}
else
{
lean_dec_ref_known(v_e_400_, 1);
return v___x_537_;
}
}
}
else
{
lean_object* v___x_539_; 
lean_dec_ref(v_lctx_523_);
v___x_539_ = lean_box(0);
v_a_409_ = v___x_539_;
goto v___jp_408_;
}
}
else
{
lean_object* v_a_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_547_; 
lean_dec_ref_known(v_e_400_, 1);
v_a_540_ = lean_ctor_get(v___x_521_, 0);
v_isSharedCheck_547_ = !lean_is_exclusive(v___x_521_);
if (v_isSharedCheck_547_ == 0)
{
v___x_542_ = v___x_521_;
v_isShared_543_ = v_isSharedCheck_547_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_a_540_);
lean_dec(v___x_521_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_547_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v___x_545_; 
if (v_isShared_543_ == 0)
{
v___x_545_ = v___x_542_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v_a_540_);
v___x_545_ = v_reuseFailAlloc_546_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
return v___x_545_;
}
}
}
}
}
}
case 5:
{
lean_object* v_fn_552_; lean_object* v_arg_553_; uint8_t v___x_603_; 
v_fn_552_ = lean_ctor_get(v_e_400_, 0);
v_arg_553_ = lean_ctor_get(v_e_400_, 1);
v___x_603_ = l_Lean_Expr_hasFVar(v_e_400_);
if (v___x_603_ == 0)
{
uint8_t v___x_604_; 
v___x_604_ = l_Lean_Expr_hasMVar(v_e_400_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; lean_object* v___x_606_; 
lean_dec_ref_known(v_e_400_, 2);
v___x_605_ = lean_box(0);
v___x_606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_606_, 0, v___x_605_);
return v___x_606_;
}
else
{
goto v___jp_554_;
}
}
else
{
goto v___jp_554_;
}
v___jp_554_:
{
lean_object* v___x_555_; lean_object* v_maxFVar_556_; lean_object* v___x_557_; 
v___x_555_ = lean_st_ref_get(v_a_402_);
v_maxFVar_556_ = lean_ctor_get(v___x_555_, 1);
lean_inc_ref(v_maxFVar_556_);
lean_dec(v___x_555_);
v___x_557_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_556_, v_e_400_);
lean_dec_ref(v_maxFVar_556_);
if (lean_obj_tag(v___x_557_) == 1)
{
lean_object* v_val_558_; lean_object* v___x_560_; uint8_t v_isShared_561_; uint8_t v_isSharedCheck_565_; 
lean_dec_ref_known(v_e_400_, 2);
v_val_558_ = lean_ctor_get(v___x_557_, 0);
v_isSharedCheck_565_ = !lean_is_exclusive(v___x_557_);
if (v_isSharedCheck_565_ == 0)
{
v___x_560_ = v___x_557_;
v_isShared_561_ = v_isSharedCheck_565_;
goto v_resetjp_559_;
}
else
{
lean_inc(v_val_558_);
lean_dec(v___x_557_);
v___x_560_ = lean_box(0);
v_isShared_561_ = v_isSharedCheck_565_;
goto v_resetjp_559_;
}
v_resetjp_559_:
{
lean_object* v___x_563_; 
if (v_isShared_561_ == 0)
{
lean_ctor_set_tag(v___x_560_, 0);
v___x_563_ = v___x_560_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_564_; 
v_reuseFailAlloc_564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_564_, 0, v_val_558_);
v___x_563_ = v_reuseFailAlloc_564_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
return v___x_563_;
}
}
}
else
{
lean_object* v___x_566_; 
lean_dec(v___x_557_);
lean_inc_ref(v_fn_552_);
v___x_566_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_fn_552_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_566_) == 0)
{
lean_object* v_a_567_; lean_object* v___x_568_; 
v_a_567_ = lean_ctor_get(v___x_566_, 0);
lean_inc(v_a_567_);
lean_dec_ref_known(v___x_566_, 1);
lean_inc_ref(v_arg_553_);
v___x_568_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_arg_553_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_568_) == 0)
{
lean_object* v_a_569_; lean_object* v___x_570_; 
v_a_569_ = lean_ctor_get(v___x_568_, 0);
lean_inc(v_a_569_);
lean_dec_ref_known(v___x_568_, 1);
v___x_570_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_a_567_, v_a_569_, v_a_403_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_570_) == 0)
{
lean_object* v_a_571_; lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_602_; 
v_a_571_ = lean_ctor_get(v___x_570_, 0);
v_isSharedCheck_602_ = !lean_is_exclusive(v___x_570_);
if (v_isSharedCheck_602_ == 0)
{
v___x_573_ = v___x_570_;
v_isShared_574_ = v_isSharedCheck_602_;
goto v_resetjp_572_;
}
else
{
lean_inc(v_a_571_);
lean_dec(v___x_570_);
v___x_573_ = lean_box(0);
v_isShared_574_ = v_isSharedCheck_602_;
goto v_resetjp_572_;
}
v_resetjp_572_:
{
lean_object* v___x_575_; lean_object* v_share_576_; lean_object* v_maxFVar_577_; lean_object* v_proofInstInfo_578_; lean_object* v_proofInstInfoFVar_579_; lean_object* v_letValue_580_; lean_object* v_inferType_581_; lean_object* v_getLevel_582_; lean_object* v_congrInfo_583_; lean_object* v_defEqI_584_; lean_object* v_extensions_585_; lean_object* v_issues_586_; lean_object* v_canon_587_; lean_object* v_instanceOverrides_588_; uint8_t v_debug_589_; lean_object* v___x_591_; uint8_t v_isShared_592_; uint8_t v_isSharedCheck_601_; 
v___x_575_ = lean_st_ref_take(v_a_402_);
v_share_576_ = lean_ctor_get(v___x_575_, 0);
v_maxFVar_577_ = lean_ctor_get(v___x_575_, 1);
v_proofInstInfo_578_ = lean_ctor_get(v___x_575_, 2);
v_proofInstInfoFVar_579_ = lean_ctor_get(v___x_575_, 3);
v_letValue_580_ = lean_ctor_get(v___x_575_, 4);
v_inferType_581_ = lean_ctor_get(v___x_575_, 5);
v_getLevel_582_ = lean_ctor_get(v___x_575_, 6);
v_congrInfo_583_ = lean_ctor_get(v___x_575_, 7);
v_defEqI_584_ = lean_ctor_get(v___x_575_, 8);
v_extensions_585_ = lean_ctor_get(v___x_575_, 9);
v_issues_586_ = lean_ctor_get(v___x_575_, 10);
v_canon_587_ = lean_ctor_get(v___x_575_, 11);
v_instanceOverrides_588_ = lean_ctor_get(v___x_575_, 12);
v_debug_589_ = lean_ctor_get_uint8(v___x_575_, sizeof(void*)*13);
v_isSharedCheck_601_ = !lean_is_exclusive(v___x_575_);
if (v_isSharedCheck_601_ == 0)
{
v___x_591_ = v___x_575_;
v_isShared_592_ = v_isSharedCheck_601_;
goto v_resetjp_590_;
}
else
{
lean_inc(v_instanceOverrides_588_);
lean_inc(v_canon_587_);
lean_inc(v_issues_586_);
lean_inc(v_extensions_585_);
lean_inc(v_defEqI_584_);
lean_inc(v_congrInfo_583_);
lean_inc(v_getLevel_582_);
lean_inc(v_inferType_581_);
lean_inc(v_letValue_580_);
lean_inc(v_proofInstInfoFVar_579_);
lean_inc(v_proofInstInfo_578_);
lean_inc(v_maxFVar_577_);
lean_inc(v_share_576_);
lean_dec(v___x_575_);
v___x_591_ = lean_box(0);
v_isShared_592_ = v_isSharedCheck_601_;
goto v_resetjp_590_;
}
v_resetjp_590_:
{
lean_object* v___x_593_; lean_object* v___x_595_; 
lean_inc(v_a_571_);
v___x_593_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_577_, v_e_400_, v_a_571_);
if (v_isShared_592_ == 0)
{
lean_ctor_set(v___x_591_, 1, v___x_593_);
v___x_595_ = v___x_591_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_600_; 
v_reuseFailAlloc_600_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_600_, 0, v_share_576_);
lean_ctor_set(v_reuseFailAlloc_600_, 1, v___x_593_);
lean_ctor_set(v_reuseFailAlloc_600_, 2, v_proofInstInfo_578_);
lean_ctor_set(v_reuseFailAlloc_600_, 3, v_proofInstInfoFVar_579_);
lean_ctor_set(v_reuseFailAlloc_600_, 4, v_letValue_580_);
lean_ctor_set(v_reuseFailAlloc_600_, 5, v_inferType_581_);
lean_ctor_set(v_reuseFailAlloc_600_, 6, v_getLevel_582_);
lean_ctor_set(v_reuseFailAlloc_600_, 7, v_congrInfo_583_);
lean_ctor_set(v_reuseFailAlloc_600_, 8, v_defEqI_584_);
lean_ctor_set(v_reuseFailAlloc_600_, 9, v_extensions_585_);
lean_ctor_set(v_reuseFailAlloc_600_, 10, v_issues_586_);
lean_ctor_set(v_reuseFailAlloc_600_, 11, v_canon_587_);
lean_ctor_set(v_reuseFailAlloc_600_, 12, v_instanceOverrides_588_);
lean_ctor_set_uint8(v_reuseFailAlloc_600_, sizeof(void*)*13, v_debug_589_);
v___x_595_ = v_reuseFailAlloc_600_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
lean_object* v___x_596_; lean_object* v___x_598_; 
v___x_596_ = lean_st_ref_put(v_a_402_, v___x_595_);
if (v_isShared_574_ == 0)
{
v___x_598_ = v___x_573_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_599_; 
v_reuseFailAlloc_599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_599_, 0, v_a_571_);
v___x_598_ = v_reuseFailAlloc_599_;
goto v_reusejp_597_;
}
v_reusejp_597_:
{
return v___x_598_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_400_, 2);
return v___x_570_;
}
}
else
{
lean_dec(v_a_567_);
lean_dec_ref_known(v_e_400_, 2);
return v___x_568_;
}
}
else
{
lean_dec_ref_known(v_e_400_, 2);
return v___x_566_;
}
}
}
}
case 6:
{
lean_object* v_binderType_607_; lean_object* v_body_608_; 
v_binderType_607_ = lean_ctor_get(v_e_400_, 1);
v_body_608_ = lean_ctor_get(v_e_400_, 2);
lean_inc_ref(v_body_608_);
lean_inc_ref(v_binderType_607_);
v_d_493_ = v_binderType_607_;
v_b_494_ = v_body_608_;
v___y_495_ = v_a_401_;
v___y_496_ = v_a_402_;
v___y_497_ = v_a_403_;
v___y_498_ = v_a_404_;
v___y_499_ = v_a_405_;
v___y_500_ = v_a_406_;
goto v___jp_492_;
}
case 7:
{
lean_object* v_binderType_609_; lean_object* v_body_610_; 
v_binderType_609_ = lean_ctor_get(v_e_400_, 1);
v_body_610_ = lean_ctor_get(v_e_400_, 2);
lean_inc_ref(v_body_610_);
lean_inc_ref(v_binderType_609_);
v_d_493_ = v_binderType_609_;
v_b_494_ = v_body_610_;
v___y_495_ = v_a_401_;
v___y_496_ = v_a_402_;
v___y_497_ = v_a_403_;
v___y_498_ = v_a_404_;
v___y_499_ = v_a_405_;
v___y_500_ = v_a_406_;
goto v___jp_492_;
}
case 8:
{
lean_object* v_type_611_; lean_object* v_value_612_; lean_object* v_body_613_; uint8_t v___x_667_; 
v_type_611_ = lean_ctor_get(v_e_400_, 1);
v_value_612_ = lean_ctor_get(v_e_400_, 2);
v_body_613_ = lean_ctor_get(v_e_400_, 3);
v___x_667_ = l_Lean_Expr_hasFVar(v_e_400_);
if (v___x_667_ == 0)
{
uint8_t v___x_668_; 
v___x_668_ = l_Lean_Expr_hasMVar(v_e_400_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; lean_object* v___x_670_; 
lean_dec_ref_known(v_e_400_, 4);
v___x_669_ = lean_box(0);
v___x_670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_670_, 0, v___x_669_);
return v___x_670_;
}
else
{
goto v___jp_614_;
}
}
else
{
goto v___jp_614_;
}
v___jp_614_:
{
lean_object* v___x_615_; lean_object* v_maxFVar_616_; lean_object* v___x_617_; 
v___x_615_ = lean_st_ref_get(v_a_402_);
v_maxFVar_616_ = lean_ctor_get(v___x_615_, 1);
lean_inc_ref(v_maxFVar_616_);
lean_dec(v___x_615_);
v___x_617_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_616_, v_e_400_);
lean_dec_ref(v_maxFVar_616_);
if (lean_obj_tag(v___x_617_) == 1)
{
lean_object* v_val_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_625_; 
lean_dec_ref_known(v_e_400_, 4);
v_val_618_ = lean_ctor_get(v___x_617_, 0);
v_isSharedCheck_625_ = !lean_is_exclusive(v___x_617_);
if (v_isSharedCheck_625_ == 0)
{
v___x_620_ = v___x_617_;
v_isShared_621_ = v_isSharedCheck_625_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_val_618_);
lean_dec(v___x_617_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_625_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v___x_623_; 
if (v_isShared_621_ == 0)
{
lean_ctor_set_tag(v___x_620_, 0);
v___x_623_ = v___x_620_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v_val_618_);
v___x_623_ = v_reuseFailAlloc_624_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
return v___x_623_;
}
}
}
else
{
lean_object* v___x_626_; 
lean_dec(v___x_617_);
lean_inc_ref(v_type_611_);
v___x_626_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_type_611_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_626_) == 0)
{
lean_object* v_a_627_; lean_object* v___x_628_; 
v_a_627_ = lean_ctor_get(v___x_626_, 0);
lean_inc(v_a_627_);
lean_dec_ref_known(v___x_626_, 1);
lean_inc_ref(v_value_612_);
v___x_628_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_value_612_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_628_) == 0)
{
lean_object* v_a_629_; lean_object* v___x_630_; 
v_a_629_ = lean_ctor_get(v___x_628_, 0);
lean_inc(v_a_629_);
lean_dec_ref_known(v___x_628_, 1);
v___x_630_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_a_627_, v_a_629_, v_a_403_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_630_) == 0)
{
lean_object* v_a_631_; lean_object* v___x_632_; 
v_a_631_ = lean_ctor_get(v___x_630_, 0);
lean_inc(v_a_631_);
lean_dec_ref_known(v___x_630_, 1);
lean_inc_ref(v_body_613_);
v___x_632_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_body_613_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_632_) == 0)
{
lean_object* v_a_633_; lean_object* v___x_634_; 
v_a_633_ = lean_ctor_get(v___x_632_, 0);
lean_inc(v_a_633_);
lean_dec_ref_known(v___x_632_, 1);
v___x_634_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_a_631_, v_a_633_, v_a_403_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_634_) == 0)
{
lean_object* v_a_635_; lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_666_; 
v_a_635_ = lean_ctor_get(v___x_634_, 0);
v_isSharedCheck_666_ = !lean_is_exclusive(v___x_634_);
if (v_isSharedCheck_666_ == 0)
{
v___x_637_ = v___x_634_;
v_isShared_638_ = v_isSharedCheck_666_;
goto v_resetjp_636_;
}
else
{
lean_inc(v_a_635_);
lean_dec(v___x_634_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_666_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___x_639_; lean_object* v_share_640_; lean_object* v_maxFVar_641_; lean_object* v_proofInstInfo_642_; lean_object* v_proofInstInfoFVar_643_; lean_object* v_letValue_644_; lean_object* v_inferType_645_; lean_object* v_getLevel_646_; lean_object* v_congrInfo_647_; lean_object* v_defEqI_648_; lean_object* v_extensions_649_; lean_object* v_issues_650_; lean_object* v_canon_651_; lean_object* v_instanceOverrides_652_; uint8_t v_debug_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_665_; 
v___x_639_ = lean_st_ref_take(v_a_402_);
v_share_640_ = lean_ctor_get(v___x_639_, 0);
v_maxFVar_641_ = lean_ctor_get(v___x_639_, 1);
v_proofInstInfo_642_ = lean_ctor_get(v___x_639_, 2);
v_proofInstInfoFVar_643_ = lean_ctor_get(v___x_639_, 3);
v_letValue_644_ = lean_ctor_get(v___x_639_, 4);
v_inferType_645_ = lean_ctor_get(v___x_639_, 5);
v_getLevel_646_ = lean_ctor_get(v___x_639_, 6);
v_congrInfo_647_ = lean_ctor_get(v___x_639_, 7);
v_defEqI_648_ = lean_ctor_get(v___x_639_, 8);
v_extensions_649_ = lean_ctor_get(v___x_639_, 9);
v_issues_650_ = lean_ctor_get(v___x_639_, 10);
v_canon_651_ = lean_ctor_get(v___x_639_, 11);
v_instanceOverrides_652_ = lean_ctor_get(v___x_639_, 12);
v_debug_653_ = lean_ctor_get_uint8(v___x_639_, sizeof(void*)*13);
v_isSharedCheck_665_ = !lean_is_exclusive(v___x_639_);
if (v_isSharedCheck_665_ == 0)
{
v___x_655_ = v___x_639_;
v_isShared_656_ = v_isSharedCheck_665_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_instanceOverrides_652_);
lean_inc(v_canon_651_);
lean_inc(v_issues_650_);
lean_inc(v_extensions_649_);
lean_inc(v_defEqI_648_);
lean_inc(v_congrInfo_647_);
lean_inc(v_getLevel_646_);
lean_inc(v_inferType_645_);
lean_inc(v_letValue_644_);
lean_inc(v_proofInstInfoFVar_643_);
lean_inc(v_proofInstInfo_642_);
lean_inc(v_maxFVar_641_);
lean_inc(v_share_640_);
lean_dec(v___x_639_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_665_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___x_657_; lean_object* v___x_659_; 
lean_inc(v_a_635_);
v___x_657_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_641_, v_e_400_, v_a_635_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 1, v___x_657_);
v___x_659_ = v___x_655_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v_share_640_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v___x_657_);
lean_ctor_set(v_reuseFailAlloc_664_, 2, v_proofInstInfo_642_);
lean_ctor_set(v_reuseFailAlloc_664_, 3, v_proofInstInfoFVar_643_);
lean_ctor_set(v_reuseFailAlloc_664_, 4, v_letValue_644_);
lean_ctor_set(v_reuseFailAlloc_664_, 5, v_inferType_645_);
lean_ctor_set(v_reuseFailAlloc_664_, 6, v_getLevel_646_);
lean_ctor_set(v_reuseFailAlloc_664_, 7, v_congrInfo_647_);
lean_ctor_set(v_reuseFailAlloc_664_, 8, v_defEqI_648_);
lean_ctor_set(v_reuseFailAlloc_664_, 9, v_extensions_649_);
lean_ctor_set(v_reuseFailAlloc_664_, 10, v_issues_650_);
lean_ctor_set(v_reuseFailAlloc_664_, 11, v_canon_651_);
lean_ctor_set(v_reuseFailAlloc_664_, 12, v_instanceOverrides_652_);
lean_ctor_set_uint8(v_reuseFailAlloc_664_, sizeof(void*)*13, v_debug_653_);
v___x_659_ = v_reuseFailAlloc_664_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
lean_object* v___x_660_; lean_object* v___x_662_; 
v___x_660_ = lean_st_ref_put(v_a_402_, v___x_659_);
if (v_isShared_638_ == 0)
{
v___x_662_ = v___x_637_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v_a_635_);
v___x_662_ = v_reuseFailAlloc_663_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
return v___x_662_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_400_, 4);
return v___x_634_;
}
}
else
{
lean_dec(v_a_631_);
lean_dec_ref_known(v_e_400_, 4);
return v___x_632_;
}
}
else
{
lean_dec_ref_known(v_e_400_, 4);
return v___x_630_;
}
}
else
{
lean_dec(v_a_627_);
lean_dec_ref_known(v_e_400_, 4);
return v___x_628_;
}
}
else
{
lean_dec_ref_known(v_e_400_, 4);
return v___x_626_;
}
}
}
}
case 10:
{
lean_object* v_expr_671_; uint8_t v___x_717_; 
v_expr_671_ = lean_ctor_get(v_e_400_, 1);
lean_inc_ref(v_expr_671_);
lean_dec_ref_known(v_e_400_, 2);
v___x_717_ = l_Lean_Expr_hasFVar(v_expr_671_);
if (v___x_717_ == 0)
{
uint8_t v___x_718_; 
v___x_718_ = l_Lean_Expr_hasMVar(v_expr_671_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; lean_object* v___x_720_; 
lean_dec_ref(v_expr_671_);
v___x_719_ = lean_box(0);
v___x_720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_720_, 0, v___x_719_);
return v___x_720_;
}
else
{
goto v___jp_672_;
}
}
else
{
goto v___jp_672_;
}
v___jp_672_:
{
lean_object* v___x_673_; lean_object* v_maxFVar_674_; lean_object* v___x_675_; 
v___x_673_ = lean_st_ref_get(v_a_402_);
v_maxFVar_674_ = lean_ctor_get(v___x_673_, 1);
lean_inc_ref(v_maxFVar_674_);
lean_dec(v___x_673_);
v___x_675_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_674_, v_expr_671_);
lean_dec_ref(v_maxFVar_674_);
if (lean_obj_tag(v___x_675_) == 1)
{
lean_object* v_val_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_683_; 
lean_dec_ref(v_expr_671_);
v_val_676_ = lean_ctor_get(v___x_675_, 0);
v_isSharedCheck_683_ = !lean_is_exclusive(v___x_675_);
if (v_isSharedCheck_683_ == 0)
{
v___x_678_ = v___x_675_;
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_val_676_);
lean_dec(v___x_675_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v___x_681_; 
if (v_isShared_679_ == 0)
{
lean_ctor_set_tag(v___x_678_, 0);
v___x_681_ = v___x_678_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v_val_676_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
}
else
{
lean_object* v___x_684_; 
lean_dec(v___x_675_);
lean_inc_ref(v_expr_671_);
v___x_684_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_expr_671_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_684_) == 0)
{
lean_object* v_a_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_716_; 
v_a_685_ = lean_ctor_get(v___x_684_, 0);
v_isSharedCheck_716_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_716_ == 0)
{
v___x_687_ = v___x_684_;
v_isShared_688_ = v_isSharedCheck_716_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_a_685_);
lean_dec(v___x_684_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_716_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_689_; lean_object* v_share_690_; lean_object* v_maxFVar_691_; lean_object* v_proofInstInfo_692_; lean_object* v_proofInstInfoFVar_693_; lean_object* v_letValue_694_; lean_object* v_inferType_695_; lean_object* v_getLevel_696_; lean_object* v_congrInfo_697_; lean_object* v_defEqI_698_; lean_object* v_extensions_699_; lean_object* v_issues_700_; lean_object* v_canon_701_; lean_object* v_instanceOverrides_702_; uint8_t v_debug_703_; lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_715_; 
v___x_689_ = lean_st_ref_take(v_a_402_);
v_share_690_ = lean_ctor_get(v___x_689_, 0);
v_maxFVar_691_ = lean_ctor_get(v___x_689_, 1);
v_proofInstInfo_692_ = lean_ctor_get(v___x_689_, 2);
v_proofInstInfoFVar_693_ = lean_ctor_get(v___x_689_, 3);
v_letValue_694_ = lean_ctor_get(v___x_689_, 4);
v_inferType_695_ = lean_ctor_get(v___x_689_, 5);
v_getLevel_696_ = lean_ctor_get(v___x_689_, 6);
v_congrInfo_697_ = lean_ctor_get(v___x_689_, 7);
v_defEqI_698_ = lean_ctor_get(v___x_689_, 8);
v_extensions_699_ = lean_ctor_get(v___x_689_, 9);
v_issues_700_ = lean_ctor_get(v___x_689_, 10);
v_canon_701_ = lean_ctor_get(v___x_689_, 11);
v_instanceOverrides_702_ = lean_ctor_get(v___x_689_, 12);
v_debug_703_ = lean_ctor_get_uint8(v___x_689_, sizeof(void*)*13);
v_isSharedCheck_715_ = !lean_is_exclusive(v___x_689_);
if (v_isSharedCheck_715_ == 0)
{
v___x_705_ = v___x_689_;
v_isShared_706_ = v_isSharedCheck_715_;
goto v_resetjp_704_;
}
else
{
lean_inc(v_instanceOverrides_702_);
lean_inc(v_canon_701_);
lean_inc(v_issues_700_);
lean_inc(v_extensions_699_);
lean_inc(v_defEqI_698_);
lean_inc(v_congrInfo_697_);
lean_inc(v_getLevel_696_);
lean_inc(v_inferType_695_);
lean_inc(v_letValue_694_);
lean_inc(v_proofInstInfoFVar_693_);
lean_inc(v_proofInstInfo_692_);
lean_inc(v_maxFVar_691_);
lean_inc(v_share_690_);
lean_dec(v___x_689_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_715_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
lean_object* v___x_707_; lean_object* v___x_709_; 
lean_inc(v_a_685_);
v___x_707_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_691_, v_expr_671_, v_a_685_);
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 1, v___x_707_);
v___x_709_ = v___x_705_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v_share_690_);
lean_ctor_set(v_reuseFailAlloc_714_, 1, v___x_707_);
lean_ctor_set(v_reuseFailAlloc_714_, 2, v_proofInstInfo_692_);
lean_ctor_set(v_reuseFailAlloc_714_, 3, v_proofInstInfoFVar_693_);
lean_ctor_set(v_reuseFailAlloc_714_, 4, v_letValue_694_);
lean_ctor_set(v_reuseFailAlloc_714_, 5, v_inferType_695_);
lean_ctor_set(v_reuseFailAlloc_714_, 6, v_getLevel_696_);
lean_ctor_set(v_reuseFailAlloc_714_, 7, v_congrInfo_697_);
lean_ctor_set(v_reuseFailAlloc_714_, 8, v_defEqI_698_);
lean_ctor_set(v_reuseFailAlloc_714_, 9, v_extensions_699_);
lean_ctor_set(v_reuseFailAlloc_714_, 10, v_issues_700_);
lean_ctor_set(v_reuseFailAlloc_714_, 11, v_canon_701_);
lean_ctor_set(v_reuseFailAlloc_714_, 12, v_instanceOverrides_702_);
lean_ctor_set_uint8(v_reuseFailAlloc_714_, sizeof(void*)*13, v_debug_703_);
v___x_709_ = v_reuseFailAlloc_714_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
lean_object* v___x_710_; lean_object* v___x_712_; 
v___x_710_ = lean_st_ref_put(v_a_402_, v___x_709_);
if (v_isShared_688_ == 0)
{
v___x_712_ = v___x_687_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v_a_685_);
v___x_712_ = v_reuseFailAlloc_713_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
return v___x_712_;
}
}
}
}
}
else
{
lean_dec_ref(v_expr_671_);
return v___x_684_;
}
}
}
}
case 11:
{
lean_object* v_struct_721_; uint8_t v___x_767_; 
v_struct_721_ = lean_ctor_get(v_e_400_, 2);
v___x_767_ = l_Lean_Expr_hasFVar(v_e_400_);
if (v___x_767_ == 0)
{
uint8_t v___x_768_; 
v___x_768_ = l_Lean_Expr_hasMVar(v_e_400_);
if (v___x_768_ == 0)
{
lean_object* v___x_769_; lean_object* v___x_770_; 
lean_dec_ref_known(v_e_400_, 3);
v___x_769_ = lean_box(0);
v___x_770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_770_, 0, v___x_769_);
return v___x_770_;
}
else
{
goto v___jp_722_;
}
}
else
{
goto v___jp_722_;
}
v___jp_722_:
{
lean_object* v___x_723_; lean_object* v_maxFVar_724_; lean_object* v___x_725_; 
v___x_723_ = lean_st_ref_get(v_a_402_);
v_maxFVar_724_ = lean_ctor_get(v___x_723_, 1);
lean_inc_ref(v_maxFVar_724_);
lean_dec(v___x_723_);
v___x_725_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_724_, v_e_400_);
lean_dec_ref(v_maxFVar_724_);
if (lean_obj_tag(v___x_725_) == 1)
{
lean_object* v_val_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_733_; 
lean_dec_ref_known(v_e_400_, 3);
v_val_726_ = lean_ctor_get(v___x_725_, 0);
v_isSharedCheck_733_ = !lean_is_exclusive(v___x_725_);
if (v_isSharedCheck_733_ == 0)
{
v___x_728_ = v___x_725_;
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_val_726_);
lean_dec(v___x_725_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_731_; 
if (v_isShared_729_ == 0)
{
lean_ctor_set_tag(v___x_728_, 0);
v___x_731_ = v___x_728_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v_val_726_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
else
{
lean_object* v___x_734_; 
lean_dec(v___x_725_);
lean_inc_ref(v_struct_721_);
v___x_734_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_struct_721_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
if (lean_ptr_tag(v___x_734_) == 0)
{
lean_object* v_a_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_766_; 
v_a_735_ = lean_ctor_get(v___x_734_, 0);
v_isSharedCheck_766_ = !lean_is_exclusive(v___x_734_);
if (v_isSharedCheck_766_ == 0)
{
v___x_737_ = v___x_734_;
v_isShared_738_ = v_isSharedCheck_766_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_a_735_);
lean_dec(v___x_734_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_766_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_739_; lean_object* v_share_740_; lean_object* v_maxFVar_741_; lean_object* v_proofInstInfo_742_; lean_object* v_proofInstInfoFVar_743_; lean_object* v_letValue_744_; lean_object* v_inferType_745_; lean_object* v_getLevel_746_; lean_object* v_congrInfo_747_; lean_object* v_defEqI_748_; lean_object* v_extensions_749_; lean_object* v_issues_750_; lean_object* v_canon_751_; lean_object* v_instanceOverrides_752_; uint8_t v_debug_753_; lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_765_; 
v___x_739_ = lean_st_ref_take(v_a_402_);
v_share_740_ = lean_ctor_get(v___x_739_, 0);
v_maxFVar_741_ = lean_ctor_get(v___x_739_, 1);
v_proofInstInfo_742_ = lean_ctor_get(v___x_739_, 2);
v_proofInstInfoFVar_743_ = lean_ctor_get(v___x_739_, 3);
v_letValue_744_ = lean_ctor_get(v___x_739_, 4);
v_inferType_745_ = lean_ctor_get(v___x_739_, 5);
v_getLevel_746_ = lean_ctor_get(v___x_739_, 6);
v_congrInfo_747_ = lean_ctor_get(v___x_739_, 7);
v_defEqI_748_ = lean_ctor_get(v___x_739_, 8);
v_extensions_749_ = lean_ctor_get(v___x_739_, 9);
v_issues_750_ = lean_ctor_get(v___x_739_, 10);
v_canon_751_ = lean_ctor_get(v___x_739_, 11);
v_instanceOverrides_752_ = lean_ctor_get(v___x_739_, 12);
v_debug_753_ = lean_ctor_get_uint8(v___x_739_, sizeof(void*)*13);
v_isSharedCheck_765_ = !lean_is_exclusive(v___x_739_);
if (v_isSharedCheck_765_ == 0)
{
v___x_755_ = v___x_739_;
v_isShared_756_ = v_isSharedCheck_765_;
goto v_resetjp_754_;
}
else
{
lean_inc(v_instanceOverrides_752_);
lean_inc(v_canon_751_);
lean_inc(v_issues_750_);
lean_inc(v_extensions_749_);
lean_inc(v_defEqI_748_);
lean_inc(v_congrInfo_747_);
lean_inc(v_getLevel_746_);
lean_inc(v_inferType_745_);
lean_inc(v_letValue_744_);
lean_inc(v_proofInstInfoFVar_743_);
lean_inc(v_proofInstInfo_742_);
lean_inc(v_maxFVar_741_);
lean_inc(v_share_740_);
lean_dec(v___x_739_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_765_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
lean_object* v___x_757_; lean_object* v___x_759_; 
lean_inc(v_a_735_);
v___x_757_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_741_, v_e_400_, v_a_735_);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 1, v___x_757_);
v___x_759_ = v___x_755_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_share_740_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v_proofInstInfo_742_);
lean_ctor_set(v_reuseFailAlloc_764_, 3, v_proofInstInfoFVar_743_);
lean_ctor_set(v_reuseFailAlloc_764_, 4, v_letValue_744_);
lean_ctor_set(v_reuseFailAlloc_764_, 5, v_inferType_745_);
lean_ctor_set(v_reuseFailAlloc_764_, 6, v_getLevel_746_);
lean_ctor_set(v_reuseFailAlloc_764_, 7, v_congrInfo_747_);
lean_ctor_set(v_reuseFailAlloc_764_, 8, v_defEqI_748_);
lean_ctor_set(v_reuseFailAlloc_764_, 9, v_extensions_749_);
lean_ctor_set(v_reuseFailAlloc_764_, 10, v_issues_750_);
lean_ctor_set(v_reuseFailAlloc_764_, 11, v_canon_751_);
lean_ctor_set(v_reuseFailAlloc_764_, 12, v_instanceOverrides_752_);
lean_ctor_set_uint8(v_reuseFailAlloc_764_, sizeof(void*)*13, v_debug_753_);
v___x_759_ = v_reuseFailAlloc_764_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v___x_760_; lean_object* v___x_762_; 
v___x_760_ = lean_st_ref_put(v_a_402_, v___x_759_);
if (v_isShared_738_ == 0)
{
v___x_762_ = v___x_737_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v_a_735_);
v___x_762_ = v_reuseFailAlloc_763_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
return v___x_762_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_400_, 3);
return v___x_734_;
}
}
}
}
default: 
{
lean_object* v___x_771_; lean_object* v___x_772_; 
lean_dec_ref(v_e_400_);
v___x_771_ = lean_box(0);
v___x_772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_772_, 0, v___x_771_);
return v___x_772_;
}
}
v___jp_408_:
{
lean_object* v___x_410_; lean_object* v_share_411_; lean_object* v_maxFVar_412_; lean_object* v_proofInstInfo_413_; lean_object* v_proofInstInfoFVar_414_; lean_object* v_letValue_415_; lean_object* v_inferType_416_; lean_object* v_getLevel_417_; lean_object* v_congrInfo_418_; lean_object* v_defEqI_419_; lean_object* v_extensions_420_; lean_object* v_issues_421_; lean_object* v_canon_422_; lean_object* v_instanceOverrides_423_; uint8_t v_debug_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_434_; 
v___x_410_ = lean_st_ref_take(v_a_402_);
v_share_411_ = lean_ctor_get(v___x_410_, 0);
v_maxFVar_412_ = lean_ctor_get(v___x_410_, 1);
v_proofInstInfo_413_ = lean_ctor_get(v___x_410_, 2);
v_proofInstInfoFVar_414_ = lean_ctor_get(v___x_410_, 3);
v_letValue_415_ = lean_ctor_get(v___x_410_, 4);
v_inferType_416_ = lean_ctor_get(v___x_410_, 5);
v_getLevel_417_ = lean_ctor_get(v___x_410_, 6);
v_congrInfo_418_ = lean_ctor_get(v___x_410_, 7);
v_defEqI_419_ = lean_ctor_get(v___x_410_, 8);
v_extensions_420_ = lean_ctor_get(v___x_410_, 9);
v_issues_421_ = lean_ctor_get(v___x_410_, 10);
v_canon_422_ = lean_ctor_get(v___x_410_, 11);
v_instanceOverrides_423_ = lean_ctor_get(v___x_410_, 12);
v_debug_424_ = lean_ctor_get_uint8(v___x_410_, sizeof(void*)*13);
v_isSharedCheck_434_ = !lean_is_exclusive(v___x_410_);
if (v_isSharedCheck_434_ == 0)
{
v___x_426_ = v___x_410_;
v_isShared_427_ = v_isSharedCheck_434_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_instanceOverrides_423_);
lean_inc(v_canon_422_);
lean_inc(v_issues_421_);
lean_inc(v_extensions_420_);
lean_inc(v_defEqI_419_);
lean_inc(v_congrInfo_418_);
lean_inc(v_getLevel_417_);
lean_inc(v_inferType_416_);
lean_inc(v_letValue_415_);
lean_inc(v_proofInstInfoFVar_414_);
lean_inc(v_proofInstInfo_413_);
lean_inc(v_maxFVar_412_);
lean_inc(v_share_411_);
lean_dec(v___x_410_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_434_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___x_428_; lean_object* v___x_430_; 
lean_inc(v_a_409_);
v___x_428_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_412_, v_e_400_, v_a_409_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 1, v___x_428_);
v___x_430_ = v___x_426_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v_share_411_);
lean_ctor_set(v_reuseFailAlloc_433_, 1, v___x_428_);
lean_ctor_set(v_reuseFailAlloc_433_, 2, v_proofInstInfo_413_);
lean_ctor_set(v_reuseFailAlloc_433_, 3, v_proofInstInfoFVar_414_);
lean_ctor_set(v_reuseFailAlloc_433_, 4, v_letValue_415_);
lean_ctor_set(v_reuseFailAlloc_433_, 5, v_inferType_416_);
lean_ctor_set(v_reuseFailAlloc_433_, 6, v_getLevel_417_);
lean_ctor_set(v_reuseFailAlloc_433_, 7, v_congrInfo_418_);
lean_ctor_set(v_reuseFailAlloc_433_, 8, v_defEqI_419_);
lean_ctor_set(v_reuseFailAlloc_433_, 9, v_extensions_420_);
lean_ctor_set(v_reuseFailAlloc_433_, 10, v_issues_421_);
lean_ctor_set(v_reuseFailAlloc_433_, 11, v_canon_422_);
lean_ctor_set(v_reuseFailAlloc_433_, 12, v_instanceOverrides_423_);
lean_ctor_set_uint8(v_reuseFailAlloc_433_, sizeof(void*)*13, v_debug_424_);
v___x_430_ = v_reuseFailAlloc_433_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_431_ = lean_st_ref_put(v_a_402_, v___x_430_);
v___x_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_432_, 0, v_a_409_);
return v___x_432_;
}
}
}
v___jp_435_:
{
lean_object* v___x_444_; lean_object* v_maxFVar_445_; lean_object* v___x_446_; 
v___x_444_ = lean_st_ref_get(v___y_443_);
v_maxFVar_445_ = lean_ctor_get(v___x_444_, 1);
lean_inc_ref(v_maxFVar_445_);
lean_dec(v___x_444_);
v___x_446_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_445_, v_e_400_);
lean_dec_ref(v_maxFVar_445_);
if (lean_obj_tag(v___x_446_) == 1)
{
lean_object* v_val_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_454_; 
lean_dec_ref(v___y_441_);
lean_dec_ref(v___y_436_);
lean_dec_ref(v_e_400_);
v_val_447_ = lean_ctor_get(v___x_446_, 0);
v_isSharedCheck_454_ = !lean_is_exclusive(v___x_446_);
if (v_isSharedCheck_454_ == 0)
{
v___x_449_ = v___x_446_;
v_isShared_450_ = v_isSharedCheck_454_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_val_447_);
lean_dec(v___x_446_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_454_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___x_452_; 
if (v_isShared_450_ == 0)
{
lean_ctor_set_tag(v___x_449_, 0);
v___x_452_ = v___x_449_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_val_447_);
v___x_452_ = v_reuseFailAlloc_453_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
return v___x_452_;
}
}
}
else
{
lean_object* v___x_455_; 
lean_dec(v___x_446_);
v___x_455_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v___y_441_, v___y_440_, v___y_443_, v___y_439_, v___y_442_, v___y_438_, v___y_437_);
if (lean_ptr_tag(v___x_455_) == 0)
{
lean_object* v_a_456_; lean_object* v___x_457_; 
v_a_456_ = lean_ctor_get(v___x_455_, 0);
lean_inc(v_a_456_);
lean_dec_ref_known(v___x_455_, 1);
v___x_457_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v___y_436_, v___y_440_, v___y_443_, v___y_439_, v___y_442_, v___y_438_, v___y_437_);
if (lean_ptr_tag(v___x_457_) == 0)
{
lean_object* v_a_458_; lean_object* v___x_459_; 
v_a_458_ = lean_ctor_get(v___x_457_, 0);
lean_inc(v_a_458_);
lean_dec_ref_known(v___x_457_, 1);
v___x_459_ = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_a_456_, v_a_458_, v___y_439_, v___y_438_, v___y_437_);
if (lean_ptr_tag(v___x_459_) == 0)
{
lean_object* v_a_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_491_; 
v_a_460_ = lean_ctor_get(v___x_459_, 0);
v_isSharedCheck_491_ = !lean_is_exclusive(v___x_459_);
if (v_isSharedCheck_491_ == 0)
{
v___x_462_ = v___x_459_;
v_isShared_463_ = v_isSharedCheck_491_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_a_460_);
lean_dec(v___x_459_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_491_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_464_; lean_object* v_share_465_; lean_object* v_maxFVar_466_; lean_object* v_proofInstInfo_467_; lean_object* v_proofInstInfoFVar_468_; lean_object* v_letValue_469_; lean_object* v_inferType_470_; lean_object* v_getLevel_471_; lean_object* v_congrInfo_472_; lean_object* v_defEqI_473_; lean_object* v_extensions_474_; lean_object* v_issues_475_; lean_object* v_canon_476_; lean_object* v_instanceOverrides_477_; uint8_t v_debug_478_; lean_object* v___x_480_; uint8_t v_isShared_481_; uint8_t v_isSharedCheck_490_; 
v___x_464_ = lean_st_ref_take(v___y_443_);
v_share_465_ = lean_ctor_get(v___x_464_, 0);
v_maxFVar_466_ = lean_ctor_get(v___x_464_, 1);
v_proofInstInfo_467_ = lean_ctor_get(v___x_464_, 2);
v_proofInstInfoFVar_468_ = lean_ctor_get(v___x_464_, 3);
v_letValue_469_ = lean_ctor_get(v___x_464_, 4);
v_inferType_470_ = lean_ctor_get(v___x_464_, 5);
v_getLevel_471_ = lean_ctor_get(v___x_464_, 6);
v_congrInfo_472_ = lean_ctor_get(v___x_464_, 7);
v_defEqI_473_ = lean_ctor_get(v___x_464_, 8);
v_extensions_474_ = lean_ctor_get(v___x_464_, 9);
v_issues_475_ = lean_ctor_get(v___x_464_, 10);
v_canon_476_ = lean_ctor_get(v___x_464_, 11);
v_instanceOverrides_477_ = lean_ctor_get(v___x_464_, 12);
v_debug_478_ = lean_ctor_get_uint8(v___x_464_, sizeof(void*)*13);
v_isSharedCheck_490_ = !lean_is_exclusive(v___x_464_);
if (v_isSharedCheck_490_ == 0)
{
v___x_480_ = v___x_464_;
v_isShared_481_ = v_isSharedCheck_490_;
goto v_resetjp_479_;
}
else
{
lean_inc(v_instanceOverrides_477_);
lean_inc(v_canon_476_);
lean_inc(v_issues_475_);
lean_inc(v_extensions_474_);
lean_inc(v_defEqI_473_);
lean_inc(v_congrInfo_472_);
lean_inc(v_getLevel_471_);
lean_inc(v_inferType_470_);
lean_inc(v_letValue_469_);
lean_inc(v_proofInstInfoFVar_468_);
lean_inc(v_proofInstInfo_467_);
lean_inc(v_maxFVar_466_);
lean_inc(v_share_465_);
lean_dec(v___x_464_);
v___x_480_ = lean_box(0);
v_isShared_481_ = v_isSharedCheck_490_;
goto v_resetjp_479_;
}
v_resetjp_479_:
{
lean_object* v___x_482_; lean_object* v___x_484_; 
lean_inc(v_a_460_);
v___x_482_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_466_, v_e_400_, v_a_460_);
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 1, v___x_482_);
v___x_484_ = v___x_480_;
goto v_reusejp_483_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v_share_465_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v___x_482_);
lean_ctor_set(v_reuseFailAlloc_489_, 2, v_proofInstInfo_467_);
lean_ctor_set(v_reuseFailAlloc_489_, 3, v_proofInstInfoFVar_468_);
lean_ctor_set(v_reuseFailAlloc_489_, 4, v_letValue_469_);
lean_ctor_set(v_reuseFailAlloc_489_, 5, v_inferType_470_);
lean_ctor_set(v_reuseFailAlloc_489_, 6, v_getLevel_471_);
lean_ctor_set(v_reuseFailAlloc_489_, 7, v_congrInfo_472_);
lean_ctor_set(v_reuseFailAlloc_489_, 8, v_defEqI_473_);
lean_ctor_set(v_reuseFailAlloc_489_, 9, v_extensions_474_);
lean_ctor_set(v_reuseFailAlloc_489_, 10, v_issues_475_);
lean_ctor_set(v_reuseFailAlloc_489_, 11, v_canon_476_);
lean_ctor_set(v_reuseFailAlloc_489_, 12, v_instanceOverrides_477_);
lean_ctor_set_uint8(v_reuseFailAlloc_489_, sizeof(void*)*13, v_debug_478_);
v___x_484_ = v_reuseFailAlloc_489_;
goto v_reusejp_483_;
}
v_reusejp_483_:
{
lean_object* v___x_485_; lean_object* v___x_487_; 
v___x_485_ = lean_st_ref_put(v___y_443_, v___x_484_);
if (v_isShared_463_ == 0)
{
v___x_487_ = v___x_462_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_a_460_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_400_);
return v___x_459_;
}
}
else
{
lean_dec(v_a_456_);
lean_dec_ref(v_e_400_);
return v___x_457_;
}
}
else
{
lean_dec_ref(v___y_436_);
lean_dec_ref(v_e_400_);
return v___x_455_;
}
}
}
v___jp_492_:
{
uint8_t v___x_501_; 
v___x_501_ = l_Lean_Expr_hasFVar(v_e_400_);
if (v___x_501_ == 0)
{
uint8_t v___x_502_; 
v___x_502_ = l_Lean_Expr_hasMVar(v_e_400_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; lean_object* v___x_504_; 
lean_dec_ref(v_b_494_);
lean_dec_ref(v_d_493_);
lean_dec_ref(v_e_400_);
v___x_503_ = lean_box(0);
v___x_504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_504_, 0, v___x_503_);
return v___x_504_;
}
else
{
v___y_436_ = v_b_494_;
v___y_437_ = v___y_500_;
v___y_438_ = v___y_499_;
v___y_439_ = v___y_497_;
v___y_440_ = v___y_495_;
v___y_441_ = v_d_493_;
v___y_442_ = v___y_498_;
v___y_443_ = v___y_496_;
goto v___jp_435_;
}
}
else
{
v___y_436_ = v_b_494_;
v___y_437_ = v___y_500_;
v___y_438_ = v___y_499_;
v___y_439_ = v___y_497_;
v___y_440_ = v___y_495_;
v___y_441_ = v_d_493_;
v___y_442_ = v___y_498_;
v___y_443_ = v___y_496_;
goto v___jp_435_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMaxFVar_x3f___boxed(lean_object* v_e_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_){
_start:
{
lean_object* v_res_781_; 
v_res_781_ = l_Lean_Meta_Sym_getMaxFVar_x3f(v_e_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
lean_dec(v_a_779_);
lean_dec_ref(v_a_778_);
lean_dec(v_a_777_);
lean_dec_ref(v_a_776_);
lean_dec(v_a_775_);
lean_dec_ref(v_a_774_);
return v_res_781_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0(lean_object* v_00_u03b2_782_, lean_object* v_x_783_, lean_object* v_x_784_){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_x_783_, v_x_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___boxed(lean_object* v_00_u03b2_786_, lean_object* v_x_787_, lean_object* v_x_788_){
_start:
{
lean_object* v_res_789_; 
v_res_789_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0(v_00_u03b2_786_, v_x_787_, v_x_788_);
lean_dec_ref(v_x_788_);
lean_dec_ref(v_x_787_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1(lean_object* v_00_u03b2_790_, lean_object* v_x_791_, lean_object* v_x_792_, lean_object* v_x_793_){
_start:
{
lean_object* v___x_794_; 
v___x_794_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_x_791_, v_x_792_, v_x_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0(lean_object* v_00_u03b2_795_, lean_object* v_x_796_, size_t v_x_797_, lean_object* v_x_798_){
_start:
{
lean_object* v___x_799_; 
v___x_799_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(v_x_796_, v_x_797_, v_x_798_);
return v___x_799_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_800_, lean_object* v_x_801_, lean_object* v_x_802_, lean_object* v_x_803_){
_start:
{
size_t v_x_4861__boxed_804_; lean_object* v_res_805_; 
v_x_4861__boxed_804_ = lean_unbox_usize(v_x_802_);
lean_dec(v_x_802_);
v_res_805_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0(v_00_u03b2_800_, v_x_801_, v_x_4861__boxed_804_, v_x_803_);
lean_dec_ref(v_x_803_);
lean_dec_ref(v_x_801_);
return v_res_805_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2(lean_object* v_00_u03b2_806_, lean_object* v_x_807_, size_t v_x_808_, size_t v_x_809_, lean_object* v_x_810_, lean_object* v_x_811_){
_start:
{
lean_object* v___x_812_; 
v___x_812_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_x_807_, v_x_808_, v_x_809_, v_x_810_, v_x_811_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___boxed(lean_object* v_00_u03b2_813_, lean_object* v_x_814_, lean_object* v_x_815_, lean_object* v_x_816_, lean_object* v_x_817_, lean_object* v_x_818_){
_start:
{
size_t v_x_4872__boxed_819_; size_t v_x_4873__boxed_820_; lean_object* v_res_821_; 
v_x_4872__boxed_819_ = lean_unbox_usize(v_x_815_);
lean_dec(v_x_815_);
v_x_4873__boxed_820_ = lean_unbox_usize(v_x_816_);
lean_dec(v_x_816_);
v_res_821_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2(v_00_u03b2_813_, v_x_814_, v_x_4872__boxed_819_, v_x_4873__boxed_820_, v_x_817_, v_x_818_);
return v_res_821_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_822_, lean_object* v_keys_823_, lean_object* v_vals_824_, lean_object* v_heq_825_, lean_object* v_i_826_, lean_object* v_k_827_){
_start:
{
lean_object* v___x_828_; 
v___x_828_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(v_keys_823_, v_vals_824_, v_i_826_, v_k_827_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_829_, lean_object* v_keys_830_, lean_object* v_vals_831_, lean_object* v_heq_832_, lean_object* v_i_833_, lean_object* v_k_834_){
_start:
{
lean_object* v_res_835_; 
v_res_835_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2(v_00_u03b2_829_, v_keys_830_, v_vals_831_, v_heq_832_, v_i_833_, v_k_834_);
lean_dec_ref(v_k_834_);
lean_dec_ref(v_vals_831_);
lean_dec_ref(v_keys_830_);
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_836_, lean_object* v_n_837_, lean_object* v_k_838_, lean_object* v_v_839_){
_start:
{
lean_object* v___x_840_; 
v___x_840_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5___redArg(v_n_837_, v_k_838_, v_v_839_);
return v___x_840_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6(lean_object* v_00_u03b2_841_, size_t v_depth_842_, lean_object* v_keys_843_, lean_object* v_vals_844_, lean_object* v_heq_845_, lean_object* v_i_846_, lean_object* v_entries_847_){
_start:
{
lean_object* v___x_848_; 
v___x_848_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(v_depth_842_, v_keys_843_, v_vals_844_, v_i_846_, v_entries_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___boxed(lean_object* v_00_u03b2_849_, lean_object* v_depth_850_, lean_object* v_keys_851_, lean_object* v_vals_852_, lean_object* v_heq_853_, lean_object* v_i_854_, lean_object* v_entries_855_){
_start:
{
size_t v_depth_boxed_856_; lean_object* v_res_857_; 
v_depth_boxed_856_ = lean_unbox_usize(v_depth_850_);
lean_dec(v_depth_850_);
v_res_857_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6(v_00_u03b2_849_, v_depth_boxed_856_, v_keys_851_, v_vals_852_, v_heq_853_, v_i_854_, v_entries_855_);
lean_dec_ref(v_vals_852_);
lean_dec_ref(v_keys_851_);
return v_res_857_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6(lean_object* v_00_u03b2_858_, lean_object* v_x_859_, lean_object* v_x_860_, lean_object* v_x_861_, lean_object* v_x_862_){
_start:
{
lean_object* v___x_863_; 
v___x_863_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6___redArg(v_x_859_, v_x_860_, v_x_861_, v_x_862_);
return v___x_863_;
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
