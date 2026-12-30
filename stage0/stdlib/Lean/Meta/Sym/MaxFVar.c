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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_index(lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
lean_object* l_Lean_LocalContext_lastDecl(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed(lean_object*);
lean_object* l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getMaxFVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(lean_object* v_fvarId1_x3f_1_, lean_object* v_fvarId2_x3f_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_){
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
lean_object* v___y_10_; uint8_t v___y_11_; 
lean_inc(v_val_7_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_val_7_, v_a_3_, v_a_4_, v_a_5_);
v___y_10_ = _res.v0;
v___y_11_ = _res.v1;
}
if (v___y_11_ == 0)
{
lean_object* v___y_12_; uint8_t v___y_13_; 
lean_inc(v_val_8_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_val_8_, v_a_3_, v_a_4_, v_a_5_);
v___y_12_ = _res.v0;
v___y_13_ = _res.v1;
}
if (v___y_13_ == 0)
{
lean_object* v___x_14_; lean_object* v___x_15_; uint8_t v___x_16_; 
v___x_14_ = l_Lean_LocalDecl_index(v___y_12_);
lean_dec(v___y_12_);
v___x_15_ = l_Lean_LocalDecl_index(v___y_10_);
lean_dec(v___y_10_);
v___x_16_ = lean_nat_dec_lt(v___x_14_, v___x_15_);
lean_dec(v___x_15_);
lean_dec(v___x_14_);
if (v___x_16_ == 0)
{
uint8_t v_tag_17_; 
lean_dec_ref_known(v_fvarId1_x3f_1_, 1);
v_tag_17_ = 0;
struct lean_results_1 _res = {v_fvarId2_x3f_2_, v_tag_17_};
return _res;
}
else
{
uint8_t v_tag_18_; 
lean_dec_ref_known(v_fvarId2_x3f_2_, 1);
v_tag_18_ = 0;
struct lean_results_1 _res = {v_fvarId1_x3f_1_, v_tag_18_};
return _res;
}
}
else
{
uint8_t v_tag_19_; 
lean_dec(v___y_10_);
lean_dec_ref_known(v_fvarId2_x3f_2_, 1);
lean_dec_ref_known(v_fvarId1_x3f_1_, 1);
v_tag_19_ = 1;
struct lean_results_1 _res = {v___y_12_, v_tag_19_};
return _res;
}
}
else
{
uint8_t v_tag_20_; 
lean_dec_ref_known(v_fvarId2_x3f_2_, 1);
lean_dec_ref_known(v_fvarId1_x3f_1_, 1);
v_tag_20_ = 1;
struct lean_results_1 _res = {v___y_10_, v_tag_20_};
return _res;
}
}
else
{
uint8_t v_tag_21_; 
lean_dec_ref_known(v_fvarId2_x3f_2_, 1);
v_tag_21_ = 0;
struct lean_results_1 _res = {v_fvarId1_x3f_1_, v_tag_21_};
return _res;
}
}
else
{
uint8_t v_tag_22_; 
lean_dec(v_fvarId2_x3f_2_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fvarId1_x3f_1_, v_tag_22_};
return _res;
}
}
else
{
uint8_t v_tag_23_; 
lean_dec(v_fvarId1_x3f_1_);
v_tag_23_ = 0;
struct lean_results_1 _res = {v_fvarId2_x3f_2_, v_tag_23_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg___boxed(lean_object* v_fvarId1_x3f_24_, lean_object* v_fvarId2_x3f_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
lean_object* v_res_30_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_fvarId1_x3f_24_, v_fvarId2_x3f_25_, v_a_26_, v_a_27_, v_a_28_);
v_res_30_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_30_, 0, _res.v0);
}
lean_dec(v_a_28_);
lean_dec_ref(v_a_27_);
lean_dec_ref(v_a_26_);
return v_res_30_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max(lean_object* v_fvarId1_x3f_31_, lean_object* v_fvarId2_x3f_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_){
_start:
{
return l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v_fvarId1_x3f_31_, v_fvarId2_x3f_32_, v_a_33_, v_a_35_, v_a_36_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___boxed(lean_object* v_fvarId1_x3f_40_, lean_object* v_fvarId2_x3f_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_){
_start:
{
lean_object* v_res_47_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max(v_fvarId1_x3f_40_, v_fvarId2_x3f_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_);
v_res_47_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_47_, 0, _res.v0);
}
lean_dec(v_a_45_);
lean_dec_ref(v_a_44_);
lean_dec(v_a_43_);
lean_dec_ref(v_a_42_);
return v_res_47_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check(lean_object* v_e_50_, lean_object* v_k_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v___f_59_; lean_object* v___f_60_; uint8_t v___x_94_; 
v___f_59_ = ((lean_object*)(l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__0));
v___f_60_ = ((lean_object*)(l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___closed__1));
v___x_94_ = l_Lean_Expr_hasFVar(v_e_50_);
if (v___x_94_ == 0)
{
uint8_t v___x_95_; 
v___x_95_ = l_Lean_Expr_hasMVar(v_e_50_);
if (v___x_95_ == 0)
{
lean_object* v___x_96_; uint8_t v_tag_97_; 
lean_dec_ref(v_k_51_);
lean_dec_ref(v_e_50_);
v___x_96_ = lean_box(0);
v_tag_97_ = 0;
struct lean_results_1 _res = {v___x_96_, v_tag_97_};
return _res;
}
else
{
goto v___jp_61_;
}
}
else
{
goto v___jp_61_;
}
v___jp_61_:
{
lean_object* v___x_62_; lean_object* v_maxFVar_63_; lean_object* v___x_64_; 
v___x_62_ = lean_st_ref_get(v_a_53_);
v_maxFVar_63_ = lean_ctor_get(v___x_62_, 1);
lean_inc_ref(v_maxFVar_63_);
lean_dec(v___x_62_);
lean_inc_ref(v_e_50_);
v___x_64_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_59_, v___f_60_, v_maxFVar_63_, v_e_50_);
lean_dec_ref(v_maxFVar_63_);
if (lean_obj_tag(v___x_64_) == 1)
{
lean_object* v_val_65_; uint8_t v_tag_66_; 
lean_dec_ref(v_k_51_);
lean_dec_ref(v_e_50_);
v_val_65_ = lean_ctor_get(v___x_64_, 0);
lean_inc(v_val_65_);
lean_dec_ref_known(v___x_64_, 1);
v_tag_66_ = 0;
struct lean_results_1 _res = {v_val_65_, v_tag_66_};
return _res;
}
else
{
lean_object* v___x_67_; 
lean_dec(v___x_64_);
lean_inc(v_a_57_);
lean_inc_ref(v_a_56_);
lean_inc(v_a_55_);
lean_inc_ref(v_a_54_);
lean_inc(v_a_53_);
lean_inc_ref(v_a_52_);
v___x_67_ = lean_apply_7(v_k_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, lean_box(0));
if (lean_ptr_tag(v___x_67_) == 0)
{
lean_object* v_a_68_; lean_object* v___x_69_; lean_object* v_share_70_; lean_object* v_maxFVar_71_; lean_object* v_proofInstInfo_72_; lean_object* v_proofInstInfoFVar_73_; lean_object* v_letValue_74_; lean_object* v_inferType_75_; lean_object* v_getLevel_76_; lean_object* v_congrInfo_77_; lean_object* v_defEqI_78_; lean_object* v_extensions_79_; lean_object* v_issues_80_; lean_object* v_canon_81_; lean_object* v_instanceOverrides_82_; uint8_t v_debug_83_; lean_object* v___x_85_; uint8_t v_isShared_86_; uint8_t v_isSharedCheck_93_; 
v_a_68_ = lean_ctor_get(v___x_67_, 0);
lean_inc(v_a_68_);
lean_dec_ref_known(v___x_67_, 1);
v___x_69_ = lean_st_ref_take(v_a_53_);
v_share_70_ = lean_ctor_get(v___x_69_, 0);
v_maxFVar_71_ = lean_ctor_get(v___x_69_, 1);
v_proofInstInfo_72_ = lean_ctor_get(v___x_69_, 2);
v_proofInstInfoFVar_73_ = lean_ctor_get(v___x_69_, 3);
v_letValue_74_ = lean_ctor_get(v___x_69_, 4);
v_inferType_75_ = lean_ctor_get(v___x_69_, 5);
v_getLevel_76_ = lean_ctor_get(v___x_69_, 6);
v_congrInfo_77_ = lean_ctor_get(v___x_69_, 7);
v_defEqI_78_ = lean_ctor_get(v___x_69_, 8);
v_extensions_79_ = lean_ctor_get(v___x_69_, 9);
v_issues_80_ = lean_ctor_get(v___x_69_, 10);
v_canon_81_ = lean_ctor_get(v___x_69_, 11);
v_instanceOverrides_82_ = lean_ctor_get(v___x_69_, 12);
v_debug_83_ = lean_ctor_get_uint8(v___x_69_, sizeof(void*)*13);
v_isSharedCheck_93_ = !lean_is_exclusive(v___x_69_);
if (v_isSharedCheck_93_ == 0)
{
v___x_85_ = v___x_69_;
v_isShared_86_ = v_isSharedCheck_93_;
goto v_resetjp_84_;
}
else
{
lean_inc(v_instanceOverrides_82_);
lean_inc(v_canon_81_);
lean_inc(v_issues_80_);
lean_inc(v_extensions_79_);
lean_inc(v_defEqI_78_);
lean_inc(v_congrInfo_77_);
lean_inc(v_getLevel_76_);
lean_inc(v_inferType_75_);
lean_inc(v_letValue_74_);
lean_inc(v_proofInstInfoFVar_73_);
lean_inc(v_proofInstInfo_72_);
lean_inc(v_maxFVar_71_);
lean_inc(v_share_70_);
lean_dec(v___x_69_);
v___x_85_ = lean_box(0);
v_isShared_86_ = v_isSharedCheck_93_;
goto v_resetjp_84_;
}
v_resetjp_84_:
{
lean_object* v___x_87_; lean_object* v___x_89_; 
lean_inc(v_a_68_);
v___x_87_ = l_Lean_PersistentHashMap_insert___redArg(v___f_59_, v___f_60_, v_maxFVar_71_, v_e_50_, v_a_68_);
if (v_isShared_86_ == 0)
{
lean_ctor_set(v___x_85_, 1, v___x_87_);
v___x_89_ = v___x_85_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_92_; 
v_reuseFailAlloc_92_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_92_, 0, v_share_70_);
lean_ctor_set(v_reuseFailAlloc_92_, 1, v___x_87_);
lean_ctor_set(v_reuseFailAlloc_92_, 2, v_proofInstInfo_72_);
lean_ctor_set(v_reuseFailAlloc_92_, 3, v_proofInstInfoFVar_73_);
lean_ctor_set(v_reuseFailAlloc_92_, 4, v_letValue_74_);
lean_ctor_set(v_reuseFailAlloc_92_, 5, v_inferType_75_);
lean_ctor_set(v_reuseFailAlloc_92_, 6, v_getLevel_76_);
lean_ctor_set(v_reuseFailAlloc_92_, 7, v_congrInfo_77_);
lean_ctor_set(v_reuseFailAlloc_92_, 8, v_defEqI_78_);
lean_ctor_set(v_reuseFailAlloc_92_, 9, v_extensions_79_);
lean_ctor_set(v_reuseFailAlloc_92_, 10, v_issues_80_);
lean_ctor_set(v_reuseFailAlloc_92_, 11, v_canon_81_);
lean_ctor_set(v_reuseFailAlloc_92_, 12, v_instanceOverrides_82_);
lean_ctor_set_uint8(v_reuseFailAlloc_92_, sizeof(void*)*13, v_debug_83_);
v___x_89_ = v_reuseFailAlloc_92_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
lean_object* v___x_90_; uint8_t v_tag_91_; 
v___x_90_ = lean_st_ref_put(v_a_53_, v___x_89_);
v_tag_91_ = 0;
struct lean_results_1 _res = {v_a_68_, v_tag_91_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_50_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_67_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_67_);
lean_dec_ref(v___x_67_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check___boxed(lean_object* v_e_98_, lean_object* v_k_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v_res_107_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_check(v_e_98_, v_k_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v_a_105_);
lean_dec_ref(v_a_104_);
lean_dec(v_a_103_);
lean_dec_ref(v_a_102_);
lean_dec(v_a_101_);
lean_dec_ref(v_a_100_);
return v_res_107_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0(void){
_start:
{
lean_object* v___x_108_; 
v___x_108_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_108_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2(lean_object* v_msg_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v___x_117_; lean_object* v___x_3424__overap_118_; lean_object* v___x_119_; 
v___x_117_ = lean_obj_once(&l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0, &l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0_once, _init_l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___closed__0);
v___x_3424__overap_118_ = lean_panic_fn_borrowed(v___x_117_, v_msg_109_);
lean_inc(v___y_115_);
lean_inc_ref(v___y_114_);
lean_inc(v___y_113_);
lean_inc_ref(v___y_112_);
lean_inc(v___y_111_);
lean_inc_ref(v___y_110_);
v___x_119_ = lean_apply_7(v___x_3424__overap_118_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_119_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_119_);
lean_dec_ref(v___x_119_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2___boxed(lean_object* v_msg_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
lean_object* v_res_128_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2(v_msg_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_);
v_res_128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_128_, 0, _res.v0);
}
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
lean_dec(v___y_122_);
lean_dec_ref(v___y_121_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_129_, lean_object* v_vals_130_, lean_object* v_k_131_, lean_object* v_miss_132_, size_t v_i_133_){
_start:
{
size_t v___x_134_; uint8_t v___x_135_; 
v___x_134_ = lean_array_size(v_keys_129_);
v___x_135_ = lean_usize_dec_lt(v_i_133_, v___x_134_);
if (v___x_135_ == 0)
{
lean_inc(v_miss_132_);
return v_miss_132_;
}
else
{
lean_object* v_key_136_; size_t v___x_137_; size_t v___x_138_; uint8_t v___x_139_; 
v_key_136_ = lean_array_uget_borrowed(v_keys_129_, v_i_133_);
v___x_137_ = lean_ptr_addr(v_k_131_);
v___x_138_ = lean_ptr_addr(v_key_136_);
v___x_139_ = lean_usize_dec_eq(v___x_137_, v___x_138_);
if (v___x_139_ == 0)
{
size_t v___x_140_; size_t v___x_141_; 
v___x_140_ = ((size_t)1ULL);
v___x_141_ = lean_usize_add(v_i_133_, v___x_140_);
v_i_133_ = v___x_141_;
goto _start;
}
else
{
lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_143_ = lean_array_uget_borrowed(v_vals_130_, v_i_133_);
lean_inc(v___x_143_);
v___x_144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_144_, 0, v___x_143_);
return v___x_144_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_145_, lean_object* v_vals_146_, lean_object* v_k_147_, lean_object* v_miss_148_, lean_object* v_i_149_){
_start:
{
size_t v_i_boxed_150_; lean_object* v_res_151_; 
v_i_boxed_150_ = lean_unbox_usize(v_i_149_);
lean_dec(v_i_149_);
v_res_151_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(v_keys_145_, v_vals_146_, v_k_147_, v_miss_148_, v_i_boxed_150_);
lean_dec(v_miss_148_);
lean_dec_ref(v_k_147_);
lean_dec_ref(v_vals_146_);
lean_dec_ref(v_keys_145_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(lean_object* v_x_152_, size_t v_x_153_, lean_object* v_x_154_){
_start:
{
if (lean_ptr_tag(v_x_152_) == 0)
{
lean_object* v_es_155_; lean_object* v___x_156_; size_t v___x_157_; size_t v___x_158_; lean_object* v_j_159_; lean_object* v___x_160_; 
v_es_155_ = lean_ctor_get(v_x_152_, 0);
v___x_156_ = lean_box(2);
v___x_157_ = ((size_t)31ULL);
v___x_158_ = lean_usize_land(v_x_153_, v___x_157_);
v_j_159_ = lean_usize_to_nat(v___x_158_);
v___x_160_ = lean_array_get_borrowed(v___x_156_, v_es_155_, v_j_159_);
lean_dec(v_j_159_);
switch(lean_obj_tag(v___x_160_))
{
case 0:
{
lean_object* v_key_161_; lean_object* v_val_162_; size_t v___x_163_; size_t v___x_164_; uint8_t v___x_165_; 
v_key_161_ = lean_ctor_get(v___x_160_, 0);
v_val_162_ = lean_ctor_get(v___x_160_, 1);
v___x_163_ = lean_ptr_addr(v_x_154_);
v___x_164_ = lean_ptr_addr(v_key_161_);
v___x_165_ = lean_usize_dec_eq(v___x_163_, v___x_164_);
if (v___x_165_ == 0)
{
lean_object* v___x_166_; 
v___x_166_ = lean_box(0);
return v___x_166_;
}
else
{
lean_object* v___x_167_; 
lean_inc(v_val_162_);
v___x_167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_167_, 0, v_val_162_);
return v___x_167_;
}
}
case 1:
{
lean_object* v_node_168_; size_t v___x_169_; size_t v___x_170_; 
v_node_168_ = lean_ctor_get(v___x_160_, 0);
v___x_169_ = ((size_t)5ULL);
v___x_170_ = lean_usize_shift_right(v_x_153_, v___x_169_);
v_x_152_ = v_node_168_;
v_x_153_ = v___x_170_;
goto _start;
}
case 2:
{
lean_object* v___x_172_; 
v___x_172_ = lean_box(0);
return v___x_172_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_173_; lean_object* v_vs_174_; lean_object* v___x_175_; size_t v_i_176_; lean_object* v___x_177_; 
v_ks_173_ = lean_ctor_get(v_x_152_, 0);
v_vs_174_ = lean_ctor_get(v_x_152_, 1);
v___x_175_ = lean_box(0);
v_i_176_ = ((size_t)0ULL);
v___x_177_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(v_ks_173_, v_vs_174_, v_x_154_, v___x_175_, v_i_176_);
return v___x_177_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_178_, lean_object* v_x_179_, lean_object* v_x_180_){
_start:
{
size_t v_x_3936__boxed_181_; lean_object* v_res_182_; 
v_x_3936__boxed_181_ = lean_unbox_usize(v_x_179_);
lean_dec(v_x_179_);
v_res_182_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(v_x_178_, v_x_3936__boxed_181_, v_x_180_);
lean_dec_ref(v_x_180_);
lean_dec_ref(v_x_178_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(lean_object* v_x_183_, lean_object* v_x_184_){
_start:
{
size_t v___x_185_; size_t v___x_186_; size_t v___x_187_; uint64_t v___x_188_; size_t v___x_189_; lean_object* v___x_190_; 
v___x_185_ = lean_ptr_addr(v_x_184_);
v___x_186_ = ((size_t)3ULL);
v___x_187_ = lean_usize_shift_right(v___x_185_, v___x_186_);
v___x_188_ = lean_usize_to_uint64(v___x_187_);
v___x_189_ = lean_uint64_to_usize(v___x_188_);
v___x_190_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(v_x_183_, v___x_189_, v_x_184_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg___boxed(lean_object* v_x_191_, lean_object* v_x_192_){
_start:
{
lean_object* v_res_193_; 
v_res_193_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_x_191_, v_x_192_);
lean_dec_ref(v_x_192_);
lean_dec_ref(v_x_191_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6___redArg(lean_object* v_x_194_, lean_object* v_x_195_, lean_object* v_x_196_, lean_object* v_x_197_){
_start:
{
lean_object* v_ks_198_; lean_object* v_vs_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_225_; 
v_ks_198_ = lean_ctor_get(v_x_194_, 0);
v_vs_199_ = lean_ctor_get(v_x_194_, 1);
v_isSharedCheck_225_ = !lean_is_exclusive(v_x_194_);
if (v_isSharedCheck_225_ == 0)
{
v___x_201_ = v_x_194_;
v_isShared_202_ = v_isSharedCheck_225_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_vs_199_);
lean_inc(v_ks_198_);
lean_dec(v_x_194_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_225_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_203_ = lean_array_get_size(v_ks_198_);
v___x_204_ = lean_nat_dec_lt(v_x_195_, v___x_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_208_; 
lean_dec(v_x_195_);
v___x_205_ = lean_array_push(v_ks_198_, v_x_196_);
v___x_206_ = lean_array_push(v_vs_199_, v_x_197_);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 1, v___x_206_);
lean_ctor_set(v___x_201_, 0, v___x_205_);
v___x_208_ = v___x_201_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v___x_205_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v___x_206_);
v___x_208_ = v_reuseFailAlloc_209_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
return v___x_208_;
}
}
else
{
lean_object* v_k_x27_210_; size_t v___x_211_; size_t v___x_212_; uint8_t v___x_213_; 
v_k_x27_210_ = lean_array_fget_borrowed(v_ks_198_, v_x_195_);
v___x_211_ = lean_ptr_addr(v_x_196_);
v___x_212_ = lean_ptr_addr(v_k_x27_210_);
v___x_213_ = lean_usize_dec_eq(v___x_211_, v___x_212_);
if (v___x_213_ == 0)
{
lean_object* v___x_215_; 
if (v_isShared_202_ == 0)
{
v___x_215_ = v___x_201_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v_ks_198_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v_vs_199_);
v___x_215_ = v_reuseFailAlloc_219_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_216_ = lean_unsigned_to_nat(1u);
v___x_217_ = lean_nat_add(v_x_195_, v___x_216_);
lean_dec(v_x_195_);
v_x_194_ = v___x_215_;
v_x_195_ = v___x_217_;
goto _start;
}
}
else
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_223_; 
v___x_220_ = lean_array_fset(v_ks_198_, v_x_195_, v_x_196_);
v___x_221_ = lean_array_fset(v_vs_199_, v_x_195_, v_x_197_);
lean_dec(v_x_195_);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 1, v___x_221_);
lean_ctor_set(v___x_201_, 0, v___x_220_);
v___x_223_ = v___x_201_;
goto v_reusejp_222_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___x_220_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v___x_221_);
v___x_223_ = v_reuseFailAlloc_224_;
goto v_reusejp_222_;
}
v_reusejp_222_:
{
return v___x_223_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5___redArg(lean_object* v_n_226_, lean_object* v_k_227_, lean_object* v_v_228_){
_start:
{
lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_229_ = lean_unsigned_to_nat(0u);
v___x_230_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6___redArg(v_n_226_, v___x_229_, v_k_227_, v_v_228_);
return v___x_230_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_231_; 
v___x_231_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(lean_object* v_x_232_, size_t v_x_233_, size_t v_x_234_, lean_object* v_x_235_, lean_object* v_x_236_){
_start:
{
if (lean_ptr_tag(v_x_232_) == 0)
{
lean_object* v_es_237_; size_t v___x_238_; size_t v___x_239_; lean_object* v_j_240_; lean_object* v___x_241_; uint8_t v___x_242_; 
v_es_237_ = lean_ctor_get(v_x_232_, 0);
v___x_238_ = ((size_t)31ULL);
v___x_239_ = lean_usize_land(v_x_233_, v___x_238_);
v_j_240_ = lean_usize_to_nat(v___x_239_);
v___x_241_ = lean_array_get_size(v_es_237_);
v___x_242_ = lean_nat_dec_lt(v_j_240_, v___x_241_);
if (v___x_242_ == 0)
{
lean_dec(v_j_240_);
lean_dec(v_x_236_);
lean_dec_ref(v_x_235_);
return v_x_232_;
}
else
{
lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_284_; 
lean_inc_ref(v_es_237_);
v_isSharedCheck_284_ = !lean_is_exclusive(v_x_232_);
if (v_isSharedCheck_284_ == 0)
{
lean_object* v_unused_285_; 
v_unused_285_ = lean_ctor_get(v_x_232_, 0);
lean_dec(v_unused_285_);
v___x_244_ = v_x_232_;
v_isShared_245_ = v_isSharedCheck_284_;
goto v_resetjp_243_;
}
else
{
lean_dec(v_x_232_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_284_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v_xs_246_; lean_object* v_v_247_; lean_object* v___x_248_; lean_object* v_xs_x27_249_; lean_object* v___y_251_; 
v_xs_246_ = lean_ensure_exclusive_array(v_es_237_);
v_v_247_ = lean_array_fget_borrowed(v_xs_246_, v_j_240_);
v___x_248_ = lean_box(0);
v_xs_x27_249_ = lean_array_fset_exclusive_no_dec(v_xs_246_, v_j_240_, v___x_248_);
switch(lean_obj_tag(v_v_247_))
{
case 0:
{
lean_object* v_key_256_; lean_object* v_val_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_269_; 
v_key_256_ = lean_ctor_get(v_v_247_, 0);
v_val_257_ = lean_ctor_get(v_v_247_, 1);
v_isSharedCheck_269_ = !lean_is_exclusive(v_v_247_);
if (v_isSharedCheck_269_ == 0)
{
v___x_259_ = v_v_247_;
v_isShared_260_ = v_isSharedCheck_269_;
goto v_resetjp_258_;
}
else
{
lean_inc(v_val_257_);
lean_inc(v_key_256_);
lean_dec(v_v_247_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_269_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
size_t v___x_261_; size_t v___x_262_; uint8_t v___x_263_; 
v___x_261_ = lean_ptr_addr(v_x_235_);
v___x_262_ = lean_ptr_addr(v_key_256_);
v___x_263_ = lean_usize_dec_eq(v___x_261_, v___x_262_);
if (v___x_263_ == 0)
{
lean_object* v___x_264_; lean_object* v___x_265_; 
lean_del_object(v___x_259_);
v___x_264_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_256_, v_val_257_, v_x_235_, v_x_236_);
v___x_265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_265_, 0, v___x_264_);
v___y_251_ = v___x_265_;
goto v___jp_250_;
}
else
{
lean_object* v___x_267_; 
lean_dec(v_val_257_);
lean_dec(v_key_256_);
if (v_isShared_260_ == 0)
{
lean_ctor_set(v___x_259_, 1, v_x_236_);
lean_ctor_set(v___x_259_, 0, v_x_235_);
v___x_267_ = v___x_259_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v_x_235_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v_x_236_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
v___y_251_ = v___x_267_;
goto v___jp_250_;
}
}
}
}
case 1:
{
lean_object* v_node_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_282_; 
v_node_270_ = lean_ctor_get(v_v_247_, 0);
v_isSharedCheck_282_ = !lean_is_exclusive(v_v_247_);
if (v_isSharedCheck_282_ == 0)
{
v___x_272_ = v_v_247_;
v_isShared_273_ = v_isSharedCheck_282_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_node_270_);
lean_dec(v_v_247_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_282_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
size_t v___x_274_; size_t v___x_275_; size_t v___x_276_; size_t v___x_277_; lean_object* v___x_278_; lean_object* v___x_280_; 
v___x_274_ = ((size_t)5ULL);
v___x_275_ = lean_usize_shift_right(v_x_233_, v___x_274_);
v___x_276_ = ((size_t)1ULL);
v___x_277_ = lean_usize_add(v_x_234_, v___x_276_);
v___x_278_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_node_270_, v___x_275_, v___x_277_, v_x_235_, v_x_236_);
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 0, v___x_278_);
v___x_280_ = v___x_272_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v___x_278_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
v___y_251_ = v___x_280_;
goto v___jp_250_;
}
}
}
case 2:
{
lean_object* v___x_283_; 
v___x_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_283_, 0, v_x_235_);
lean_ctor_set(v___x_283_, 1, v_x_236_);
v___y_251_ = v___x_283_;
goto v___jp_250_;
}
default: LEAN_UNREACHABLE();
}
v___jp_250_:
{
lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_252_ = lean_array_fset(v_xs_x27_249_, v_j_240_, v___y_251_);
lean_dec(v_j_240_);
if (v_isShared_245_ == 0)
{
lean_ctor_set(v___x_244_, 0, v___x_252_);
v___x_254_ = v___x_244_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_252_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
}
}
}
else
{
lean_object* v_ks_286_; lean_object* v_vs_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_305_; 
v_ks_286_ = lean_ctor_get(v_x_232_, 0);
v_vs_287_ = lean_ctor_get(v_x_232_, 1);
v_isSharedCheck_305_ = !lean_is_exclusive(v_x_232_);
if (v_isSharedCheck_305_ == 0)
{
v___x_289_ = v_x_232_;
v_isShared_290_ = v_isSharedCheck_305_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_vs_287_);
lean_inc(v_ks_286_);
lean_dec(v_x_232_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_305_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v___x_292_; 
if (v_isShared_290_ == 0)
{
v___x_292_ = v___x_289_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_ks_286_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_vs_287_);
v___x_292_ = v_reuseFailAlloc_304_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
lean_object* v_newNode_293_; size_t v___x_294_; uint8_t v___x_295_; 
v_newNode_293_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5___redArg(v___x_292_, v_x_235_, v_x_236_);
v___x_294_ = ((size_t)7ULL);
v___x_295_ = lean_usize_dec_le(v___x_294_, v_x_234_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; lean_object* v___x_297_; uint8_t v___x_298_; 
v___x_296_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_293_);
v___x_297_ = lean_unsigned_to_nat(4u);
v___x_298_ = lean_nat_dec_lt(v___x_296_, v___x_297_);
lean_dec(v___x_296_);
if (v___x_298_ == 0)
{
lean_object* v_ks_299_; lean_object* v_vs_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v_ks_299_ = lean_ctor_get(v_newNode_293_, 0);
lean_inc_ref(v_ks_299_);
v_vs_300_ = lean_ctor_get(v_newNode_293_, 1);
lean_inc_ref(v_vs_300_);
lean_dec_ref(v_newNode_293_);
v___x_301_ = lean_unsigned_to_nat(0u);
v___x_302_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___closed__0);
v___x_303_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(v_x_234_, v_ks_299_, v_vs_300_, v___x_301_, v___x_302_);
lean_dec_ref(v_vs_300_);
lean_dec_ref(v_ks_299_);
return v___x_303_;
}
else
{
return v_newNode_293_;
}
}
else
{
return v_newNode_293_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(size_t v_depth_306_, lean_object* v_keys_307_, lean_object* v_vals_308_, lean_object* v_i_309_, lean_object* v_entries_310_){
_start:
{
lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_311_ = lean_array_get_size(v_keys_307_);
v___x_312_ = lean_nat_dec_lt(v_i_309_, v___x_311_);
if (v___x_312_ == 0)
{
lean_dec(v_i_309_);
return v_entries_310_;
}
else
{
lean_object* v_k_313_; lean_object* v_v_314_; size_t v___x_315_; size_t v___x_316_; size_t v___x_317_; uint64_t v___x_318_; size_t v_h_319_; size_t v___x_320_; lean_object* v___x_321_; size_t v___x_322_; size_t v___x_323_; size_t v___x_324_; size_t v_h_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v_k_313_ = lean_array_fget_borrowed(v_keys_307_, v_i_309_);
v_v_314_ = lean_array_fget_borrowed(v_vals_308_, v_i_309_);
v___x_315_ = lean_ptr_addr(v_k_313_);
v___x_316_ = ((size_t)3ULL);
v___x_317_ = lean_usize_shift_right(v___x_315_, v___x_316_);
v___x_318_ = lean_usize_to_uint64(v___x_317_);
v_h_319_ = lean_uint64_to_usize(v___x_318_);
v___x_320_ = ((size_t)5ULL);
v___x_321_ = lean_unsigned_to_nat(1u);
v___x_322_ = ((size_t)1ULL);
v___x_323_ = lean_usize_sub(v_depth_306_, v___x_322_);
v___x_324_ = lean_usize_mul(v___x_320_, v___x_323_);
v_h_325_ = lean_usize_shift_right(v_h_319_, v___x_324_);
v___x_326_ = lean_nat_add(v_i_309_, v___x_321_);
lean_dec(v_i_309_);
lean_inc(v_v_314_);
lean_inc(v_k_313_);
v___x_327_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_entries_310_, v_h_325_, v_depth_306_, v_k_313_, v_v_314_);
v_i_309_ = v___x_326_;
v_entries_310_ = v___x_327_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg___boxed(lean_object* v_depth_329_, lean_object* v_keys_330_, lean_object* v_vals_331_, lean_object* v_i_332_, lean_object* v_entries_333_){
_start:
{
size_t v_depth_boxed_334_; lean_object* v_res_335_; 
v_depth_boxed_334_ = lean_unbox_usize(v_depth_329_);
lean_dec(v_depth_329_);
v_res_335_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(v_depth_boxed_334_, v_keys_330_, v_vals_331_, v_i_332_, v_entries_333_);
lean_dec_ref(v_vals_331_);
lean_dec_ref(v_keys_330_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg___boxed(lean_object* v_x_336_, lean_object* v_x_337_, lean_object* v_x_338_, lean_object* v_x_339_, lean_object* v_x_340_){
_start:
{
size_t v_x_4088__boxed_341_; size_t v_x_4089__boxed_342_; lean_object* v_res_343_; 
v_x_4088__boxed_341_ = lean_unbox_usize(v_x_337_);
lean_dec(v_x_337_);
v_x_4089__boxed_342_ = lean_unbox_usize(v_x_338_);
lean_dec(v_x_338_);
v_res_343_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_x_336_, v_x_4088__boxed_341_, v_x_4089__boxed_342_, v_x_339_, v_x_340_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(lean_object* v_x_344_, lean_object* v_x_345_, lean_object* v_x_346_){
_start:
{
size_t v___x_347_; size_t v___x_348_; size_t v___x_349_; uint64_t v___x_350_; size_t v___x_351_; size_t v___x_352_; lean_object* v___x_353_; 
v___x_347_ = lean_ptr_addr(v_x_345_);
v___x_348_ = ((size_t)3ULL);
v___x_349_ = lean_usize_shift_right(v___x_347_, v___x_348_);
v___x_350_ = lean_usize_to_uint64(v___x_349_);
v___x_351_ = lean_uint64_to_usize(v___x_350_);
v___x_352_ = ((size_t)1ULL);
v___x_353_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_x_344_, v___x_351_, v___x_352_, v_x_345_, v_x_346_);
return v___x_353_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3(void){
_start:
{
lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_357_ = ((lean_object*)(l_Lean_Meta_Sym_getMaxFVar_x3f___closed__2));
v___x_358_ = lean_unsigned_to_nat(37u);
v___x_359_ = lean_unsigned_to_nat(52u);
v___x_360_ = ((lean_object*)(l_Lean_Meta_Sym_getMaxFVar_x3f___closed__1));
v___x_361_ = ((lean_object*)(l_Lean_Meta_Sym_getMaxFVar_x3f___closed__0));
v___x_362_ = l_mkPanicMessageWithDecl(v___x_361_, v___x_360_, v___x_359_, v___x_358_, v___x_357_);
return v___x_362_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getMaxFVar_x3f(lean_object* v_e_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_){
_start:
{
lean_object* v_a_372_; lean_object* v___y_399_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v___y_406_; lean_object* v_d_444_; lean_object* v_b_445_; lean_object* v___y_446_; lean_object* v___y_447_; lean_object* v___y_448_; lean_object* v___y_449_; lean_object* v___y_450_; lean_object* v___y_451_; 
switch(lean_ptr_tag(v_e_363_))
{
case 1:
{
lean_object* v_fvarId_456_; lean_object* v___x_457_; uint8_t v_tag_458_; 
v_fvarId_456_ = lean_ctor_get(v_e_363_, 0);
lean_inc(v_fvarId_456_);
lean_dec_ref_known(v_e_363_, 1);
v___x_457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_457_, 0, v_fvarId_456_);
v_tag_458_ = 0;
struct lean_results_1 _res = {v___x_457_, v_tag_458_};
return _res;
}
case 2:
{
lean_object* v_mvarId_459_; uint8_t v___x_486_; 
v_mvarId_459_ = lean_ctor_get(v_e_363_, 0);
v___x_486_ = l_Lean_Expr_hasFVar(v_e_363_);
if (v___x_486_ == 0)
{
uint8_t v___x_487_; 
v___x_487_ = l_Lean_Expr_hasMVar(v_e_363_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; uint8_t v_tag_489_; 
lean_dec_ref_known(v_e_363_, 1);
v___x_488_ = lean_box(0);
v_tag_489_ = 0;
struct lean_results_1 _res = {v___x_488_, v_tag_489_};
return _res;
}
else
{
goto v___jp_460_;
}
}
else
{
goto v___jp_460_;
}
v___jp_460_:
{
lean_object* v___x_461_; lean_object* v_maxFVar_462_; lean_object* v___x_463_; 
v___x_461_ = lean_st_ref_get(v_a_365_);
v_maxFVar_462_ = lean_ctor_get(v___x_461_, 1);
lean_inc_ref(v_maxFVar_462_);
lean_dec(v___x_461_);
v___x_463_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_462_, v_e_363_);
lean_dec_ref(v_maxFVar_462_);
if (lean_obj_tag(v___x_463_) == 1)
{
lean_object* v_val_464_; uint8_t v_tag_465_; 
lean_dec_ref_known(v_e_363_, 1);
v_val_464_ = lean_ctor_get(v___x_463_, 0);
lean_inc(v_val_464_);
lean_dec_ref_known(v___x_463_, 1);
v_tag_465_ = 0;
struct lean_results_1 _res = {v_val_464_, v_tag_465_};
return _res;
}
else
{
lean_object* v___y_466_; uint8_t v___y_467_; 
lean_dec(v___x_463_);
lean_inc(v_mvarId_459_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_459_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v___y_466_ = _res.v0;
v___y_467_ = _res.v1;
}
if (v___y_467_ == 0)
{
lean_object* v_lctx_468_; lean_object* v_decls_469_; uint8_t v___x_470_; 
v_lctx_468_ = lean_ctor_get(v___y_466_, 1);
lean_inc_ref(v_lctx_468_);
lean_dec(v___y_466_);
v_decls_469_ = lean_ctor_get(v_lctx_468_, 1);
v___x_470_ = l_Lean_PersistentArray_isEmpty___redArg(v_decls_469_);
if (v___x_470_ == 0)
{
lean_object* v___x_471_; 
v___x_471_ = l_Lean_LocalContext_lastDecl(v_lctx_468_);
lean_dec_ref(v_lctx_468_);
if (lean_obj_tag(v___x_471_) == 1)
{
lean_object* v_val_472_; lean_object* v___x_474_; uint8_t v_isShared_475_; uint8_t v_isSharedCheck_480_; 
v_val_472_ = lean_ctor_get(v___x_471_, 0);
v_isSharedCheck_480_ = !lean_is_exclusive(v___x_471_);
if (v_isSharedCheck_480_ == 0)
{
v___x_474_ = v___x_471_;
v_isShared_475_ = v_isSharedCheck_480_;
goto v_resetjp_473_;
}
else
{
lean_inc(v_val_472_);
lean_dec(v___x_471_);
v___x_474_ = lean_box(0);
v_isShared_475_ = v_isSharedCheck_480_;
goto v_resetjp_473_;
}
v_resetjp_473_:
{
lean_object* v___x_476_; lean_object* v___x_478_; 
v___x_476_ = l_Lean_LocalDecl_fvarId(v_val_472_);
lean_dec(v_val_472_);
if (v_isShared_475_ == 0)
{
lean_ctor_set(v___x_474_, 0, v___x_476_);
v___x_478_ = v___x_474_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v___x_476_);
v___x_478_ = v_reuseFailAlloc_479_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
v_a_372_ = v___x_478_;
goto v___jp_371_;
}
}
}
else
{
lean_object* v___x_481_; lean_object* v___y_482_; uint8_t v___y_483_; 
lean_dec(v___x_471_);
v___x_481_ = lean_obj_once(&l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3, &l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3_once, _init_l_Lean_Meta_Sym_getMaxFVar_x3f___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__2(v___x_481_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v___y_482_ = _res.v0;
v___y_483_ = _res.v1;
}
if (v___y_483_ == 0)
{
v_a_372_ = v___y_482_;
goto v___jp_371_;
}
else
{
lean_dec_ref_known(v_e_363_, 1);
struct lean_results_1 _res = {v___y_482_, v___y_483_};
return _res;
}
}
}
else
{
lean_object* v___x_484_; 
lean_dec_ref(v_lctx_468_);
v___x_484_ = lean_box(0);
v_a_372_ = v___x_484_;
goto v___jp_371_;
}
}
else
{
uint8_t v_tag_485_; 
lean_dec_ref_known(v_e_363_, 1);
v_tag_485_ = 1;
struct lean_results_1 _res = {v___y_466_, v_tag_485_};
return _res;
}
}
}
}
case 5:
{
lean_object* v_fn_490_; lean_object* v_arg_491_; uint8_t v___x_529_; 
v_fn_490_ = lean_ctor_get(v_e_363_, 0);
v_arg_491_ = lean_ctor_get(v_e_363_, 1);
v___x_529_ = l_Lean_Expr_hasFVar(v_e_363_);
if (v___x_529_ == 0)
{
uint8_t v___x_530_; 
v___x_530_ = l_Lean_Expr_hasMVar(v_e_363_);
if (v___x_530_ == 0)
{
lean_object* v___x_531_; uint8_t v_tag_532_; 
lean_dec_ref_known(v_e_363_, 2);
v___x_531_ = lean_box(0);
v_tag_532_ = 0;
struct lean_results_1 _res = {v___x_531_, v_tag_532_};
return _res;
}
else
{
goto v___jp_492_;
}
}
else
{
goto v___jp_492_;
}
v___jp_492_:
{
lean_object* v___x_493_; lean_object* v_maxFVar_494_; lean_object* v___x_495_; 
v___x_493_ = lean_st_ref_get(v_a_365_);
v_maxFVar_494_ = lean_ctor_get(v___x_493_, 1);
lean_inc_ref(v_maxFVar_494_);
lean_dec(v___x_493_);
v___x_495_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_494_, v_e_363_);
lean_dec_ref(v_maxFVar_494_);
if (lean_obj_tag(v___x_495_) == 1)
{
lean_object* v_val_496_; uint8_t v_tag_497_; 
lean_dec_ref_known(v_e_363_, 2);
v_val_496_ = lean_ctor_get(v___x_495_, 0);
lean_inc(v_val_496_);
lean_dec_ref_known(v___x_495_, 1);
v_tag_497_ = 0;
struct lean_results_1 _res = {v_val_496_, v_tag_497_};
return _res;
}
else
{
lean_object* v___y_498_; uint8_t v___y_499_; 
lean_dec(v___x_495_);
lean_inc_ref(v_fn_490_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getMaxFVar_x3f(v_fn_490_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
lean_object* v___y_500_; uint8_t v___y_501_; 
lean_inc_ref(v_arg_491_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getMaxFVar_x3f(v_arg_491_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
lean_object* v___y_502_; uint8_t v___y_503_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v___y_498_, v___y_500_, v_a_366_, v_a_368_, v_a_369_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
lean_object* v___x_504_; lean_object* v_share_505_; lean_object* v_maxFVar_506_; lean_object* v_proofInstInfo_507_; lean_object* v_proofInstInfoFVar_508_; lean_object* v_letValue_509_; lean_object* v_inferType_510_; lean_object* v_getLevel_511_; lean_object* v_congrInfo_512_; lean_object* v_defEqI_513_; lean_object* v_extensions_514_; lean_object* v_issues_515_; lean_object* v_canon_516_; lean_object* v_instanceOverrides_517_; uint8_t v_debug_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_528_; 
v___x_504_ = lean_st_ref_take(v_a_365_);
v_share_505_ = lean_ctor_get(v___x_504_, 0);
v_maxFVar_506_ = lean_ctor_get(v___x_504_, 1);
v_proofInstInfo_507_ = lean_ctor_get(v___x_504_, 2);
v_proofInstInfoFVar_508_ = lean_ctor_get(v___x_504_, 3);
v_letValue_509_ = lean_ctor_get(v___x_504_, 4);
v_inferType_510_ = lean_ctor_get(v___x_504_, 5);
v_getLevel_511_ = lean_ctor_get(v___x_504_, 6);
v_congrInfo_512_ = lean_ctor_get(v___x_504_, 7);
v_defEqI_513_ = lean_ctor_get(v___x_504_, 8);
v_extensions_514_ = lean_ctor_get(v___x_504_, 9);
v_issues_515_ = lean_ctor_get(v___x_504_, 10);
v_canon_516_ = lean_ctor_get(v___x_504_, 11);
v_instanceOverrides_517_ = lean_ctor_get(v___x_504_, 12);
v_debug_518_ = lean_ctor_get_uint8(v___x_504_, sizeof(void*)*13);
v_isSharedCheck_528_ = !lean_is_exclusive(v___x_504_);
if (v_isSharedCheck_528_ == 0)
{
v___x_520_ = v___x_504_;
v_isShared_521_ = v_isSharedCheck_528_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_instanceOverrides_517_);
lean_inc(v_canon_516_);
lean_inc(v_issues_515_);
lean_inc(v_extensions_514_);
lean_inc(v_defEqI_513_);
lean_inc(v_congrInfo_512_);
lean_inc(v_getLevel_511_);
lean_inc(v_inferType_510_);
lean_inc(v_letValue_509_);
lean_inc(v_proofInstInfoFVar_508_);
lean_inc(v_proofInstInfo_507_);
lean_inc(v_maxFVar_506_);
lean_inc(v_share_505_);
lean_dec(v___x_504_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_528_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v___x_522_; lean_object* v___x_524_; 
lean_inc(v___y_502_);
v___x_522_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_506_, v_e_363_, v___y_502_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 1, v___x_522_);
v___x_524_ = v___x_520_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_share_505_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v___x_522_);
lean_ctor_set(v_reuseFailAlloc_527_, 2, v_proofInstInfo_507_);
lean_ctor_set(v_reuseFailAlloc_527_, 3, v_proofInstInfoFVar_508_);
lean_ctor_set(v_reuseFailAlloc_527_, 4, v_letValue_509_);
lean_ctor_set(v_reuseFailAlloc_527_, 5, v_inferType_510_);
lean_ctor_set(v_reuseFailAlloc_527_, 6, v_getLevel_511_);
lean_ctor_set(v_reuseFailAlloc_527_, 7, v_congrInfo_512_);
lean_ctor_set(v_reuseFailAlloc_527_, 8, v_defEqI_513_);
lean_ctor_set(v_reuseFailAlloc_527_, 9, v_extensions_514_);
lean_ctor_set(v_reuseFailAlloc_527_, 10, v_issues_515_);
lean_ctor_set(v_reuseFailAlloc_527_, 11, v_canon_516_);
lean_ctor_set(v_reuseFailAlloc_527_, 12, v_instanceOverrides_517_);
lean_ctor_set_uint8(v_reuseFailAlloc_527_, sizeof(void*)*13, v_debug_518_);
v___x_524_ = v_reuseFailAlloc_527_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
lean_object* v___x_525_; uint8_t v_tag_526_; 
v___x_525_ = lean_st_ref_put(v_a_365_, v___x_524_);
v_tag_526_ = 0;
struct lean_results_1 _res = {v___y_502_, v_tag_526_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_e_363_, 2);
struct lean_results_1 _res = {v___y_502_, v___y_503_};
return _res;
}
}
else
{
lean_dec(v___y_498_);
lean_dec_ref_known(v_e_363_, 2);
struct lean_results_1 _res = {v___y_500_, v___y_501_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_363_, 2);
struct lean_results_1 _res = {v___y_498_, v___y_499_};
return _res;
}
}
}
}
case 6:
{
lean_object* v_binderType_533_; lean_object* v_body_534_; 
v_binderType_533_ = lean_ctor_get(v_e_363_, 1);
v_body_534_ = lean_ctor_get(v_e_363_, 2);
lean_inc_ref(v_body_534_);
lean_inc_ref(v_binderType_533_);
v_d_444_ = v_binderType_533_;
v_b_445_ = v_body_534_;
v___y_446_ = v_a_364_;
v___y_447_ = v_a_365_;
v___y_448_ = v_a_366_;
v___y_449_ = v_a_367_;
v___y_450_ = v_a_368_;
v___y_451_ = v_a_369_;
goto v___jp_443_;
}
case 7:
{
lean_object* v_binderType_535_; lean_object* v_body_536_; 
v_binderType_535_ = lean_ctor_get(v_e_363_, 1);
v_body_536_ = lean_ctor_get(v_e_363_, 2);
lean_inc_ref(v_body_536_);
lean_inc_ref(v_binderType_535_);
v_d_444_ = v_binderType_535_;
v_b_445_ = v_body_536_;
v___y_446_ = v_a_364_;
v___y_447_ = v_a_365_;
v___y_448_ = v_a_366_;
v___y_449_ = v_a_367_;
v___y_450_ = v_a_368_;
v___y_451_ = v_a_369_;
goto v___jp_443_;
}
case 8:
{
lean_object* v_type_537_; lean_object* v_value_538_; lean_object* v_body_539_; uint8_t v___x_581_; 
v_type_537_ = lean_ctor_get(v_e_363_, 1);
v_value_538_ = lean_ctor_get(v_e_363_, 2);
v_body_539_ = lean_ctor_get(v_e_363_, 3);
v___x_581_ = l_Lean_Expr_hasFVar(v_e_363_);
if (v___x_581_ == 0)
{
uint8_t v___x_582_; 
v___x_582_ = l_Lean_Expr_hasMVar(v_e_363_);
if (v___x_582_ == 0)
{
lean_object* v___x_583_; uint8_t v_tag_584_; 
lean_dec_ref_known(v_e_363_, 4);
v___x_583_ = lean_box(0);
v_tag_584_ = 0;
struct lean_results_1 _res = {v___x_583_, v_tag_584_};
return _res;
}
else
{
goto v___jp_540_;
}
}
else
{
goto v___jp_540_;
}
v___jp_540_:
{
lean_object* v___x_541_; lean_object* v_maxFVar_542_; lean_object* v___x_543_; 
v___x_541_ = lean_st_ref_get(v_a_365_);
v_maxFVar_542_ = lean_ctor_get(v___x_541_, 1);
lean_inc_ref(v_maxFVar_542_);
lean_dec(v___x_541_);
v___x_543_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_542_, v_e_363_);
lean_dec_ref(v_maxFVar_542_);
if (lean_obj_tag(v___x_543_) == 1)
{
lean_object* v_val_544_; uint8_t v_tag_545_; 
lean_dec_ref_known(v_e_363_, 4);
v_val_544_ = lean_ctor_get(v___x_543_, 0);
lean_inc(v_val_544_);
lean_dec_ref_known(v___x_543_, 1);
v_tag_545_ = 0;
struct lean_results_1 _res = {v_val_544_, v_tag_545_};
return _res;
}
else
{
lean_object* v___y_546_; uint8_t v___y_547_; 
lean_dec(v___x_543_);
lean_inc_ref(v_type_537_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getMaxFVar_x3f(v_type_537_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v___y_546_ = _res.v0;
v___y_547_ = _res.v1;
}
if (v___y_547_ == 0)
{
lean_object* v___y_548_; uint8_t v___y_549_; 
lean_inc_ref(v_value_538_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getMaxFVar_x3f(v_value_538_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v___y_548_ = _res.v0;
v___y_549_ = _res.v1;
}
if (v___y_549_ == 0)
{
lean_object* v___y_550_; uint8_t v___y_551_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v___y_546_, v___y_548_, v_a_366_, v_a_368_, v_a_369_);
v___y_550_ = _res.v0;
v___y_551_ = _res.v1;
}
if (v___y_551_ == 0)
{
lean_object* v___y_552_; uint8_t v___y_553_; 
lean_inc_ref(v_body_539_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getMaxFVar_x3f(v_body_539_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v___y_552_ = _res.v0;
v___y_553_ = _res.v1;
}
if (v___y_553_ == 0)
{
lean_object* v___y_554_; uint8_t v___y_555_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v___y_550_, v___y_552_, v_a_366_, v_a_368_, v_a_369_);
v___y_554_ = _res.v0;
v___y_555_ = _res.v1;
}
if (v___y_555_ == 0)
{
lean_object* v___x_556_; lean_object* v_share_557_; lean_object* v_maxFVar_558_; lean_object* v_proofInstInfo_559_; lean_object* v_proofInstInfoFVar_560_; lean_object* v_letValue_561_; lean_object* v_inferType_562_; lean_object* v_getLevel_563_; lean_object* v_congrInfo_564_; lean_object* v_defEqI_565_; lean_object* v_extensions_566_; lean_object* v_issues_567_; lean_object* v_canon_568_; lean_object* v_instanceOverrides_569_; uint8_t v_debug_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_580_; 
v___x_556_ = lean_st_ref_take(v_a_365_);
v_share_557_ = lean_ctor_get(v___x_556_, 0);
v_maxFVar_558_ = lean_ctor_get(v___x_556_, 1);
v_proofInstInfo_559_ = lean_ctor_get(v___x_556_, 2);
v_proofInstInfoFVar_560_ = lean_ctor_get(v___x_556_, 3);
v_letValue_561_ = lean_ctor_get(v___x_556_, 4);
v_inferType_562_ = lean_ctor_get(v___x_556_, 5);
v_getLevel_563_ = lean_ctor_get(v___x_556_, 6);
v_congrInfo_564_ = lean_ctor_get(v___x_556_, 7);
v_defEqI_565_ = lean_ctor_get(v___x_556_, 8);
v_extensions_566_ = lean_ctor_get(v___x_556_, 9);
v_issues_567_ = lean_ctor_get(v___x_556_, 10);
v_canon_568_ = lean_ctor_get(v___x_556_, 11);
v_instanceOverrides_569_ = lean_ctor_get(v___x_556_, 12);
v_debug_570_ = lean_ctor_get_uint8(v___x_556_, sizeof(void*)*13);
v_isSharedCheck_580_ = !lean_is_exclusive(v___x_556_);
if (v_isSharedCheck_580_ == 0)
{
v___x_572_ = v___x_556_;
v_isShared_573_ = v_isSharedCheck_580_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_instanceOverrides_569_);
lean_inc(v_canon_568_);
lean_inc(v_issues_567_);
lean_inc(v_extensions_566_);
lean_inc(v_defEqI_565_);
lean_inc(v_congrInfo_564_);
lean_inc(v_getLevel_563_);
lean_inc(v_inferType_562_);
lean_inc(v_letValue_561_);
lean_inc(v_proofInstInfoFVar_560_);
lean_inc(v_proofInstInfo_559_);
lean_inc(v_maxFVar_558_);
lean_inc(v_share_557_);
lean_dec(v___x_556_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_580_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_574_; lean_object* v___x_576_; 
lean_inc(v___y_554_);
v___x_574_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_558_, v_e_363_, v___y_554_);
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 1, v___x_574_);
v___x_576_ = v___x_572_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v_share_557_);
lean_ctor_set(v_reuseFailAlloc_579_, 1, v___x_574_);
lean_ctor_set(v_reuseFailAlloc_579_, 2, v_proofInstInfo_559_);
lean_ctor_set(v_reuseFailAlloc_579_, 3, v_proofInstInfoFVar_560_);
lean_ctor_set(v_reuseFailAlloc_579_, 4, v_letValue_561_);
lean_ctor_set(v_reuseFailAlloc_579_, 5, v_inferType_562_);
lean_ctor_set(v_reuseFailAlloc_579_, 6, v_getLevel_563_);
lean_ctor_set(v_reuseFailAlloc_579_, 7, v_congrInfo_564_);
lean_ctor_set(v_reuseFailAlloc_579_, 8, v_defEqI_565_);
lean_ctor_set(v_reuseFailAlloc_579_, 9, v_extensions_566_);
lean_ctor_set(v_reuseFailAlloc_579_, 10, v_issues_567_);
lean_ctor_set(v_reuseFailAlloc_579_, 11, v_canon_568_);
lean_ctor_set(v_reuseFailAlloc_579_, 12, v_instanceOverrides_569_);
lean_ctor_set_uint8(v_reuseFailAlloc_579_, sizeof(void*)*13, v_debug_570_);
v___x_576_ = v_reuseFailAlloc_579_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
lean_object* v___x_577_; uint8_t v_tag_578_; 
v___x_577_ = lean_st_ref_put(v_a_365_, v___x_576_);
v_tag_578_ = 0;
struct lean_results_1 _res = {v___y_554_, v_tag_578_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_e_363_, 4);
struct lean_results_1 _res = {v___y_554_, v___y_555_};
return _res;
}
}
else
{
lean_dec(v___y_550_);
lean_dec_ref_known(v_e_363_, 4);
struct lean_results_1 _res = {v___y_552_, v___y_553_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_363_, 4);
struct lean_results_1 _res = {v___y_550_, v___y_551_};
return _res;
}
}
else
{
lean_dec(v___y_546_);
lean_dec_ref_known(v_e_363_, 4);
struct lean_results_1 _res = {v___y_548_, v___y_549_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_363_, 4);
struct lean_results_1 _res = {v___y_546_, v___y_547_};
return _res;
}
}
}
}
case 10:
{
lean_object* v_expr_585_; uint8_t v___x_619_; 
v_expr_585_ = lean_ctor_get(v_e_363_, 1);
lean_inc_ref(v_expr_585_);
lean_dec_ref_known(v_e_363_, 2);
v___x_619_ = l_Lean_Expr_hasFVar(v_expr_585_);
if (v___x_619_ == 0)
{
uint8_t v___x_620_; 
v___x_620_ = l_Lean_Expr_hasMVar(v_expr_585_);
if (v___x_620_ == 0)
{
lean_object* v___x_621_; uint8_t v_tag_622_; 
lean_dec_ref(v_expr_585_);
v___x_621_ = lean_box(0);
v_tag_622_ = 0;
struct lean_results_1 _res = {v___x_621_, v_tag_622_};
return _res;
}
else
{
goto v___jp_586_;
}
}
else
{
goto v___jp_586_;
}
v___jp_586_:
{
lean_object* v___x_587_; lean_object* v_maxFVar_588_; lean_object* v___x_589_; 
v___x_587_ = lean_st_ref_get(v_a_365_);
v_maxFVar_588_ = lean_ctor_get(v___x_587_, 1);
lean_inc_ref(v_maxFVar_588_);
lean_dec(v___x_587_);
v___x_589_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_588_, v_expr_585_);
lean_dec_ref(v_maxFVar_588_);
if (lean_obj_tag(v___x_589_) == 1)
{
lean_object* v_val_590_; uint8_t v_tag_591_; 
lean_dec_ref(v_expr_585_);
v_val_590_ = lean_ctor_get(v___x_589_, 0);
lean_inc(v_val_590_);
lean_dec_ref_known(v___x_589_, 1);
v_tag_591_ = 0;
struct lean_results_1 _res = {v_val_590_, v_tag_591_};
return _res;
}
else
{
lean_object* v___y_592_; uint8_t v___y_593_; 
lean_dec(v___x_589_);
lean_inc_ref(v_expr_585_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getMaxFVar_x3f(v_expr_585_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v___y_592_ = _res.v0;
v___y_593_ = _res.v1;
}
if (v___y_593_ == 0)
{
lean_object* v___x_594_; lean_object* v_share_595_; lean_object* v_maxFVar_596_; lean_object* v_proofInstInfo_597_; lean_object* v_proofInstInfoFVar_598_; lean_object* v_letValue_599_; lean_object* v_inferType_600_; lean_object* v_getLevel_601_; lean_object* v_congrInfo_602_; lean_object* v_defEqI_603_; lean_object* v_extensions_604_; lean_object* v_issues_605_; lean_object* v_canon_606_; lean_object* v_instanceOverrides_607_; uint8_t v_debug_608_; lean_object* v___x_610_; uint8_t v_isShared_611_; uint8_t v_isSharedCheck_618_; 
v___x_594_ = lean_st_ref_take(v_a_365_);
v_share_595_ = lean_ctor_get(v___x_594_, 0);
v_maxFVar_596_ = lean_ctor_get(v___x_594_, 1);
v_proofInstInfo_597_ = lean_ctor_get(v___x_594_, 2);
v_proofInstInfoFVar_598_ = lean_ctor_get(v___x_594_, 3);
v_letValue_599_ = lean_ctor_get(v___x_594_, 4);
v_inferType_600_ = lean_ctor_get(v___x_594_, 5);
v_getLevel_601_ = lean_ctor_get(v___x_594_, 6);
v_congrInfo_602_ = lean_ctor_get(v___x_594_, 7);
v_defEqI_603_ = lean_ctor_get(v___x_594_, 8);
v_extensions_604_ = lean_ctor_get(v___x_594_, 9);
v_issues_605_ = lean_ctor_get(v___x_594_, 10);
v_canon_606_ = lean_ctor_get(v___x_594_, 11);
v_instanceOverrides_607_ = lean_ctor_get(v___x_594_, 12);
v_debug_608_ = lean_ctor_get_uint8(v___x_594_, sizeof(void*)*13);
v_isSharedCheck_618_ = !lean_is_exclusive(v___x_594_);
if (v_isSharedCheck_618_ == 0)
{
v___x_610_ = v___x_594_;
v_isShared_611_ = v_isSharedCheck_618_;
goto v_resetjp_609_;
}
else
{
lean_inc(v_instanceOverrides_607_);
lean_inc(v_canon_606_);
lean_inc(v_issues_605_);
lean_inc(v_extensions_604_);
lean_inc(v_defEqI_603_);
lean_inc(v_congrInfo_602_);
lean_inc(v_getLevel_601_);
lean_inc(v_inferType_600_);
lean_inc(v_letValue_599_);
lean_inc(v_proofInstInfoFVar_598_);
lean_inc(v_proofInstInfo_597_);
lean_inc(v_maxFVar_596_);
lean_inc(v_share_595_);
lean_dec(v___x_594_);
v___x_610_ = lean_box(0);
v_isShared_611_ = v_isSharedCheck_618_;
goto v_resetjp_609_;
}
v_resetjp_609_:
{
lean_object* v___x_612_; lean_object* v___x_614_; 
lean_inc(v___y_592_);
v___x_612_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_596_, v_expr_585_, v___y_592_);
if (v_isShared_611_ == 0)
{
lean_ctor_set(v___x_610_, 1, v___x_612_);
v___x_614_ = v___x_610_;
goto v_reusejp_613_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v_share_595_);
lean_ctor_set(v_reuseFailAlloc_617_, 1, v___x_612_);
lean_ctor_set(v_reuseFailAlloc_617_, 2, v_proofInstInfo_597_);
lean_ctor_set(v_reuseFailAlloc_617_, 3, v_proofInstInfoFVar_598_);
lean_ctor_set(v_reuseFailAlloc_617_, 4, v_letValue_599_);
lean_ctor_set(v_reuseFailAlloc_617_, 5, v_inferType_600_);
lean_ctor_set(v_reuseFailAlloc_617_, 6, v_getLevel_601_);
lean_ctor_set(v_reuseFailAlloc_617_, 7, v_congrInfo_602_);
lean_ctor_set(v_reuseFailAlloc_617_, 8, v_defEqI_603_);
lean_ctor_set(v_reuseFailAlloc_617_, 9, v_extensions_604_);
lean_ctor_set(v_reuseFailAlloc_617_, 10, v_issues_605_);
lean_ctor_set(v_reuseFailAlloc_617_, 11, v_canon_606_);
lean_ctor_set(v_reuseFailAlloc_617_, 12, v_instanceOverrides_607_);
lean_ctor_set_uint8(v_reuseFailAlloc_617_, sizeof(void*)*13, v_debug_608_);
v___x_614_ = v_reuseFailAlloc_617_;
goto v_reusejp_613_;
}
v_reusejp_613_:
{
lean_object* v___x_615_; uint8_t v_tag_616_; 
v___x_615_ = lean_st_ref_put(v_a_365_, v___x_614_);
v_tag_616_ = 0;
struct lean_results_1 _res = {v___y_592_, v_tag_616_};
return _res;
}
}
}
else
{
lean_dec_ref(v_expr_585_);
struct lean_results_1 _res = {v___y_592_, v___y_593_};
return _res;
}
}
}
}
case 11:
{
lean_object* v_struct_623_; uint8_t v___x_657_; 
v_struct_623_ = lean_ctor_get(v_e_363_, 2);
v___x_657_ = l_Lean_Expr_hasFVar(v_e_363_);
if (v___x_657_ == 0)
{
uint8_t v___x_658_; 
v___x_658_ = l_Lean_Expr_hasMVar(v_e_363_);
if (v___x_658_ == 0)
{
lean_object* v___x_659_; uint8_t v_tag_660_; 
lean_dec_ref_known(v_e_363_, 3);
v___x_659_ = lean_box(0);
v_tag_660_ = 0;
struct lean_results_1 _res = {v___x_659_, v_tag_660_};
return _res;
}
else
{
goto v___jp_624_;
}
}
else
{
goto v___jp_624_;
}
v___jp_624_:
{
lean_object* v___x_625_; lean_object* v_maxFVar_626_; lean_object* v___x_627_; 
v___x_625_ = lean_st_ref_get(v_a_365_);
v_maxFVar_626_ = lean_ctor_get(v___x_625_, 1);
lean_inc_ref(v_maxFVar_626_);
lean_dec(v___x_625_);
v___x_627_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_626_, v_e_363_);
lean_dec_ref(v_maxFVar_626_);
if (lean_obj_tag(v___x_627_) == 1)
{
lean_object* v_val_628_; uint8_t v_tag_629_; 
lean_dec_ref_known(v_e_363_, 3);
v_val_628_ = lean_ctor_get(v___x_627_, 0);
lean_inc(v_val_628_);
lean_dec_ref_known(v___x_627_, 1);
v_tag_629_ = 0;
struct lean_results_1 _res = {v_val_628_, v_tag_629_};
return _res;
}
else
{
lean_object* v___y_630_; uint8_t v___y_631_; 
lean_dec(v___x_627_);
lean_inc_ref(v_struct_623_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getMaxFVar_x3f(v_struct_623_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v___y_630_ = _res.v0;
v___y_631_ = _res.v1;
}
if (v___y_631_ == 0)
{
lean_object* v___x_632_; lean_object* v_share_633_; lean_object* v_maxFVar_634_; lean_object* v_proofInstInfo_635_; lean_object* v_proofInstInfoFVar_636_; lean_object* v_letValue_637_; lean_object* v_inferType_638_; lean_object* v_getLevel_639_; lean_object* v_congrInfo_640_; lean_object* v_defEqI_641_; lean_object* v_extensions_642_; lean_object* v_issues_643_; lean_object* v_canon_644_; lean_object* v_instanceOverrides_645_; uint8_t v_debug_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_656_; 
v___x_632_ = lean_st_ref_take(v_a_365_);
v_share_633_ = lean_ctor_get(v___x_632_, 0);
v_maxFVar_634_ = lean_ctor_get(v___x_632_, 1);
v_proofInstInfo_635_ = lean_ctor_get(v___x_632_, 2);
v_proofInstInfoFVar_636_ = lean_ctor_get(v___x_632_, 3);
v_letValue_637_ = lean_ctor_get(v___x_632_, 4);
v_inferType_638_ = lean_ctor_get(v___x_632_, 5);
v_getLevel_639_ = lean_ctor_get(v___x_632_, 6);
v_congrInfo_640_ = lean_ctor_get(v___x_632_, 7);
v_defEqI_641_ = lean_ctor_get(v___x_632_, 8);
v_extensions_642_ = lean_ctor_get(v___x_632_, 9);
v_issues_643_ = lean_ctor_get(v___x_632_, 10);
v_canon_644_ = lean_ctor_get(v___x_632_, 11);
v_instanceOverrides_645_ = lean_ctor_get(v___x_632_, 12);
v_debug_646_ = lean_ctor_get_uint8(v___x_632_, sizeof(void*)*13);
v_isSharedCheck_656_ = !lean_is_exclusive(v___x_632_);
if (v_isSharedCheck_656_ == 0)
{
v___x_648_ = v___x_632_;
v_isShared_649_ = v_isSharedCheck_656_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_instanceOverrides_645_);
lean_inc(v_canon_644_);
lean_inc(v_issues_643_);
lean_inc(v_extensions_642_);
lean_inc(v_defEqI_641_);
lean_inc(v_congrInfo_640_);
lean_inc(v_getLevel_639_);
lean_inc(v_inferType_638_);
lean_inc(v_letValue_637_);
lean_inc(v_proofInstInfoFVar_636_);
lean_inc(v_proofInstInfo_635_);
lean_inc(v_maxFVar_634_);
lean_inc(v_share_633_);
lean_dec(v___x_632_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_656_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v___x_650_; lean_object* v___x_652_; 
lean_inc(v___y_630_);
v___x_650_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_634_, v_e_363_, v___y_630_);
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 1, v___x_650_);
v___x_652_ = v___x_648_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v_share_633_);
lean_ctor_set(v_reuseFailAlloc_655_, 1, v___x_650_);
lean_ctor_set(v_reuseFailAlloc_655_, 2, v_proofInstInfo_635_);
lean_ctor_set(v_reuseFailAlloc_655_, 3, v_proofInstInfoFVar_636_);
lean_ctor_set(v_reuseFailAlloc_655_, 4, v_letValue_637_);
lean_ctor_set(v_reuseFailAlloc_655_, 5, v_inferType_638_);
lean_ctor_set(v_reuseFailAlloc_655_, 6, v_getLevel_639_);
lean_ctor_set(v_reuseFailAlloc_655_, 7, v_congrInfo_640_);
lean_ctor_set(v_reuseFailAlloc_655_, 8, v_defEqI_641_);
lean_ctor_set(v_reuseFailAlloc_655_, 9, v_extensions_642_);
lean_ctor_set(v_reuseFailAlloc_655_, 10, v_issues_643_);
lean_ctor_set(v_reuseFailAlloc_655_, 11, v_canon_644_);
lean_ctor_set(v_reuseFailAlloc_655_, 12, v_instanceOverrides_645_);
lean_ctor_set_uint8(v_reuseFailAlloc_655_, sizeof(void*)*13, v_debug_646_);
v___x_652_ = v_reuseFailAlloc_655_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
lean_object* v___x_653_; uint8_t v_tag_654_; 
v___x_653_ = lean_st_ref_put(v_a_365_, v___x_652_);
v_tag_654_ = 0;
struct lean_results_1 _res = {v___y_630_, v_tag_654_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_e_363_, 3);
struct lean_results_1 _res = {v___y_630_, v___y_631_};
return _res;
}
}
}
}
default: 
{
lean_object* v___x_661_; uint8_t v_tag_662_; 
lean_dec_ref(v_e_363_);
v___x_661_ = lean_box(0);
v_tag_662_ = 0;
struct lean_results_1 _res = {v___x_661_, v_tag_662_};
return _res;
}
}
v___jp_371_:
{
lean_object* v___x_373_; lean_object* v_share_374_; lean_object* v_maxFVar_375_; lean_object* v_proofInstInfo_376_; lean_object* v_proofInstInfoFVar_377_; lean_object* v_letValue_378_; lean_object* v_inferType_379_; lean_object* v_getLevel_380_; lean_object* v_congrInfo_381_; lean_object* v_defEqI_382_; lean_object* v_extensions_383_; lean_object* v_issues_384_; lean_object* v_canon_385_; lean_object* v_instanceOverrides_386_; uint8_t v_debug_387_; lean_object* v___x_389_; uint8_t v_isShared_390_; uint8_t v_isSharedCheck_397_; 
v___x_373_ = lean_st_ref_take(v_a_365_);
v_share_374_ = lean_ctor_get(v___x_373_, 0);
v_maxFVar_375_ = lean_ctor_get(v___x_373_, 1);
v_proofInstInfo_376_ = lean_ctor_get(v___x_373_, 2);
v_proofInstInfoFVar_377_ = lean_ctor_get(v___x_373_, 3);
v_letValue_378_ = lean_ctor_get(v___x_373_, 4);
v_inferType_379_ = lean_ctor_get(v___x_373_, 5);
v_getLevel_380_ = lean_ctor_get(v___x_373_, 6);
v_congrInfo_381_ = lean_ctor_get(v___x_373_, 7);
v_defEqI_382_ = lean_ctor_get(v___x_373_, 8);
v_extensions_383_ = lean_ctor_get(v___x_373_, 9);
v_issues_384_ = lean_ctor_get(v___x_373_, 10);
v_canon_385_ = lean_ctor_get(v___x_373_, 11);
v_instanceOverrides_386_ = lean_ctor_get(v___x_373_, 12);
v_debug_387_ = lean_ctor_get_uint8(v___x_373_, sizeof(void*)*13);
v_isSharedCheck_397_ = !lean_is_exclusive(v___x_373_);
if (v_isSharedCheck_397_ == 0)
{
v___x_389_ = v___x_373_;
v_isShared_390_ = v_isSharedCheck_397_;
goto v_resetjp_388_;
}
else
{
lean_inc(v_instanceOverrides_386_);
lean_inc(v_canon_385_);
lean_inc(v_issues_384_);
lean_inc(v_extensions_383_);
lean_inc(v_defEqI_382_);
lean_inc(v_congrInfo_381_);
lean_inc(v_getLevel_380_);
lean_inc(v_inferType_379_);
lean_inc(v_letValue_378_);
lean_inc(v_proofInstInfoFVar_377_);
lean_inc(v_proofInstInfo_376_);
lean_inc(v_maxFVar_375_);
lean_inc(v_share_374_);
lean_dec(v___x_373_);
v___x_389_ = lean_box(0);
v_isShared_390_ = v_isSharedCheck_397_;
goto v_resetjp_388_;
}
v_resetjp_388_:
{
lean_object* v___x_391_; lean_object* v___x_393_; 
lean_inc(v_a_372_);
v___x_391_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_375_, v_e_363_, v_a_372_);
if (v_isShared_390_ == 0)
{
lean_ctor_set(v___x_389_, 1, v___x_391_);
v___x_393_ = v___x_389_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v_share_374_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v___x_391_);
lean_ctor_set(v_reuseFailAlloc_396_, 2, v_proofInstInfo_376_);
lean_ctor_set(v_reuseFailAlloc_396_, 3, v_proofInstInfoFVar_377_);
lean_ctor_set(v_reuseFailAlloc_396_, 4, v_letValue_378_);
lean_ctor_set(v_reuseFailAlloc_396_, 5, v_inferType_379_);
lean_ctor_set(v_reuseFailAlloc_396_, 6, v_getLevel_380_);
lean_ctor_set(v_reuseFailAlloc_396_, 7, v_congrInfo_381_);
lean_ctor_set(v_reuseFailAlloc_396_, 8, v_defEqI_382_);
lean_ctor_set(v_reuseFailAlloc_396_, 9, v_extensions_383_);
lean_ctor_set(v_reuseFailAlloc_396_, 10, v_issues_384_);
lean_ctor_set(v_reuseFailAlloc_396_, 11, v_canon_385_);
lean_ctor_set(v_reuseFailAlloc_396_, 12, v_instanceOverrides_386_);
lean_ctor_set_uint8(v_reuseFailAlloc_396_, sizeof(void*)*13, v_debug_387_);
v___x_393_ = v_reuseFailAlloc_396_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
lean_object* v___x_394_; uint8_t v_tag_395_; 
v___x_394_ = lean_st_ref_put(v_a_365_, v___x_393_);
v_tag_395_ = 0;
struct lean_results_1 _res = {v_a_372_, v_tag_395_};
return _res;
}
}
}
v___jp_398_:
{
lean_object* v___x_407_; lean_object* v_maxFVar_408_; lean_object* v___x_409_; 
v___x_407_ = lean_st_ref_get(v___y_406_);
v_maxFVar_408_ = lean_ctor_get(v___x_407_, 1);
lean_inc_ref(v_maxFVar_408_);
lean_dec(v___x_407_);
v___x_409_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_maxFVar_408_, v_e_363_);
lean_dec_ref(v_maxFVar_408_);
if (lean_obj_tag(v___x_409_) == 1)
{
lean_object* v_val_410_; uint8_t v_tag_411_; 
lean_dec_ref(v___y_404_);
lean_dec_ref(v___y_399_);
lean_dec_ref(v_e_363_);
v_val_410_ = lean_ctor_get(v___x_409_, 0);
lean_inc(v_val_410_);
lean_dec_ref_known(v___x_409_, 1);
v_tag_411_ = 0;
struct lean_results_1 _res = {v_val_410_, v_tag_411_};
return _res;
}
else
{
lean_object* v___y_412_; uint8_t v___y_413_; 
lean_dec(v___x_409_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getMaxFVar_x3f(v___y_404_, v___y_403_, v___y_406_, v___y_402_, v___y_405_, v___y_401_, v___y_400_);
v___y_412_ = _res.v0;
v___y_413_ = _res.v1;
}
if (v___y_413_ == 0)
{
lean_object* v___y_414_; uint8_t v___y_415_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getMaxFVar_x3f(v___y_399_, v___y_403_, v___y_406_, v___y_402_, v___y_405_, v___y_401_, v___y_400_);
v___y_414_ = _res.v0;
v___y_415_ = _res.v1;
}
if (v___y_415_ == 0)
{
lean_object* v___y_416_; uint8_t v___y_417_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_MaxFVar_0__Lean_Meta_Sym_max___redArg(v___y_412_, v___y_414_, v___y_402_, v___y_401_, v___y_400_);
v___y_416_ = _res.v0;
v___y_417_ = _res.v1;
}
if (v___y_417_ == 0)
{
lean_object* v___x_418_; lean_object* v_share_419_; lean_object* v_maxFVar_420_; lean_object* v_proofInstInfo_421_; lean_object* v_proofInstInfoFVar_422_; lean_object* v_letValue_423_; lean_object* v_inferType_424_; lean_object* v_getLevel_425_; lean_object* v_congrInfo_426_; lean_object* v_defEqI_427_; lean_object* v_extensions_428_; lean_object* v_issues_429_; lean_object* v_canon_430_; lean_object* v_instanceOverrides_431_; uint8_t v_debug_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_442_; 
v___x_418_ = lean_st_ref_take(v___y_406_);
v_share_419_ = lean_ctor_get(v___x_418_, 0);
v_maxFVar_420_ = lean_ctor_get(v___x_418_, 1);
v_proofInstInfo_421_ = lean_ctor_get(v___x_418_, 2);
v_proofInstInfoFVar_422_ = lean_ctor_get(v___x_418_, 3);
v_letValue_423_ = lean_ctor_get(v___x_418_, 4);
v_inferType_424_ = lean_ctor_get(v___x_418_, 5);
v_getLevel_425_ = lean_ctor_get(v___x_418_, 6);
v_congrInfo_426_ = lean_ctor_get(v___x_418_, 7);
v_defEqI_427_ = lean_ctor_get(v___x_418_, 8);
v_extensions_428_ = lean_ctor_get(v___x_418_, 9);
v_issues_429_ = lean_ctor_get(v___x_418_, 10);
v_canon_430_ = lean_ctor_get(v___x_418_, 11);
v_instanceOverrides_431_ = lean_ctor_get(v___x_418_, 12);
v_debug_432_ = lean_ctor_get_uint8(v___x_418_, sizeof(void*)*13);
v_isSharedCheck_442_ = !lean_is_exclusive(v___x_418_);
if (v_isSharedCheck_442_ == 0)
{
v___x_434_ = v___x_418_;
v_isShared_435_ = v_isSharedCheck_442_;
goto v_resetjp_433_;
}
else
{
lean_inc(v_instanceOverrides_431_);
lean_inc(v_canon_430_);
lean_inc(v_issues_429_);
lean_inc(v_extensions_428_);
lean_inc(v_defEqI_427_);
lean_inc(v_congrInfo_426_);
lean_inc(v_getLevel_425_);
lean_inc(v_inferType_424_);
lean_inc(v_letValue_423_);
lean_inc(v_proofInstInfoFVar_422_);
lean_inc(v_proofInstInfo_421_);
lean_inc(v_maxFVar_420_);
lean_inc(v_share_419_);
lean_dec(v___x_418_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_442_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_436_; lean_object* v___x_438_; 
lean_inc(v___y_416_);
v___x_436_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_maxFVar_420_, v_e_363_, v___y_416_);
if (v_isShared_435_ == 0)
{
lean_ctor_set(v___x_434_, 1, v___x_436_);
v___x_438_ = v___x_434_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v_share_419_);
lean_ctor_set(v_reuseFailAlloc_441_, 1, v___x_436_);
lean_ctor_set(v_reuseFailAlloc_441_, 2, v_proofInstInfo_421_);
lean_ctor_set(v_reuseFailAlloc_441_, 3, v_proofInstInfoFVar_422_);
lean_ctor_set(v_reuseFailAlloc_441_, 4, v_letValue_423_);
lean_ctor_set(v_reuseFailAlloc_441_, 5, v_inferType_424_);
lean_ctor_set(v_reuseFailAlloc_441_, 6, v_getLevel_425_);
lean_ctor_set(v_reuseFailAlloc_441_, 7, v_congrInfo_426_);
lean_ctor_set(v_reuseFailAlloc_441_, 8, v_defEqI_427_);
lean_ctor_set(v_reuseFailAlloc_441_, 9, v_extensions_428_);
lean_ctor_set(v_reuseFailAlloc_441_, 10, v_issues_429_);
lean_ctor_set(v_reuseFailAlloc_441_, 11, v_canon_430_);
lean_ctor_set(v_reuseFailAlloc_441_, 12, v_instanceOverrides_431_);
lean_ctor_set_uint8(v_reuseFailAlloc_441_, sizeof(void*)*13, v_debug_432_);
v___x_438_ = v_reuseFailAlloc_441_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
lean_object* v___x_439_; uint8_t v_tag_440_; 
v___x_439_ = lean_st_ref_put(v___y_406_, v___x_438_);
v_tag_440_ = 0;
struct lean_results_1 _res = {v___y_416_, v_tag_440_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_363_);
struct lean_results_1 _res = {v___y_416_, v___y_417_};
return _res;
}
}
else
{
lean_dec(v___y_412_);
lean_dec_ref(v_e_363_);
struct lean_results_1 _res = {v___y_414_, v___y_415_};
return _res;
}
}
else
{
lean_dec_ref(v___y_399_);
lean_dec_ref(v_e_363_);
struct lean_results_1 _res = {v___y_412_, v___y_413_};
return _res;
}
}
}
v___jp_443_:
{
uint8_t v___x_452_; 
v___x_452_ = l_Lean_Expr_hasFVar(v_e_363_);
if (v___x_452_ == 0)
{
uint8_t v___x_453_; 
v___x_453_ = l_Lean_Expr_hasMVar(v_e_363_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; uint8_t v_tag_455_; 
lean_dec_ref(v_b_445_);
lean_dec_ref(v_d_444_);
lean_dec_ref(v_e_363_);
v___x_454_ = lean_box(0);
v_tag_455_ = 0;
struct lean_results_1 _res = {v___x_454_, v_tag_455_};
return _res;
}
else
{
v___y_399_ = v_b_445_;
v___y_400_ = v___y_451_;
v___y_401_ = v___y_450_;
v___y_402_ = v___y_448_;
v___y_403_ = v___y_446_;
v___y_404_ = v_d_444_;
v___y_405_ = v___y_449_;
v___y_406_ = v___y_447_;
goto v___jp_398_;
}
}
else
{
v___y_399_ = v_b_445_;
v___y_400_ = v___y_451_;
v___y_401_ = v___y_450_;
v___y_402_ = v___y_448_;
v___y_403_ = v___y_446_;
v___y_404_ = v_d_444_;
v___y_405_ = v___y_449_;
v___y_406_ = v___y_447_;
goto v___jp_398_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMaxFVar_x3f___boxed(lean_object* v_e_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_){
_start:
{
lean_object* v_res_671_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getMaxFVar_x3f(v_e_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_);
v_res_671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_671_, 0, _res.v0);
}
lean_dec(v_a_669_);
lean_dec_ref(v_a_668_);
lean_dec(v_a_667_);
lean_dec_ref(v_a_666_);
lean_dec(v_a_665_);
lean_dec_ref(v_a_664_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0(lean_object* v_00_u03b2_672_, lean_object* v_x_673_, lean_object* v_x_674_){
_start:
{
lean_object* v___x_675_; 
v___x_675_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___redArg(v_x_673_, v_x_674_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0___boxed(lean_object* v_00_u03b2_676_, lean_object* v_x_677_, lean_object* v_x_678_){
_start:
{
lean_object* v_res_679_; 
v_res_679_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0(v_00_u03b2_676_, v_x_677_, v_x_678_);
lean_dec_ref(v_x_678_);
lean_dec_ref(v_x_677_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1(lean_object* v_00_u03b2_680_, lean_object* v_x_681_, lean_object* v_x_682_, lean_object* v_x_683_){
_start:
{
lean_object* v___x_684_; 
v___x_684_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1___redArg(v_x_681_, v_x_682_, v_x_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0(lean_object* v_00_u03b2_685_, lean_object* v_x_686_, size_t v_x_687_, lean_object* v_x_688_){
_start:
{
lean_object* v___x_689_; 
v___x_689_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___redArg(v_x_686_, v_x_687_, v_x_688_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_690_, lean_object* v_x_691_, lean_object* v_x_692_, lean_object* v_x_693_){
_start:
{
size_t v_x_4771__boxed_694_; lean_object* v_res_695_; 
v_x_4771__boxed_694_ = lean_unbox_usize(v_x_692_);
lean_dec(v_x_692_);
v_res_695_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0(v_00_u03b2_690_, v_x_691_, v_x_4771__boxed_694_, v_x_693_);
lean_dec_ref(v_x_693_);
lean_dec_ref(v_x_691_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2(lean_object* v_00_u03b2_696_, lean_object* v_x_697_, size_t v_x_698_, size_t v_x_699_, lean_object* v_x_700_, lean_object* v_x_701_){
_start:
{
lean_object* v___x_702_; 
v___x_702_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___redArg(v_x_697_, v_x_698_, v_x_699_, v_x_700_, v_x_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2___boxed(lean_object* v_00_u03b2_703_, lean_object* v_x_704_, lean_object* v_x_705_, lean_object* v_x_706_, lean_object* v_x_707_, lean_object* v_x_708_){
_start:
{
size_t v_x_4782__boxed_709_; size_t v_x_4783__boxed_710_; lean_object* v_res_711_; 
v_x_4782__boxed_709_ = lean_unbox_usize(v_x_705_);
lean_dec(v_x_705_);
v_x_4783__boxed_710_ = lean_unbox_usize(v_x_706_);
lean_dec(v_x_706_);
v_res_711_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2(v_00_u03b2_703_, v_x_704_, v_x_4782__boxed_709_, v_x_4783__boxed_710_, v_x_707_, v_x_708_);
return v_res_711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_712_, lean_object* v_keys_713_, lean_object* v_vals_714_, lean_object* v_heq_715_, lean_object* v_k_716_, lean_object* v_miss_717_, size_t v_i_718_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___redArg(v_keys_713_, v_vals_714_, v_k_716_, v_miss_717_, v_i_718_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_720_, lean_object* v_keys_721_, lean_object* v_vals_722_, lean_object* v_heq_723_, lean_object* v_k_724_, lean_object* v_miss_725_, lean_object* v_i_726_){
_start:
{
size_t v_i_boxed_727_; lean_object* v_res_728_; 
v_i_boxed_727_ = lean_unbox_usize(v_i_726_);
lean_dec(v_i_726_);
v_res_728_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__0_spec__0_spec__2(v_00_u03b2_720_, v_keys_721_, v_vals_722_, v_heq_723_, v_k_724_, v_miss_725_, v_i_boxed_727_);
lean_dec(v_miss_725_);
lean_dec_ref(v_k_724_);
lean_dec_ref(v_vals_722_);
lean_dec_ref(v_keys_721_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_729_, lean_object* v_n_730_, lean_object* v_k_731_, lean_object* v_v_732_){
_start:
{
lean_object* v___x_733_; 
v___x_733_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5___redArg(v_n_730_, v_k_731_, v_v_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6(lean_object* v_00_u03b2_734_, size_t v_depth_735_, lean_object* v_keys_736_, lean_object* v_vals_737_, lean_object* v_heq_738_, lean_object* v_i_739_, lean_object* v_entries_740_){
_start:
{
lean_object* v___x_741_; 
v___x_741_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___redArg(v_depth_735_, v_keys_736_, v_vals_737_, v_i_739_, v_entries_740_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6___boxed(lean_object* v_00_u03b2_742_, lean_object* v_depth_743_, lean_object* v_keys_744_, lean_object* v_vals_745_, lean_object* v_heq_746_, lean_object* v_i_747_, lean_object* v_entries_748_){
_start:
{
size_t v_depth_boxed_749_; lean_object* v_res_750_; 
v_depth_boxed_749_ = lean_unbox_usize(v_depth_743_);
lean_dec(v_depth_743_);
v_res_750_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__6(v_00_u03b2_742_, v_depth_boxed_749_, v_keys_744_, v_vals_745_, v_heq_746_, v_i_747_, v_entries_748_);
lean_dec_ref(v_vals_745_);
lean_dec_ref(v_keys_744_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6(lean_object* v_00_u03b2_751_, lean_object* v_x_752_, lean_object* v_x_753_, lean_object* v_x_754_, lean_object* v_x_755_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getMaxFVar_x3f_spec__1_spec__2_spec__5_spec__6___redArg(v_x_752_, v_x_753_, v_x_754_, v_x_755_);
return v___x_756_;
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
