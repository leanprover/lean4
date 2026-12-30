// Lean compiler output
// Module: Lean.Meta.Tactic.Assumption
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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_findLocalDeclWithType_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_findLocalDeclWithType_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assumptionCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assumptionCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_assumptionCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "assumption"};
static const lean_object* l_Lean_MVarId_assumptionCore___closed__0 = (const lean_object*)&l_Lean_MVarId_assumptionCore___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_assumptionCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_assumptionCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 18, 34, 73, 19, 20, 120, 164)}};
static const lean_object* l_Lean_MVarId_assumptionCore___closed__1 = (const lean_object*)&l_Lean_MVarId_assumptionCore___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assumptionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assumptionCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assumption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assumption___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_type_1_, lean_object* v_as_2_, lean_object* v_i_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v_zero_9_; uint8_t v_isZero_10_; 
v_zero_9_ = lean_unsigned_to_nat(0u);
v_isZero_10_ = lean_nat_dec_eq(v_i_3_, v_zero_9_);
if (v_isZero_10_ == 1)
{
lean_object* v___x_11_; uint8_t v_tag_12_; 
lean_dec(v_i_3_);
lean_dec_ref(v_type_1_);
v___x_11_ = lean_box(0);
v_tag_12_ = 0;
struct lean_results_1 _res = {v___x_11_, v_tag_12_};
return _res;
}
else
{
lean_object* v_one_13_; lean_object* v_n_14_; lean_object* v___x_15_; 
v_one_13_ = lean_unsigned_to_nat(1u);
v_n_14_ = lean_nat_sub(v_i_3_, v_one_13_);
lean_dec(v_i_3_);
v___x_15_ = lean_array_fget(v_as_2_, v_n_14_);
if (!lean_is_scalar(v___x_15_))
{
lean_object* v_val_18_; lean_object* v___x_20_; uint8_t v_isShared_21_; uint8_t v_isSharedCheck_37_; 
v_val_18_ = lean_ctor_get(v___x_15_, 0);
v_isSharedCheck_37_ = !lean_is_exclusive(v___x_15_);
if (v_isSharedCheck_37_ == 0)
{
v___x_20_ = v___x_15_;
v_isShared_21_ = v_isSharedCheck_37_;
goto v_resetjp_19_;
}
else
{
lean_inc(v_val_18_);
lean_dec(v___x_15_);
v___x_20_ = lean_box(0);
v_isShared_21_ = v_isSharedCheck_37_;
goto v_resetjp_19_;
}
v_resetjp_19_:
{
uint8_t v___x_22_; 
v___x_22_ = l_Lean_LocalDecl_isImplementationDetail(v_val_18_);
if (v___x_22_ == 0)
{
lean_object* v___x_23_; lean_object* v___y_24_; uint8_t v___y_25_; 
v___x_23_ = l_Lean_LocalDecl_type(v_val_18_);
lean_inc_ref(v_type_1_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_type_1_, v___x_23_, v___y_4_, v___y_5_, v___y_6_, v___y_7_);
v___y_24_ = _res.v0;
v___y_25_ = _res.v1;
}
if (v___y_25_ == 0)
{
uint8_t v___x_26_; 
v___x_26_ = lean_unbox(v___y_24_);
lean_dec(v___y_24_);
if (v___x_26_ == 0)
{
lean_del_object(v___x_20_);
lean_dec(v_val_18_);
v_i_3_ = v_n_14_;
goto _start;
}
else
{
lean_object* v___x_29_; lean_object* v___x_31_; 
lean_dec(v_n_14_);
lean_dec_ref(v_type_1_);
v___x_29_ = l_Lean_LocalDecl_fvarId(v_val_18_);
lean_dec(v_val_18_);
if (v_isShared_21_ == 0)
{
lean_ctor_set(v___x_20_, 0, v___x_29_);
v___x_31_ = v___x_20_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_33_; 
v_reuseFailAlloc_33_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_33_, 0, v___x_29_);
v___x_31_ = v_reuseFailAlloc_33_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
uint8_t v_tag_32_; 
v_tag_32_ = 0;
struct lean_results_1 _res = {v___x_31_, v_tag_32_};
return _res;
}
}
}
else
{
uint8_t v_tag_34_; 
lean_del_object(v___x_20_);
lean_dec(v_val_18_);
lean_dec(v_n_14_);
lean_dec_ref(v_type_1_);
v_tag_34_ = 1;
struct lean_results_1 _res = {v___y_24_, v_tag_34_};
return _res;
}
}
else
{
lean_del_object(v___x_20_);
lean_dec(v_val_18_);
v_i_3_ = v_n_14_;
goto _start;
}
}
}
else
{
v_i_3_ = v_n_14_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_type_38_, lean_object* v_as_39_, lean_object* v_i_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1___redArg(v_type_38_, v_as_39_, v_i_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec_ref(v_as_39_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_type_47_, lean_object* v_as_48_, lean_object* v_i_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_){
_start:
{
lean_object* v_zero_55_; uint8_t v_isZero_56_; 
v_zero_55_ = lean_unsigned_to_nat(0u);
v_isZero_56_ = lean_nat_dec_eq(v_i_49_, v_zero_55_);
if (v_isZero_56_ == 1)
{
lean_object* v___x_57_; uint8_t v_tag_58_; 
lean_dec(v_i_49_);
lean_dec_ref(v_type_47_);
v___x_57_ = lean_box(0);
v_tag_58_ = 0;
struct lean_results_1 _res = {v___x_57_, v_tag_58_};
return _res;
}
else
{
lean_object* v_one_59_; lean_object* v_n_60_; lean_object* v___x_61_; lean_object* v___y_62_; uint8_t v___y_63_; 
v_one_59_ = lean_unsigned_to_nat(1u);
v_n_60_ = lean_nat_sub(v_i_49_, v_one_59_);
lean_dec(v_i_49_);
v___x_61_ = lean_array_fget_borrowed(v_as_48_, v_n_60_);
lean_inc_ref(v_type_47_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2(v_type_47_, v___x_61_, v___y_50_, v___y_51_, v___y_52_, v___y_53_);
v___y_62_ = _res.v0;
v___y_63_ = _res.v1;
}
if (v___y_63_ == 0)
{
if (!lean_is_scalar(v___y_62_))
{
lean_dec(v_n_60_);
lean_dec_ref(v_type_47_);
struct lean_results_1 _res = {v___y_62_, v___y_63_};
return _res;
}
else
{
v_i_49_ = v_n_60_;
goto _start;
}
}
else
{
lean_dec(v_n_60_);
lean_dec_ref(v_type_47_);
struct lean_results_1 _res = {v___y_62_, v___y_63_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2(lean_object* v_type_66_, lean_object* v_x_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
if (lean_ptr_tag(v_x_67_) == 0)
{
lean_object* v_cs_73_; lean_object* v___x_74_; 
v_cs_73_ = lean_ctor_get(v_x_67_, 0);
v___x_74_ = lean_array_get_size(v_cs_73_);
return l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3___redArg(v_type_66_, v_cs_73_, v___x_74_, v___y_68_, v___y_69_, v___y_70_, v___y_71_);
}
else
{
lean_object* v_vs_77_; lean_object* v___x_78_; 
v_vs_77_ = lean_ctor_get(v_x_67_, 0);
v___x_78_ = lean_array_get_size(v_vs_77_);
return l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1___redArg(v_type_66_, v_vs_77_, v___x_78_, v___y_68_, v___y_69_, v___y_70_, v___y_71_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_type_81_, lean_object* v_x_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_){
_start:
{
lean_object* v_res_88_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2(v_type_81_, v_x_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_);
v_res_88_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_88_, 0, _res.v0);
}
lean_dec(v___y_86_);
lean_dec_ref(v___y_85_);
lean_dec(v___y_84_);
lean_dec_ref(v___y_83_);
lean_dec_ref(v_x_82_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object* v_type_89_, lean_object* v_as_90_, lean_object* v_i_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
lean_object* v_res_97_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3___redArg(v_type_89_, v_as_90_, v_i_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_);
v_res_97_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_97_, 0, _res.v0);
}
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
lean_dec_ref(v___y_92_);
lean_dec_ref(v_as_90_);
return v_res_97_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0(lean_object* v_type_98_, lean_object* v_t_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_){
_start:
{
lean_object* v_root_105_; lean_object* v_tail_106_; lean_object* v___x_107_; lean_object* v___y_108_; uint8_t v___y_109_; 
v_root_105_ = lean_ctor_get(v_t_99_, 0);
v_tail_106_ = lean_ctor_get(v_t_99_, 1);
v___x_107_ = lean_array_get_size(v_tail_106_);
lean_inc_ref(v_type_98_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1___redArg(v_type_98_, v_tail_106_, v___x_107_, v___y_100_, v___y_101_, v___y_102_, v___y_103_);
v___y_108_ = _res.v0;
v___y_109_ = _res.v1;
}
if (v___y_109_ == 0)
{
if (!lean_is_scalar(v___y_108_))
{
lean_dec_ref(v_type_98_);
struct lean_results_1 _res = {v___y_108_, v___y_109_};
return _res;
}
else
{
return l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2(v_type_98_, v_root_105_, v___y_100_, v___y_101_, v___y_102_, v___y_103_);
}
}
else
{
lean_dec_ref(v_type_98_);
struct lean_results_1 _res = {v___y_108_, v___y_109_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0___boxed(lean_object* v_type_112_, lean_object* v_t_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
lean_object* v_res_119_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0(v_type_112_, v_t_113_, v___y_114_, v___y_115_, v___y_116_, v___y_117_);
v_res_119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_119_, 0, _res.v0);
}
lean_dec(v___y_117_);
lean_dec_ref(v___y_116_);
lean_dec(v___y_115_);
lean_dec_ref(v___y_114_);
lean_dec_ref(v_t_113_);
return v_res_119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0(lean_object* v_type_120_, lean_object* v_lctx_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
lean_object* v_decls_127_; 
v_decls_127_ = lean_ctor_get(v_lctx_121_, 1);
return l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0(v_type_120_, v_decls_127_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0___boxed(lean_object* v_type_130_, lean_object* v_lctx_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_){
_start:
{
lean_object* v_res_137_; 
{
struct lean_results_1 _res = l_Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0(v_type_130_, v_lctx_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_);
v_res_137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_137_, 0, _res.v0);
}
lean_dec(v___y_135_);
lean_dec_ref(v___y_134_);
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
lean_dec_ref(v_lctx_131_);
return v_res_137_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_findLocalDeclWithType_x3f(lean_object* v_type_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_){
_start:
{
lean_object* v_lctx_144_; 
v_lctx_144_ = lean_ctor_get(v_a_139_, 2);
return l_Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0(v_type_138_, v_lctx_144_, v_a_139_, v_a_140_, v_a_141_, v_a_142_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_findLocalDeclWithType_x3f___boxed(lean_object* v_type_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_){
_start:
{
lean_object* v_res_153_; 
{
struct lean_results_1 _res = l_Lean_Meta_findLocalDeclWithType_x3f(v_type_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_);
v_res_153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_153_, 0, _res.v0);
}
lean_dec(v_a_151_);
lean_dec_ref(v_a_150_);
lean_dec(v_a_149_);
lean_dec_ref(v_a_148_);
return v_res_153_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1(lean_object* v_type_154_, lean_object* v_as_155_, lean_object* v_i_156_, lean_object* v_a_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1___redArg(v_type_154_, v_as_155_, v_i_156_, v___y_158_, v___y_159_, v___y_160_, v___y_161_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_type_165_, lean_object* v_as_166_, lean_object* v_i_167_, lean_object* v_a_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_){
_start:
{
lean_object* v_res_174_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__1(v_type_165_, v_as_166_, v_i_167_, v_a_168_, v___y_169_, v___y_170_, v___y_171_, v___y_172_);
v_res_174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_174_, 0, _res.v0);
}
lean_dec(v___y_172_);
lean_dec_ref(v___y_171_);
lean_dec(v___y_170_);
lean_dec_ref(v___y_169_);
lean_dec_ref(v_as_166_);
return v_res_174_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3(lean_object* v_type_175_, lean_object* v_as_176_, lean_object* v_i_177_, lean_object* v_a_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3___redArg(v_type_175_, v_as_176_, v_i_177_, v___y_179_, v___y_180_, v___y_181_, v___y_182_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_type_186_, lean_object* v_as_187_, lean_object* v_i_188_, lean_object* v_a_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_){
_start:
{
lean_object* v_res_195_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findDeclRevM_x3f___at___00Lean_Meta_findLocalDeclWithType_x3f_spec__0_spec__0_spec__2_spec__3(v_type_186_, v_as_187_, v_i_188_, v_a_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
v_res_195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_195_, 0, _res.v0);
}
lean_dec(v___y_193_);
lean_dec_ref(v___y_192_);
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
lean_dec_ref(v_as_187_);
return v_res_195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1___redArg(lean_object* v_mvarId_196_, lean_object* v_x_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_){
_start:
{
lean_object* v___y_203_; uint8_t v___y_204_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_196_, v_x_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v___y_203_ = _res.v0;
v___y_204_ = _res.v1;
}
if (v___y_204_ == 0)
{
uint8_t v_tag_205_; 
v_tag_205_ = 0;
struct lean_results_1 _res = {v___y_203_, v_tag_205_};
return _res;
}
else
{
uint8_t v_tag_206_; 
v_tag_206_ = 1;
struct lean_results_1 _res = {v___y_203_, v_tag_206_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1___redArg___boxed(lean_object* v_mvarId_207_, lean_object* v_x_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
lean_object* v_res_214_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1___redArg(v_mvarId_207_, v_x_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_);
v_res_214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_214_, 0, _res.v0);
}
lean_dec(v___y_212_);
lean_dec_ref(v___y_211_);
lean_dec(v___y_210_);
lean_dec_ref(v___y_209_);
return v_res_214_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1(lean_object* v_00_u03b1_215_, lean_object* v_mvarId_216_, lean_object* v_x_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1___redArg(v_mvarId_216_, v_x_217_, v___y_218_, v___y_219_, v___y_220_, v___y_221_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1___boxed(lean_object* v_00_u03b1_225_, lean_object* v_mvarId_226_, lean_object* v_x_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_){
_start:
{
lean_object* v_res_233_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1(v_00_u03b1_225_, v_mvarId_226_, v_x_227_, v___y_228_, v___y_229_, v___y_230_, v___y_231_);
v_res_233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_233_, 0, _res.v0);
}
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
lean_dec(v___y_229_);
lean_dec_ref(v___y_228_);
return v_res_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_x_234_, lean_object* v_x_235_, lean_object* v_x_236_, lean_object* v_x_237_){
_start:
{
lean_object* v_ks_238_; lean_object* v_vs_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_263_; 
v_ks_238_ = lean_ctor_get(v_x_234_, 0);
v_vs_239_ = lean_ctor_get(v_x_234_, 1);
v_isSharedCheck_263_ = !lean_is_exclusive(v_x_234_);
if (v_isSharedCheck_263_ == 0)
{
v___x_241_ = v_x_234_;
v_isShared_242_ = v_isSharedCheck_263_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_vs_239_);
lean_inc(v_ks_238_);
lean_dec(v_x_234_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_263_;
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
lean_object* v_k_x27_250_; uint8_t v___x_251_; 
v_k_x27_250_ = lean_array_fget_borrowed(v_ks_238_, v_x_235_);
v___x_251_ = l_Lean_instBEqMVarId_beq(v_x_236_, v_k_x27_250_);
if (v___x_251_ == 0)
{
lean_object* v___x_253_; 
if (v_isShared_242_ == 0)
{
v___x_253_ = v___x_241_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v_ks_238_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v_vs_239_);
v___x_253_ = v_reuseFailAlloc_257_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = lean_unsigned_to_nat(1u);
v___x_255_ = lean_nat_add(v_x_235_, v___x_254_);
lean_dec(v_x_235_);
v_x_234_ = v___x_253_;
v_x_235_ = v___x_255_;
goto _start;
}
}
else
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_261_; 
v___x_258_ = lean_array_fset(v_ks_238_, v_x_235_, v_x_236_);
v___x_259_ = lean_array_fset(v_vs_239_, v_x_235_, v_x_237_);
lean_dec(v_x_235_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 1, v___x_259_);
lean_ctor_set(v___x_241_, 0, v___x_258_);
v___x_261_ = v___x_241_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___x_258_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v___x_259_);
v___x_261_ = v_reuseFailAlloc_262_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
return v___x_261_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_n_264_, lean_object* v_k_265_, lean_object* v_v_266_){
_start:
{
lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_267_ = lean_unsigned_to_nat(0u);
v___x_268_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_n_264_, v___x_267_, v_k_265_, v_v_266_);
return v___x_268_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg(lean_object* v_x_270_, size_t v_x_271_, size_t v_x_272_, lean_object* v_x_273_, lean_object* v_x_274_){
_start:
{
if (lean_ptr_tag(v_x_270_) == 0)
{
lean_object* v_es_275_; size_t v___x_276_; size_t v___x_277_; lean_object* v_j_278_; lean_object* v___x_279_; uint8_t v___x_280_; 
v_es_275_ = lean_ctor_get(v_x_270_, 0);
v___x_276_ = ((size_t)31ULL);
v___x_277_ = lean_usize_land(v_x_271_, v___x_276_);
v_j_278_ = lean_usize_to_nat(v___x_277_);
v___x_279_ = lean_array_get_size(v_es_275_);
v___x_280_ = lean_nat_dec_lt(v_j_278_, v___x_279_);
if (v___x_280_ == 0)
{
lean_dec(v_j_278_);
lean_dec(v_x_274_);
lean_dec(v_x_273_);
return v_x_270_;
}
else
{
lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_320_; 
lean_inc_ref(v_es_275_);
v_isSharedCheck_320_ = !lean_is_exclusive(v_x_270_);
if (v_isSharedCheck_320_ == 0)
{
lean_object* v_unused_321_; 
v_unused_321_ = lean_ctor_get(v_x_270_, 0);
lean_dec(v_unused_321_);
v___x_282_ = v_x_270_;
v_isShared_283_ = v_isSharedCheck_320_;
goto v_resetjp_281_;
}
else
{
lean_dec(v_x_270_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_320_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v_xs_284_; lean_object* v_v_285_; lean_object* v___x_286_; lean_object* v_xs_x27_287_; lean_object* v___y_289_; 
v_xs_284_ = lean_ensure_exclusive_array(v_es_275_);
v_v_285_ = lean_array_fget_borrowed(v_xs_284_, v_j_278_);
v___x_286_ = lean_box(0);
v_xs_x27_287_ = lean_array_fset_exclusive_no_dec(v_xs_284_, v_j_278_, v___x_286_);
switch(lean_obj_tag(v_v_285_))
{
case 0:
{
lean_object* v_key_294_; lean_object* v_val_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_305_; 
v_key_294_ = lean_ctor_get(v_v_285_, 0);
v_val_295_ = lean_ctor_get(v_v_285_, 1);
v_isSharedCheck_305_ = !lean_is_exclusive(v_v_285_);
if (v_isSharedCheck_305_ == 0)
{
v___x_297_ = v_v_285_;
v_isShared_298_ = v_isSharedCheck_305_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_val_295_);
lean_inc(v_key_294_);
lean_dec(v_v_285_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_305_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
uint8_t v___x_299_; 
v___x_299_ = l_Lean_instBEqMVarId_beq(v_x_273_, v_key_294_);
if (v___x_299_ == 0)
{
lean_object* v___x_300_; lean_object* v___x_301_; 
lean_del_object(v___x_297_);
v___x_300_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_294_, v_val_295_, v_x_273_, v_x_274_);
v___x_301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_301_, 0, v___x_300_);
v___y_289_ = v___x_301_;
goto v___jp_288_;
}
else
{
lean_object* v___x_303_; 
lean_dec(v_val_295_);
lean_dec(v_key_294_);
if (v_isShared_298_ == 0)
{
lean_ctor_set(v___x_297_, 1, v_x_274_);
lean_ctor_set(v___x_297_, 0, v_x_273_);
v___x_303_ = v___x_297_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_x_273_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_x_274_);
v___x_303_ = v_reuseFailAlloc_304_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
v___y_289_ = v___x_303_;
goto v___jp_288_;
}
}
}
}
case 1:
{
lean_object* v_node_306_; lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_318_; 
v_node_306_ = lean_ctor_get(v_v_285_, 0);
v_isSharedCheck_318_ = !lean_is_exclusive(v_v_285_);
if (v_isSharedCheck_318_ == 0)
{
v___x_308_ = v_v_285_;
v_isShared_309_ = v_isSharedCheck_318_;
goto v_resetjp_307_;
}
else
{
lean_inc(v_node_306_);
lean_dec(v_v_285_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_318_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
size_t v___x_310_; size_t v___x_311_; size_t v___x_312_; size_t v___x_313_; lean_object* v___x_314_; lean_object* v___x_316_; 
v___x_310_ = ((size_t)5ULL);
v___x_311_ = lean_usize_shift_right(v_x_271_, v___x_310_);
v___x_312_ = ((size_t)1ULL);
v___x_313_ = lean_usize_add(v_x_272_, v___x_312_);
v___x_314_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg(v_node_306_, v___x_311_, v___x_313_, v_x_273_, v_x_274_);
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 0, v___x_314_);
v___x_316_ = v___x_308_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v___x_314_);
v___x_316_ = v_reuseFailAlloc_317_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
v___y_289_ = v___x_316_;
goto v___jp_288_;
}
}
}
case 2:
{
lean_object* v___x_319_; 
v___x_319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_319_, 0, v_x_273_);
lean_ctor_set(v___x_319_, 1, v_x_274_);
v___y_289_ = v___x_319_;
goto v___jp_288_;
}
default: LEAN_UNREACHABLE();
}
v___jp_288_:
{
lean_object* v___x_290_; lean_object* v___x_292_; 
v___x_290_ = lean_array_fset(v_xs_x27_287_, v_j_278_, v___y_289_);
lean_dec(v_j_278_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 0, v___x_290_);
v___x_292_ = v___x_282_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v___x_290_);
v___x_292_ = v_reuseFailAlloc_293_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
return v___x_292_;
}
}
}
}
}
else
{
lean_object* v_ks_322_; lean_object* v_vs_323_; lean_object* v___x_325_; uint8_t v_isShared_326_; uint8_t v_isSharedCheck_341_; 
v_ks_322_ = lean_ctor_get(v_x_270_, 0);
v_vs_323_ = lean_ctor_get(v_x_270_, 1);
v_isSharedCheck_341_ = !lean_is_exclusive(v_x_270_);
if (v_isSharedCheck_341_ == 0)
{
v___x_325_ = v_x_270_;
v_isShared_326_ = v_isSharedCheck_341_;
goto v_resetjp_324_;
}
else
{
lean_inc(v_vs_323_);
lean_inc(v_ks_322_);
lean_dec(v_x_270_);
v___x_325_ = lean_box(0);
v_isShared_326_ = v_isSharedCheck_341_;
goto v_resetjp_324_;
}
v_resetjp_324_:
{
lean_object* v___x_328_; 
if (v_isShared_326_ == 0)
{
v___x_328_ = v___x_325_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v_ks_322_);
lean_ctor_set(v_reuseFailAlloc_340_, 1, v_vs_323_);
v___x_328_ = v_reuseFailAlloc_340_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
lean_object* v_newNode_329_; size_t v___x_330_; uint8_t v___x_331_; 
v_newNode_329_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3___redArg(v___x_328_, v_x_273_, v_x_274_);
v___x_330_ = ((size_t)7ULL);
v___x_331_ = lean_usize_dec_le(v___x_330_, v_x_272_);
if (v___x_331_ == 0)
{
lean_object* v___x_332_; lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_332_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_329_);
v___x_333_ = lean_unsigned_to_nat(4u);
v___x_334_ = lean_nat_dec_lt(v___x_332_, v___x_333_);
lean_dec(v___x_332_);
if (v___x_334_ == 0)
{
lean_object* v_ks_335_; lean_object* v_vs_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v_ks_335_ = lean_ctor_get(v_newNode_329_, 0);
lean_inc_ref(v_ks_335_);
v_vs_336_ = lean_ctor_get(v_newNode_329_, 1);
lean_inc_ref(v_vs_336_);
lean_dec_ref(v_newNode_329_);
v___x_337_ = lean_unsigned_to_nat(0u);
v___x_338_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_339_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4___redArg(v_x_272_, v_ks_335_, v_vs_336_, v___x_337_, v___x_338_);
lean_dec_ref(v_vs_336_);
lean_dec_ref(v_ks_335_);
return v___x_339_;
}
else
{
return v_newNode_329_;
}
}
else
{
return v_newNode_329_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4___redArg(size_t v_depth_342_, lean_object* v_keys_343_, lean_object* v_vals_344_, lean_object* v_i_345_, lean_object* v_entries_346_){
_start:
{
lean_object* v___x_347_; uint8_t v___x_348_; 
v___x_347_ = lean_array_get_size(v_keys_343_);
v___x_348_ = lean_nat_dec_lt(v_i_345_, v___x_347_);
if (v___x_348_ == 0)
{
lean_dec(v_i_345_);
return v_entries_346_;
}
else
{
lean_object* v_k_349_; lean_object* v_v_350_; uint64_t v___x_351_; size_t v_h_352_; size_t v___x_353_; lean_object* v___x_354_; size_t v___x_355_; size_t v___x_356_; size_t v___x_357_; size_t v_h_358_; lean_object* v___x_359_; lean_object* v___x_360_; 
v_k_349_ = lean_array_fget_borrowed(v_keys_343_, v_i_345_);
v_v_350_ = lean_array_fget_borrowed(v_vals_344_, v_i_345_);
v___x_351_ = l_Lean_instHashableMVarId_hash(v_k_349_);
v_h_352_ = lean_uint64_to_usize(v___x_351_);
v___x_353_ = ((size_t)5ULL);
v___x_354_ = lean_unsigned_to_nat(1u);
v___x_355_ = ((size_t)1ULL);
v___x_356_ = lean_usize_sub(v_depth_342_, v___x_355_);
v___x_357_ = lean_usize_mul(v___x_353_, v___x_356_);
v_h_358_ = lean_usize_shift_right(v_h_352_, v___x_357_);
v___x_359_ = lean_nat_add(v_i_345_, v___x_354_);
lean_dec(v_i_345_);
lean_inc(v_v_350_);
lean_inc(v_k_349_);
v___x_360_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg(v_entries_346_, v_h_358_, v_depth_342_, v_k_349_, v_v_350_);
v_i_345_ = v___x_359_;
v_entries_346_ = v___x_360_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_depth_362_, lean_object* v_keys_363_, lean_object* v_vals_364_, lean_object* v_i_365_, lean_object* v_entries_366_){
_start:
{
size_t v_depth_boxed_367_; lean_object* v_res_368_; 
v_depth_boxed_367_ = lean_unbox_usize(v_depth_362_);
lean_dec(v_depth_362_);
v_res_368_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_boxed_367_, v_keys_363_, v_vals_364_, v_i_365_, v_entries_366_);
lean_dec_ref(v_vals_364_);
lean_dec_ref(v_keys_363_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_369_, lean_object* v_x_370_, lean_object* v_x_371_, lean_object* v_x_372_, lean_object* v_x_373_){
_start:
{
size_t v_x_1122__boxed_374_; size_t v_x_1123__boxed_375_; lean_object* v_res_376_; 
v_x_1122__boxed_374_ = lean_unbox_usize(v_x_370_);
lean_dec(v_x_370_);
v_x_1123__boxed_375_ = lean_unbox_usize(v_x_371_);
lean_dec(v_x_371_);
v_res_376_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg(v_x_369_, v_x_1122__boxed_374_, v_x_1123__boxed_375_, v_x_372_, v_x_373_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0___redArg(lean_object* v_x_377_, lean_object* v_x_378_, lean_object* v_x_379_){
_start:
{
uint64_t v___x_380_; size_t v___x_381_; size_t v___x_382_; lean_object* v___x_383_; 
v___x_380_ = l_Lean_instHashableMVarId_hash(v_x_378_);
v___x_381_ = lean_uint64_to_usize(v___x_380_);
v___x_382_ = ((size_t)1ULL);
v___x_383_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg(v_x_377_, v___x_381_, v___x_382_, v_x_378_, v_x_379_);
return v___x_383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0___redArg(lean_object* v_mvarId_384_, lean_object* v_val_385_, lean_object* v___y_386_){
_start:
{
lean_object* v___x_388_; lean_object* v_mctx_389_; lean_object* v_cache_390_; lean_object* v_zetaDeltaFVarIds_391_; lean_object* v_postponed_392_; lean_object* v_diag_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_422_; 
v___x_388_ = lean_st_ref_take(v___y_386_);
v_mctx_389_ = lean_ctor_get(v___x_388_, 0);
v_cache_390_ = lean_ctor_get(v___x_388_, 1);
v_zetaDeltaFVarIds_391_ = lean_ctor_get(v___x_388_, 2);
v_postponed_392_ = lean_ctor_get(v___x_388_, 3);
v_diag_393_ = lean_ctor_get(v___x_388_, 4);
v_isSharedCheck_422_ = !lean_is_exclusive(v___x_388_);
if (v_isSharedCheck_422_ == 0)
{
v___x_395_ = v___x_388_;
v_isShared_396_ = v_isSharedCheck_422_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_diag_393_);
lean_inc(v_postponed_392_);
lean_inc(v_zetaDeltaFVarIds_391_);
lean_inc(v_cache_390_);
lean_inc(v_mctx_389_);
lean_dec(v___x_388_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_422_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v_depth_397_; lean_object* v_levelAssignDepth_398_; lean_object* v_lmvarCounter_399_; lean_object* v_mvarCounter_400_; lean_object* v_lDecls_401_; lean_object* v_decls_402_; lean_object* v_userNames_403_; lean_object* v_lAssignment_404_; lean_object* v_eAssignment_405_; lean_object* v_dAssignment_406_; lean_object* v_instanceTypedMVars_407_; lean_object* v___x_409_; uint8_t v_isShared_410_; uint8_t v_isSharedCheck_421_; 
v_depth_397_ = lean_ctor_get(v_mctx_389_, 0);
v_levelAssignDepth_398_ = lean_ctor_get(v_mctx_389_, 1);
v_lmvarCounter_399_ = lean_ctor_get(v_mctx_389_, 2);
v_mvarCounter_400_ = lean_ctor_get(v_mctx_389_, 3);
v_lDecls_401_ = lean_ctor_get(v_mctx_389_, 4);
v_decls_402_ = lean_ctor_get(v_mctx_389_, 5);
v_userNames_403_ = lean_ctor_get(v_mctx_389_, 6);
v_lAssignment_404_ = lean_ctor_get(v_mctx_389_, 7);
v_eAssignment_405_ = lean_ctor_get(v_mctx_389_, 8);
v_dAssignment_406_ = lean_ctor_get(v_mctx_389_, 9);
v_instanceTypedMVars_407_ = lean_ctor_get(v_mctx_389_, 10);
v_isSharedCheck_421_ = !lean_is_exclusive(v_mctx_389_);
if (v_isSharedCheck_421_ == 0)
{
v___x_409_ = v_mctx_389_;
v_isShared_410_ = v_isSharedCheck_421_;
goto v_resetjp_408_;
}
else
{
lean_inc(v_instanceTypedMVars_407_);
lean_inc(v_dAssignment_406_);
lean_inc(v_eAssignment_405_);
lean_inc(v_lAssignment_404_);
lean_inc(v_userNames_403_);
lean_inc(v_decls_402_);
lean_inc(v_lDecls_401_);
lean_inc(v_mvarCounter_400_);
lean_inc(v_lmvarCounter_399_);
lean_inc(v_levelAssignDepth_398_);
lean_inc(v_depth_397_);
lean_dec(v_mctx_389_);
v___x_409_ = lean_box(0);
v_isShared_410_ = v_isSharedCheck_421_;
goto v_resetjp_408_;
}
v_resetjp_408_:
{
lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_414_; 
v___x_411_ = lean_box(0);
v___x_412_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0___redArg(v_eAssignment_405_, v_mvarId_384_, v_val_385_);
if (v_isShared_410_ == 0)
{
lean_ctor_set(v___x_409_, 8, v___x_412_);
v___x_414_ = v___x_409_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v_depth_397_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v_levelAssignDepth_398_);
lean_ctor_set(v_reuseFailAlloc_420_, 2, v_lmvarCounter_399_);
lean_ctor_set(v_reuseFailAlloc_420_, 3, v_mvarCounter_400_);
lean_ctor_set(v_reuseFailAlloc_420_, 4, v_lDecls_401_);
lean_ctor_set(v_reuseFailAlloc_420_, 5, v_decls_402_);
lean_ctor_set(v_reuseFailAlloc_420_, 6, v_userNames_403_);
lean_ctor_set(v_reuseFailAlloc_420_, 7, v_lAssignment_404_);
lean_ctor_set(v_reuseFailAlloc_420_, 8, v___x_412_);
lean_ctor_set(v_reuseFailAlloc_420_, 9, v_dAssignment_406_);
lean_ctor_set(v_reuseFailAlloc_420_, 10, v_instanceTypedMVars_407_);
v___x_414_ = v_reuseFailAlloc_420_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
lean_object* v___x_416_; 
if (v_isShared_396_ == 0)
{
lean_ctor_set(v___x_395_, 0, v___x_414_);
v___x_416_ = v___x_395_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v___x_414_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_cache_390_);
lean_ctor_set(v_reuseFailAlloc_419_, 2, v_zetaDeltaFVarIds_391_);
lean_ctor_set(v_reuseFailAlloc_419_, 3, v_postponed_392_);
lean_ctor_set(v_reuseFailAlloc_419_, 4, v_diag_393_);
v___x_416_ = v_reuseFailAlloc_419_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
lean_object* v___x_417_; uint8_t v_tag_418_; 
v___x_417_ = lean_st_ref_put(v___y_386_, v___x_416_);
v_tag_418_ = 0;
struct lean_results_1 _res = {v___x_411_, v_tag_418_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0___redArg___boxed(lean_object* v_mvarId_423_, lean_object* v_val_424_, lean_object* v___y_425_, lean_object* v___y_426_){
_start:
{
lean_object* v_res_427_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0___redArg(v_mvarId_423_, v_val_424_, v___y_425_);
v_res_427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_427_, 0, _res.v0);
}
lean_dec(v___y_425_);
return v_res_427_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assumptionCore___lam__0(lean_object* v_mvarId_428_, lean_object* v___x_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_){
_start:
{
lean_object* v___y_435_; uint8_t v___y_436_; 
lean_inc(v_mvarId_428_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_428_, v___x_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_);
v___y_435_ = _res.v0;
v___y_436_ = _res.v1;
}
if (v___y_436_ == 0)
{
lean_object* v___y_437_; uint8_t v___y_438_; 
lean_dec(v___y_435_);
lean_inc(v_mvarId_428_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_428_, v___y_430_, v___y_431_, v___y_432_, v___y_433_);
v___y_437_ = _res.v0;
v___y_438_ = _res.v1;
}
if (v___y_438_ == 0)
{
lean_object* v___y_439_; uint8_t v___y_440_; 
{
struct lean_results_1 _res = l_Lean_Meta_findLocalDeclWithType_x3f(v___y_437_, v___y_430_, v___y_431_, v___y_432_, v___y_433_);
v___y_439_ = _res.v0;
v___y_440_ = _res.v1;
}
if (v___y_440_ == 0)
{
if (!lean_is_scalar(v___y_439_))
{
lean_object* v_val_444_; lean_object* v___x_445_; lean_object* v___y_446_; uint8_t v___y_447_; uint8_t v___x_448_; uint8_t v_tag_449_; lean_object* v___x_450_; 
v_val_444_ = lean_ctor_get(v___y_439_, 0);
lean_inc(v_val_444_);
lean_dec_ref_known(v___y_439_, 1);
v___x_445_ = l_Lean_mkFVar(v_val_444_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0___redArg(v_mvarId_428_, v___x_445_, v___y_431_);
v___y_446_ = _res.v0;
v___y_447_ = _res.v1;
}
lean_dec(v___y_446_);
v___x_448_ = 1;
v_tag_449_ = 0;
v___x_450_ = lean_box(v___x_448_);
struct lean_results_1 _res = {v___x_450_, v_tag_449_};
return _res;
}
else
{
uint8_t v___x_441_; uint8_t v_tag_442_; lean_object* v___x_443_; 
lean_dec(v_mvarId_428_);
v___x_441_ = 0;
v_tag_442_ = 0;
v___x_443_ = lean_box(v___x_441_);
struct lean_results_1 _res = {v___x_443_, v_tag_442_};
return _res;
}
}
else
{
uint8_t v_tag_451_; 
lean_dec(v_mvarId_428_);
v_tag_451_ = 1;
struct lean_results_1 _res = {v___y_439_, v_tag_451_};
return _res;
}
}
else
{
uint8_t v_tag_452_; 
lean_dec(v_mvarId_428_);
v_tag_452_ = 1;
struct lean_results_1 _res = {v___y_437_, v_tag_452_};
return _res;
}
}
else
{
uint8_t v_tag_453_; 
lean_dec(v_mvarId_428_);
v_tag_453_ = 1;
struct lean_results_1 _res = {v___y_435_, v_tag_453_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assumptionCore___lam__0___boxed(lean_object* v_mvarId_454_, lean_object* v___x_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_){
_start:
{
lean_object* v_res_461_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assumptionCore___lam__0(v_mvarId_454_, v___x_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_);
v_res_461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_461_, 0, _res.v0);
}
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec(v___y_457_);
lean_dec_ref(v___y_456_);
return v_res_461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assumptionCore(lean_object* v_mvarId_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_){
_start:
{
lean_object* v___x_471_; lean_object* v___f_472_; 
v___x_471_ = ((lean_object*)(l_Lean_MVarId_assumptionCore___closed__1));
lean_inc(v_mvarId_465_);
v___f_472_ = lean_alloc_closure((void*)(l_Lean_MVarId_assumptionCore___lam__0___boxed), 7, 2);
lean_closure_set(v___f_472_, 0, v_mvarId_465_);
lean_closure_set(v___f_472_, 1, v___x_471_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_assumptionCore_spec__1___redArg(v_mvarId_465_, v___f_472_, v_a_466_, v_a_467_, v_a_468_, v_a_469_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assumptionCore___boxed(lean_object* v_mvarId_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_){
_start:
{
lean_object* v_res_481_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assumptionCore(v_mvarId_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_);
v_res_481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_481_, 0, _res.v0);
}
lean_dec(v_a_479_);
lean_dec_ref(v_a_478_);
lean_dec(v_a_477_);
lean_dec_ref(v_a_476_);
return v_res_481_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0(lean_object* v_mvarId_482_, lean_object* v_val_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0___redArg(v_mvarId_482_, v_val_483_, v___y_485_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0___boxed(lean_object* v_mvarId_491_, lean_object* v_val_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_){
_start:
{
lean_object* v_res_498_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0(v_mvarId_491_, v_val_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_);
v_res_498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_498_, 0, _res.v0);
}
lean_dec(v___y_496_);
lean_dec_ref(v___y_495_);
lean_dec(v___y_494_);
lean_dec_ref(v___y_493_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0(lean_object* v_00_u03b2_499_, lean_object* v_x_500_, lean_object* v_x_501_, lean_object* v_x_502_){
_start:
{
lean_object* v___x_503_; 
v___x_503_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0___redArg(v_x_500_, v_x_501_, v_x_502_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_504_, lean_object* v_x_505_, size_t v_x_506_, size_t v_x_507_, lean_object* v_x_508_, lean_object* v_x_509_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___redArg(v_x_505_, v_x_506_, v_x_507_, v_x_508_, v_x_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_511_, lean_object* v_x_512_, lean_object* v_x_513_, lean_object* v_x_514_, lean_object* v_x_515_, lean_object* v_x_516_){
_start:
{
size_t v_x_1455__boxed_517_; size_t v_x_1456__boxed_518_; lean_object* v_res_519_; 
v_x_1455__boxed_517_ = lean_unbox_usize(v_x_513_);
lean_dec(v_x_513_);
v_x_1456__boxed_518_ = lean_unbox_usize(v_x_514_);
lean_dec(v_x_514_);
v_res_519_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2(v_00_u03b2_511_, v_x_512_, v_x_1455__boxed_517_, v_x_1456__boxed_518_, v_x_515_, v_x_516_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_520_, lean_object* v_n_521_, lean_object* v_k_522_, lean_object* v_v_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3___redArg(v_n_521_, v_k_522_, v_v_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_525_, size_t v_depth_526_, lean_object* v_keys_527_, lean_object* v_vals_528_, lean_object* v_heq_529_, lean_object* v_i_530_, lean_object* v_entries_531_){
_start:
{
lean_object* v___x_532_; 
v___x_532_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_526_, v_keys_527_, v_vals_528_, v_i_530_, v_entries_531_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_00_u03b2_533_, lean_object* v_depth_534_, lean_object* v_keys_535_, lean_object* v_vals_536_, lean_object* v_heq_537_, lean_object* v_i_538_, lean_object* v_entries_539_){
_start:
{
size_t v_depth_boxed_540_; lean_object* v_res_541_; 
v_depth_boxed_540_ = lean_unbox_usize(v_depth_534_);
lean_dec(v_depth_534_);
v_res_541_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__4(v_00_u03b2_533_, v_depth_boxed_540_, v_keys_535_, v_vals_536_, v_heq_537_, v_i_538_, v_entries_539_);
lean_dec_ref(v_vals_536_);
lean_dec_ref(v_keys_535_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_542_, lean_object* v_x_543_, lean_object* v_x_544_, lean_object* v_x_545_, lean_object* v_x_546_){
_start:
{
lean_object* v___x_547_; 
v___x_547_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_assumptionCore_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_x_543_, v_x_544_, v_x_545_, v_x_546_);
return v___x_547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assumption(lean_object* v_mvarId_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_){
_start:
{
lean_object* v___y_554_; uint8_t v___y_555_; 
lean_inc(v_mvarId_548_);
{
struct lean_results_1 _res = l_Lean_MVarId_assumptionCore(v_mvarId_548_, v_a_549_, v_a_550_, v_a_551_, v_a_552_);
v___y_554_ = _res.v0;
v___y_555_ = _res.v1;
}
if (v___y_555_ == 0)
{
uint8_t v___x_556_; 
v___x_556_ = lean_unbox(v___y_554_);
lean_dec(v___y_554_);
if (v___x_556_ == 0)
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_557_ = ((lean_object*)(l_Lean_MVarId_assumptionCore___closed__1));
v___x_558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_558_, 0, v_mvarId_548_);
v___x_559_ = lean_box(0);
return l_Lean_Meta_throwTacticEx___redArg(v___x_557_, v___x_558_, v___x_559_, v_a_549_, v_a_550_, v_a_551_, v_a_552_);
}
else
{
lean_object* v___x_562_; uint8_t v_tag_563_; 
lean_dec(v_mvarId_548_);
v___x_562_ = lean_box(0);
v_tag_563_ = 0;
struct lean_results_1 _res = {v___x_562_, v_tag_563_};
return _res;
}
}
else
{
uint8_t v_tag_564_; 
lean_dec(v_mvarId_548_);
v_tag_564_ = 1;
struct lean_results_1 _res = {v___y_554_, v_tag_564_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assumption___boxed(lean_object* v_mvarId_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_){
_start:
{
lean_object* v_res_571_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assumption(v_mvarId_565_, v_a_566_, v_a_567_, v_a_568_, v_a_569_);
v_res_571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_571_, 0, _res.v0);
}
lean_dec(v_a_569_);
lean_dec_ref(v_a_568_);
lean_dec(v_a_567_);
lean_dec_ref(v_a_566_);
return v_res_571_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin) {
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
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Assumption(builtin);
}
#ifdef __cplusplus
}
#endif
