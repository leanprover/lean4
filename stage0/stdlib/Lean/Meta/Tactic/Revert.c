// Lean compiler output
// Module: Lean.Meta.Tactic.Revert
// Imports: public import Lean.Meta.Tactic.Clear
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
struct lean_results_1 l_Lean_MVarId_setKind___redArg(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_setTag___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_collectForwardDeps(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_clear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_revert(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_LocalDecl_index(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_getFVarIds(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_revert_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_revert_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_revert_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_revert_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Failed to revert `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 106, .m_capacity = 106, .m_length = 105, .m_data = "`: It is an auxiliary declaration created to represent a recursive reference to an in-progress definition"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_MVarId_revert___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_revert___lam__0___closed__0;
static const lean_string_object l_Lean_MVarId_revert___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "failed to create binder due to failure when reverting variable dependencies"};
static const lean_object* l_Lean_MVarId_revert___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_revert___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_MVarId_revert___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_revert___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revert___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_revert___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_revert___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "revert"};
static const lean_object* l_Lean_MVarId_revert___closed__0 = (const lean_object*)&l_Lean_MVarId_revert___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_revert___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_revert___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 122, 252, 27, 38, 131, 244, 91)}};
static const lean_object* l_Lean_MVarId_revert___closed__1 = (const lean_object*)&l_Lean_MVarId_revert___closed__1_value;
static const lean_array_object l_Lean_MVarId_revert___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_MVarId_revert___closed__2 = (const lean_object*)&l_Lean_MVarId_revert___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revert(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_revert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_revert_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_revert_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertAfter___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_revertAfter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertAfter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_revertAfter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertFrom___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_revertFrom___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertFrom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_revertFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertAll___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_revertAll___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_revertAll___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "revertAll"};
static const lean_object* l_Lean_MVarId_revertAll___closed__0 = (const lean_object*)&l_Lean_MVarId_revertAll___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_revertAll___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_revertAll___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 62, 121, 47, 113, 229, 251, 224)}};
static const lean_object* l_Lean_MVarId_revertAll___closed__1 = (const lean_object*)&l_Lean_MVarId_revertAll___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_revertAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___redArg(lean_object* v_mvarId_1_, lean_object* v_x_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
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
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___redArg___boxed(lean_object* v_mvarId_12_, lean_object* v_x_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___redArg(v_mvarId_12_, v_x_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5(lean_object* v_00_u03b1_20_, lean_object* v_mvarId_21_, lean_object* v_x_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___redArg(v_mvarId_21_, v_x_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___boxed(lean_object* v_00_u03b1_30_, lean_object* v_mvarId_31_, lean_object* v_x_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5(v_00_u03b1_30_, v_mvarId_31_, v_x_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_revert_spec__3_spec__3(lean_object* v_msgData_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
lean_object* v___x_45_; lean_object* v_env_46_; uint8_t v___x_47_; lean_object* v_env_48_; lean_object* v___x_49_; lean_object* v_toCold_50_; lean_object* v_mctx_51_; lean_object* v_lctx_52_; lean_object* v_options_53_; lean_object* v___x_54_; lean_object* v___x_55_; uint8_t v_tag_56_; 
v___x_45_ = lean_st_ref_get(v___y_43_);
v_env_46_ = lean_ctor_get(v___x_45_, 0);
lean_inc_ref(v_env_46_);
lean_dec(v___x_45_);
v___x_47_ = 0;
v_env_48_ = l_Lean_Environment_setRecordingDeps(v_env_46_, v___x_47_);
v___x_49_ = lean_st_ref_get(v___y_41_);
v_toCold_50_ = lean_ctor_get(v___y_42_, 0);
v_mctx_51_ = lean_ctor_get(v___x_49_, 0);
lean_inc_ref(v_mctx_51_);
lean_dec(v___x_49_);
v_lctx_52_ = lean_ctor_get(v___y_40_, 2);
v_options_53_ = lean_ctor_get(v_toCold_50_, 2);
lean_inc_ref(v_options_53_);
lean_inc_ref(v_lctx_52_);
v___x_54_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_54_, 0, v_env_48_);
lean_ctor_set(v___x_54_, 1, v_mctx_51_);
lean_ctor_set(v___x_54_, 2, v_lctx_52_);
lean_ctor_set(v___x_54_, 3, v_options_53_);
v___x_55_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_55_, 0, v___x_54_);
lean_ctor_set(v___x_55_, 1, v_msgData_39_);
v_tag_56_ = 0;
struct lean_results_1 _res = {v___x_55_, v_tag_56_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_revert_spec__3_spec__3___boxed(lean_object* v_msgData_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_){
_start:
{
lean_object* v_res_63_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_revert_spec__3_spec__3(v_msgData_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
return v_res_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_revert_spec__3___redArg(lean_object* v_msg_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_){
_start:
{
lean_object* v_ref_70_; lean_object* v___y_71_; uint8_t v___y_72_; lean_object* v___x_73_; uint8_t v_tag_74_; 
v_ref_70_ = lean_ctor_get(v___y_67_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_revert_spec__3_spec__3(v_msg_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_);
v___y_71_ = _res.v0;
v___y_72_ = _res.v1;
}
lean_inc(v_ref_70_);
v___x_73_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_73_, 0, v_ref_70_);
lean_ctor_set(v___x_73_, 1, v___y_71_);
v_tag_74_ = 1;
struct lean_results_1 _res = {v___x_73_, v_tag_74_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_revert_spec__3___redArg___boxed(lean_object* v_msg_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
lean_object* v_res_81_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_revert_spec__3___redArg(v_msg_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_);
v_res_81_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_81_, 0, _res.v0);
}
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
lean_dec(v___y_77_);
lean_dec_ref(v___y_76_);
return v_res_81_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__1(void){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_83_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__0));
v___x_84_ = l_Lean_stringToMessageData(v___x_83_);
return v___x_84_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__3(void){
_start:
{
lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_86_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__2));
v___x_87_ = l_Lean_stringToMessageData(v___x_86_);
return v___x_87_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4(lean_object* v_as_88_, size_t v_sz_89_, size_t v_i_90_, lean_object* v_b_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_a_98_; uint8_t v___x_103_; 
v___x_103_ = lean_usize_dec_lt(v_i_90_, v_sz_89_);
if (v___x_103_ == 0)
{
uint8_t v_tag_104_; 
v_tag_104_ = 0;
struct lean_results_1 _res = {v_b_91_, v_tag_104_};
return _res;
}
else
{
lean_object* v___x_105_; lean_object* v_a_106_; lean_object* v___y_107_; uint8_t v___y_108_; 
v___x_105_ = lean_box(0);
v_a_106_ = lean_array_uget_borrowed(v_as_88_, v_i_90_);
lean_inc(v_a_106_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_a_106_, v___y_92_, v___y_94_, v___y_95_);
v___y_107_ = _res.v0;
v___y_108_ = _res.v1;
}
if (v___y_108_ == 0)
{
uint8_t v___x_109_; 
v___x_109_ = l_Lean_LocalDecl_isAuxDecl(v___y_107_);
lean_dec(v___y_107_);
if (v___x_109_ == 0)
{
v_a_98_ = v___x_105_;
goto v___jp_97_;
}
else
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___y_116_; uint8_t v___y_117_; 
v___x_110_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__1);
lean_inc(v_a_106_);
v___x_111_ = l_Lean_mkFVar(v_a_106_);
v___x_112_ = l_Lean_MessageData_ofExpr(v___x_111_);
v___x_113_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_113_, 0, v___x_110_);
lean_ctor_set(v___x_113_, 1, v___x_112_);
v___x_114_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___closed__3);
v___x_115_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_115_, 0, v___x_113_);
lean_ctor_set(v___x_115_, 1, v___x_114_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_revert_spec__3___redArg(v___x_115_, v___y_92_, v___y_93_, v___y_94_, v___y_95_);
v___y_116_ = _res.v0;
v___y_117_ = _res.v1;
}
if (v___y_117_ == 0)
{
lean_dec(v___y_116_);
v_a_98_ = v___x_105_;
goto v___jp_97_;
}
else
{
struct lean_results_1 _res = {v___y_116_, v___y_117_};
return _res;
}
}
}
else
{
uint8_t v_tag_118_; 
v_tag_118_ = 1;
struct lean_results_1 _res = {v___y_107_, v_tag_118_};
return _res;
}
}
v___jp_97_:
{
size_t v___x_99_; size_t v___x_100_; 
v___x_99_ = ((size_t)1ULL);
v___x_100_ = lean_usize_add(v_i_90_, v___x_99_);
v_i_90_ = v___x_100_;
v_b_91_ = v_a_98_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4___boxed(lean_object* v_as_119_, lean_object* v_sz_120_, lean_object* v_i_121_, lean_object* v_b_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
size_t v_sz_boxed_128_; size_t v_i_boxed_129_; lean_object* v_res_130_; 
v_sz_boxed_128_ = lean_unbox_usize(v_sz_120_);
lean_dec(v_sz_120_);
v_i_boxed_129_ = lean_unbox_usize(v_i_121_);
lean_dec(v_i_121_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4(v_as_119_, v_sz_boxed_128_, v_i_boxed_129_, v_b_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
lean_dec_ref(v_as_119_);
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__0(size_t v_sz_131_, size_t v_i_132_, lean_object* v_bs_133_){
_start:
{
uint8_t v___x_134_; 
v___x_134_ = lean_usize_dec_lt(v_i_132_, v_sz_131_);
if (v___x_134_ == 0)
{
return v_bs_133_;
}
else
{
lean_object* v_v_135_; lean_object* v___x_136_; lean_object* v_bs_x27_137_; lean_object* v___x_138_; size_t v___x_139_; size_t v___x_140_; lean_object* v___x_141_; 
v_v_135_ = lean_array_uget(v_bs_133_, v_i_132_);
v___x_136_ = lean_unsigned_to_nat(0u);
v_bs_x27_137_ = lean_array_uset(v_bs_133_, v_i_132_, v___x_136_);
v___x_138_ = l_Lean_mkFVar(v_v_135_);
v___x_139_ = ((size_t)1ULL);
v___x_140_ = lean_usize_add(v_i_132_, v___x_139_);
v___x_141_ = lean_array_uset(v_bs_x27_137_, v_i_132_, v___x_138_);
v_i_132_ = v___x_140_;
v_bs_133_ = v___x_141_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__0___boxed(lean_object* v_sz_143_, lean_object* v_i_144_, lean_object* v_bs_145_){
_start:
{
size_t v_sz_boxed_146_; size_t v_i_boxed_147_; lean_object* v_res_148_; 
v_sz_boxed_146_ = lean_unbox_usize(v_sz_143_);
lean_dec(v_sz_143_);
v_i_boxed_147_ = lean_unbox_usize(v_i_144_);
lean_dec(v_i_144_);
v_res_148_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__0(v_sz_boxed_146_, v_i_boxed_147_, v_bs_145_);
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__2(size_t v_sz_149_, size_t v_i_150_, lean_object* v_bs_151_){
_start:
{
uint8_t v___x_152_; 
v___x_152_ = lean_usize_dec_lt(v_i_150_, v_sz_149_);
if (v___x_152_ == 0)
{
return v_bs_151_;
}
else
{
lean_object* v_v_153_; lean_object* v___x_154_; lean_object* v_bs_x27_155_; lean_object* v___x_156_; size_t v___x_157_; size_t v___x_158_; lean_object* v___x_159_; 
v_v_153_ = lean_array_uget(v_bs_151_, v_i_150_);
v___x_154_ = lean_unsigned_to_nat(0u);
v_bs_x27_155_ = lean_array_uset(v_bs_151_, v_i_150_, v___x_154_);
v___x_156_ = l_Lean_Expr_fvarId_x21(v_v_153_);
lean_dec(v_v_153_);
v___x_157_ = ((size_t)1ULL);
v___x_158_ = lean_usize_add(v_i_150_, v___x_157_);
v___x_159_ = lean_array_uset(v_bs_x27_155_, v_i_150_, v___x_156_);
v_i_150_ = v___x_158_;
v_bs_151_ = v___x_159_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__2___boxed(lean_object* v_sz_161_, lean_object* v_i_162_, lean_object* v_bs_163_){
_start:
{
size_t v_sz_boxed_164_; size_t v_i_boxed_165_; lean_object* v_res_166_; 
v_sz_boxed_164_ = lean_unbox_usize(v_sz_161_);
lean_dec(v_sz_161_);
v_i_boxed_165_ = lean_unbox_usize(v_i_162_);
lean_dec(v_i_162_);
v_res_166_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__2(v_sz_boxed_164_, v_i_boxed_165_, v_bs_163_);
return v_res_166_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__1(lean_object* v_as_167_, size_t v_sz_168_, size_t v_i_169_, lean_object* v_b_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_){
_start:
{
lean_object* v_a_177_; uint8_t v___x_182_; 
v___x_182_ = lean_usize_dec_lt(v_i_169_, v_sz_168_);
if (v___x_182_ == 0)
{
uint8_t v_tag_183_; 
v_tag_183_ = 0;
struct lean_results_1 _res = {v_b_170_, v_tag_183_};
return _res;
}
else
{
lean_object* v_fst_184_; lean_object* v_snd_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_205_; 
v_fst_184_ = lean_ctor_get(v_b_170_, 0);
v_snd_185_ = lean_ctor_get(v_b_170_, 1);
v_isSharedCheck_205_ = !lean_is_exclusive(v_b_170_);
if (v_isSharedCheck_205_ == 0)
{
v___x_187_ = v_b_170_;
v_isShared_188_ = v_isSharedCheck_205_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_snd_185_);
lean_inc(v_fst_184_);
lean_dec(v_b_170_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_205_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v_a_189_; lean_object* v___x_190_; lean_object* v___y_191_; uint8_t v___y_192_; 
v_a_189_ = lean_array_uget_borrowed(v_as_167_, v_i_169_);
v___x_190_ = l_Lean_Expr_fvarId_x21(v_a_189_);
lean_inc(v___x_190_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_190_, v___y_171_, v___y_173_, v___y_174_);
v___y_191_ = _res.v0;
v___y_192_ = _res.v1;
}
if (v___y_192_ == 0)
{
uint8_t v___x_193_; 
v___x_193_ = l_Lean_LocalDecl_isAuxDecl(v___y_191_);
lean_dec(v___y_191_);
if (v___x_193_ == 0)
{
lean_object* v___x_194_; lean_object* v___x_196_; 
lean_dec(v___x_190_);
lean_inc(v_a_189_);
v___x_194_ = lean_array_push(v_snd_185_, v_a_189_);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 1, v___x_194_);
v___x_196_ = v___x_187_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v_fst_184_);
lean_ctor_set(v_reuseFailAlloc_197_, 1, v___x_194_);
v___x_196_ = v_reuseFailAlloc_197_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
v_a_177_ = v___x_196_;
goto v___jp_176_;
}
}
else
{
lean_object* v___y_198_; uint8_t v___y_199_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v_fst_184_, v___x_190_, v___y_171_, v___y_172_, v___y_173_, v___y_174_);
v___y_198_ = _res.v0;
v___y_199_ = _res.v1;
}
if (v___y_199_ == 0)
{
lean_object* v___x_201_; 
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 0, v___y_198_);
v___x_201_ = v___x_187_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___y_198_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v_snd_185_);
v___x_201_ = v_reuseFailAlloc_202_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
v_a_177_ = v___x_201_;
goto v___jp_176_;
}
}
else
{
uint8_t v_tag_203_; 
lean_del_object(v___x_187_);
lean_dec(v_snd_185_);
v_tag_203_ = 1;
struct lean_results_1 _res = {v___y_198_, v_tag_203_};
return _res;
}
}
}
else
{
uint8_t v_tag_204_; 
lean_dec(v___x_190_);
lean_del_object(v___x_187_);
lean_dec(v_snd_185_);
lean_dec(v_fst_184_);
v_tag_204_ = 1;
struct lean_results_1 _res = {v___y_191_, v_tag_204_};
return _res;
}
}
}
v___jp_176_:
{
size_t v___x_178_; size_t v___x_179_; 
v___x_178_ = ((size_t)1ULL);
v___x_179_ = lean_usize_add(v_i_169_, v___x_178_);
v_i_169_ = v___x_179_;
v_b_170_ = v_a_177_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__1___boxed(lean_object* v_as_206_, lean_object* v_sz_207_, lean_object* v_i_208_, lean_object* v_b_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
size_t v_sz_boxed_215_; size_t v_i_boxed_216_; lean_object* v_res_217_; 
v_sz_boxed_215_ = lean_unbox_usize(v_sz_207_);
lean_dec(v_sz_207_);
v_i_boxed_216_ = lean_unbox_usize(v_i_208_);
lean_dec(v_i_208_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__1(v_as_206_, v_sz_boxed_215_, v_i_boxed_216_, v_b_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
v_res_217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_217_, 0, _res.v0);
}
lean_dec(v___y_213_);
lean_dec_ref(v___y_212_);
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
lean_dec_ref(v_as_206_);
return v_res_217_;
}
}
static lean_object* _init_l_Lean_MVarId_revert___lam__0___closed__0(void){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_218_ = lean_box(0);
v___x_219_ = lean_unsigned_to_nat(16u);
v___x_220_ = lean_mk_array(v___x_219_, v___x_218_);
return v___x_220_;
}
}
static lean_object* _init_l_Lean_MVarId_revert___lam__0___closed__2(void){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_222_ = ((lean_object*)(l_Lean_MVarId_revert___lam__0___closed__1));
v___x_223_ = l_Lean_stringToMessageData(v___x_222_);
return v___x_223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revert___lam__0(lean_object* v_fvarIds_224_, uint8_t v_preserveOrder_225_, uint8_t v___x_226_, lean_object* v___x_227_, lean_object* v_mvarId_228_, lean_object* v___x_229_, uint8_t v_clearAuxDeclsInsteadOfRevert_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
lean_object* v___y_237_; uint8_t v___y_238_; lean_object* v___y_239_; lean_object* v___y_240_; size_t v___y_241_; lean_object* v_a_242_; lean_object* v___y_391_; uint8_t v___y_392_; 
lean_inc(v_mvarId_228_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_228_, v___x_229_, v___y_231_, v___y_232_, v___y_233_, v___y_234_);
v___y_391_ = _res.v0;
v___y_392_ = _res.v1;
}
if (v___y_392_ == 0)
{
lean_dec(v___y_391_);
if (v_clearAuxDeclsInsteadOfRevert_230_ == 0)
{
lean_object* v___x_393_; size_t v_sz_394_; size_t v___x_395_; lean_object* v___y_396_; uint8_t v___y_397_; 
v___x_393_ = lean_box(0);
v_sz_394_ = lean_array_size(v_fvarIds_224_);
v___x_395_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__4(v_fvarIds_224_, v_sz_394_, v___x_395_, v___x_393_, v___y_231_, v___y_232_, v___y_233_, v___y_234_);
v___y_396_ = _res.v0;
v___y_397_ = _res.v1;
}
if (v___y_397_ == 0)
{
lean_dec(v___y_396_);
goto v___jp_266_;
}
else
{
uint8_t v_tag_398_; 
lean_dec(v_mvarId_228_);
lean_dec(v___x_227_);
lean_dec_ref(v_fvarIds_224_);
v_tag_398_ = 1;
struct lean_results_1 _res = {v___y_396_, v_tag_398_};
return _res;
}
}
else
{
goto v___jp_266_;
}
}
else
{
uint8_t v_tag_399_; 
lean_dec(v_mvarId_228_);
lean_dec(v___x_227_);
lean_dec_ref(v_fvarIds_224_);
v_tag_399_ = 1;
struct lean_results_1 _res = {v___y_391_, v_tag_399_};
return _res;
}
v___jp_236_:
{
lean_object* v___y_243_; uint8_t v___y_244_; 
{
struct lean_results_1 _res = l_Lean_MVarId_setKind___redArg(v___y_240_, v___y_238_, v___y_237_);
v___y_243_ = _res.v0;
v___y_244_ = _res.v1;
}
if (v___y_244_ == 0)
{
lean_object* v_fst_245_; lean_object* v_snd_246_; lean_object* v___x_248_; uint8_t v_isShared_249_; uint8_t v_isSharedCheck_264_; 
lean_dec(v___y_243_);
v_fst_245_ = lean_ctor_get(v_a_242_, 0);
v_snd_246_ = lean_ctor_get(v_a_242_, 1);
v_isSharedCheck_264_ = !lean_is_exclusive(v_a_242_);
if (v_isSharedCheck_264_ == 0)
{
v___x_248_ = v_a_242_;
v_isShared_249_ = v_isSharedCheck_264_;
goto v_resetjp_247_;
}
else
{
lean_inc(v_snd_246_);
lean_inc(v_fst_245_);
lean_dec(v_a_242_);
v___x_248_ = lean_box(0);
v_isShared_249_ = v_isSharedCheck_264_;
goto v_resetjp_247_;
}
v_resetjp_247_:
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___y_252_; uint8_t v___y_253_; 
v___x_250_ = l_Lean_Expr_getAppFn(v_fst_245_);
lean_dec(v_fst_245_);
v___x_251_ = l_Lean_Expr_mvarId_x21(v___x_250_);
lean_dec_ref(v___x_250_);
lean_inc(v___x_251_);
{
struct lean_results_1 _res = l_Lean_MVarId_setKind___redArg(v___x_251_, v___y_238_, v___y_237_);
v___y_252_ = _res.v0;
v___y_253_ = _res.v1;
}
if (v___y_253_ == 0)
{
lean_object* v___y_254_; uint8_t v___y_255_; 
lean_dec(v___y_252_);
lean_inc(v___x_251_);
{
struct lean_results_1 _res = l_Lean_MVarId_setTag___redArg(v___x_251_, v___y_239_, v___y_237_);
v___y_254_ = _res.v0;
v___y_255_ = _res.v1;
}
if (v___y_255_ == 0)
{
size_t v_sz_256_; lean_object* v___x_257_; lean_object* v___x_259_; 
lean_dec(v___y_254_);
v_sz_256_ = lean_array_size(v_snd_246_);
v___x_257_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__2(v_sz_256_, v___y_241_, v_snd_246_);
if (v_isShared_249_ == 0)
{
lean_ctor_set(v___x_248_, 1, v___x_251_);
lean_ctor_set(v___x_248_, 0, v___x_257_);
v___x_259_ = v___x_248_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_261_, 1, v___x_251_);
v___x_259_ = v_reuseFailAlloc_261_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
uint8_t v_tag_260_; 
v_tag_260_ = 0;
struct lean_results_1 _res = {v___x_259_, v_tag_260_};
return _res;
}
}
else
{
uint8_t v_tag_262_; 
lean_dec(v___x_251_);
lean_del_object(v___x_248_);
lean_dec(v_snd_246_);
v_tag_262_ = 1;
struct lean_results_1 _res = {v___y_254_, v_tag_262_};
return _res;
}
}
else
{
uint8_t v_tag_263_; 
lean_dec(v___x_251_);
lean_del_object(v___x_248_);
lean_dec(v_snd_246_);
lean_dec(v___y_239_);
v_tag_263_ = 1;
struct lean_results_1 _res = {v___y_252_, v_tag_263_};
return _res;
}
}
}
else
{
uint8_t v_tag_265_; 
lean_dec_ref(v_a_242_);
lean_dec(v___y_239_);
v_tag_265_ = 1;
struct lean_results_1 _res = {v___y_243_, v_tag_265_};
return _res;
}
}
v___jp_266_:
{
size_t v_sz_267_; size_t v___x_268_; lean_object* v___x_269_; lean_object* v___y_270_; uint8_t v___y_271_; 
v_sz_267_ = lean_array_size(v_fvarIds_224_);
v___x_268_ = ((size_t)0ULL);
v___x_269_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_revert_spec__0(v_sz_267_, v___x_268_, v_fvarIds_224_);
{
struct lean_results_1 _res = l_Lean_Meta_collectForwardDeps(v___x_269_, v_preserveOrder_225_, v___x_226_, v___y_231_, v___y_232_, v___y_233_, v___y_234_);
v___y_270_ = _res.v0;
v___y_271_ = _res.v1;
}
if (v___y_271_ == 0)
{
lean_object* v___x_272_; lean_object* v___x_273_; size_t v_sz_274_; lean_object* v___y_275_; uint8_t v___y_276_; 
v___x_272_ = lean_mk_empty_array_with_capacity(v___x_227_);
v___x_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_273_, 0, v_mvarId_228_);
lean_ctor_set(v___x_273_, 1, v___x_272_);
v_sz_274_ = lean_array_size(v___y_270_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revert_spec__1(v___y_270_, v_sz_274_, v___x_268_, v___x_273_, v___y_231_, v___y_232_, v___y_233_, v___y_234_);
v___y_275_ = _res.v0;
v___y_276_ = _res.v1;
}
lean_dec(v___y_270_);
if (v___y_276_ == 0)
{
lean_object* v_fst_277_; lean_object* v_snd_278_; lean_object* v___x_280_; uint8_t v_isShared_281_; uint8_t v_isSharedCheck_388_; 
v_fst_277_ = lean_ctor_get(v___y_275_, 0);
v_snd_278_ = lean_ctor_get(v___y_275_, 1);
v_isSharedCheck_388_ = !lean_is_exclusive(v___y_275_);
if (v_isSharedCheck_388_ == 0)
{
v___x_280_ = v___y_275_;
v_isShared_281_ = v_isSharedCheck_388_;
goto v_resetjp_279_;
}
else
{
lean_inc(v_snd_278_);
lean_inc(v_fst_277_);
lean_dec(v___y_275_);
v___x_280_ = lean_box(0);
v_isShared_281_ = v_isSharedCheck_388_;
goto v_resetjp_279_;
}
v_resetjp_279_:
{
lean_object* v___y_282_; uint8_t v___y_283_; 
lean_inc(v_fst_277_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_fst_277_, v___y_231_, v___y_232_, v___y_233_, v___y_234_);
v___y_282_ = _res.v0;
v___y_283_ = _res.v1;
}
if (v___y_283_ == 0)
{
uint8_t v___x_284_; lean_object* v___y_285_; uint8_t v___y_286_; 
v___x_284_ = 0;
lean_inc(v_fst_277_);
{
struct lean_results_1 _res = l_Lean_MVarId_setKind___redArg(v_fst_277_, v___x_284_, v___y_232_);
v___y_285_ = _res.v0;
v___y_286_ = _res.v1;
}
if (v___y_286_ == 0)
{
lean_object* v_lctx_287_; uint8_t v___x_288_; lean_object* v___x_289_; lean_object* v_mctx_290_; lean_object* v___x_291_; lean_object* v_ngen_292_; lean_object* v___x_293_; lean_object* v_toCold_294_; lean_object* v_quotContext_295_; lean_object* v_nextMacroScope_296_; lean_object* v___x_298_; 
lean_dec(v___y_285_);
v_lctx_287_ = lean_ctor_get(v___y_231_, 2);
v___x_288_ = 2;
v___x_289_ = lean_st_ref_get(v___y_232_);
v_mctx_290_ = lean_ctor_get(v___x_289_, 0);
lean_inc_ref(v_mctx_290_);
lean_dec(v___x_289_);
v___x_291_ = lean_st_ref_get(v___y_234_);
v_ngen_292_ = lean_ctor_get(v___x_291_, 2);
lean_inc_ref(v_ngen_292_);
lean_dec(v___x_291_);
v___x_293_ = lean_st_ref_get(v___y_234_);
v_toCold_294_ = lean_ctor_get(v___y_233_, 0);
v_quotContext_295_ = lean_ctor_get(v_toCold_294_, 8);
v_nextMacroScope_296_ = lean_ctor_get(v___x_293_, 1);
lean_inc(v_nextMacroScope_296_);
lean_dec(v___x_293_);
lean_inc_ref(v_lctx_287_);
lean_inc(v_quotContext_295_);
if (v_isShared_281_ == 0)
{
lean_ctor_set(v___x_280_, 1, v_lctx_287_);
lean_ctor_set(v___x_280_, 0, v_quotContext_295_);
v___x_298_ = v___x_280_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v_quotContext_295_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v_lctx_287_);
v___x_298_ = v_reuseFailAlloc_385_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_299_ = lean_obj_once(&l_Lean_MVarId_revert___lam__0___closed__0, &l_Lean_MVarId_revert___lam__0___closed__0_once, _init_l_Lean_MVarId_revert___lam__0___closed__0);
v___x_300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_300_, 0, v___x_227_);
lean_ctor_set(v___x_300_, 1, v___x_299_);
v___x_301_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_301_, 0, v_mctx_290_);
lean_ctor_set(v___x_301_, 1, v_nextMacroScope_296_);
lean_ctor_set(v___x_301_, 2, v_ngen_292_);
lean_ctor_set(v___x_301_, 3, v___x_300_);
lean_inc(v_fst_277_);
v___x_302_ = l_Lean_MetavarContext_revert(v_snd_278_, v_fst_277_, v_preserveOrder_225_, v___x_298_, v___x_301_);
lean_dec_ref(v___x_298_);
lean_dec(v_snd_278_);
if (lean_ptr_tag(v___x_302_) == 0)
{
lean_object* v_a_303_; lean_object* v_a_304_; lean_object* v_mctx_305_; lean_object* v_nextMacroScope_306_; lean_object* v_ngen_307_; lean_object* v___x_308_; lean_object* v_cache_309_; lean_object* v_zetaDeltaFVarIds_310_; lean_object* v_postponed_311_; lean_object* v_diag_312_; lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_339_; 
v_a_303_ = lean_ctor_get(v___x_302_, 1);
lean_inc(v_a_303_);
v_a_304_ = lean_ctor_get(v___x_302_, 0);
lean_inc(v_a_304_);
lean_dec_ref_known(v___x_302_, 2);
v_mctx_305_ = lean_ctor_get(v_a_303_, 0);
lean_inc_ref(v_mctx_305_);
v_nextMacroScope_306_ = lean_ctor_get(v_a_303_, 1);
lean_inc(v_nextMacroScope_306_);
v_ngen_307_ = lean_ctor_get(v_a_303_, 2);
lean_inc_ref(v_ngen_307_);
lean_dec(v_a_303_);
v___x_308_ = lean_st_ref_take(v___y_232_);
v_cache_309_ = lean_ctor_get(v___x_308_, 1);
v_zetaDeltaFVarIds_310_ = lean_ctor_get(v___x_308_, 2);
v_postponed_311_ = lean_ctor_get(v___x_308_, 3);
v_diag_312_ = lean_ctor_get(v___x_308_, 4);
v_isSharedCheck_339_ = !lean_is_exclusive(v___x_308_);
if (v_isSharedCheck_339_ == 0)
{
lean_object* v_unused_340_; 
v_unused_340_ = lean_ctor_get(v___x_308_, 0);
lean_dec(v_unused_340_);
v___x_314_ = v___x_308_;
v_isShared_315_ = v_isSharedCheck_339_;
goto v_resetjp_313_;
}
else
{
lean_inc(v_diag_312_);
lean_inc(v_postponed_311_);
lean_inc(v_zetaDeltaFVarIds_310_);
lean_inc(v_cache_309_);
lean_dec(v___x_308_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_339_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
lean_object* v___x_317_; 
if (v_isShared_315_ == 0)
{
lean_ctor_set(v___x_314_, 0, v_mctx_305_);
v___x_317_ = v___x_314_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v_mctx_305_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_cache_309_);
lean_ctor_set(v_reuseFailAlloc_338_, 2, v_zetaDeltaFVarIds_310_);
lean_ctor_set(v_reuseFailAlloc_338_, 3, v_postponed_311_);
lean_ctor_set(v_reuseFailAlloc_338_, 4, v_diag_312_);
v___x_317_ = v_reuseFailAlloc_338_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v_env_320_; lean_object* v_auxDeclNGen_321_; lean_object* v_traceState_322_; lean_object* v_cache_323_; lean_object* v_recordedDeps_324_; lean_object* v_messages_325_; lean_object* v_infoState_326_; lean_object* v_snapshotTasks_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_335_; 
v___x_318_ = lean_st_ref_put(v___y_232_, v___x_317_);
v___x_319_ = lean_st_ref_take(v___y_234_);
v_env_320_ = lean_ctor_get(v___x_319_, 0);
v_auxDeclNGen_321_ = lean_ctor_get(v___x_319_, 3);
v_traceState_322_ = lean_ctor_get(v___x_319_, 4);
v_cache_323_ = lean_ctor_get(v___x_319_, 5);
v_recordedDeps_324_ = lean_ctor_get(v___x_319_, 6);
v_messages_325_ = lean_ctor_get(v___x_319_, 7);
v_infoState_326_ = lean_ctor_get(v___x_319_, 8);
v_snapshotTasks_327_ = lean_ctor_get(v___x_319_, 9);
v_isSharedCheck_335_ = !lean_is_exclusive(v___x_319_);
if (v_isSharedCheck_335_ == 0)
{
lean_object* v_unused_336_; lean_object* v_unused_337_; 
v_unused_336_ = lean_ctor_get(v___x_319_, 2);
lean_dec(v_unused_336_);
v_unused_337_ = lean_ctor_get(v___x_319_, 1);
lean_dec(v_unused_337_);
v___x_329_ = v___x_319_;
v_isShared_330_ = v_isSharedCheck_335_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_snapshotTasks_327_);
lean_inc(v_infoState_326_);
lean_inc(v_messages_325_);
lean_inc(v_recordedDeps_324_);
lean_inc(v_cache_323_);
lean_inc(v_traceState_322_);
lean_inc(v_auxDeclNGen_321_);
lean_inc(v_env_320_);
lean_dec(v___x_319_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_335_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_332_; 
if (v_isShared_330_ == 0)
{
lean_ctor_set(v___x_329_, 2, v_ngen_307_);
lean_ctor_set(v___x_329_, 1, v_nextMacroScope_306_);
v___x_332_ = v___x_329_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_env_320_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_nextMacroScope_306_);
lean_ctor_set(v_reuseFailAlloc_334_, 2, v_ngen_307_);
lean_ctor_set(v_reuseFailAlloc_334_, 3, v_auxDeclNGen_321_);
lean_ctor_set(v_reuseFailAlloc_334_, 4, v_traceState_322_);
lean_ctor_set(v_reuseFailAlloc_334_, 5, v_cache_323_);
lean_ctor_set(v_reuseFailAlloc_334_, 6, v_recordedDeps_324_);
lean_ctor_set(v_reuseFailAlloc_334_, 7, v_messages_325_);
lean_ctor_set(v_reuseFailAlloc_334_, 8, v_infoState_326_);
lean_ctor_set(v_reuseFailAlloc_334_, 9, v_snapshotTasks_327_);
v___x_332_ = v_reuseFailAlloc_334_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
lean_object* v___x_333_; 
v___x_333_ = lean_st_ref_put(v___y_234_, v___x_332_);
v___y_237_ = v___y_232_;
v___y_238_ = v___x_288_;
v___y_239_ = v___y_282_;
v___y_240_ = v_fst_277_;
v___y_241_ = v___x_268_;
v_a_242_ = v_a_304_;
goto v___jp_236_;
}
}
}
}
}
else
{
lean_object* v_a_341_; lean_object* v_mctx_342_; lean_object* v_nextMacroScope_343_; lean_object* v_ngen_344_; lean_object* v___x_345_; lean_object* v_cache_346_; lean_object* v_zetaDeltaFVarIds_347_; lean_object* v_postponed_348_; lean_object* v_diag_349_; lean_object* v___x_351_; uint8_t v_isShared_352_; uint8_t v_isSharedCheck_383_; 
lean_dec(v___y_282_);
v_a_341_ = lean_ctor_get(v___x_302_, 1);
lean_inc(v_a_341_);
lean_dec_ref_known(v___x_302_, 2);
v_mctx_342_ = lean_ctor_get(v_a_341_, 0);
lean_inc_ref(v_mctx_342_);
v_nextMacroScope_343_ = lean_ctor_get(v_a_341_, 1);
lean_inc(v_nextMacroScope_343_);
v_ngen_344_ = lean_ctor_get(v_a_341_, 2);
lean_inc_ref(v_ngen_344_);
lean_dec(v_a_341_);
v___x_345_ = lean_st_ref_take(v___y_232_);
v_cache_346_ = lean_ctor_get(v___x_345_, 1);
v_zetaDeltaFVarIds_347_ = lean_ctor_get(v___x_345_, 2);
v_postponed_348_ = lean_ctor_get(v___x_345_, 3);
v_diag_349_ = lean_ctor_get(v___x_345_, 4);
v_isSharedCheck_383_ = !lean_is_exclusive(v___x_345_);
if (v_isSharedCheck_383_ == 0)
{
lean_object* v_unused_384_; 
v_unused_384_ = lean_ctor_get(v___x_345_, 0);
lean_dec(v_unused_384_);
v___x_351_ = v___x_345_;
v_isShared_352_ = v_isSharedCheck_383_;
goto v_resetjp_350_;
}
else
{
lean_inc(v_diag_349_);
lean_inc(v_postponed_348_);
lean_inc(v_zetaDeltaFVarIds_347_);
lean_inc(v_cache_346_);
lean_dec(v___x_345_);
v___x_351_ = lean_box(0);
v_isShared_352_ = v_isSharedCheck_383_;
goto v_resetjp_350_;
}
v_resetjp_350_:
{
lean_object* v___x_354_; 
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 0, v_mctx_342_);
v___x_354_ = v___x_351_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v_mctx_342_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v_cache_346_);
lean_ctor_set(v_reuseFailAlloc_382_, 2, v_zetaDeltaFVarIds_347_);
lean_ctor_set(v_reuseFailAlloc_382_, 3, v_postponed_348_);
lean_ctor_set(v_reuseFailAlloc_382_, 4, v_diag_349_);
v___x_354_ = v_reuseFailAlloc_382_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v_env_357_; lean_object* v_auxDeclNGen_358_; lean_object* v_traceState_359_; lean_object* v_cache_360_; lean_object* v_recordedDeps_361_; lean_object* v_messages_362_; lean_object* v_infoState_363_; lean_object* v_snapshotTasks_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_379_; 
v___x_355_ = lean_st_ref_put(v___y_232_, v___x_354_);
v___x_356_ = lean_st_ref_take(v___y_234_);
v_env_357_ = lean_ctor_get(v___x_356_, 0);
v_auxDeclNGen_358_ = lean_ctor_get(v___x_356_, 3);
v_traceState_359_ = lean_ctor_get(v___x_356_, 4);
v_cache_360_ = lean_ctor_get(v___x_356_, 5);
v_recordedDeps_361_ = lean_ctor_get(v___x_356_, 6);
v_messages_362_ = lean_ctor_get(v___x_356_, 7);
v_infoState_363_ = lean_ctor_get(v___x_356_, 8);
v_snapshotTasks_364_ = lean_ctor_get(v___x_356_, 9);
v_isSharedCheck_379_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_379_ == 0)
{
lean_object* v_unused_380_; lean_object* v_unused_381_; 
v_unused_380_ = lean_ctor_get(v___x_356_, 2);
lean_dec(v_unused_380_);
v_unused_381_ = lean_ctor_get(v___x_356_, 1);
lean_dec(v_unused_381_);
v___x_366_ = v___x_356_;
v_isShared_367_ = v_isSharedCheck_379_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_snapshotTasks_364_);
lean_inc(v_infoState_363_);
lean_inc(v_messages_362_);
lean_inc(v_recordedDeps_361_);
lean_inc(v_cache_360_);
lean_inc(v_traceState_359_);
lean_inc(v_auxDeclNGen_358_);
lean_inc(v_env_357_);
lean_dec(v___x_356_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_379_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_369_; 
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 2, v_ngen_344_);
lean_ctor_set(v___x_366_, 1, v_nextMacroScope_343_);
v___x_369_ = v___x_366_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_env_357_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v_nextMacroScope_343_);
lean_ctor_set(v_reuseFailAlloc_378_, 2, v_ngen_344_);
lean_ctor_set(v_reuseFailAlloc_378_, 3, v_auxDeclNGen_358_);
lean_ctor_set(v_reuseFailAlloc_378_, 4, v_traceState_359_);
lean_ctor_set(v_reuseFailAlloc_378_, 5, v_cache_360_);
lean_ctor_set(v_reuseFailAlloc_378_, 6, v_recordedDeps_361_);
lean_ctor_set(v_reuseFailAlloc_378_, 7, v_messages_362_);
lean_ctor_set(v_reuseFailAlloc_378_, 8, v_infoState_363_);
lean_ctor_set(v_reuseFailAlloc_378_, 9, v_snapshotTasks_364_);
v___x_369_ = v_reuseFailAlloc_378_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___y_372_; uint8_t v___y_373_; lean_object* v___y_374_; uint8_t v___y_375_; 
v___x_370_ = lean_st_ref_put(v___y_234_, v___x_369_);
v___x_371_ = lean_obj_once(&l_Lean_MVarId_revert___lam__0___closed__2, &l_Lean_MVarId_revert___lam__0___closed__2_once, _init_l_Lean_MVarId_revert___lam__0___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_revert_spec__3___redArg(v___x_371_, v___y_231_, v___y_232_, v___y_233_, v___y_234_);
v___y_372_ = _res.v0;
v___y_373_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_MVarId_setKind___redArg(v_fst_277_, v___x_288_, v___y_232_);
v___y_374_ = _res.v0;
v___y_375_ = _res.v1;
}
if (v___y_375_ == 0)
{
uint8_t v_tag_376_; 
lean_dec(v___y_374_);
v_tag_376_ = 1;
struct lean_results_1 _res = {v___y_372_, v_tag_376_};
return _res;
}
else
{
uint8_t v_tag_377_; 
lean_dec(v___y_372_);
v_tag_377_ = 1;
struct lean_results_1 _res = {v___y_374_, v_tag_377_};
return _res;
}
}
}
}
}
}
}
}
else
{
uint8_t v_tag_386_; 
lean_dec(v___y_282_);
lean_del_object(v___x_280_);
lean_dec(v_snd_278_);
lean_dec(v_fst_277_);
lean_dec(v___x_227_);
v_tag_386_ = 1;
struct lean_results_1 _res = {v___y_285_, v_tag_386_};
return _res;
}
}
else
{
uint8_t v_tag_387_; 
lean_del_object(v___x_280_);
lean_dec(v_snd_278_);
lean_dec(v_fst_277_);
lean_dec(v___x_227_);
v_tag_387_ = 1;
struct lean_results_1 _res = {v___y_282_, v_tag_387_};
return _res;
}
}
}
else
{
uint8_t v_tag_389_; 
lean_dec(v___x_227_);
v_tag_389_ = 1;
struct lean_results_1 _res = {v___y_275_, v_tag_389_};
return _res;
}
}
else
{
uint8_t v_tag_390_; 
lean_dec(v_mvarId_228_);
lean_dec(v___x_227_);
v_tag_390_ = 1;
struct lean_results_1 _res = {v___y_270_, v_tag_390_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_revert___lam__0___boxed(lean_object* v_fvarIds_400_, lean_object* v_preserveOrder_401_, lean_object* v___x_402_, lean_object* v___x_403_, lean_object* v_mvarId_404_, lean_object* v___x_405_, lean_object* v_clearAuxDeclsInsteadOfRevert_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
uint8_t v_preserveOrder_boxed_412_; uint8_t v___x_7794__boxed_413_; uint8_t v_clearAuxDeclsInsteadOfRevert_boxed_414_; lean_object* v_res_415_; 
v_preserveOrder_boxed_412_ = lean_unbox(v_preserveOrder_401_);
v___x_7794__boxed_413_ = lean_unbox(v___x_402_);
v_clearAuxDeclsInsteadOfRevert_boxed_414_ = lean_unbox(v_clearAuxDeclsInsteadOfRevert_406_);
{
struct lean_results_1 _res = l_Lean_MVarId_revert___lam__0(v_fvarIds_400_, v_preserveOrder_boxed_412_, v___x_7794__boxed_413_, v___x_403_, v_mvarId_404_, v___x_405_, v_clearAuxDeclsInsteadOfRevert_boxed_414_, v___y_407_, v___y_408_, v___y_409_, v___y_410_);
v_res_415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_415_, 0, _res.v0);
}
lean_dec(v___y_410_);
lean_dec_ref(v___y_409_);
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
return v_res_415_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revert(lean_object* v_mvarId_421_, lean_object* v_fvarIds_422_, uint8_t v_preserveOrder_423_, uint8_t v_clearAuxDeclsInsteadOfRevert_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; uint8_t v___x_432_; 
v___x_430_ = lean_array_get_size(v_fvarIds_422_);
v___x_431_ = lean_unsigned_to_nat(0u);
v___x_432_ = lean_nat_dec_eq(v___x_430_, v___x_431_);
if (v___x_432_ == 0)
{
uint8_t v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___f_438_; 
v___x_433_ = 1;
v___x_434_ = ((lean_object*)(l_Lean_MVarId_revert___closed__1));
v___x_435_ = lean_box(v_preserveOrder_423_);
v___x_436_ = lean_box(v___x_433_);
v___x_437_ = lean_box(v_clearAuxDeclsInsteadOfRevert_424_);
lean_inc(v_mvarId_421_);
v___f_438_ = lean_alloc_closure((void*)(l_Lean_MVarId_revert___lam__0___boxed), 12, 7);
lean_closure_set(v___f_438_, 0, v_fvarIds_422_);
lean_closure_set(v___f_438_, 1, v___x_435_);
lean_closure_set(v___f_438_, 2, v___x_436_);
lean_closure_set(v___f_438_, 3, v___x_431_);
lean_closure_set(v___f_438_, 4, v_mvarId_421_);
lean_closure_set(v___f_438_, 5, v___x_434_);
lean_closure_set(v___f_438_, 6, v___x_437_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___redArg(v_mvarId_421_, v___f_438_, v_a_425_, v_a_426_, v_a_427_, v_a_428_);
}
else
{
lean_object* v___x_441_; lean_object* v___x_442_; uint8_t v_tag_443_; 
lean_dec_ref(v_fvarIds_422_);
v___x_441_ = ((lean_object*)(l_Lean_MVarId_revert___closed__2));
v___x_442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_442_, 0, v___x_441_);
lean_ctor_set(v___x_442_, 1, v_mvarId_421_);
v_tag_443_ = 0;
struct lean_results_1 _res = {v___x_442_, v_tag_443_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_revert___boxed(lean_object* v_mvarId_444_, lean_object* v_fvarIds_445_, lean_object* v_preserveOrder_446_, lean_object* v_clearAuxDeclsInsteadOfRevert_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_){
_start:
{
uint8_t v_preserveOrder_boxed_453_; uint8_t v_clearAuxDeclsInsteadOfRevert_boxed_454_; lean_object* v_res_455_; 
v_preserveOrder_boxed_453_ = lean_unbox(v_preserveOrder_446_);
v_clearAuxDeclsInsteadOfRevert_boxed_454_ = lean_unbox(v_clearAuxDeclsInsteadOfRevert_447_);
{
struct lean_results_1 _res = l_Lean_MVarId_revert(v_mvarId_444_, v_fvarIds_445_, v_preserveOrder_boxed_453_, v_clearAuxDeclsInsteadOfRevert_boxed_454_, v_a_448_, v_a_449_, v_a_450_, v_a_451_);
v_res_455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_455_, 0, _res.v0);
}
lean_dec(v_a_451_);
lean_dec_ref(v_a_450_);
lean_dec(v_a_449_);
lean_dec_ref(v_a_448_);
return v_res_455_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_revert_spec__3(lean_object* v_00_u03b1_456_, lean_object* v_msg_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_){
_start:
{
return l_Lean_throwError___at___00Lean_MVarId_revert_spec__3___redArg(v_msg_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_revert_spec__3___boxed(lean_object* v_00_u03b1_465_, lean_object* v_msg_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_){
_start:
{
lean_object* v_res_472_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_revert_spec__3(v_00_u03b1_465_, v_msg_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_);
v_res_472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_472_, 0, _res.v0);
}
lean_dec(v___y_470_);
lean_dec_ref(v___y_469_);
lean_dec(v___y_468_);
lean_dec_ref(v___y_467_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__2(lean_object* v_as_473_, size_t v_i_474_, size_t v_stop_475_, lean_object* v_b_476_){
_start:
{
lean_object* v___y_478_; uint8_t v___x_482_; 
v___x_482_ = lean_usize_dec_eq(v_i_474_, v_stop_475_);
if (v___x_482_ == 0)
{
lean_object* v___x_483_; 
v___x_483_ = lean_array_uget_borrowed(v_as_473_, v_i_474_);
if (!lean_is_scalar(v___x_483_))
{
lean_object* v_val_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v_val_484_ = lean_ctor_get(v___x_483_, 0);
v___x_485_ = l_Lean_LocalDecl_fvarId(v_val_484_);
v___x_486_ = lean_array_push(v_b_476_, v___x_485_);
v___y_478_ = v___x_486_;
goto v___jp_477_;
}
else
{
v___y_478_ = v_b_476_;
goto v___jp_477_;
}
}
else
{
return v_b_476_;
}
v___jp_477_:
{
size_t v___x_479_; size_t v___x_480_; 
v___x_479_ = ((size_t)1ULL);
v___x_480_ = lean_usize_add(v_i_474_, v___x_479_);
v_i_474_ = v___x_480_;
v_b_476_ = v___y_478_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__2___boxed(lean_object* v_as_487_, lean_object* v_i_488_, lean_object* v_stop_489_, lean_object* v_b_490_){
_start:
{
size_t v_i_boxed_491_; size_t v_stop_boxed_492_; lean_object* v_res_493_; 
v_i_boxed_491_ = lean_unbox_usize(v_i_488_);
lean_dec(v_i_488_);
v_stop_boxed_492_ = lean_unbox_usize(v_stop_489_);
lean_dec(v_stop_489_);
v_res_493_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__2(v_as_487_, v_i_boxed_491_, v_stop_boxed_492_, v_b_490_);
lean_dec_ref(v_as_487_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__3(lean_object* v_x_494_, lean_object* v_x_495_){
_start:
{
if (lean_ptr_tag(v_x_494_) == 0)
{
lean_object* v_cs_496_; lean_object* v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; 
v_cs_496_ = lean_ctor_get(v_x_494_, 0);
v___x_497_ = lean_unsigned_to_nat(0u);
v___x_498_ = lean_array_get_size(v_cs_496_);
v___x_499_ = lean_nat_dec_lt(v___x_497_, v___x_498_);
if (v___x_499_ == 0)
{
return v_x_495_;
}
else
{
size_t v___x_500_; size_t v___x_501_; lean_object* v___x_502_; 
v___x_500_ = ((size_t)0ULL);
v___x_501_ = lean_usize_of_nat(v___x_498_);
v___x_502_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1_spec__2(v_cs_496_, v___x_500_, v___x_501_, v_x_495_);
return v___x_502_;
}
}
else
{
lean_object* v_vs_503_; lean_object* v___x_504_; lean_object* v___x_505_; uint8_t v___x_506_; 
v_vs_503_ = lean_ctor_get(v_x_494_, 0);
v___x_504_ = lean_unsigned_to_nat(0u);
v___x_505_ = lean_array_get_size(v_vs_503_);
v___x_506_ = lean_nat_dec_lt(v___x_504_, v___x_505_);
if (v___x_506_ == 0)
{
return v_x_495_;
}
else
{
size_t v___x_507_; size_t v___x_508_; lean_object* v___x_509_; 
v___x_507_ = ((size_t)0ULL);
v___x_508_ = lean_usize_of_nat(v___x_505_);
v___x_509_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__2(v_vs_503_, v___x_507_, v___x_508_, v_x_495_);
return v___x_509_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1_spec__2(lean_object* v_as_510_, size_t v_i_511_, size_t v_stop_512_, lean_object* v_b_513_){
_start:
{
uint8_t v___x_514_; 
v___x_514_ = lean_usize_dec_eq(v_i_511_, v_stop_512_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; size_t v___x_517_; size_t v___x_518_; 
v___x_515_ = lean_array_uget_borrowed(v_as_510_, v_i_511_);
v___x_516_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__3(v___x_515_, v_b_513_);
v___x_517_ = ((size_t)1ULL);
v___x_518_ = lean_usize_add(v_i_511_, v___x_517_);
v_i_511_ = v___x_518_;
v_b_513_ = v___x_516_;
goto _start;
}
else
{
return v_b_513_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_as_520_, lean_object* v_i_521_, lean_object* v_stop_522_, lean_object* v_b_523_){
_start:
{
size_t v_i_boxed_524_; size_t v_stop_boxed_525_; lean_object* v_res_526_; 
v_i_boxed_524_ = lean_unbox_usize(v_i_521_);
lean_dec(v_i_521_);
v_stop_boxed_525_ = lean_unbox_usize(v_stop_522_);
lean_dec(v_stop_522_);
v_res_526_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1_spec__2(v_as_520_, v_i_boxed_524_, v_stop_boxed_525_, v_b_523_);
lean_dec_ref(v_as_520_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__3___boxed(lean_object* v_x_527_, lean_object* v_x_528_){
_start:
{
lean_object* v_res_529_; 
v_res_529_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__3(v_x_527_, v_x_528_);
lean_dec_ref(v_x_527_);
return v_res_529_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_530_; 
v___x_530_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1(lean_object* v_x_531_, size_t v_x_532_, size_t v_x_533_, lean_object* v_x_534_){
_start:
{
if (lean_ptr_tag(v_x_531_) == 0)
{
lean_object* v_cs_535_; lean_object* v___x_536_; size_t v___x_537_; lean_object* v_j_538_; lean_object* v___x_539_; size_t v___x_540_; size_t v___x_541_; size_t v___x_542_; size_t v___x_543_; size_t v___x_544_; size_t v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; uint8_t v___x_550_; 
v_cs_535_ = lean_ctor_get(v_x_531_, 0);
v___x_536_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1___closed__0);
v___x_537_ = lean_usize_shift_right(v_x_532_, v_x_533_);
v_j_538_ = lean_usize_to_nat(v___x_537_);
v___x_539_ = lean_array_get_borrowed(v___x_536_, v_cs_535_, v_j_538_);
v___x_540_ = ((size_t)1ULL);
v___x_541_ = lean_usize_shift_left(v___x_540_, v_x_533_);
v___x_542_ = lean_usize_sub(v___x_541_, v___x_540_);
v___x_543_ = lean_usize_land(v_x_532_, v___x_542_);
v___x_544_ = ((size_t)5ULL);
v___x_545_ = lean_usize_sub(v_x_533_, v___x_544_);
v___x_546_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1(v___x_539_, v___x_543_, v___x_545_, v_x_534_);
v___x_547_ = lean_unsigned_to_nat(1u);
v___x_548_ = lean_nat_add(v_j_538_, v___x_547_);
lean_dec(v_j_538_);
v___x_549_ = lean_array_get_size(v_cs_535_);
v___x_550_ = lean_nat_dec_lt(v___x_548_, v___x_549_);
if (v___x_550_ == 0)
{
lean_dec(v___x_548_);
return v___x_546_;
}
else
{
size_t v___x_551_; size_t v___x_552_; lean_object* v___x_553_; 
v___x_551_ = lean_usize_of_nat(v___x_548_);
lean_dec(v___x_548_);
v___x_552_ = lean_usize_of_nat(v___x_549_);
v___x_553_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1_spec__2(v_cs_535_, v___x_551_, v___x_552_, v___x_546_);
return v___x_553_;
}
}
else
{
lean_object* v_vs_554_; lean_object* v___x_555_; lean_object* v___x_556_; uint8_t v___x_557_; 
v_vs_554_ = lean_ctor_get(v_x_531_, 0);
v___x_555_ = lean_usize_to_nat(v_x_532_);
v___x_556_ = lean_array_get_size(v_vs_554_);
v___x_557_ = lean_nat_dec_lt(v___x_555_, v___x_556_);
if (v___x_557_ == 0)
{
lean_dec(v___x_555_);
return v_x_534_;
}
else
{
size_t v___x_558_; size_t v___x_559_; lean_object* v___x_560_; 
v___x_558_ = lean_usize_of_nat(v___x_555_);
lean_dec(v___x_555_);
v___x_559_ = lean_usize_of_nat(v___x_556_);
v___x_560_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__2(v_vs_554_, v___x_558_, v___x_559_, v_x_534_);
return v___x_560_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1___boxed(lean_object* v_x_561_, lean_object* v_x_562_, lean_object* v_x_563_, lean_object* v_x_564_){
_start:
{
size_t v_x_879__boxed_565_; size_t v_x_880__boxed_566_; lean_object* v_res_567_; 
v_x_879__boxed_565_ = lean_unbox_usize(v_x_562_);
lean_dec(v_x_562_);
v_x_880__boxed_566_ = lean_unbox_usize(v_x_563_);
lean_dec(v_x_563_);
v_res_567_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1(v_x_561_, v_x_879__boxed_565_, v_x_880__boxed_566_, v_x_564_);
lean_dec_ref(v_x_561_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0(lean_object* v_t_568_, lean_object* v_init_569_, lean_object* v_start_570_){
_start:
{
lean_object* v___x_571_; uint8_t v___x_572_; 
v___x_571_ = lean_unsigned_to_nat(0u);
v___x_572_ = lean_nat_dec_eq(v_start_570_, v___x_571_);
if (v___x_572_ == 0)
{
lean_object* v_root_573_; lean_object* v_tail_574_; size_t v_shift_575_; lean_object* v_tailOff_576_; uint8_t v___x_577_; 
v_root_573_ = lean_ctor_get(v_t_568_, 0);
v_tail_574_ = lean_ctor_get(v_t_568_, 1);
v_shift_575_ = lean_ctor_get_usize(v_t_568_, 4);
v_tailOff_576_ = lean_ctor_get(v_t_568_, 3);
v___x_577_ = lean_nat_dec_le(v_tailOff_576_, v_start_570_);
if (v___x_577_ == 0)
{
size_t v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; uint8_t v___x_581_; 
v___x_578_ = lean_usize_of_nat(v_start_570_);
v___x_579_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__1(v_root_573_, v___x_578_, v_shift_575_, v_init_569_);
v___x_580_ = lean_array_get_size(v_tail_574_);
v___x_581_ = lean_nat_dec_lt(v___x_571_, v___x_580_);
if (v___x_581_ == 0)
{
return v___x_579_;
}
else
{
size_t v___x_582_; size_t v___x_583_; lean_object* v___x_584_; 
v___x_582_ = ((size_t)0ULL);
v___x_583_ = lean_usize_of_nat(v___x_580_);
v___x_584_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__2(v_tail_574_, v___x_582_, v___x_583_, v___x_579_);
return v___x_584_;
}
}
else
{
lean_object* v___x_585_; lean_object* v___x_586_; uint8_t v___x_587_; 
v___x_585_ = lean_nat_sub(v_start_570_, v_tailOff_576_);
v___x_586_ = lean_array_get_size(v_tail_574_);
v___x_587_ = lean_nat_dec_lt(v___x_585_, v___x_586_);
if (v___x_587_ == 0)
{
lean_dec(v___x_585_);
return v_init_569_;
}
else
{
size_t v___x_588_; size_t v___x_589_; lean_object* v___x_590_; 
v___x_588_ = lean_usize_of_nat(v___x_585_);
lean_dec(v___x_585_);
v___x_589_ = lean_usize_of_nat(v___x_586_);
v___x_590_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__2(v_tail_574_, v___x_588_, v___x_589_, v_init_569_);
return v___x_590_;
}
}
}
else
{
lean_object* v_root_591_; lean_object* v_tail_592_; lean_object* v___x_593_; lean_object* v___x_594_; uint8_t v___x_595_; 
v_root_591_ = lean_ctor_get(v_t_568_, 0);
v_tail_592_ = lean_ctor_get(v_t_568_, 1);
v___x_593_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__3(v_root_591_, v_init_569_);
v___x_594_ = lean_array_get_size(v_tail_592_);
v___x_595_ = lean_nat_dec_lt(v___x_571_, v___x_594_);
if (v___x_595_ == 0)
{
return v___x_593_;
}
else
{
size_t v___x_596_; size_t v___x_597_; lean_object* v___x_598_; 
v___x_596_ = ((size_t)0ULL);
v___x_597_ = lean_usize_of_nat(v___x_594_);
v___x_598_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0_spec__2(v_tail_592_, v___x_596_, v___x_597_, v___x_593_);
return v___x_598_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0___boxed(lean_object* v_t_599_, lean_object* v_init_600_, lean_object* v_start_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0(v_t_599_, v_init_600_, v_start_601_);
lean_dec(v_start_601_);
lean_dec_ref(v_t_599_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0(lean_object* v_lctx_603_, lean_object* v_init_604_, lean_object* v_start_605_){
_start:
{
lean_object* v_decls_606_; lean_object* v___x_607_; 
v_decls_606_ = lean_ctor_get(v_lctx_603_, 1);
v___x_607_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0_spec__0(v_decls_606_, v_init_604_, v_start_605_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0___boxed(lean_object* v_lctx_608_, lean_object* v_init_609_, lean_object* v_start_610_){
_start:
{
lean_object* v_res_611_; 
v_res_611_ = l_Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0(v_lctx_608_, v_init_609_, v_start_610_);
lean_dec(v_start_610_);
lean_dec_ref(v_lctx_608_);
return v_res_611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertAfter___lam__0(lean_object* v_fvarId_612_, lean_object* v_mvarId_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
lean_object* v___y_619_; uint8_t v___y_620_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_612_, v___y_614_, v___y_616_, v___y_617_);
v___y_619_ = _res.v0;
v___y_620_ = _res.v1;
}
if (v___y_620_ == 0)
{
lean_object* v_lctx_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; uint8_t v___x_627_; 
v_lctx_621_ = lean_ctor_get(v___y_614_, 2);
v___x_622_ = ((lean_object*)(l_Lean_MVarId_revert___closed__2));
v___x_623_ = l_Lean_LocalDecl_index(v___y_619_);
lean_dec(v___y_619_);
v___x_624_ = lean_unsigned_to_nat(1u);
v___x_625_ = lean_nat_add(v___x_623_, v___x_624_);
lean_dec(v___x_623_);
v___x_626_ = l_Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0(v_lctx_621_, v___x_622_, v___x_625_);
lean_dec(v___x_625_);
v___x_627_ = 1;
return l_Lean_MVarId_revert(v_mvarId_613_, v___x_626_, v___x_627_, v___x_627_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
}
else
{
uint8_t v_tag_630_; 
lean_dec(v_mvarId_613_);
v_tag_630_ = 1;
struct lean_results_1 _res = {v___y_619_, v_tag_630_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_revertAfter___lam__0___boxed(lean_object* v_fvarId_631_, lean_object* v_mvarId_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_){
_start:
{
lean_object* v_res_638_; 
{
struct lean_results_1 _res = l_Lean_MVarId_revertAfter___lam__0(v_fvarId_631_, v_mvarId_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
v_res_638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_638_, 0, _res.v0);
}
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
lean_dec(v___y_634_);
lean_dec_ref(v___y_633_);
return v_res_638_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertAfter(lean_object* v_mvarId_639_, lean_object* v_fvarId_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_){
_start:
{
lean_object* v___f_646_; 
lean_inc(v_mvarId_639_);
v___f_646_ = lean_alloc_closure((void*)(l_Lean_MVarId_revertAfter___lam__0___boxed), 7, 2);
lean_closure_set(v___f_646_, 0, v_fvarId_640_);
lean_closure_set(v___f_646_, 1, v_mvarId_639_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___redArg(v_mvarId_639_, v___f_646_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_revertAfter___boxed(lean_object* v_mvarId_649_, lean_object* v_fvarId_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_){
_start:
{
lean_object* v_res_656_; 
{
struct lean_results_1 _res = l_Lean_MVarId_revertAfter(v_mvarId_649_, v_fvarId_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_);
v_res_656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_656_, 0, _res.v0);
}
lean_dec(v_a_654_);
lean_dec_ref(v_a_653_);
lean_dec(v_a_652_);
lean_dec_ref(v_a_651_);
return v_res_656_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertFrom___lam__0(lean_object* v_fvarId_657_, lean_object* v_mvarId_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_){
_start:
{
lean_object* v___y_664_; uint8_t v___y_665_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_657_, v___y_659_, v___y_661_, v___y_662_);
v___y_664_ = _res.v0;
v___y_665_ = _res.v1;
}
if (v___y_665_ == 0)
{
lean_object* v_lctx_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; uint8_t v___x_670_; 
v_lctx_666_ = lean_ctor_get(v___y_659_, 2);
v___x_667_ = ((lean_object*)(l_Lean_MVarId_revert___closed__2));
v___x_668_ = l_Lean_LocalDecl_index(v___y_664_);
lean_dec(v___y_664_);
v___x_669_ = l_Lean_LocalContext_foldlM___at___00Lean_MVarId_revertAfter_spec__0(v_lctx_666_, v___x_667_, v___x_668_);
lean_dec(v___x_668_);
v___x_670_ = 1;
return l_Lean_MVarId_revert(v_mvarId_658_, v___x_669_, v___x_670_, v___x_670_, v___y_659_, v___y_660_, v___y_661_, v___y_662_);
}
else
{
uint8_t v_tag_673_; 
lean_dec(v_mvarId_658_);
v_tag_673_ = 1;
struct lean_results_1 _res = {v___y_664_, v_tag_673_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_revertFrom___lam__0___boxed(lean_object* v_fvarId_674_, lean_object* v_mvarId_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_){
_start:
{
lean_object* v_res_681_; 
{
struct lean_results_1 _res = l_Lean_MVarId_revertFrom___lam__0(v_fvarId_674_, v_mvarId_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_);
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
return v_res_681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertFrom(lean_object* v_mvarId_682_, lean_object* v_fvarId_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_){
_start:
{
lean_object* v___f_689_; 
lean_inc(v_mvarId_682_);
v___f_689_ = lean_alloc_closure((void*)(l_Lean_MVarId_revertFrom___lam__0___boxed), 7, 2);
lean_closure_set(v___f_689_, 0, v_fvarId_683_);
lean_closure_set(v___f_689_, 1, v_mvarId_682_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___redArg(v_mvarId_682_, v___f_689_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_revertFrom___boxed(lean_object* v_mvarId_692_, lean_object* v_fvarId_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_){
_start:
{
lean_object* v_res_699_; 
{
struct lean_results_1 _res = l_Lean_MVarId_revertFrom(v_mvarId_692_, v_fvarId_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_);
v_res_699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_699_, 0, _res.v0);
}
lean_dec(v_a_697_);
lean_dec_ref(v_a_696_);
lean_dec(v_a_695_);
lean_dec_ref(v_a_694_);
return v_res_699_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0___redArg(lean_object* v_as_700_, size_t v_sz_701_, size_t v_i_702_, lean_object* v_b_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_){
_start:
{
lean_object* v_a_709_; uint8_t v___x_714_; 
v___x_714_ = lean_usize_dec_lt(v_i_702_, v_sz_701_);
if (v___x_714_ == 0)
{
uint8_t v_tag_715_; 
v_tag_715_ = 0;
struct lean_results_1 _res = {v_b_703_, v_tag_715_};
return _res;
}
else
{
lean_object* v_a_716_; lean_object* v___y_717_; uint8_t v___y_718_; 
v_a_716_ = lean_array_uget_borrowed(v_as_700_, v_i_702_);
lean_inc(v_a_716_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_a_716_, v___y_704_, v___y_705_, v___y_706_);
v___y_717_ = _res.v0;
v___y_718_ = _res.v1;
}
if (v___y_718_ == 0)
{
uint8_t v___x_719_; 
v___x_719_ = l_Lean_LocalDecl_isAuxDecl(v___y_717_);
lean_dec(v___y_717_);
if (v___x_719_ == 0)
{
lean_object* v___x_720_; 
lean_inc(v_a_716_);
v___x_720_ = lean_array_push(v_b_703_, v_a_716_);
v_a_709_ = v___x_720_;
goto v___jp_708_;
}
else
{
v_a_709_ = v_b_703_;
goto v___jp_708_;
}
}
else
{
uint8_t v_tag_721_; 
lean_dec_ref(v_b_703_);
v_tag_721_ = 1;
struct lean_results_1 _res = {v___y_717_, v_tag_721_};
return _res;
}
}
v___jp_708_:
{
size_t v___x_710_; size_t v___x_711_; 
v___x_710_ = ((size_t)1ULL);
v___x_711_ = lean_usize_add(v_i_702_, v___x_710_);
v_i_702_ = v___x_711_;
v_b_703_ = v_a_709_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0___redArg___boxed(lean_object* v_as_722_, lean_object* v_sz_723_, lean_object* v_i_724_, lean_object* v_b_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
size_t v_sz_boxed_730_; size_t v_i_boxed_731_; lean_object* v_res_732_; 
v_sz_boxed_730_ = lean_unbox_usize(v_sz_723_);
lean_dec(v_sz_723_);
v_i_boxed_731_ = lean_unbox_usize(v_i_724_);
lean_dec(v_i_724_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0___redArg(v_as_722_, v_sz_boxed_730_, v_i_boxed_731_, v_b_725_, v___y_726_, v___y_727_, v___y_728_);
v_res_732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_732_, 0, _res.v0);
}
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
lean_dec_ref(v___y_726_);
lean_dec_ref(v_as_722_);
return v_res_732_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertAll___lam__0(lean_object* v_mvarId_733_, lean_object* v___x_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
lean_object* v___y_740_; uint8_t v___y_741_; 
lean_inc(v_mvarId_733_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_733_, v___x_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
if (v___y_741_ == 0)
{
lean_object* v_lctx_742_; lean_object* v___x_743_; lean_object* v___x_744_; size_t v_sz_745_; size_t v___x_746_; lean_object* v___y_747_; uint8_t v___y_748_; 
lean_dec(v___y_740_);
v_lctx_742_ = lean_ctor_get(v___y_735_, 2);
v___x_743_ = ((lean_object*)(l_Lean_MVarId_revert___closed__2));
v___x_744_ = l_Lean_LocalContext_getFVarIds(v_lctx_742_);
v_sz_745_ = lean_array_size(v___x_744_);
v___x_746_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0___redArg(v___x_744_, v_sz_745_, v___x_746_, v___x_743_, v___y_735_, v___y_737_, v___y_738_);
v___y_747_ = _res.v0;
v___y_748_ = _res.v1;
}
lean_dec_ref(v___x_744_);
if (v___y_748_ == 0)
{
uint8_t v___x_749_; lean_object* v___y_750_; uint8_t v___y_751_; 
v___x_749_ = 1;
{
struct lean_results_1 _res = l_Lean_MVarId_revert(v_mvarId_733_, v___y_747_, v___x_749_, v___x_749_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
if (v___y_751_ == 0)
{
lean_object* v_snd_752_; uint8_t v_tag_753_; 
v_snd_752_ = lean_ctor_get(v___y_750_, 1);
lean_inc(v_snd_752_);
lean_dec(v___y_750_);
v_tag_753_ = 0;
struct lean_results_1 _res = {v_snd_752_, v_tag_753_};
return _res;
}
else
{
uint8_t v_tag_754_; 
v_tag_754_ = 1;
struct lean_results_1 _res = {v___y_750_, v_tag_754_};
return _res;
}
}
else
{
uint8_t v_tag_755_; 
lean_dec(v_mvarId_733_);
v_tag_755_ = 1;
struct lean_results_1 _res = {v___y_747_, v_tag_755_};
return _res;
}
}
else
{
uint8_t v_tag_756_; 
lean_dec(v_mvarId_733_);
v_tag_756_ = 1;
struct lean_results_1 _res = {v___y_740_, v_tag_756_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_revertAll___lam__0___boxed(lean_object* v_mvarId_757_, lean_object* v___x_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
lean_object* v_res_764_; 
{
struct lean_results_1 _res = l_Lean_MVarId_revertAll___lam__0(v_mvarId_757_, v___x_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_);
v_res_764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_764_, 0, _res.v0);
}
lean_dec(v___y_762_);
lean_dec_ref(v___y_761_);
lean_dec(v___y_760_);
lean_dec_ref(v___y_759_);
return v_res_764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_revertAll(lean_object* v_mvarId_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_){
_start:
{
lean_object* v___x_774_; lean_object* v___f_775_; 
v___x_774_ = ((lean_object*)(l_Lean_MVarId_revertAll___closed__1));
lean_inc(v_mvarId_768_);
v___f_775_ = lean_alloc_closure((void*)(l_Lean_MVarId_revertAll___lam__0___boxed), 7, 2);
lean_closure_set(v___f_775_, 0, v_mvarId_768_);
lean_closure_set(v___f_775_, 1, v___x_774_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_revert_spec__5___redArg(v_mvarId_768_, v___f_775_, v_a_769_, v_a_770_, v_a_771_, v_a_772_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_revertAll___boxed(lean_object* v_mvarId_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_){
_start:
{
lean_object* v_res_784_; 
{
struct lean_results_1 _res = l_Lean_MVarId_revertAll(v_mvarId_778_, v_a_779_, v_a_780_, v_a_781_, v_a_782_);
v_res_784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_784_, 0, _res.v0);
}
lean_dec(v_a_782_);
lean_dec_ref(v_a_781_);
lean_dec(v_a_780_);
lean_dec_ref(v_a_779_);
return v_res_784_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0(lean_object* v_as_785_, size_t v_sz_786_, size_t v_i_787_, lean_object* v_b_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0___redArg(v_as_785_, v_sz_786_, v_i_787_, v_b_788_, v___y_789_, v___y_791_, v___y_792_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0___boxed(lean_object* v_as_796_, lean_object* v_sz_797_, lean_object* v_i_798_, lean_object* v_b_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_){
_start:
{
size_t v_sz_boxed_805_; size_t v_i_boxed_806_; lean_object* v_res_807_; 
v_sz_boxed_805_ = lean_unbox_usize(v_sz_797_);
lean_dec(v_sz_797_);
v_i_boxed_806_ = lean_unbox_usize(v_i_798_);
lean_dec(v_i_798_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_MVarId_revertAll_spec__0(v_as_796_, v_sz_boxed_805_, v_i_boxed_806_, v_b_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
v_res_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_807_, 0, _res.v0);
}
lean_dec(v___y_803_);
lean_dec_ref(v___y_802_);
lean_dec(v___y_801_);
lean_dec_ref(v___y_800_);
lean_dec_ref(v_as_796_);
return v_res_807_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Clear(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Revert(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Clear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Revert(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Clear(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Revert(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Clear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Revert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Revert(builtin);
}
#ifdef __cplusplus
}
#endif
