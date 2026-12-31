// Lean compiler output
// Module: Lean.Compiler.LCNF.LCtx
// Imports: public import Lean.Compiler.LCNF.Basic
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
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LetValue_toExpr(uint8_t, lean_object*);
lean_object* l_Lean_LocalContext_addDecl(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
static lean_once_cell_t l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedLCtx_default;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedLCtx;
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addParam(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addParam___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addFunDecl(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addFunDecl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParam(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParam___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseParams_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseParams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParams(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParams___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseLetDecl(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseLetDecl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseFunDecl(uint8_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseCode(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseAlts_spec__2(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseAlts(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseAlts___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseAlts_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseCode___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_params(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_params___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_letDecls(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_letDecls___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_funDecls(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_funDecls___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__4(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__2;
static lean_once_cell_t l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__3;
static lean_once_cell_t l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__4;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext___boxed(lean_object*, lean_object*);
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = lean_unsigned_to_nat(16u);
v___x_3_ = lean_mk_array(v___x_2_, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__1(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__0, &l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__0);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__2(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_7_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__1, &l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__1_once, _init_l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__1);
v___x_8_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_8_, 0, v___x_7_);
lean_ctor_set(v___x_8_, 1, v___x_7_);
lean_ctor_set(v___x_8_, 2, v___x_7_);
lean_ctor_set(v___x_8_, 3, v___x_7_);
lean_ctor_set(v___x_8_, 4, v___x_7_);
lean_ctor_set(v___x_8_, 5, v___x_7_);
return v___x_8_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLCtx_default(void){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__2, &l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__2_once, _init_l_Lean_Compiler_LCNF_instInhabitedLCtx_default___closed__2);
return v___x_9_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedLCtx(void){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = l_Lean_Compiler_LCNF_instInhabitedLCtx_default;
return v___x_10_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0___redArg(lean_object* v_a_11_, lean_object* v_x_12_){
_start:
{
if (!lean_is_scalar(v_x_12_))
{
lean_object* v_key_14_; lean_object* v_tail_15_; uint8_t v___x_16_; 
v_key_14_ = lean_ctor_get(v_x_12_, 0);
v_tail_15_ = lean_ctor_get(v_x_12_, 2);
v___x_16_ = l_Lean_instBEqFVarId_beq(v_key_14_, v_a_11_);
if (v___x_16_ == 0)
{
v_x_12_ = v_tail_15_;
goto _start;
}
else
{
return v___x_16_;
}
}
else
{
uint8_t v___x_13_; 
v___x_13_ = 0;
return v___x_13_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0___redArg___boxed(lean_object* v_a_18_, lean_object* v_x_19_){
_start:
{
uint8_t v_res_20_; lean_object* v_r_21_; 
v_res_20_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0___redArg(v_a_18_, v_x_19_);
lean_dec(v_x_19_);
lean_dec(v_a_18_);
v_r_21_ = lean_box(v_res_20_);
return v_r_21_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_22_, lean_object* v_x_23_){
_start:
{
if (!lean_is_scalar(v_x_23_))
{
lean_object* v_key_24_; lean_object* v_value_25_; lean_object* v_tail_26_; lean_object* v___x_28_; uint8_t v_isShared_29_; uint8_t v_isSharedCheck_49_; 
v_key_24_ = lean_ctor_get(v_x_23_, 0);
v_value_25_ = lean_ctor_get(v_x_23_, 1);
v_tail_26_ = lean_ctor_get(v_x_23_, 2);
v_isSharedCheck_49_ = !lean_is_exclusive(v_x_23_);
if (v_isSharedCheck_49_ == 0)
{
v___x_28_ = v_x_23_;
v_isShared_29_ = v_isSharedCheck_49_;
goto v_resetjp_27_;
}
else
{
lean_inc(v_tail_26_);
lean_inc(v_value_25_);
lean_inc(v_key_24_);
lean_dec(v_x_23_);
v___x_28_ = lean_box(0);
v_isShared_29_ = v_isSharedCheck_49_;
goto v_resetjp_27_;
}
v_resetjp_27_:
{
lean_object* v___x_30_; uint64_t v___x_31_; uint64_t v___x_32_; uint64_t v___x_33_; uint64_t v_fold_34_; uint64_t v___x_35_; uint64_t v___x_36_; uint64_t v___x_37_; size_t v___x_38_; size_t v___x_39_; size_t v___x_40_; size_t v___x_41_; size_t v___x_42_; lean_object* v___x_43_; lean_object* v___x_45_; 
v___x_30_ = lean_array_get_size(v_x_22_);
v___x_31_ = l_Lean_instHashableFVarId_hash(v_key_24_);
v___x_32_ = 32ULL;
v___x_33_ = lean_uint64_shift_right(v___x_31_, v___x_32_);
v_fold_34_ = lean_uint64_xor(v___x_31_, v___x_33_);
v___x_35_ = 16ULL;
v___x_36_ = lean_uint64_shift_right(v_fold_34_, v___x_35_);
v___x_37_ = lean_uint64_xor(v_fold_34_, v___x_36_);
v___x_38_ = lean_uint64_to_usize(v___x_37_);
v___x_39_ = lean_usize_of_nat(v___x_30_);
v___x_40_ = ((size_t)1ULL);
v___x_41_ = lean_usize_sub(v___x_39_, v___x_40_);
v___x_42_ = lean_usize_land(v___x_38_, v___x_41_);
v___x_43_ = lean_array_uget_borrowed(v_x_22_, v___x_42_);
lean_inc(v___x_43_);
if (v_isShared_29_ == 0)
{
lean_ctor_set(v___x_28_, 2, v___x_43_);
v___x_45_ = v___x_28_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_48_; 
v_reuseFailAlloc_48_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_48_, 0, v_key_24_);
lean_ctor_set(v_reuseFailAlloc_48_, 1, v_value_25_);
lean_ctor_set(v_reuseFailAlloc_48_, 2, v___x_43_);
v___x_45_ = v_reuseFailAlloc_48_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
lean_object* v___x_46_; 
v___x_46_ = lean_array_uset(v_x_22_, v___x_42_, v___x_45_);
v_x_22_ = v___x_46_;
v_x_23_ = v_tail_26_;
goto _start;
}
}
}
else
{
return v_x_22_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2___redArg(lean_object* v_i_50_, lean_object* v_source_51_, lean_object* v_target_52_){
_start:
{
lean_object* v___x_53_; uint8_t v___x_54_; 
v___x_53_ = lean_array_get_size(v_source_51_);
v___x_54_ = lean_nat_dec_lt(v_i_50_, v___x_53_);
if (v___x_54_ == 0)
{
lean_dec_ref(v_source_51_);
lean_dec(v_i_50_);
return v_target_52_;
}
else
{
lean_object* v_xs_55_; lean_object* v_es_56_; lean_object* v___x_57_; lean_object* v_source_58_; lean_object* v_target_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v_xs_55_ = lean_ensure_exclusive_array(v_source_51_);
v_es_56_ = lean_array_fget_borrowed(v_xs_55_, v_i_50_);
v___x_57_ = lean_box(0);
v_source_58_ = lean_array_fset_exclusive_no_dec(v_xs_55_, v_i_50_, v___x_57_);
v_target_59_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2_spec__3___redArg(v_target_52_, v_es_56_);
v___x_60_ = lean_unsigned_to_nat(1u);
v___x_61_ = lean_nat_add(v_i_50_, v___x_60_);
lean_dec(v_i_50_);
v_i_50_ = v___x_61_;
v_source_51_ = v_source_58_;
v_target_52_ = v_target_59_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1___redArg(lean_object* v_data_63_){
_start:
{
lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v_nbuckets_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_64_ = lean_array_get_size(v_data_63_);
v___x_65_ = lean_unsigned_to_nat(2u);
v_nbuckets_66_ = lean_nat_mul(v___x_64_, v___x_65_);
v___x_67_ = lean_unsigned_to_nat(0u);
v___x_68_ = lean_box(0);
v___x_69_ = lean_mk_array(v_nbuckets_66_, v___x_68_);
v___x_70_ = lean_array_propagate_mark(v_data_63_, v___x_69_);
v___x_71_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2___redArg(v___x_67_, v_data_63_, v___x_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__2___redArg(lean_object* v_a_72_, lean_object* v_b_73_, lean_object* v_x_74_){
_start:
{
if (!lean_is_scalar(v_x_74_))
{
lean_object* v_key_75_; lean_object* v_value_76_; lean_object* v_tail_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_89_; 
v_key_75_ = lean_ctor_get(v_x_74_, 0);
v_value_76_ = lean_ctor_get(v_x_74_, 1);
v_tail_77_ = lean_ctor_get(v_x_74_, 2);
v_isSharedCheck_89_ = !lean_is_exclusive(v_x_74_);
if (v_isSharedCheck_89_ == 0)
{
v___x_79_ = v_x_74_;
v_isShared_80_ = v_isSharedCheck_89_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_tail_77_);
lean_inc(v_value_76_);
lean_inc(v_key_75_);
lean_dec(v_x_74_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_89_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
uint8_t v___x_81_; 
v___x_81_ = l_Lean_instBEqFVarId_beq(v_key_75_, v_a_72_);
if (v___x_81_ == 0)
{
lean_object* v___x_82_; lean_object* v___x_84_; 
v___x_82_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__2___redArg(v_a_72_, v_b_73_, v_tail_77_);
if (v_isShared_80_ == 0)
{
lean_ctor_set(v___x_79_, 2, v___x_82_);
v___x_84_ = v___x_79_;
goto v_reusejp_83_;
}
else
{
lean_object* v_reuseFailAlloc_85_; 
v_reuseFailAlloc_85_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_85_, 0, v_key_75_);
lean_ctor_set(v_reuseFailAlloc_85_, 1, v_value_76_);
lean_ctor_set(v_reuseFailAlloc_85_, 2, v___x_82_);
v___x_84_ = v_reuseFailAlloc_85_;
goto v_reusejp_83_;
}
v_reusejp_83_:
{
return v___x_84_;
}
}
else
{
lean_object* v___x_87_; 
lean_dec(v_value_76_);
lean_dec(v_key_75_);
if (v_isShared_80_ == 0)
{
lean_ctor_set(v___x_79_, 1, v_b_73_);
lean_ctor_set(v___x_79_, 0, v_a_72_);
v___x_87_ = v___x_79_;
goto v_reusejp_86_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v_a_72_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v_b_73_);
lean_ctor_set(v_reuseFailAlloc_88_, 2, v_tail_77_);
v___x_87_ = v_reuseFailAlloc_88_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
return v___x_87_;
}
}
}
}
else
{
lean_dec(v_b_73_);
lean_dec(v_a_72_);
return v_x_74_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0___redArg(lean_object* v_m_90_, lean_object* v_a_91_, lean_object* v_b_92_){
_start:
{
lean_object* v_size_93_; lean_object* v_buckets_94_; lean_object* v___x_96_; uint8_t v_isShared_97_; uint8_t v_isSharedCheck_137_; 
v_size_93_ = lean_ctor_get(v_m_90_, 0);
v_buckets_94_ = lean_ctor_get(v_m_90_, 1);
v_isSharedCheck_137_ = !lean_is_exclusive(v_m_90_);
if (v_isSharedCheck_137_ == 0)
{
v___x_96_ = v_m_90_;
v_isShared_97_ = v_isSharedCheck_137_;
goto v_resetjp_95_;
}
else
{
lean_inc(v_buckets_94_);
lean_inc(v_size_93_);
lean_dec(v_m_90_);
v___x_96_ = lean_box(0);
v_isShared_97_ = v_isSharedCheck_137_;
goto v_resetjp_95_;
}
v_resetjp_95_:
{
lean_object* v___x_98_; uint64_t v___x_99_; uint64_t v___x_100_; uint64_t v___x_101_; uint64_t v_fold_102_; uint64_t v___x_103_; uint64_t v___x_104_; uint64_t v___x_105_; size_t v___x_106_; size_t v___x_107_; size_t v___x_108_; size_t v___x_109_; size_t v___x_110_; lean_object* v_bkt_111_; uint8_t v___x_112_; 
v___x_98_ = lean_array_get_size(v_buckets_94_);
v___x_99_ = l_Lean_instHashableFVarId_hash(v_a_91_);
v___x_100_ = 32ULL;
v___x_101_ = lean_uint64_shift_right(v___x_99_, v___x_100_);
v_fold_102_ = lean_uint64_xor(v___x_99_, v___x_101_);
v___x_103_ = 16ULL;
v___x_104_ = lean_uint64_shift_right(v_fold_102_, v___x_103_);
v___x_105_ = lean_uint64_xor(v_fold_102_, v___x_104_);
v___x_106_ = lean_uint64_to_usize(v___x_105_);
v___x_107_ = lean_usize_of_nat(v___x_98_);
v___x_108_ = ((size_t)1ULL);
v___x_109_ = lean_usize_sub(v___x_107_, v___x_108_);
v___x_110_ = lean_usize_land(v___x_106_, v___x_109_);
v_bkt_111_ = lean_array_uget_borrowed(v_buckets_94_, v___x_110_);
v___x_112_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0___redArg(v_a_91_, v_bkt_111_);
if (v___x_112_ == 0)
{
lean_object* v___x_113_; lean_object* v_size_x27_114_; lean_object* v___x_115_; lean_object* v_buckets_x27_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; 
v___x_113_ = lean_unsigned_to_nat(1u);
v_size_x27_114_ = lean_nat_add(v_size_93_, v___x_113_);
lean_dec(v_size_93_);
lean_inc(v_bkt_111_);
v___x_115_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_115_, 0, v_a_91_);
lean_ctor_set(v___x_115_, 1, v_b_92_);
lean_ctor_set(v___x_115_, 2, v_bkt_111_);
v_buckets_x27_116_ = lean_array_uset(v_buckets_94_, v___x_110_, v___x_115_);
v___x_117_ = lean_unsigned_to_nat(4u);
v___x_118_ = lean_nat_mul(v_size_x27_114_, v___x_117_);
v___x_119_ = lean_unsigned_to_nat(3u);
v___x_120_ = lean_nat_div(v___x_118_, v___x_119_);
lean_dec(v___x_118_);
v___x_121_ = lean_array_get_size(v_buckets_x27_116_);
v___x_122_ = lean_nat_dec_le(v___x_120_, v___x_121_);
lean_dec(v___x_120_);
if (v___x_122_ == 0)
{
lean_object* v_val_123_; lean_object* v___x_125_; 
v_val_123_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1___redArg(v_buckets_x27_116_);
if (v_isShared_97_ == 0)
{
lean_ctor_set(v___x_96_, 1, v_val_123_);
lean_ctor_set(v___x_96_, 0, v_size_x27_114_);
v___x_125_ = v___x_96_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v_size_x27_114_);
lean_ctor_set(v_reuseFailAlloc_126_, 1, v_val_123_);
v___x_125_ = v_reuseFailAlloc_126_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
return v___x_125_;
}
}
else
{
lean_object* v___x_128_; 
if (v_isShared_97_ == 0)
{
lean_ctor_set(v___x_96_, 1, v_buckets_x27_116_);
lean_ctor_set(v___x_96_, 0, v_size_x27_114_);
v___x_128_ = v___x_96_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_size_x27_114_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_buckets_x27_116_);
v___x_128_ = v_reuseFailAlloc_129_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
return v___x_128_;
}
}
}
else
{
lean_object* v___x_130_; lean_object* v_buckets_x27_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_135_; 
lean_inc(v_bkt_111_);
v___x_130_ = lean_box(0);
v_buckets_x27_131_ = lean_array_uset(v_buckets_94_, v___x_110_, v___x_130_);
v___x_132_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__2___redArg(v_a_91_, v_b_92_, v_bkt_111_);
v___x_133_ = lean_array_uset(v_buckets_x27_131_, v___x_110_, v___x_132_);
if (v_isShared_97_ == 0)
{
lean_ctor_set(v___x_96_, 1, v___x_133_);
v___x_135_ = v___x_96_;
goto v_reusejp_134_;
}
else
{
lean_object* v_reuseFailAlloc_136_; 
v_reuseFailAlloc_136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_136_, 0, v_size_93_);
lean_ctor_set(v_reuseFailAlloc_136_, 1, v___x_133_);
v___x_135_ = v_reuseFailAlloc_136_;
goto v_reusejp_134_;
}
v_reusejp_134_:
{
return v___x_135_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addParam(uint8_t v_pu_138_, lean_object* v_lctx_139_, lean_object* v_param_140_){
_start:
{
if (v_pu_138_ == 0)
{
lean_object* v_paramsPure_141_; lean_object* v_paramsImpure_142_; lean_object* v_letDeclsPure_143_; lean_object* v_letDeclsImpure_144_; lean_object* v_funDeclsPure_145_; lean_object* v_funDeclsImpure_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_155_; 
v_paramsPure_141_ = lean_ctor_get(v_lctx_139_, 0);
v_paramsImpure_142_ = lean_ctor_get(v_lctx_139_, 1);
v_letDeclsPure_143_ = lean_ctor_get(v_lctx_139_, 2);
v_letDeclsImpure_144_ = lean_ctor_get(v_lctx_139_, 3);
v_funDeclsPure_145_ = lean_ctor_get(v_lctx_139_, 4);
v_funDeclsImpure_146_ = lean_ctor_get(v_lctx_139_, 5);
v_isSharedCheck_155_ = !lean_is_exclusive(v_lctx_139_);
if (v_isSharedCheck_155_ == 0)
{
v___x_148_ = v_lctx_139_;
v_isShared_149_ = v_isSharedCheck_155_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_funDeclsImpure_146_);
lean_inc(v_funDeclsPure_145_);
lean_inc(v_letDeclsImpure_144_);
lean_inc(v_letDeclsPure_143_);
lean_inc(v_paramsImpure_142_);
lean_inc(v_paramsPure_141_);
lean_dec(v_lctx_139_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_155_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v_fvarId_150_; lean_object* v___x_151_; lean_object* v___x_153_; 
v_fvarId_150_ = lean_ctor_get(v_param_140_, 0);
lean_inc(v_fvarId_150_);
v___x_151_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0___redArg(v_paramsPure_141_, v_fvarId_150_, v_param_140_);
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 0, v___x_151_);
v___x_153_ = v___x_148_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v___x_151_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v_paramsImpure_142_);
lean_ctor_set(v_reuseFailAlloc_154_, 2, v_letDeclsPure_143_);
lean_ctor_set(v_reuseFailAlloc_154_, 3, v_letDeclsImpure_144_);
lean_ctor_set(v_reuseFailAlloc_154_, 4, v_funDeclsPure_145_);
lean_ctor_set(v_reuseFailAlloc_154_, 5, v_funDeclsImpure_146_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
else
{
lean_object* v_paramsPure_156_; lean_object* v_paramsImpure_157_; lean_object* v_letDeclsPure_158_; lean_object* v_letDeclsImpure_159_; lean_object* v_funDeclsPure_160_; lean_object* v_funDeclsImpure_161_; lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_170_; 
v_paramsPure_156_ = lean_ctor_get(v_lctx_139_, 0);
v_paramsImpure_157_ = lean_ctor_get(v_lctx_139_, 1);
v_letDeclsPure_158_ = lean_ctor_get(v_lctx_139_, 2);
v_letDeclsImpure_159_ = lean_ctor_get(v_lctx_139_, 3);
v_funDeclsPure_160_ = lean_ctor_get(v_lctx_139_, 4);
v_funDeclsImpure_161_ = lean_ctor_get(v_lctx_139_, 5);
v_isSharedCheck_170_ = !lean_is_exclusive(v_lctx_139_);
if (v_isSharedCheck_170_ == 0)
{
v___x_163_ = v_lctx_139_;
v_isShared_164_ = v_isSharedCheck_170_;
goto v_resetjp_162_;
}
else
{
lean_inc(v_funDeclsImpure_161_);
lean_inc(v_funDeclsPure_160_);
lean_inc(v_letDeclsImpure_159_);
lean_inc(v_letDeclsPure_158_);
lean_inc(v_paramsImpure_157_);
lean_inc(v_paramsPure_156_);
lean_dec(v_lctx_139_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_170_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v_fvarId_165_; lean_object* v___x_166_; lean_object* v___x_168_; 
v_fvarId_165_ = lean_ctor_get(v_param_140_, 0);
lean_inc(v_fvarId_165_);
v___x_166_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0___redArg(v_paramsImpure_157_, v_fvarId_165_, v_param_140_);
if (v_isShared_164_ == 0)
{
lean_ctor_set(v___x_163_, 1, v___x_166_);
v___x_168_ = v___x_163_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_paramsPure_156_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_169_, 2, v_letDeclsPure_158_);
lean_ctor_set(v_reuseFailAlloc_169_, 3, v_letDeclsImpure_159_);
lean_ctor_set(v_reuseFailAlloc_169_, 4, v_funDeclsPure_160_);
lean_ctor_set(v_reuseFailAlloc_169_, 5, v_funDeclsImpure_161_);
v___x_168_ = v_reuseFailAlloc_169_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
return v___x_168_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addParam___boxed(lean_object* v_pu_171_, lean_object* v_lctx_172_, lean_object* v_param_173_){
_start:
{
uint8_t v_pu_boxed_174_; lean_object* v_res_175_; 
v_pu_boxed_174_ = lean_unbox(v_pu_171_);
v_res_175_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_boxed_174_, v_lctx_172_, v_param_173_);
return v_res_175_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0(lean_object* v_00_u03b2_176_, lean_object* v_m_177_, lean_object* v_a_178_, lean_object* v_b_179_){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0___redArg(v_m_177_, v_a_178_, v_b_179_);
return v___x_180_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0(lean_object* v_00_u03b2_181_, lean_object* v_a_182_, lean_object* v_x_183_){
_start:
{
uint8_t v___x_184_; 
v___x_184_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0___redArg(v_a_182_, v_x_183_);
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0___boxed(lean_object* v_00_u03b2_185_, lean_object* v_a_186_, lean_object* v_x_187_){
_start:
{
uint8_t v_res_188_; lean_object* v_r_189_; 
v_res_188_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0(v_00_u03b2_185_, v_a_186_, v_x_187_);
lean_dec(v_x_187_);
lean_dec(v_a_186_);
v_r_189_ = lean_box(v_res_188_);
return v_r_189_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1(lean_object* v_00_u03b2_190_, lean_object* v_data_191_){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1___redArg(v_data_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__2(lean_object* v_00_u03b2_193_, lean_object* v_a_194_, lean_object* v_b_195_, lean_object* v_x_196_){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__2___redArg(v_a_194_, v_b_195_, v_x_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_198_, lean_object* v_i_199_, lean_object* v_source_200_, lean_object* v_target_201_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2___redArg(v_i_199_, v_source_200_, v_target_201_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_203_, lean_object* v_x_204_, lean_object* v_x_205_){
_start:
{
lean_object* v___x_206_; 
v___x_206_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__1_spec__2_spec__3___redArg(v_x_204_, v_x_205_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl(uint8_t v_pu_207_, lean_object* v_lctx_208_, lean_object* v_letDecl_209_){
_start:
{
if (v_pu_207_ == 0)
{
lean_object* v_paramsPure_210_; lean_object* v_paramsImpure_211_; lean_object* v_letDeclsPure_212_; lean_object* v_letDeclsImpure_213_; lean_object* v_funDeclsPure_214_; lean_object* v_funDeclsImpure_215_; lean_object* v___x_217_; uint8_t v_isShared_218_; uint8_t v_isSharedCheck_224_; 
v_paramsPure_210_ = lean_ctor_get(v_lctx_208_, 0);
v_paramsImpure_211_ = lean_ctor_get(v_lctx_208_, 1);
v_letDeclsPure_212_ = lean_ctor_get(v_lctx_208_, 2);
v_letDeclsImpure_213_ = lean_ctor_get(v_lctx_208_, 3);
v_funDeclsPure_214_ = lean_ctor_get(v_lctx_208_, 4);
v_funDeclsImpure_215_ = lean_ctor_get(v_lctx_208_, 5);
v_isSharedCheck_224_ = !lean_is_exclusive(v_lctx_208_);
if (v_isSharedCheck_224_ == 0)
{
v___x_217_ = v_lctx_208_;
v_isShared_218_ = v_isSharedCheck_224_;
goto v_resetjp_216_;
}
else
{
lean_inc(v_funDeclsImpure_215_);
lean_inc(v_funDeclsPure_214_);
lean_inc(v_letDeclsImpure_213_);
lean_inc(v_letDeclsPure_212_);
lean_inc(v_paramsImpure_211_);
lean_inc(v_paramsPure_210_);
lean_dec(v_lctx_208_);
v___x_217_ = lean_box(0);
v_isShared_218_ = v_isSharedCheck_224_;
goto v_resetjp_216_;
}
v_resetjp_216_:
{
lean_object* v_fvarId_219_; lean_object* v___x_220_; lean_object* v___x_222_; 
v_fvarId_219_ = lean_ctor_get(v_letDecl_209_, 0);
lean_inc(v_fvarId_219_);
v___x_220_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0___redArg(v_letDeclsPure_212_, v_fvarId_219_, v_letDecl_209_);
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 2, v___x_220_);
v___x_222_ = v___x_217_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v_paramsPure_210_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v_paramsImpure_211_);
lean_ctor_set(v_reuseFailAlloc_223_, 2, v___x_220_);
lean_ctor_set(v_reuseFailAlloc_223_, 3, v_letDeclsImpure_213_);
lean_ctor_set(v_reuseFailAlloc_223_, 4, v_funDeclsPure_214_);
lean_ctor_set(v_reuseFailAlloc_223_, 5, v_funDeclsImpure_215_);
v___x_222_ = v_reuseFailAlloc_223_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
return v___x_222_;
}
}
}
else
{
lean_object* v_paramsPure_225_; lean_object* v_paramsImpure_226_; lean_object* v_letDeclsPure_227_; lean_object* v_letDeclsImpure_228_; lean_object* v_funDeclsPure_229_; lean_object* v_funDeclsImpure_230_; lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_239_; 
v_paramsPure_225_ = lean_ctor_get(v_lctx_208_, 0);
v_paramsImpure_226_ = lean_ctor_get(v_lctx_208_, 1);
v_letDeclsPure_227_ = lean_ctor_get(v_lctx_208_, 2);
v_letDeclsImpure_228_ = lean_ctor_get(v_lctx_208_, 3);
v_funDeclsPure_229_ = lean_ctor_get(v_lctx_208_, 4);
v_funDeclsImpure_230_ = lean_ctor_get(v_lctx_208_, 5);
v_isSharedCheck_239_ = !lean_is_exclusive(v_lctx_208_);
if (v_isSharedCheck_239_ == 0)
{
v___x_232_ = v_lctx_208_;
v_isShared_233_ = v_isSharedCheck_239_;
goto v_resetjp_231_;
}
else
{
lean_inc(v_funDeclsImpure_230_);
lean_inc(v_funDeclsPure_229_);
lean_inc(v_letDeclsImpure_228_);
lean_inc(v_letDeclsPure_227_);
lean_inc(v_paramsImpure_226_);
lean_inc(v_paramsPure_225_);
lean_dec(v_lctx_208_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_239_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
lean_object* v_fvarId_234_; lean_object* v___x_235_; lean_object* v___x_237_; 
v_fvarId_234_ = lean_ctor_get(v_letDecl_209_, 0);
lean_inc(v_fvarId_234_);
v___x_235_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0___redArg(v_letDeclsImpure_228_, v_fvarId_234_, v_letDecl_209_);
if (v_isShared_233_ == 0)
{
lean_ctor_set(v___x_232_, 3, v___x_235_);
v___x_237_ = v___x_232_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v_paramsPure_225_);
lean_ctor_set(v_reuseFailAlloc_238_, 1, v_paramsImpure_226_);
lean_ctor_set(v_reuseFailAlloc_238_, 2, v_letDeclsPure_227_);
lean_ctor_set(v_reuseFailAlloc_238_, 3, v___x_235_);
lean_ctor_set(v_reuseFailAlloc_238_, 4, v_funDeclsPure_229_);
lean_ctor_set(v_reuseFailAlloc_238_, 5, v_funDeclsImpure_230_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
return v___x_237_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl___boxed(lean_object* v_pu_240_, lean_object* v_lctx_241_, lean_object* v_letDecl_242_){
_start:
{
uint8_t v_pu_boxed_243_; lean_object* v_res_244_; 
v_pu_boxed_243_ = lean_unbox(v_pu_240_);
v_res_244_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v_pu_boxed_243_, v_lctx_241_, v_letDecl_242_);
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addFunDecl(uint8_t v_pu_245_, lean_object* v_lctx_246_, lean_object* v_funDecl_247_){
_start:
{
if (v_pu_245_ == 0)
{
lean_object* v_fvarId_248_; lean_object* v_paramsPure_249_; lean_object* v_paramsImpure_250_; lean_object* v_letDeclsPure_251_; lean_object* v_letDeclsImpure_252_; lean_object* v_funDeclsPure_253_; lean_object* v_funDeclsImpure_254_; lean_object* v___x_256_; uint8_t v_isShared_257_; uint8_t v_isSharedCheck_262_; 
v_fvarId_248_ = lean_ctor_get(v_funDecl_247_, 0);
lean_inc(v_fvarId_248_);
v_paramsPure_249_ = lean_ctor_get(v_lctx_246_, 0);
v_paramsImpure_250_ = lean_ctor_get(v_lctx_246_, 1);
v_letDeclsPure_251_ = lean_ctor_get(v_lctx_246_, 2);
v_letDeclsImpure_252_ = lean_ctor_get(v_lctx_246_, 3);
v_funDeclsPure_253_ = lean_ctor_get(v_lctx_246_, 4);
v_funDeclsImpure_254_ = lean_ctor_get(v_lctx_246_, 5);
v_isSharedCheck_262_ = !lean_is_exclusive(v_lctx_246_);
if (v_isSharedCheck_262_ == 0)
{
v___x_256_ = v_lctx_246_;
v_isShared_257_ = v_isSharedCheck_262_;
goto v_resetjp_255_;
}
else
{
lean_inc(v_funDeclsImpure_254_);
lean_inc(v_funDeclsPure_253_);
lean_inc(v_letDeclsImpure_252_);
lean_inc(v_letDeclsPure_251_);
lean_inc(v_paramsImpure_250_);
lean_inc(v_paramsPure_249_);
lean_dec(v_lctx_246_);
v___x_256_ = lean_box(0);
v_isShared_257_ = v_isSharedCheck_262_;
goto v_resetjp_255_;
}
v_resetjp_255_:
{
lean_object* v___x_258_; lean_object* v___x_260_; 
v___x_258_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0___redArg(v_funDeclsPure_253_, v_fvarId_248_, v_funDecl_247_);
if (v_isShared_257_ == 0)
{
lean_ctor_set(v___x_256_, 4, v___x_258_);
v___x_260_ = v___x_256_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v_paramsPure_249_);
lean_ctor_set(v_reuseFailAlloc_261_, 1, v_paramsImpure_250_);
lean_ctor_set(v_reuseFailAlloc_261_, 2, v_letDeclsPure_251_);
lean_ctor_set(v_reuseFailAlloc_261_, 3, v_letDeclsImpure_252_);
lean_ctor_set(v_reuseFailAlloc_261_, 4, v___x_258_);
lean_ctor_set(v_reuseFailAlloc_261_, 5, v_funDeclsImpure_254_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
return v___x_260_;
}
}
}
else
{
lean_object* v_fvarId_263_; lean_object* v_paramsPure_264_; lean_object* v_paramsImpure_265_; lean_object* v_letDeclsPure_266_; lean_object* v_letDeclsImpure_267_; lean_object* v_funDeclsPure_268_; lean_object* v_funDeclsImpure_269_; lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_277_; 
v_fvarId_263_ = lean_ctor_get(v_funDecl_247_, 0);
lean_inc(v_fvarId_263_);
v_paramsPure_264_ = lean_ctor_get(v_lctx_246_, 0);
v_paramsImpure_265_ = lean_ctor_get(v_lctx_246_, 1);
v_letDeclsPure_266_ = lean_ctor_get(v_lctx_246_, 2);
v_letDeclsImpure_267_ = lean_ctor_get(v_lctx_246_, 3);
v_funDeclsPure_268_ = lean_ctor_get(v_lctx_246_, 4);
v_funDeclsImpure_269_ = lean_ctor_get(v_lctx_246_, 5);
v_isSharedCheck_277_ = !lean_is_exclusive(v_lctx_246_);
if (v_isSharedCheck_277_ == 0)
{
v___x_271_ = v_lctx_246_;
v_isShared_272_ = v_isSharedCheck_277_;
goto v_resetjp_270_;
}
else
{
lean_inc(v_funDeclsImpure_269_);
lean_inc(v_funDeclsPure_268_);
lean_inc(v_letDeclsImpure_267_);
lean_inc(v_letDeclsPure_266_);
lean_inc(v_paramsImpure_265_);
lean_inc(v_paramsPure_264_);
lean_dec(v_lctx_246_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_277_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
lean_object* v___x_273_; lean_object* v___x_275_; 
v___x_273_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0___redArg(v_funDeclsImpure_269_, v_fvarId_263_, v_funDecl_247_);
if (v_isShared_272_ == 0)
{
lean_ctor_set(v___x_271_, 5, v___x_273_);
v___x_275_ = v___x_271_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v_paramsPure_264_);
lean_ctor_set(v_reuseFailAlloc_276_, 1, v_paramsImpure_265_);
lean_ctor_set(v_reuseFailAlloc_276_, 2, v_letDeclsPure_266_);
lean_ctor_set(v_reuseFailAlloc_276_, 3, v_letDeclsImpure_267_);
lean_ctor_set(v_reuseFailAlloc_276_, 4, v_funDeclsPure_268_);
lean_ctor_set(v_reuseFailAlloc_276_, 5, v___x_273_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_addFunDecl___boxed(lean_object* v_pu_278_, lean_object* v_lctx_279_, lean_object* v_funDecl_280_){
_start:
{
uint8_t v_pu_boxed_281_; lean_object* v_res_282_; 
v_pu_boxed_281_ = lean_unbox(v_pu_278_);
v_res_282_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v_pu_boxed_281_, v_lctx_279_, v_funDecl_280_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0___redArg(lean_object* v_a_283_, lean_object* v_x_284_){
_start:
{
if (!lean_is_scalar(v_x_284_))
{
lean_object* v_key_285_; lean_object* v_value_286_; lean_object* v_tail_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_296_; 
v_key_285_ = lean_ctor_get(v_x_284_, 0);
v_value_286_ = lean_ctor_get(v_x_284_, 1);
v_tail_287_ = lean_ctor_get(v_x_284_, 2);
v_isSharedCheck_296_ = !lean_is_exclusive(v_x_284_);
if (v_isSharedCheck_296_ == 0)
{
v___x_289_ = v_x_284_;
v_isShared_290_ = v_isSharedCheck_296_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_tail_287_);
lean_inc(v_value_286_);
lean_inc(v_key_285_);
lean_dec(v_x_284_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_296_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
uint8_t v___x_291_; 
v___x_291_ = l_Lean_instBEqFVarId_beq(v_key_285_, v_a_283_);
if (v___x_291_ == 0)
{
lean_object* v___x_292_; lean_object* v___x_294_; 
v___x_292_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0___redArg(v_a_283_, v_tail_287_);
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 2, v___x_292_);
v___x_294_ = v___x_289_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_295_; 
v_reuseFailAlloc_295_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_295_, 0, v_key_285_);
lean_ctor_set(v_reuseFailAlloc_295_, 1, v_value_286_);
lean_ctor_set(v_reuseFailAlloc_295_, 2, v___x_292_);
v___x_294_ = v_reuseFailAlloc_295_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
return v___x_294_;
}
}
else
{
lean_del_object(v___x_289_);
lean_dec(v_value_286_);
lean_dec(v_key_285_);
return v_tail_287_;
}
}
}
else
{
return v_x_284_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0___redArg___boxed(lean_object* v_a_297_, lean_object* v_x_298_){
_start:
{
lean_object* v_res_299_; 
v_res_299_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0___redArg(v_a_297_, v_x_298_);
lean_dec(v_a_297_);
return v_res_299_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg(lean_object* v_m_300_, lean_object* v_a_301_){
_start:
{
lean_object* v_size_302_; lean_object* v_buckets_303_; lean_object* v___x_304_; uint64_t v___x_305_; uint64_t v___x_306_; uint64_t v___x_307_; uint64_t v_fold_308_; uint64_t v___x_309_; uint64_t v___x_310_; uint64_t v___x_311_; size_t v___x_312_; size_t v___x_313_; size_t v___x_314_; size_t v___x_315_; size_t v___x_316_; lean_object* v_bkt_317_; uint8_t v___x_318_; 
v_size_302_ = lean_ctor_get(v_m_300_, 0);
v_buckets_303_ = lean_ctor_get(v_m_300_, 1);
v___x_304_ = lean_array_get_size(v_buckets_303_);
v___x_305_ = l_Lean_instHashableFVarId_hash(v_a_301_);
v___x_306_ = 32ULL;
v___x_307_ = lean_uint64_shift_right(v___x_305_, v___x_306_);
v_fold_308_ = lean_uint64_xor(v___x_305_, v___x_307_);
v___x_309_ = 16ULL;
v___x_310_ = lean_uint64_shift_right(v_fold_308_, v___x_309_);
v___x_311_ = lean_uint64_xor(v_fold_308_, v___x_310_);
v___x_312_ = lean_uint64_to_usize(v___x_311_);
v___x_313_ = lean_usize_of_nat(v___x_304_);
v___x_314_ = ((size_t)1ULL);
v___x_315_ = lean_usize_sub(v___x_313_, v___x_314_);
v___x_316_ = lean_usize_land(v___x_312_, v___x_315_);
v_bkt_317_ = lean_array_uget_borrowed(v_buckets_303_, v___x_316_);
v___x_318_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_LCtx_addParam_spec__0_spec__0___redArg(v_a_301_, v_bkt_317_);
if (v___x_318_ == 0)
{
return v_m_300_;
}
else
{
lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_331_; 
lean_inc(v_bkt_317_);
lean_inc_ref(v_buckets_303_);
lean_inc(v_size_302_);
v_isSharedCheck_331_ = !lean_is_exclusive(v_m_300_);
if (v_isSharedCheck_331_ == 0)
{
lean_object* v_unused_332_; lean_object* v_unused_333_; 
v_unused_332_ = lean_ctor_get(v_m_300_, 1);
lean_dec(v_unused_332_);
v_unused_333_ = lean_ctor_get(v_m_300_, 0);
lean_dec(v_unused_333_);
v___x_320_ = v_m_300_;
v_isShared_321_ = v_isSharedCheck_331_;
goto v_resetjp_319_;
}
else
{
lean_dec(v_m_300_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_331_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___x_322_; lean_object* v_buckets_x27_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_329_; 
v___x_322_ = lean_box(0);
v_buckets_x27_323_ = lean_array_uset(v_buckets_303_, v___x_316_, v___x_322_);
v___x_324_ = lean_unsigned_to_nat(1u);
v___x_325_ = lean_nat_sub(v_size_302_, v___x_324_);
lean_dec(v_size_302_);
v___x_326_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0___redArg(v_a_301_, v_bkt_317_);
v___x_327_ = lean_array_uset(v_buckets_x27_323_, v___x_316_, v___x_326_);
if (v_isShared_321_ == 0)
{
lean_ctor_set(v___x_320_, 1, v___x_327_);
lean_ctor_set(v___x_320_, 0, v___x_325_);
v___x_329_ = v___x_320_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v___x_325_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v___x_327_);
v___x_329_ = v_reuseFailAlloc_330_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
return v___x_329_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg___boxed(lean_object* v_m_334_, lean_object* v_a_335_){
_start:
{
lean_object* v_res_336_; 
v_res_336_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg(v_m_334_, v_a_335_);
lean_dec(v_a_335_);
return v_res_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParam(uint8_t v_pu_337_, lean_object* v_lctx_338_, lean_object* v_param_339_){
_start:
{
if (v_pu_337_ == 0)
{
lean_object* v_paramsPure_340_; lean_object* v_paramsImpure_341_; lean_object* v_letDeclsPure_342_; lean_object* v_letDeclsImpure_343_; lean_object* v_funDeclsPure_344_; lean_object* v_funDeclsImpure_345_; lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_354_; 
v_paramsPure_340_ = lean_ctor_get(v_lctx_338_, 0);
v_paramsImpure_341_ = lean_ctor_get(v_lctx_338_, 1);
v_letDeclsPure_342_ = lean_ctor_get(v_lctx_338_, 2);
v_letDeclsImpure_343_ = lean_ctor_get(v_lctx_338_, 3);
v_funDeclsPure_344_ = lean_ctor_get(v_lctx_338_, 4);
v_funDeclsImpure_345_ = lean_ctor_get(v_lctx_338_, 5);
v_isSharedCheck_354_ = !lean_is_exclusive(v_lctx_338_);
if (v_isSharedCheck_354_ == 0)
{
v___x_347_ = v_lctx_338_;
v_isShared_348_ = v_isSharedCheck_354_;
goto v_resetjp_346_;
}
else
{
lean_inc(v_funDeclsImpure_345_);
lean_inc(v_funDeclsPure_344_);
lean_inc(v_letDeclsImpure_343_);
lean_inc(v_letDeclsPure_342_);
lean_inc(v_paramsImpure_341_);
lean_inc(v_paramsPure_340_);
lean_dec(v_lctx_338_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_354_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
lean_object* v_fvarId_349_; lean_object* v___x_350_; lean_object* v___x_352_; 
v_fvarId_349_ = lean_ctor_get(v_param_339_, 0);
v___x_350_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg(v_paramsPure_340_, v_fvarId_349_);
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 0, v___x_350_);
v___x_352_ = v___x_347_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v___x_350_);
lean_ctor_set(v_reuseFailAlloc_353_, 1, v_paramsImpure_341_);
lean_ctor_set(v_reuseFailAlloc_353_, 2, v_letDeclsPure_342_);
lean_ctor_set(v_reuseFailAlloc_353_, 3, v_letDeclsImpure_343_);
lean_ctor_set(v_reuseFailAlloc_353_, 4, v_funDeclsPure_344_);
lean_ctor_set(v_reuseFailAlloc_353_, 5, v_funDeclsImpure_345_);
v___x_352_ = v_reuseFailAlloc_353_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
return v___x_352_;
}
}
}
else
{
lean_object* v_paramsPure_355_; lean_object* v_paramsImpure_356_; lean_object* v_letDeclsPure_357_; lean_object* v_letDeclsImpure_358_; lean_object* v_funDeclsPure_359_; lean_object* v_funDeclsImpure_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_369_; 
v_paramsPure_355_ = lean_ctor_get(v_lctx_338_, 0);
v_paramsImpure_356_ = lean_ctor_get(v_lctx_338_, 1);
v_letDeclsPure_357_ = lean_ctor_get(v_lctx_338_, 2);
v_letDeclsImpure_358_ = lean_ctor_get(v_lctx_338_, 3);
v_funDeclsPure_359_ = lean_ctor_get(v_lctx_338_, 4);
v_funDeclsImpure_360_ = lean_ctor_get(v_lctx_338_, 5);
v_isSharedCheck_369_ = !lean_is_exclusive(v_lctx_338_);
if (v_isSharedCheck_369_ == 0)
{
v___x_362_ = v_lctx_338_;
v_isShared_363_ = v_isSharedCheck_369_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_funDeclsImpure_360_);
lean_inc(v_funDeclsPure_359_);
lean_inc(v_letDeclsImpure_358_);
lean_inc(v_letDeclsPure_357_);
lean_inc(v_paramsImpure_356_);
lean_inc(v_paramsPure_355_);
lean_dec(v_lctx_338_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_369_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
lean_object* v_fvarId_364_; lean_object* v___x_365_; lean_object* v___x_367_; 
v_fvarId_364_ = lean_ctor_get(v_param_339_, 0);
v___x_365_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg(v_paramsImpure_356_, v_fvarId_364_);
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 1, v___x_365_);
v___x_367_ = v___x_362_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v_paramsPure_355_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v___x_365_);
lean_ctor_set(v_reuseFailAlloc_368_, 2, v_letDeclsPure_357_);
lean_ctor_set(v_reuseFailAlloc_368_, 3, v_letDeclsImpure_358_);
lean_ctor_set(v_reuseFailAlloc_368_, 4, v_funDeclsPure_359_);
lean_ctor_set(v_reuseFailAlloc_368_, 5, v_funDeclsImpure_360_);
v___x_367_ = v_reuseFailAlloc_368_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
return v___x_367_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParam___boxed(lean_object* v_pu_370_, lean_object* v_lctx_371_, lean_object* v_param_372_){
_start:
{
uint8_t v_pu_boxed_373_; lean_object* v_res_374_; 
v_pu_boxed_373_ = lean_unbox(v_pu_370_);
v_res_374_ = l_Lean_Compiler_LCNF_LCtx_eraseParam(v_pu_boxed_373_, v_lctx_371_, v_param_372_);
lean_dec_ref(v_param_372_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0(lean_object* v_00_u03b2_375_, lean_object* v_m_376_, lean_object* v_a_377_){
_start:
{
lean_object* v___x_378_; 
v___x_378_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg(v_m_376_, v_a_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___boxed(lean_object* v_00_u03b2_379_, lean_object* v_m_380_, lean_object* v_a_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0(v_00_u03b2_379_, v_m_380_, v_a_381_);
lean_dec(v_a_381_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0(lean_object* v_00_u03b2_383_, lean_object* v_a_384_, lean_object* v_x_385_){
_start:
{
lean_object* v___x_386_; 
v___x_386_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0___redArg(v_a_384_, v_x_385_);
return v___x_386_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0___boxed(lean_object* v_00_u03b2_387_, lean_object* v_a_388_, lean_object* v_x_389_){
_start:
{
lean_object* v_res_390_; 
v_res_390_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0_spec__0(v_00_u03b2_387_, v_a_388_, v_x_389_);
lean_dec(v_a_388_);
return v_res_390_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseParams_spec__0(lean_object* v_as_391_, size_t v_i_392_, size_t v_stop_393_, lean_object* v_b_394_){
_start:
{
uint8_t v___x_395_; 
v___x_395_ = lean_usize_dec_eq(v_i_392_, v_stop_393_);
if (v___x_395_ == 0)
{
lean_object* v___x_396_; lean_object* v_fvarId_397_; lean_object* v___x_398_; size_t v___x_399_; size_t v___x_400_; 
v___x_396_ = lean_array_uget_borrowed(v_as_391_, v_i_392_);
v_fvarId_397_ = lean_ctor_get(v___x_396_, 0);
v___x_398_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg(v_b_394_, v_fvarId_397_);
v___x_399_ = ((size_t)1ULL);
v___x_400_ = lean_usize_add(v_i_392_, v___x_399_);
v_i_392_ = v___x_400_;
v_b_394_ = v___x_398_;
goto _start;
}
else
{
return v_b_394_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseParams_spec__0___boxed(lean_object* v_as_402_, lean_object* v_i_403_, lean_object* v_stop_404_, lean_object* v_b_405_){
_start:
{
size_t v_i_boxed_406_; size_t v_stop_boxed_407_; lean_object* v_res_408_; 
v_i_boxed_406_ = lean_unbox_usize(v_i_403_);
lean_dec(v_i_403_);
v_stop_boxed_407_ = lean_unbox_usize(v_stop_404_);
lean_dec(v_stop_404_);
v_res_408_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseParams_spec__0(v_as_402_, v_i_boxed_406_, v_stop_boxed_407_, v_b_405_);
lean_dec_ref(v_as_402_);
return v_res_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParams(uint8_t v_pu_409_, lean_object* v_lctx_410_, lean_object* v_ps_411_){
_start:
{
if (v_pu_409_ == 0)
{
lean_object* v_paramsPure_412_; lean_object* v_paramsImpure_413_; lean_object* v_letDeclsPure_414_; lean_object* v_letDeclsImpure_415_; lean_object* v_funDeclsPure_416_; lean_object* v_funDeclsImpure_417_; lean_object* v___x_418_; lean_object* v___x_419_; uint8_t v___x_420_; 
v_paramsPure_412_ = lean_ctor_get(v_lctx_410_, 0);
v_paramsImpure_413_ = lean_ctor_get(v_lctx_410_, 1);
v_letDeclsPure_414_ = lean_ctor_get(v_lctx_410_, 2);
v_letDeclsImpure_415_ = lean_ctor_get(v_lctx_410_, 3);
v_funDeclsPure_416_ = lean_ctor_get(v_lctx_410_, 4);
v_funDeclsImpure_417_ = lean_ctor_get(v_lctx_410_, 5);
v___x_418_ = lean_unsigned_to_nat(0u);
v___x_419_ = lean_array_get_size(v_ps_411_);
v___x_420_ = lean_nat_dec_lt(v___x_418_, v___x_419_);
if (v___x_420_ == 0)
{
return v_lctx_410_;
}
else
{
lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_430_; 
lean_inc_ref(v_funDeclsImpure_417_);
lean_inc_ref(v_funDeclsPure_416_);
lean_inc_ref(v_letDeclsImpure_415_);
lean_inc_ref(v_letDeclsPure_414_);
lean_inc_ref(v_paramsImpure_413_);
lean_inc_ref(v_paramsPure_412_);
v_isSharedCheck_430_ = !lean_is_exclusive(v_lctx_410_);
if (v_isSharedCheck_430_ == 0)
{
lean_object* v_unused_431_; lean_object* v_unused_432_; lean_object* v_unused_433_; lean_object* v_unused_434_; lean_object* v_unused_435_; lean_object* v_unused_436_; 
v_unused_431_ = lean_ctor_get(v_lctx_410_, 5);
lean_dec(v_unused_431_);
v_unused_432_ = lean_ctor_get(v_lctx_410_, 4);
lean_dec(v_unused_432_);
v_unused_433_ = lean_ctor_get(v_lctx_410_, 3);
lean_dec(v_unused_433_);
v_unused_434_ = lean_ctor_get(v_lctx_410_, 2);
lean_dec(v_unused_434_);
v_unused_435_ = lean_ctor_get(v_lctx_410_, 1);
lean_dec(v_unused_435_);
v_unused_436_ = lean_ctor_get(v_lctx_410_, 0);
lean_dec(v_unused_436_);
v___x_422_ = v_lctx_410_;
v_isShared_423_ = v_isSharedCheck_430_;
goto v_resetjp_421_;
}
else
{
lean_dec(v_lctx_410_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_430_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
size_t v___x_424_; size_t v___x_425_; lean_object* v___x_426_; lean_object* v___x_428_; 
v___x_424_ = ((size_t)0ULL);
v___x_425_ = lean_usize_of_nat(v___x_419_);
v___x_426_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseParams_spec__0(v_ps_411_, v___x_424_, v___x_425_, v_paramsPure_412_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 0, v___x_426_);
v___x_428_ = v___x_422_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_426_);
lean_ctor_set(v_reuseFailAlloc_429_, 1, v_paramsImpure_413_);
lean_ctor_set(v_reuseFailAlloc_429_, 2, v_letDeclsPure_414_);
lean_ctor_set(v_reuseFailAlloc_429_, 3, v_letDeclsImpure_415_);
lean_ctor_set(v_reuseFailAlloc_429_, 4, v_funDeclsPure_416_);
lean_ctor_set(v_reuseFailAlloc_429_, 5, v_funDeclsImpure_417_);
v___x_428_ = v_reuseFailAlloc_429_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
return v___x_428_;
}
}
}
}
else
{
lean_object* v_paramsPure_437_; lean_object* v_paramsImpure_438_; lean_object* v_letDeclsPure_439_; lean_object* v_letDeclsImpure_440_; lean_object* v_funDeclsPure_441_; lean_object* v_funDeclsImpure_442_; lean_object* v___x_443_; lean_object* v___x_444_; uint8_t v___x_445_; 
v_paramsPure_437_ = lean_ctor_get(v_lctx_410_, 0);
v_paramsImpure_438_ = lean_ctor_get(v_lctx_410_, 1);
v_letDeclsPure_439_ = lean_ctor_get(v_lctx_410_, 2);
v_letDeclsImpure_440_ = lean_ctor_get(v_lctx_410_, 3);
v_funDeclsPure_441_ = lean_ctor_get(v_lctx_410_, 4);
v_funDeclsImpure_442_ = lean_ctor_get(v_lctx_410_, 5);
v___x_443_ = lean_unsigned_to_nat(0u);
v___x_444_ = lean_array_get_size(v_ps_411_);
v___x_445_ = lean_nat_dec_lt(v___x_443_, v___x_444_);
if (v___x_445_ == 0)
{
return v_lctx_410_;
}
else
{
lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_455_; 
lean_inc_ref(v_funDeclsImpure_442_);
lean_inc_ref(v_funDeclsPure_441_);
lean_inc_ref(v_letDeclsImpure_440_);
lean_inc_ref(v_letDeclsPure_439_);
lean_inc_ref(v_paramsImpure_438_);
lean_inc_ref(v_paramsPure_437_);
v_isSharedCheck_455_ = !lean_is_exclusive(v_lctx_410_);
if (v_isSharedCheck_455_ == 0)
{
lean_object* v_unused_456_; lean_object* v_unused_457_; lean_object* v_unused_458_; lean_object* v_unused_459_; lean_object* v_unused_460_; lean_object* v_unused_461_; 
v_unused_456_ = lean_ctor_get(v_lctx_410_, 5);
lean_dec(v_unused_456_);
v_unused_457_ = lean_ctor_get(v_lctx_410_, 4);
lean_dec(v_unused_457_);
v_unused_458_ = lean_ctor_get(v_lctx_410_, 3);
lean_dec(v_unused_458_);
v_unused_459_ = lean_ctor_get(v_lctx_410_, 2);
lean_dec(v_unused_459_);
v_unused_460_ = lean_ctor_get(v_lctx_410_, 1);
lean_dec(v_unused_460_);
v_unused_461_ = lean_ctor_get(v_lctx_410_, 0);
lean_dec(v_unused_461_);
v___x_447_ = v_lctx_410_;
v_isShared_448_ = v_isSharedCheck_455_;
goto v_resetjp_446_;
}
else
{
lean_dec(v_lctx_410_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_455_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
size_t v___x_449_; size_t v___x_450_; lean_object* v___x_451_; lean_object* v___x_453_; 
v___x_449_ = ((size_t)0ULL);
v___x_450_ = lean_usize_of_nat(v___x_444_);
v___x_451_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseParams_spec__0(v_ps_411_, v___x_449_, v___x_450_, v_paramsImpure_438_);
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 1, v___x_451_);
v___x_453_ = v___x_447_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_paramsPure_437_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v___x_451_);
lean_ctor_set(v_reuseFailAlloc_454_, 2, v_letDeclsPure_439_);
lean_ctor_set(v_reuseFailAlloc_454_, 3, v_letDeclsImpure_440_);
lean_ctor_set(v_reuseFailAlloc_454_, 4, v_funDeclsPure_441_);
lean_ctor_set(v_reuseFailAlloc_454_, 5, v_funDeclsImpure_442_);
v___x_453_ = v_reuseFailAlloc_454_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
return v___x_453_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParams___boxed(lean_object* v_pu_462_, lean_object* v_lctx_463_, lean_object* v_ps_464_){
_start:
{
uint8_t v_pu_boxed_465_; lean_object* v_res_466_; 
v_pu_boxed_465_ = lean_unbox(v_pu_462_);
v_res_466_ = l_Lean_Compiler_LCNF_LCtx_eraseParams(v_pu_boxed_465_, v_lctx_463_, v_ps_464_);
lean_dec_ref(v_ps_464_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseLetDecl(uint8_t v_pu_467_, lean_object* v_lctx_468_, lean_object* v_decl_469_){
_start:
{
if (v_pu_467_ == 0)
{
lean_object* v_paramsPure_470_; lean_object* v_paramsImpure_471_; lean_object* v_letDeclsPure_472_; lean_object* v_letDeclsImpure_473_; lean_object* v_funDeclsPure_474_; lean_object* v_funDeclsImpure_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_484_; 
v_paramsPure_470_ = lean_ctor_get(v_lctx_468_, 0);
v_paramsImpure_471_ = lean_ctor_get(v_lctx_468_, 1);
v_letDeclsPure_472_ = lean_ctor_get(v_lctx_468_, 2);
v_letDeclsImpure_473_ = lean_ctor_get(v_lctx_468_, 3);
v_funDeclsPure_474_ = lean_ctor_get(v_lctx_468_, 4);
v_funDeclsImpure_475_ = lean_ctor_get(v_lctx_468_, 5);
v_isSharedCheck_484_ = !lean_is_exclusive(v_lctx_468_);
if (v_isSharedCheck_484_ == 0)
{
v___x_477_ = v_lctx_468_;
v_isShared_478_ = v_isSharedCheck_484_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_funDeclsImpure_475_);
lean_inc(v_funDeclsPure_474_);
lean_inc(v_letDeclsImpure_473_);
lean_inc(v_letDeclsPure_472_);
lean_inc(v_paramsImpure_471_);
lean_inc(v_paramsPure_470_);
lean_dec(v_lctx_468_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_484_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v_fvarId_479_; lean_object* v___x_480_; lean_object* v___x_482_; 
v_fvarId_479_ = lean_ctor_get(v_decl_469_, 0);
v___x_480_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg(v_letDeclsPure_472_, v_fvarId_479_);
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 2, v___x_480_);
v___x_482_ = v___x_477_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v_paramsPure_470_);
lean_ctor_set(v_reuseFailAlloc_483_, 1, v_paramsImpure_471_);
lean_ctor_set(v_reuseFailAlloc_483_, 2, v___x_480_);
lean_ctor_set(v_reuseFailAlloc_483_, 3, v_letDeclsImpure_473_);
lean_ctor_set(v_reuseFailAlloc_483_, 4, v_funDeclsPure_474_);
lean_ctor_set(v_reuseFailAlloc_483_, 5, v_funDeclsImpure_475_);
v___x_482_ = v_reuseFailAlloc_483_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
return v___x_482_;
}
}
}
else
{
lean_object* v_paramsPure_485_; lean_object* v_paramsImpure_486_; lean_object* v_letDeclsPure_487_; lean_object* v_letDeclsImpure_488_; lean_object* v_funDeclsPure_489_; lean_object* v_funDeclsImpure_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_499_; 
v_paramsPure_485_ = lean_ctor_get(v_lctx_468_, 0);
v_paramsImpure_486_ = lean_ctor_get(v_lctx_468_, 1);
v_letDeclsPure_487_ = lean_ctor_get(v_lctx_468_, 2);
v_letDeclsImpure_488_ = lean_ctor_get(v_lctx_468_, 3);
v_funDeclsPure_489_ = lean_ctor_get(v_lctx_468_, 4);
v_funDeclsImpure_490_ = lean_ctor_get(v_lctx_468_, 5);
v_isSharedCheck_499_ = !lean_is_exclusive(v_lctx_468_);
if (v_isSharedCheck_499_ == 0)
{
v___x_492_ = v_lctx_468_;
v_isShared_493_ = v_isSharedCheck_499_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_funDeclsImpure_490_);
lean_inc(v_funDeclsPure_489_);
lean_inc(v_letDeclsImpure_488_);
lean_inc(v_letDeclsPure_487_);
lean_inc(v_paramsImpure_486_);
lean_inc(v_paramsPure_485_);
lean_dec(v_lctx_468_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_499_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v_fvarId_494_; lean_object* v___x_495_; lean_object* v___x_497_; 
v_fvarId_494_ = lean_ctor_get(v_decl_469_, 0);
v___x_495_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg(v_letDeclsImpure_488_, v_fvarId_494_);
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 3, v___x_495_);
v___x_497_ = v___x_492_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v_paramsPure_485_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v_paramsImpure_486_);
lean_ctor_set(v_reuseFailAlloc_498_, 2, v_letDeclsPure_487_);
lean_ctor_set(v_reuseFailAlloc_498_, 3, v___x_495_);
lean_ctor_set(v_reuseFailAlloc_498_, 4, v_funDeclsPure_489_);
lean_ctor_set(v_reuseFailAlloc_498_, 5, v_funDeclsImpure_490_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
return v___x_497_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseLetDecl___boxed(lean_object* v_pu_500_, lean_object* v_lctx_501_, lean_object* v_decl_502_){
_start:
{
uint8_t v_pu_boxed_503_; lean_object* v_res_504_; 
v_pu_boxed_503_ = lean_unbox(v_pu_500_);
v_res_504_ = l_Lean_Compiler_LCNF_LCtx_eraseLetDecl(v_pu_boxed_503_, v_lctx_501_, v_decl_502_);
lean_dec_ref(v_decl_502_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseFunDecl(uint8_t v_pu_505_, lean_object* v_lctx_506_, lean_object* v_decl_507_, uint8_t v_recursive_508_){
_start:
{
lean_object* v___y_510_; 
if (v_pu_505_ == 0)
{
lean_object* v_fvarId_515_; lean_object* v_paramsPure_516_; lean_object* v_paramsImpure_517_; lean_object* v_letDeclsPure_518_; lean_object* v_letDeclsImpure_519_; lean_object* v_funDeclsPure_520_; lean_object* v_funDeclsImpure_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_529_; 
v_fvarId_515_ = lean_ctor_get(v_decl_507_, 0);
v_paramsPure_516_ = lean_ctor_get(v_lctx_506_, 0);
v_paramsImpure_517_ = lean_ctor_get(v_lctx_506_, 1);
v_letDeclsPure_518_ = lean_ctor_get(v_lctx_506_, 2);
v_letDeclsImpure_519_ = lean_ctor_get(v_lctx_506_, 3);
v_funDeclsPure_520_ = lean_ctor_get(v_lctx_506_, 4);
v_funDeclsImpure_521_ = lean_ctor_get(v_lctx_506_, 5);
v_isSharedCheck_529_ = !lean_is_exclusive(v_lctx_506_);
if (v_isSharedCheck_529_ == 0)
{
v___x_523_ = v_lctx_506_;
v_isShared_524_ = v_isSharedCheck_529_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_funDeclsImpure_521_);
lean_inc(v_funDeclsPure_520_);
lean_inc(v_letDeclsImpure_519_);
lean_inc(v_letDeclsPure_518_);
lean_inc(v_paramsImpure_517_);
lean_inc(v_paramsPure_516_);
lean_dec(v_lctx_506_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_529_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v___x_525_; lean_object* v___x_527_; 
v___x_525_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg(v_funDeclsPure_520_, v_fvarId_515_);
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 4, v___x_525_);
v___x_527_ = v___x_523_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v_paramsPure_516_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v_paramsImpure_517_);
lean_ctor_set(v_reuseFailAlloc_528_, 2, v_letDeclsPure_518_);
lean_ctor_set(v_reuseFailAlloc_528_, 3, v_letDeclsImpure_519_);
lean_ctor_set(v_reuseFailAlloc_528_, 4, v___x_525_);
lean_ctor_set(v_reuseFailAlloc_528_, 5, v_funDeclsImpure_521_);
v___x_527_ = v_reuseFailAlloc_528_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
v___y_510_ = v___x_527_;
goto v___jp_509_;
}
}
}
else
{
lean_object* v_fvarId_530_; lean_object* v_paramsPure_531_; lean_object* v_paramsImpure_532_; lean_object* v_letDeclsPure_533_; lean_object* v_letDeclsImpure_534_; lean_object* v_funDeclsPure_535_; lean_object* v_funDeclsImpure_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_544_; 
v_fvarId_530_ = lean_ctor_get(v_decl_507_, 0);
v_paramsPure_531_ = lean_ctor_get(v_lctx_506_, 0);
v_paramsImpure_532_ = lean_ctor_get(v_lctx_506_, 1);
v_letDeclsPure_533_ = lean_ctor_get(v_lctx_506_, 2);
v_letDeclsImpure_534_ = lean_ctor_get(v_lctx_506_, 3);
v_funDeclsPure_535_ = lean_ctor_get(v_lctx_506_, 4);
v_funDeclsImpure_536_ = lean_ctor_get(v_lctx_506_, 5);
v_isSharedCheck_544_ = !lean_is_exclusive(v_lctx_506_);
if (v_isSharedCheck_544_ == 0)
{
v___x_538_ = v_lctx_506_;
v_isShared_539_ = v_isSharedCheck_544_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_funDeclsImpure_536_);
lean_inc(v_funDeclsPure_535_);
lean_inc(v_letDeclsImpure_534_);
lean_inc(v_letDeclsPure_533_);
lean_inc(v_paramsImpure_532_);
lean_inc(v_paramsPure_531_);
lean_dec(v_lctx_506_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_544_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_540_; lean_object* v___x_542_; 
v___x_540_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_Compiler_LCNF_LCtx_eraseParam_spec__0___redArg(v_funDeclsImpure_536_, v_fvarId_530_);
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 5, v___x_540_);
v___x_542_ = v___x_538_;
goto v_reusejp_541_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v_paramsPure_531_);
lean_ctor_set(v_reuseFailAlloc_543_, 1, v_paramsImpure_532_);
lean_ctor_set(v_reuseFailAlloc_543_, 2, v_letDeclsPure_533_);
lean_ctor_set(v_reuseFailAlloc_543_, 3, v_letDeclsImpure_534_);
lean_ctor_set(v_reuseFailAlloc_543_, 4, v_funDeclsPure_535_);
lean_ctor_set(v_reuseFailAlloc_543_, 5, v___x_540_);
v___x_542_ = v_reuseFailAlloc_543_;
goto v_reusejp_541_;
}
v_reusejp_541_:
{
v___y_510_ = v___x_542_;
goto v___jp_509_;
}
}
}
v___jp_509_:
{
if (v_recursive_508_ == 0)
{
return v___y_510_;
}
else
{
lean_object* v_params_511_; lean_object* v_value_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
v_params_511_ = lean_ctor_get(v_decl_507_, 2);
v_value_512_ = lean_ctor_get(v_decl_507_, 4);
v___x_513_ = l_Lean_Compiler_LCNF_LCtx_eraseParams(v_pu_505_, v___y_510_, v_params_511_);
v___x_514_ = l_Lean_Compiler_LCNF_LCtx_eraseCode(v_pu_505_, v_value_512_, v___x_513_);
return v___x_514_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseCode(uint8_t v_pu_545_, lean_object* v_code_546_, lean_object* v_lctx_547_){
_start:
{
switch(lean_ptr_tag(v_code_546_))
{
case 0:
{
lean_object* v_decl_548_; lean_object* v_k_549_; lean_object* v___x_550_; 
v_decl_548_ = lean_ctor_get(v_code_546_, 0);
v_k_549_ = lean_ctor_get(v_code_546_, 1);
v___x_550_ = l_Lean_Compiler_LCNF_LCtx_eraseLetDecl(v_pu_545_, v_lctx_547_, v_decl_548_);
v_code_546_ = v_k_549_;
v_lctx_547_ = v___x_550_;
goto _start;
}
case 1:
{
lean_object* v_decl_552_; lean_object* v_k_553_; uint8_t v___x_554_; lean_object* v___x_555_; 
v_decl_552_ = lean_ctor_get(v_code_546_, 0);
v_k_553_ = lean_ctor_get(v_code_546_, 1);
v___x_554_ = 1;
v___x_555_ = l_Lean_Compiler_LCNF_LCtx_eraseFunDecl(v_pu_545_, v_lctx_547_, v_decl_552_, v___x_554_);
v_code_546_ = v_k_553_;
v_lctx_547_ = v___x_555_;
goto _start;
}
case 2:
{
lean_object* v_decl_557_; lean_object* v_k_558_; uint8_t v___x_559_; lean_object* v___x_560_; 
v_decl_557_ = lean_ctor_get(v_code_546_, 0);
v_k_558_ = lean_ctor_get(v_code_546_, 1);
v___x_559_ = 1;
v___x_560_ = l_Lean_Compiler_LCNF_LCtx_eraseFunDecl(v_pu_545_, v_lctx_547_, v_decl_557_, v___x_559_);
v_code_546_ = v_k_558_;
v_lctx_547_ = v___x_560_;
goto _start;
}
case 4:
{
lean_object* v_cases_562_; lean_object* v_alts_563_; lean_object* v___x_564_; 
v_cases_562_ = lean_ctor_get(v_code_546_, 0);
v_alts_563_ = lean_ctor_get(v_cases_562_, 3);
v___x_564_ = l_Lean_Compiler_LCNF_LCtx_eraseAlts(v_pu_545_, v_alts_563_, v_lctx_547_);
return v___x_564_;
}
case 7:
{
lean_object* v_k_565_; 
v_k_565_ = lean_ctor_get(v_code_546_, 3);
v_code_546_ = v_k_565_;
goto _start;
}
case 8:
{
lean_object* v_k_567_; 
v_k_567_ = lean_ctor_get(v_code_546_, 3);
v_code_546_ = v_k_567_;
goto _start;
}
case 9:
{
lean_object* v_k_569_; 
v_k_569_ = lean_ctor_get(v_code_546_, 5);
v_code_546_ = v_k_569_;
goto _start;
}
case 10:
{
lean_object* v_k_571_; 
v_k_571_ = lean_ctor_get(v_code_546_, 2);
v_code_546_ = v_k_571_;
goto _start;
}
case 11:
{
lean_object* v_k_573_; 
v_k_573_ = lean_ctor_get(v_code_546_, 2);
v_code_546_ = v_k_573_;
goto _start;
}
case 12:
{
lean_object* v_k_575_; 
v_k_575_ = lean_ctor_get(v_code_546_, 3);
v_code_546_ = v_k_575_;
goto _start;
}
case 13:
{
lean_object* v_k_577_; 
v_k_577_ = lean_ctor_get(v_code_546_, 1);
v_code_546_ = v_k_577_;
goto _start;
}
case 14:
{
lean_object* v_results_579_; lean_object* v_k_580_; lean_object* v___x_581_; 
v_results_579_ = lean_ctor_get(v_code_546_, 0);
v_k_580_ = lean_ctor_get(v_code_546_, 3);
v___x_581_ = l_Lean_Compiler_LCNF_LCtx_eraseParams(v_pu_545_, v_lctx_547_, v_results_579_);
v_code_546_ = v_k_580_;
v_lctx_547_ = v___x_581_;
goto _start;
}
default: 
{
return v_lctx_547_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseAlts_spec__2(uint8_t v_pu_583_, lean_object* v_as_584_, size_t v_i_585_, size_t v_stop_586_, lean_object* v_b_587_){
_start:
{
lean_object* v___y_589_; uint8_t v___x_593_; 
v___x_593_ = lean_usize_dec_eq(v_i_585_, v_stop_586_);
if (v___x_593_ == 0)
{
lean_object* v___x_594_; 
v___x_594_ = lean_array_uget_borrowed(v_as_584_, v_i_585_);
switch(lean_obj_tag(v___x_594_))
{
case 0:
{
lean_object* v_params_595_; lean_object* v_code_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v_params_595_ = lean_ctor_get(v___x_594_, 1);
v_code_596_ = lean_ctor_get(v___x_594_, 2);
v___x_597_ = l_Lean_Compiler_LCNF_LCtx_eraseParams(v_pu_583_, v_b_587_, v_params_595_);
v___x_598_ = l_Lean_Compiler_LCNF_LCtx_eraseCode(v_pu_583_, v_code_596_, v___x_597_);
v___y_589_ = v___x_598_;
goto v___jp_588_;
}
case 1:
{
lean_object* v_code_599_; lean_object* v___x_600_; 
v_code_599_ = lean_ctor_get(v___x_594_, 1);
v___x_600_ = l_Lean_Compiler_LCNF_LCtx_eraseCode(v_pu_583_, v_code_599_, v_b_587_);
v___y_589_ = v___x_600_;
goto v___jp_588_;
}
case 2:
{
lean_object* v_code_601_; lean_object* v___x_602_; 
v_code_601_ = lean_ctor_get(v___x_594_, 0);
v___x_602_ = l_Lean_Compiler_LCNF_LCtx_eraseCode(v_pu_583_, v_code_601_, v_b_587_);
v___y_589_ = v___x_602_;
goto v___jp_588_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
return v_b_587_;
}
v___jp_588_:
{
size_t v___x_590_; size_t v___x_591_; 
v___x_590_ = ((size_t)1ULL);
v___x_591_ = lean_usize_add(v_i_585_, v___x_590_);
v_i_585_ = v___x_591_;
v_b_587_ = v___y_589_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseAlts(uint8_t v_pu_603_, lean_object* v_alts_604_, lean_object* v_lctx_605_){
_start:
{
lean_object* v___x_606_; lean_object* v___x_607_; uint8_t v___x_608_; 
v___x_606_ = lean_unsigned_to_nat(0u);
v___x_607_ = lean_array_get_size(v_alts_604_);
v___x_608_ = lean_nat_dec_lt(v___x_606_, v___x_607_);
if (v___x_608_ == 0)
{
return v_lctx_605_;
}
else
{
size_t v___x_609_; size_t v___x_610_; lean_object* v___x_611_; 
v___x_609_ = ((size_t)0ULL);
v___x_610_ = lean_usize_of_nat(v___x_607_);
v___x_611_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseAlts_spec__2(v_pu_603_, v_alts_604_, v___x_609_, v___x_610_, v_lctx_605_);
return v___x_611_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseAlts___boxed(lean_object* v_pu_612_, lean_object* v_alts_613_, lean_object* v_lctx_614_){
_start:
{
uint8_t v_pu_boxed_615_; lean_object* v_res_616_; 
v_pu_boxed_615_ = lean_unbox(v_pu_612_);
v_res_616_ = l_Lean_Compiler_LCNF_LCtx_eraseAlts(v_pu_boxed_615_, v_alts_613_, v_lctx_614_);
lean_dec_ref(v_alts_613_);
return v_res_616_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseAlts_spec__2___boxed(lean_object* v_pu_617_, lean_object* v_as_618_, lean_object* v_i_619_, lean_object* v_stop_620_, lean_object* v_b_621_){
_start:
{
uint8_t v_pu_boxed_622_; size_t v_i_boxed_623_; size_t v_stop_boxed_624_; lean_object* v_res_625_; 
v_pu_boxed_622_ = lean_unbox(v_pu_617_);
v_i_boxed_623_ = lean_unbox_usize(v_i_619_);
lean_dec(v_i_619_);
v_stop_boxed_624_ = lean_unbox_usize(v_stop_620_);
lean_dec(v_stop_620_);
v_res_625_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LCtx_eraseAlts_spec__2(v_pu_boxed_622_, v_as_618_, v_i_boxed_623_, v_stop_boxed_624_, v_b_621_);
lean_dec_ref(v_as_618_);
return v_res_625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseFunDecl___boxed(lean_object* v_pu_626_, lean_object* v_lctx_627_, lean_object* v_decl_628_, lean_object* v_recursive_629_){
_start:
{
uint8_t v_pu_boxed_630_; uint8_t v_recursive_boxed_631_; lean_object* v_res_632_; 
v_pu_boxed_630_ = lean_unbox(v_pu_626_);
v_recursive_boxed_631_ = lean_unbox(v_recursive_629_);
v_res_632_ = l_Lean_Compiler_LCNF_LCtx_eraseFunDecl(v_pu_boxed_630_, v_lctx_627_, v_decl_628_, v_recursive_boxed_631_);
lean_dec_ref(v_decl_628_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_eraseCode___boxed(lean_object* v_pu_633_, lean_object* v_code_634_, lean_object* v_lctx_635_){
_start:
{
uint8_t v_pu_boxed_636_; lean_object* v_res_637_; 
v_pu_boxed_636_ = lean_unbox(v_pu_633_);
v_res_637_ = l_Lean_Compiler_LCNF_LCtx_eraseCode(v_pu_boxed_636_, v_code_634_, v_lctx_635_);
lean_dec_ref(v_code_634_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_params(lean_object* v_lctx_638_, uint8_t v_pu_639_){
_start:
{
if (v_pu_639_ == 0)
{
lean_object* v_paramsPure_640_; 
v_paramsPure_640_ = lean_ctor_get(v_lctx_638_, 0);
lean_inc_ref(v_paramsPure_640_);
return v_paramsPure_640_;
}
else
{
lean_object* v_paramsImpure_641_; 
v_paramsImpure_641_ = lean_ctor_get(v_lctx_638_, 1);
lean_inc_ref(v_paramsImpure_641_);
return v_paramsImpure_641_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_params___boxed(lean_object* v_lctx_642_, lean_object* v_pu_643_){
_start:
{
uint8_t v_pu_boxed_644_; lean_object* v_res_645_; 
v_pu_boxed_644_ = lean_unbox(v_pu_643_);
v_res_645_ = l_Lean_Compiler_LCNF_LCtx_params(v_lctx_642_, v_pu_boxed_644_);
lean_dec_ref(v_lctx_642_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_letDecls(lean_object* v_lctx_646_, uint8_t v_pu_647_){
_start:
{
if (v_pu_647_ == 0)
{
lean_object* v_letDeclsPure_648_; 
v_letDeclsPure_648_ = lean_ctor_get(v_lctx_646_, 2);
lean_inc_ref(v_letDeclsPure_648_);
return v_letDeclsPure_648_;
}
else
{
lean_object* v_letDeclsImpure_649_; 
v_letDeclsImpure_649_ = lean_ctor_get(v_lctx_646_, 3);
lean_inc_ref(v_letDeclsImpure_649_);
return v_letDeclsImpure_649_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_letDecls___boxed(lean_object* v_lctx_650_, lean_object* v_pu_651_){
_start:
{
uint8_t v_pu_boxed_652_; lean_object* v_res_653_; 
v_pu_boxed_652_ = lean_unbox(v_pu_651_);
v_res_653_ = l_Lean_Compiler_LCNF_LCtx_letDecls(v_lctx_650_, v_pu_boxed_652_);
lean_dec_ref(v_lctx_650_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_funDecls(lean_object* v_lctx_654_, uint8_t v_pu_655_){
_start:
{
if (v_pu_655_ == 0)
{
lean_object* v_funDeclsPure_656_; 
v_funDeclsPure_656_ = lean_ctor_get(v_lctx_654_, 4);
lean_inc_ref(v_funDeclsPure_656_);
return v_funDeclsPure_656_;
}
else
{
lean_object* v_funDeclsImpure_657_; 
v_funDeclsImpure_657_ = lean_ctor_get(v_lctx_654_, 5);
lean_inc_ref(v_funDeclsImpure_657_);
return v_funDeclsImpure_657_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_funDecls___boxed(lean_object* v_lctx_658_, lean_object* v_pu_659_){
_start:
{
uint8_t v_pu_boxed_660_; lean_object* v_res_661_; 
v_pu_boxed_660_ = lean_unbox(v_pu_659_);
v_res_661_ = l_Lean_Compiler_LCNF_LCtx_funDecls(v_lctx_658_, v_pu_boxed_660_);
lean_dec_ref(v_lctx_658_);
return v_res_661_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__1(lean_object* v_a_662_, lean_object* v_a_663_){
_start:
{
if (!lean_is_scalar(v_a_662_))
{
lean_object* v_value_665_; lean_object* v_tail_666_; lean_object* v_fvarId_667_; lean_object* v_binderName_668_; lean_object* v_type_669_; lean_object* v___x_670_; uint8_t v___x_671_; uint8_t v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
v_value_665_ = lean_ctor_get(v_a_662_, 1);
v_tail_666_ = lean_ctor_get(v_a_662_, 2);
v_fvarId_667_ = lean_ctor_get(v_value_665_, 0);
v_binderName_668_ = lean_ctor_get(v_value_665_, 1);
v_type_669_ = lean_ctor_get(v_value_665_, 3);
v___x_670_ = lean_unsigned_to_nat(0u);
v___x_671_ = 0;
v___x_672_ = 0;
lean_inc_ref(v_type_669_);
lean_inc(v_binderName_668_);
lean_inc(v_fvarId_667_);
v___x_673_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_673_, 0, v___x_670_);
lean_ctor_set(v___x_673_, 1, v_fvarId_667_);
lean_ctor_set(v___x_673_, 2, v_binderName_668_);
lean_ctor_set(v___x_673_, 3, v_type_669_);
lean_ctor_set_uint8(v___x_673_, sizeof(void*)*4, v___x_671_);
lean_ctor_set_uint8(v___x_673_, sizeof(void*)*4 + 1, v___x_672_);
v___x_674_ = l_Lean_LocalContext_addDecl(v_a_663_, v___x_673_);
v_a_662_ = v_tail_666_;
v_a_663_ = v___x_674_;
goto _start;
}
else
{
lean_object* v___x_664_; 
v___x_664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_664_, 0, v_a_663_);
return v___x_664_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__1___boxed(lean_object* v_a_676_, lean_object* v_a_677_){
_start:
{
lean_object* v_res_678_; 
v_res_678_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__1(v_a_676_, v_a_677_);
lean_dec(v_a_676_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__5(lean_object* v_as_679_, size_t v_sz_680_, size_t v_i_681_, lean_object* v_b_682_){
_start:
{
uint8_t v___x_683_; 
v___x_683_ = lean_usize_dec_lt(v_i_681_, v_sz_680_);
if (v___x_683_ == 0)
{
return v_b_682_;
}
else
{
lean_object* v_a_684_; lean_object* v___x_685_; 
v_a_684_ = lean_array_uget_borrowed(v_as_679_, v_i_681_);
v___x_685_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__1(v_a_684_, v_b_682_);
if (lean_ptr_tag(v___x_685_) == 0)
{
lean_object* v_a_686_; 
v_a_686_ = lean_ctor_get(v___x_685_, 0);
lean_inc(v_a_686_);
lean_dec_ref_known(v___x_685_, 1);
return v_a_686_;
}
else
{
lean_object* v_a_687_; size_t v___x_688_; size_t v___x_689_; 
v_a_687_ = lean_ctor_get(v___x_685_, 0);
lean_inc(v_a_687_);
lean_dec_ref_known(v___x_685_, 1);
v___x_688_ = ((size_t)1ULL);
v___x_689_ = lean_usize_add(v_i_681_, v___x_688_);
v_i_681_ = v___x_689_;
v_b_682_ = v_a_687_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__5___boxed(lean_object* v_as_691_, lean_object* v_sz_692_, lean_object* v_i_693_, lean_object* v_b_694_){
_start:
{
size_t v_sz_boxed_695_; size_t v_i_boxed_696_; lean_object* v_res_697_; 
v_sz_boxed_695_ = lean_unbox_usize(v_sz_692_);
lean_dec(v_sz_692_);
v_i_boxed_696_ = lean_unbox_usize(v_i_693_);
lean_dec(v_i_693_);
v_res_697_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__5(v_as_691_, v_sz_boxed_695_, v_i_boxed_696_, v_b_694_);
lean_dec_ref(v_as_691_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__0(uint8_t v_pu_698_, lean_object* v_a_699_, lean_object* v_a_700_){
_start:
{
if (!lean_is_scalar(v_a_699_))
{
lean_object* v_value_702_; lean_object* v_tail_703_; lean_object* v_fvarId_704_; lean_object* v_binderName_705_; lean_object* v_type_706_; lean_object* v_value_707_; lean_object* v___x_708_; lean_object* v___x_709_; uint8_t v___x_710_; uint8_t v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v_value_702_ = lean_ctor_get(v_a_699_, 1);
lean_inc(v_value_702_);
v_tail_703_ = lean_ctor_get(v_a_699_, 2);
lean_inc(v_tail_703_);
lean_dec_ref_known(v_a_699_, 3);
v_fvarId_704_ = lean_ctor_get(v_value_702_, 0);
lean_inc(v_fvarId_704_);
v_binderName_705_ = lean_ctor_get(v_value_702_, 1);
lean_inc(v_binderName_705_);
v_type_706_ = lean_ctor_get(v_value_702_, 2);
lean_inc_ref(v_type_706_);
v_value_707_ = lean_ctor_get(v_value_702_, 3);
lean_inc(v_value_707_);
lean_dec(v_value_702_);
v___x_708_ = lean_unsigned_to_nat(0u);
v___x_709_ = l_Lean_Compiler_LCNF_LetValue_toExpr(v_pu_698_, v_value_707_);
v___x_710_ = 1;
v___x_711_ = 0;
v___x_712_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v___x_712_, 0, v___x_708_);
lean_ctor_set(v___x_712_, 1, v_fvarId_704_);
lean_ctor_set(v___x_712_, 2, v_binderName_705_);
lean_ctor_set(v___x_712_, 3, v_type_706_);
lean_ctor_set(v___x_712_, 4, v___x_709_);
lean_ctor_set_uint8(v___x_712_, sizeof(void*)*5, v___x_710_);
lean_ctor_set_uint8(v___x_712_, sizeof(void*)*5 + 1, v___x_711_);
v___x_713_ = l_Lean_LocalContext_addDecl(v_a_700_, v___x_712_);
v_a_699_ = v_tail_703_;
v_a_700_ = v___x_713_;
goto _start;
}
else
{
lean_object* v___x_701_; 
v___x_701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_701_, 0, v_a_700_);
return v___x_701_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__0___boxed(lean_object* v_pu_715_, lean_object* v_a_716_, lean_object* v_a_717_){
_start:
{
uint8_t v_pu_boxed_718_; lean_object* v_res_719_; 
v_pu_boxed_718_ = lean_unbox(v_pu_715_);
v_res_719_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__0(v_pu_boxed_718_, v_a_716_, v_a_717_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__4(uint8_t v_pu_720_, lean_object* v_as_721_, size_t v_sz_722_, size_t v_i_723_, lean_object* v_b_724_){
_start:
{
uint8_t v___x_725_; 
v___x_725_ = lean_usize_dec_lt(v_i_723_, v_sz_722_);
if (v___x_725_ == 0)
{
return v_b_724_;
}
else
{
lean_object* v_a_726_; lean_object* v___x_727_; 
v_a_726_ = lean_array_uget_borrowed(v_as_721_, v_i_723_);
lean_inc(v_a_726_);
v___x_727_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__0(v_pu_720_, v_a_726_, v_b_724_);
if (lean_ptr_tag(v___x_727_) == 0)
{
lean_object* v_a_728_; 
v_a_728_ = lean_ctor_get(v___x_727_, 0);
lean_inc(v_a_728_);
lean_dec_ref_known(v___x_727_, 1);
return v_a_728_;
}
else
{
lean_object* v_a_729_; size_t v___x_730_; size_t v___x_731_; 
v_a_729_ = lean_ctor_get(v___x_727_, 0);
lean_inc(v_a_729_);
lean_dec_ref_known(v___x_727_, 1);
v___x_730_ = ((size_t)1ULL);
v___x_731_ = lean_usize_add(v_i_723_, v___x_730_);
v_i_723_ = v___x_731_;
v_b_724_ = v_a_729_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__4___boxed(lean_object* v_pu_733_, lean_object* v_as_734_, lean_object* v_sz_735_, lean_object* v_i_736_, lean_object* v_b_737_){
_start:
{
uint8_t v_pu_boxed_738_; size_t v_sz_boxed_739_; size_t v_i_boxed_740_; lean_object* v_res_741_; 
v_pu_boxed_738_ = lean_unbox(v_pu_733_);
v_sz_boxed_739_ = lean_unbox_usize(v_sz_735_);
lean_dec(v_sz_735_);
v_i_boxed_740_ = lean_unbox_usize(v_i_736_);
lean_dec(v_i_736_);
v_res_741_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__4(v_pu_boxed_738_, v_as_734_, v_sz_boxed_739_, v_i_boxed_740_, v_b_737_);
lean_dec_ref(v_as_734_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__2(lean_object* v_a_742_, lean_object* v_a_743_){
_start:
{
if (!lean_is_scalar(v_a_742_))
{
lean_object* v_value_745_; lean_object* v_tail_746_; lean_object* v_fvarId_747_; lean_object* v_binderName_748_; lean_object* v_type_749_; lean_object* v___x_750_; uint8_t v___x_751_; uint8_t v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; 
v_value_745_ = lean_ctor_get(v_a_742_, 1);
v_tail_746_ = lean_ctor_get(v_a_742_, 2);
v_fvarId_747_ = lean_ctor_get(v_value_745_, 0);
v_binderName_748_ = lean_ctor_get(v_value_745_, 1);
v_type_749_ = lean_ctor_get(v_value_745_, 2);
v___x_750_ = lean_unsigned_to_nat(0u);
v___x_751_ = 0;
v___x_752_ = 0;
lean_inc_ref(v_type_749_);
lean_inc(v_binderName_748_);
lean_inc(v_fvarId_747_);
v___x_753_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_753_, 0, v___x_750_);
lean_ctor_set(v___x_753_, 1, v_fvarId_747_);
lean_ctor_set(v___x_753_, 2, v_binderName_748_);
lean_ctor_set(v___x_753_, 3, v_type_749_);
lean_ctor_set_uint8(v___x_753_, sizeof(void*)*4, v___x_751_);
lean_ctor_set_uint8(v___x_753_, sizeof(void*)*4 + 1, v___x_752_);
v___x_754_ = l_Lean_LocalContext_addDecl(v_a_743_, v___x_753_);
v_a_742_ = v_tail_746_;
v_a_743_ = v___x_754_;
goto _start;
}
else
{
lean_object* v___x_744_; 
v___x_744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_744_, 0, v_a_743_);
return v___x_744_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__2___boxed(lean_object* v_a_756_, lean_object* v_a_757_){
_start:
{
lean_object* v_res_758_; 
v_res_758_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__2(v_a_756_, v_a_757_);
lean_dec(v_a_756_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__3(lean_object* v_as_759_, size_t v_sz_760_, size_t v_i_761_, lean_object* v_b_762_){
_start:
{
uint8_t v___x_763_; 
v___x_763_ = lean_usize_dec_lt(v_i_761_, v_sz_760_);
if (v___x_763_ == 0)
{
return v_b_762_;
}
else
{
lean_object* v_a_764_; lean_object* v___x_765_; 
v_a_764_ = lean_array_uget_borrowed(v_as_759_, v_i_761_);
v___x_765_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__2(v_a_764_, v_b_762_);
if (lean_ptr_tag(v___x_765_) == 0)
{
lean_object* v_a_766_; 
v_a_766_ = lean_ctor_get(v___x_765_, 0);
lean_inc(v_a_766_);
lean_dec_ref_known(v___x_765_, 1);
return v_a_766_;
}
else
{
lean_object* v_a_767_; size_t v___x_768_; size_t v___x_769_; 
v_a_767_ = lean_ctor_get(v___x_765_, 0);
lean_inc(v_a_767_);
lean_dec_ref_known(v___x_765_, 1);
v___x_768_ = ((size_t)1ULL);
v___x_769_ = lean_usize_add(v_i_761_, v___x_768_);
v_i_761_ = v___x_769_;
v_b_762_ = v_a_767_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__3___boxed(lean_object* v_as_771_, lean_object* v_sz_772_, lean_object* v_i_773_, lean_object* v_b_774_){
_start:
{
size_t v_sz_boxed_775_; size_t v_i_boxed_776_; lean_object* v_res_777_; 
v_sz_boxed_775_ = lean_unbox_usize(v_sz_772_);
lean_dec(v_sz_772_);
v_i_boxed_776_ = lean_unbox_usize(v_i_773_);
lean_dec(v_i_773_);
v_res_777_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__3(v_as_771_, v_sz_boxed_775_, v_i_boxed_776_, v_b_774_);
lean_dec_ref(v_as_771_);
return v_res_777_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__0(void){
_start:
{
lean_object* v___x_778_; 
v___x_778_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_778_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__1(void){
_start:
{
lean_object* v___x_779_; lean_object* v___x_780_; 
v___x_779_ = lean_obj_once(&l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__0, &l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__0_once, _init_l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__0);
v___x_780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_780_, 0, v___x_779_);
return v___x_780_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__2(void){
_start:
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_781_ = lean_unsigned_to_nat(32u);
v___x_782_ = lean_mk_empty_array_with_capacity(v___x_781_);
v___x_783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_783_, 0, v___x_782_);
return v___x_783_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__3(void){
_start:
{
size_t v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; 
v___x_784_ = ((size_t)5ULL);
v___x_785_ = lean_unsigned_to_nat(0u);
v___x_786_ = lean_unsigned_to_nat(32u);
v___x_787_ = lean_mk_empty_array_with_capacity(v___x_786_);
v___x_788_ = lean_obj_once(&l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__2, &l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__2_once, _init_l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__2);
v___x_789_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_789_, 0, v___x_788_);
lean_ctor_set(v___x_789_, 1, v___x_787_);
lean_ctor_set(v___x_789_, 2, v___x_785_);
lean_ctor_set(v___x_789_, 3, v___x_785_);
lean_ctor_set_usize(v___x_789_, 4, v___x_784_);
return v___x_789_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__4(void){
_start:
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v_result_793_; 
v___x_790_ = lean_box(1);
v___x_791_ = lean_obj_once(&l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__3, &l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__3_once, _init_l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__3);
v___x_792_ = lean_obj_once(&l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__1, &l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__1_once, _init_l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__1);
v_result_793_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_result_793_, 0, v___x_792_);
lean_ctor_set(v_result_793_, 1, v___x_791_);
lean_ctor_set(v_result_793_, 2, v___x_790_);
return v_result_793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object* v_lctx_794_, uint8_t v_pu_795_){
_start:
{
lean_object* v___y_797_; size_t v___y_798_; lean_object* v___y_799_; size_t v___y_804_; lean_object* v___y_805_; lean_object* v___y_806_; lean_object* v_result_812_; lean_object* v___y_814_; 
v_result_812_ = lean_obj_once(&l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__4, &l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__4_once, _init_l_Lean_Compiler_LCNF_LCtx_toLocalContext___closed__4);
if (v_pu_795_ == 0)
{
lean_object* v_paramsPure_821_; 
v_paramsPure_821_ = lean_ctor_get(v_lctx_794_, 0);
v___y_814_ = v_paramsPure_821_;
goto v___jp_813_;
}
else
{
lean_object* v_paramsImpure_822_; 
v_paramsImpure_822_ = lean_ctor_get(v_lctx_794_, 1);
v___y_814_ = v_paramsImpure_822_;
goto v___jp_813_;
}
v___jp_796_:
{
lean_object* v_buckets_800_; size_t v_sz_801_; lean_object* v___x_802_; 
v_buckets_800_ = lean_ctor_get(v___y_799_, 1);
v_sz_801_ = lean_array_size(v_buckets_800_);
v___x_802_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__5(v_buckets_800_, v_sz_801_, v___y_798_, v___y_797_);
return v___x_802_;
}
v___jp_803_:
{
lean_object* v_buckets_807_; size_t v_sz_808_; lean_object* v___x_809_; 
v_buckets_807_ = lean_ctor_get(v___y_806_, 1);
v_sz_808_ = lean_array_size(v_buckets_807_);
v___x_809_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__4(v_pu_795_, v_buckets_807_, v_sz_808_, v___y_804_, v___y_805_);
if (v_pu_795_ == 0)
{
lean_object* v_funDeclsPure_810_; 
v_funDeclsPure_810_ = lean_ctor_get(v_lctx_794_, 4);
v___y_797_ = v___x_809_;
v___y_798_ = v___y_804_;
v___y_799_ = v_funDeclsPure_810_;
goto v___jp_796_;
}
else
{
lean_object* v_funDeclsImpure_811_; 
v_funDeclsImpure_811_ = lean_ctor_get(v_lctx_794_, 5);
v___y_797_ = v___x_809_;
v___y_798_ = v___y_804_;
v___y_799_ = v_funDeclsImpure_811_;
goto v___jp_796_;
}
}
v___jp_813_:
{
lean_object* v_buckets_815_; size_t v_sz_816_; size_t v___x_817_; lean_object* v___x_818_; 
v_buckets_815_ = lean_ctor_get(v___y_814_, 1);
v_sz_816_ = lean_array_size(v_buckets_815_);
v___x_817_ = ((size_t)0ULL);
v___x_818_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LCtx_toLocalContext_spec__3(v_buckets_815_, v_sz_816_, v___x_817_, v_result_812_);
if (v_pu_795_ == 0)
{
lean_object* v_letDeclsPure_819_; 
v_letDeclsPure_819_ = lean_ctor_get(v_lctx_794_, 2);
v___y_804_ = v___x_817_;
v___y_805_ = v___x_818_;
v___y_806_ = v_letDeclsPure_819_;
goto v___jp_803_;
}
else
{
lean_object* v_letDeclsImpure_820_; 
v_letDeclsImpure_820_ = lean_ctor_get(v_lctx_794_, 3);
v___y_804_ = v___x_817_;
v___y_805_ = v___x_818_;
v___y_806_ = v_letDeclsImpure_820_;
goto v___jp_803_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext___boxed(lean_object* v_lctx_823_, lean_object* v_pu_824_){
_start:
{
uint8_t v_pu_boxed_825_; lean_object* v_res_826_; 
v_pu_boxed_825_ = lean_unbox(v_pu_824_);
v_res_826_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_823_, v_pu_boxed_825_);
lean_dec_ref(v_lctx_823_);
return v_res_826_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_LCtx(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_instInhabitedLCtx_default = _init_l_Lean_Compiler_LCNF_instInhabitedLCtx_default();
lean_mark_persistent(l_Lean_Compiler_LCNF_instInhabitedLCtx_default);
l_Lean_Compiler_LCNF_instInhabitedLCtx = _init_l_Lean_Compiler_LCNF_instInhabitedLCtx();
lean_mark_persistent(l_Lean_Compiler_LCNF_instInhabitedLCtx);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_LCtx(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_LCtx(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_LCtx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_LCtx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_LCtx(builtin);
}
#ifdef __cplusplus
}
#endif
