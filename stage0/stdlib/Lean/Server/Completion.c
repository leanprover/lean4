// Lean compiler output
// Module: Lean.Server.Completion
// Imports: public import Lean.Server.Completion.CompletionCollectors public import Std.Data.HashMap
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
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint64_t l_Lean_Lsp_instHashableInsertReplaceEdit_hash(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Lsp_instBEqInsertReplaceEdit_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_findPrioritizedCompletionPartitionsAt(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Server_CancellableM_checkCancelled(lean_object*);
lean_object* l_Lean_Server_Completion_idCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Server_Completion_dotCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_dotIdCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_fieldIdCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_optionCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_errorNameCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_endSectionCompletion(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Server_Completion_tacticCompletion(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__0_value;
static lean_once_cell_t l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__1;
static lean_once_cell_t l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__2;
static lean_once_cell_t l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0_spec__0(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_1_))
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_val_6_; lean_object* v_val_7_; uint8_t v___x_8_; 
v_val_6_ = lean_ctor_get(v_x_1_, 0);
v_val_7_ = lean_ctor_get(v_x_2_, 0);
v___x_8_ = l_Lean_Lsp_instBEqInsertReplaceEdit_beq(v_val_6_, v_val_7_);
return v___x_8_;
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
else
{
if (!lean_is_scalar(v_x_2_))
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0_spec__0___boxed(lean_object* v_x_9_, lean_object* v_x_10_){
_start:
{
uint8_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0_spec__0(v_x_9_, v_x_10_);
lean_dec(v_x_10_);
lean_dec(v_x_9_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0___redArg(lean_object* v_a_13_, lean_object* v_x_14_){
_start:
{
if (!lean_is_scalar(v_x_14_))
{
lean_object* v_key_16_; lean_object* v_tail_17_; lean_object* v_fst_18_; lean_object* v_snd_19_; lean_object* v_fst_20_; lean_object* v_snd_21_; uint8_t v___x_22_; 
v_key_16_ = lean_ctor_get(v_x_14_, 0);
v_tail_17_ = lean_ctor_get(v_x_14_, 2);
v_fst_18_ = lean_ctor_get(v_key_16_, 0);
v_snd_19_ = lean_ctor_get(v_key_16_, 1);
v_fst_20_ = lean_ctor_get(v_a_13_, 0);
v_snd_21_ = lean_ctor_get(v_a_13_, 1);
v___x_22_ = lean_string_dec_eq(v_fst_18_, v_fst_20_);
if (v___x_22_ == 0)
{
v_x_14_ = v_tail_17_;
goto _start;
}
else
{
uint8_t v___x_24_; 
v___x_24_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0_spec__0(v_snd_19_, v_snd_21_);
if (v___x_24_ == 0)
{
v_x_14_ = v_tail_17_;
goto _start;
}
else
{
return v___x_24_;
}
}
}
else
{
uint8_t v___x_15_; 
v___x_15_ = 0;
return v___x_15_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0___redArg___boxed(lean_object* v_a_26_, lean_object* v_x_27_){
_start:
{
uint8_t v_res_28_; lean_object* v_r_29_; 
v_res_28_ = l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0___redArg(v_a_26_, v_x_27_);
lean_dec(v_x_27_);
lean_dec_ref(v_a_26_);
v_r_29_ = lean_box(v_res_28_);
return v_r_29_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2_spec__3___redArg(lean_object* v_x_30_, lean_object* v_x_31_){
_start:
{
if (!lean_is_scalar(v_x_31_))
{
lean_object* v_key_32_; lean_object* v_value_33_; lean_object* v_tail_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_67_; 
v_key_32_ = lean_ctor_get(v_x_31_, 0);
v_value_33_ = lean_ctor_get(v_x_31_, 1);
v_tail_34_ = lean_ctor_get(v_x_31_, 2);
v_isSharedCheck_67_ = !lean_is_exclusive(v_x_31_);
if (v_isSharedCheck_67_ == 0)
{
v___x_36_ = v_x_31_;
v_isShared_37_ = v_isSharedCheck_67_;
goto v_resetjp_35_;
}
else
{
lean_inc(v_tail_34_);
lean_inc(v_value_33_);
lean_inc(v_key_32_);
lean_dec(v_x_31_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_67_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
lean_object* v_fst_38_; lean_object* v_snd_39_; lean_object* v___x_40_; uint64_t v___x_41_; uint64_t v___y_43_; 
v_fst_38_ = lean_ctor_get(v_key_32_, 0);
v_snd_39_ = lean_ctor_get(v_key_32_, 1);
v___x_40_ = lean_array_get_size(v_x_30_);
v___x_41_ = lean_string_hash(v_fst_38_);
if (!lean_is_scalar(v_snd_39_))
{
lean_object* v_val_63_; uint64_t v___x_64_; uint64_t v___x_65_; uint64_t v___x_66_; 
v_val_63_ = lean_ctor_get(v_snd_39_, 0);
v___x_64_ = l_Lean_Lsp_instHashableInsertReplaceEdit_hash(v_val_63_);
v___x_65_ = 13ULL;
v___x_66_ = lean_uint64_mix_hash(v___x_64_, v___x_65_);
v___y_43_ = v___x_66_;
goto v___jp_42_;
}
else
{
uint64_t v___x_62_; 
v___x_62_ = 11ULL;
v___y_43_ = v___x_62_;
goto v___jp_42_;
}
v___jp_42_:
{
uint64_t v___x_44_; uint64_t v___x_45_; uint64_t v___x_46_; uint64_t v_fold_47_; uint64_t v___x_48_; uint64_t v___x_49_; uint64_t v___x_50_; size_t v___x_51_; size_t v___x_52_; size_t v___x_53_; size_t v___x_54_; size_t v___x_55_; lean_object* v___x_56_; lean_object* v___x_58_; 
v___x_44_ = lean_uint64_mix_hash(v___x_41_, v___y_43_);
v___x_45_ = 32ULL;
v___x_46_ = lean_uint64_shift_right(v___x_44_, v___x_45_);
v_fold_47_ = lean_uint64_xor(v___x_44_, v___x_46_);
v___x_48_ = 16ULL;
v___x_49_ = lean_uint64_shift_right(v_fold_47_, v___x_48_);
v___x_50_ = lean_uint64_xor(v_fold_47_, v___x_49_);
v___x_51_ = lean_uint64_to_usize(v___x_50_);
v___x_52_ = lean_usize_of_nat(v___x_40_);
v___x_53_ = ((size_t)1ULL);
v___x_54_ = lean_usize_sub(v___x_52_, v___x_53_);
v___x_55_ = lean_usize_land(v___x_51_, v___x_54_);
v___x_56_ = lean_array_uget_borrowed(v_x_30_, v___x_55_);
lean_inc(v___x_56_);
if (v_isShared_37_ == 0)
{
lean_ctor_set(v___x_36_, 2, v___x_56_);
v___x_58_ = v___x_36_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_61_; 
v_reuseFailAlloc_61_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_61_, 0, v_key_32_);
lean_ctor_set(v_reuseFailAlloc_61_, 1, v_value_33_);
lean_ctor_set(v_reuseFailAlloc_61_, 2, v___x_56_);
v___x_58_ = v_reuseFailAlloc_61_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
lean_object* v___x_59_; 
v___x_59_ = lean_array_uset(v_x_30_, v___x_55_, v___x_58_);
v_x_30_ = v___x_59_;
v_x_31_ = v_tail_34_;
goto _start;
}
}
}
}
else
{
return v_x_30_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2___redArg(lean_object* v_i_68_, lean_object* v_source_69_, lean_object* v_target_70_){
_start:
{
lean_object* v___x_71_; uint8_t v___x_72_; 
v___x_71_ = lean_array_get_size(v_source_69_);
v___x_72_ = lean_nat_dec_lt(v_i_68_, v___x_71_);
if (v___x_72_ == 0)
{
lean_dec_ref(v_source_69_);
lean_dec(v_i_68_);
return v_target_70_;
}
else
{
lean_object* v_xs_73_; lean_object* v_es_74_; lean_object* v___x_75_; lean_object* v_source_76_; lean_object* v_target_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v_xs_73_ = lean_ensure_exclusive_array(v_source_69_);
v_es_74_ = lean_array_fget_borrowed(v_xs_73_, v_i_68_);
v___x_75_ = lean_box(0);
v_source_76_ = lean_array_fset_exclusive_no_dec(v_xs_73_, v_i_68_, v___x_75_);
v_target_77_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2_spec__3___redArg(v_target_70_, v_es_74_);
v___x_78_ = lean_unsigned_to_nat(1u);
v___x_79_ = lean_nat_add(v_i_68_, v___x_78_);
lean_dec(v_i_68_);
v_i_68_ = v___x_79_;
v_source_69_ = v_source_76_;
v_target_70_ = v_target_77_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1___redArg(lean_object* v_data_81_){
_start:
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v_nbuckets_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_82_ = lean_array_get_size(v_data_81_);
v___x_83_ = lean_unsigned_to_nat(2u);
v_nbuckets_84_ = lean_nat_mul(v___x_82_, v___x_83_);
v___x_85_ = lean_unsigned_to_nat(0u);
v___x_86_ = lean_box(0);
v___x_87_ = lean_mk_array(v_nbuckets_84_, v___x_86_);
v___x_88_ = lean_array_propagate_mark(v_data_81_, v___x_87_);
v___x_89_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2___redArg(v___x_85_, v_data_81_, v___x_88_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__2(lean_object* v_as_90_, size_t v_sz_91_, size_t v_i_92_, lean_object* v_b_93_){
_start:
{
lean_object* v_a_95_; uint8_t v___x_99_; 
v___x_99_ = lean_usize_dec_lt(v_i_92_, v_sz_91_);
if (v___x_99_ == 0)
{
return v_b_93_;
}
else
{
lean_object* v_snd_100_; lean_object* v_fst_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_165_; 
v_snd_100_ = lean_ctor_get(v_b_93_, 1);
v_fst_101_ = lean_ctor_get(v_b_93_, 0);
v_isSharedCheck_165_ = !lean_is_exclusive(v_b_93_);
if (v_isSharedCheck_165_ == 0)
{
v___x_103_ = v_b_93_;
v_isShared_104_ = v_isSharedCheck_165_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_snd_100_);
lean_inc(v_fst_101_);
lean_dec(v_b_93_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_165_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v_size_105_; lean_object* v_buckets_106_; lean_object* v_a_107_; lean_object* v_snd_109_; lean_object* v_label_114_; lean_object* v_textEdit_x3f_115_; lean_object* v___x_116_; lean_object* v___x_117_; uint64_t v___x_118_; uint64_t v___y_120_; 
v_size_105_ = lean_ctor_get(v_snd_100_, 0);
v_buckets_106_ = lean_ctor_get(v_snd_100_, 1);
v_a_107_ = lean_array_uget_borrowed(v_as_90_, v_i_92_);
v_label_114_ = lean_ctor_get(v_a_107_, 0);
v_textEdit_x3f_115_ = lean_ctor_get(v_a_107_, 4);
lean_inc(v_textEdit_x3f_115_);
lean_inc_ref(v_label_114_);
v___x_116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_116_, 0, v_label_114_);
lean_ctor_set(v___x_116_, 1, v_textEdit_x3f_115_);
v___x_117_ = lean_array_get_size(v_buckets_106_);
v___x_118_ = lean_string_hash(v_label_114_);
if (!lean_is_scalar(v_textEdit_x3f_115_))
{
lean_object* v_val_161_; uint64_t v___x_162_; uint64_t v___x_163_; uint64_t v___x_164_; 
v_val_161_ = lean_ctor_get(v_textEdit_x3f_115_, 0);
v___x_162_ = l_Lean_Lsp_instHashableInsertReplaceEdit_hash(v_val_161_);
v___x_163_ = 13ULL;
v___x_164_ = lean_uint64_mix_hash(v___x_162_, v___x_163_);
v___y_120_ = v___x_164_;
goto v___jp_119_;
}
else
{
uint64_t v___x_160_; 
v___x_160_ = 11ULL;
v___y_120_ = v___x_160_;
goto v___jp_119_;
}
v___jp_108_:
{
lean_object* v___x_110_; lean_object* v___x_112_; 
lean_inc(v_a_107_);
v___x_110_ = lean_array_push(v_fst_101_, v_a_107_);
if (v_isShared_104_ == 0)
{
lean_ctor_set(v___x_103_, 1, v_snd_109_);
lean_ctor_set(v___x_103_, 0, v___x_110_);
v___x_112_ = v___x_103_;
goto v_reusejp_111_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v___x_110_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v_snd_109_);
v___x_112_ = v_reuseFailAlloc_113_;
goto v_reusejp_111_;
}
v_reusejp_111_:
{
v_a_95_ = v___x_112_;
goto v___jp_94_;
}
}
v___jp_119_:
{
uint64_t v___x_121_; uint64_t v___x_122_; uint64_t v___x_123_; uint64_t v_fold_124_; uint64_t v___x_125_; uint64_t v___x_126_; uint64_t v___x_127_; size_t v___x_128_; size_t v___x_129_; size_t v___x_130_; size_t v___x_131_; size_t v___x_132_; lean_object* v_bkt_133_; uint8_t v___x_134_; 
v___x_121_ = lean_uint64_mix_hash(v___x_118_, v___y_120_);
v___x_122_ = 32ULL;
v___x_123_ = lean_uint64_shift_right(v___x_121_, v___x_122_);
v_fold_124_ = lean_uint64_xor(v___x_121_, v___x_123_);
v___x_125_ = 16ULL;
v___x_126_ = lean_uint64_shift_right(v_fold_124_, v___x_125_);
v___x_127_ = lean_uint64_xor(v_fold_124_, v___x_126_);
v___x_128_ = lean_uint64_to_usize(v___x_127_);
v___x_129_ = lean_usize_of_nat(v___x_117_);
v___x_130_ = ((size_t)1ULL);
v___x_131_ = lean_usize_sub(v___x_129_, v___x_130_);
v___x_132_ = lean_usize_land(v___x_128_, v___x_131_);
v_bkt_133_ = lean_array_uget_borrowed(v_buckets_106_, v___x_132_);
v___x_134_ = l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0___redArg(v___x_116_, v_bkt_133_);
if (v___x_134_ == 0)
{
lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_156_; 
lean_inc_ref(v_buckets_106_);
lean_inc(v_size_105_);
v_isSharedCheck_156_ = !lean_is_exclusive(v_snd_100_);
if (v_isSharedCheck_156_ == 0)
{
lean_object* v_unused_157_; lean_object* v_unused_158_; 
v_unused_157_ = lean_ctor_get(v_snd_100_, 1);
lean_dec(v_unused_157_);
v_unused_158_ = lean_ctor_get(v_snd_100_, 0);
lean_dec(v_unused_158_);
v___x_136_ = v_snd_100_;
v_isShared_137_ = v_isSharedCheck_156_;
goto v_resetjp_135_;
}
else
{
lean_dec(v_snd_100_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_156_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v_size_x27_140_; lean_object* v___x_141_; lean_object* v_buckets_x27_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; uint8_t v___x_148_; 
v___x_138_ = lean_box(0);
v___x_139_ = lean_unsigned_to_nat(1u);
v_size_x27_140_ = lean_nat_add(v_size_105_, v___x_139_);
lean_dec(v_size_105_);
lean_inc(v_bkt_133_);
v___x_141_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_141_, 0, v___x_116_);
lean_ctor_set(v___x_141_, 1, v___x_138_);
lean_ctor_set(v___x_141_, 2, v_bkt_133_);
v_buckets_x27_142_ = lean_array_uset(v_buckets_106_, v___x_132_, v___x_141_);
v___x_143_ = lean_unsigned_to_nat(4u);
v___x_144_ = lean_nat_mul(v_size_x27_140_, v___x_143_);
v___x_145_ = lean_unsigned_to_nat(3u);
v___x_146_ = lean_nat_div(v___x_144_, v___x_145_);
lean_dec(v___x_144_);
v___x_147_ = lean_array_get_size(v_buckets_x27_142_);
v___x_148_ = lean_nat_dec_le(v___x_146_, v___x_147_);
lean_dec(v___x_146_);
if (v___x_148_ == 0)
{
lean_object* v_val_149_; lean_object* v___x_151_; 
v_val_149_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1___redArg(v_buckets_x27_142_);
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 1, v_val_149_);
lean_ctor_set(v___x_136_, 0, v_size_x27_140_);
v___x_151_ = v___x_136_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_size_x27_140_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v_val_149_);
v___x_151_ = v_reuseFailAlloc_152_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
v_snd_109_ = v___x_151_;
goto v___jp_108_;
}
}
else
{
lean_object* v___x_154_; 
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 1, v_buckets_x27_142_);
lean_ctor_set(v___x_136_, 0, v_size_x27_140_);
v___x_154_ = v___x_136_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_size_x27_140_);
lean_ctor_set(v_reuseFailAlloc_155_, 1, v_buckets_x27_142_);
v___x_154_ = v_reuseFailAlloc_155_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
v_snd_109_ = v___x_154_;
goto v___jp_108_;
}
}
}
}
else
{
lean_object* v___x_159_; 
lean_dec_ref_known(v___x_116_, 2);
lean_del_object(v___x_103_);
v___x_159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_159_, 0, v_fst_101_);
lean_ctor_set(v___x_159_, 1, v_snd_100_);
v_a_95_ = v___x_159_;
goto v___jp_94_;
}
}
}
}
v___jp_94_:
{
size_t v___x_96_; size_t v___x_97_; 
v___x_96_ = ((size_t)1ULL);
v___x_97_ = lean_usize_add(v_i_92_, v___x_96_);
v_i_92_ = v___x_97_;
v_b_93_ = v_a_95_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__2___boxed(lean_object* v_as_166_, lean_object* v_sz_167_, lean_object* v_i_168_, lean_object* v_b_169_){
_start:
{
size_t v_sz_boxed_170_; size_t v_i_boxed_171_; lean_object* v_res_172_; 
v_sz_boxed_170_ = lean_unbox_usize(v_sz_167_);
lean_dec(v_sz_167_);
v_i_boxed_171_ = lean_unbox_usize(v_i_168_);
lean_dec(v_i_168_);
v_res_172_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__2(v_as_166_, v_sz_boxed_170_, v_i_boxed_171_, v_b_169_);
lean_dec_ref(v_as_166_);
return v_res_172_;
}
}
static lean_object* _init_l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__1(void){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_175_ = lean_box(0);
v___x_176_ = lean_unsigned_to_nat(16u);
v___x_177_ = lean_mk_array(v___x_176_, v___x_175_);
return v___x_177_;
}
}
static lean_object* _init_l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__2(void){
_start:
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v_index_180_; 
v___x_178_ = lean_obj_once(&l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__1, &l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__1_once, _init_l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__1);
v___x_179_ = lean_unsigned_to_nat(0u);
v_index_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_index_180_, 0, v___x_179_);
lean_ctor_set(v_index_180_, 1, v___x_178_);
return v_index_180_;
}
}
static lean_object* _init_l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__3(void){
_start:
{
lean_object* v_index_181_; lean_object* v_r_182_; lean_object* v___x_183_; 
v_index_181_ = lean_obj_once(&l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__2, &l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__2_once, _init_l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__2);
v_r_182_ = ((lean_object*)(l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__0));
v___x_183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_183_, 0, v_r_182_);
lean_ctor_set(v___x_183_, 1, v_index_181_);
return v___x_183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems(lean_object* v_items_184_){
_start:
{
lean_object* v___x_185_; size_t v_sz_186_; size_t v___x_187_; lean_object* v___x_188_; lean_object* v_fst_189_; 
v___x_185_ = lean_obj_once(&l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__3, &l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__3_once, _init_l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__3);
v_sz_186_ = lean_array_size(v_items_184_);
v___x_187_ = ((size_t)0ULL);
v___x_188_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__2(v_items_184_, v_sz_186_, v___x_187_, v___x_185_);
v_fst_189_ = lean_ctor_get(v___x_188_, 0);
lean_inc(v_fst_189_);
lean_dec_ref(v___x_188_);
return v_fst_189_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___boxed(lean_object* v_items_190_){
_start:
{
lean_object* v_res_191_; 
v_res_191_ = l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems(v_items_190_);
lean_dec_ref(v_items_190_);
return v_res_191_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0(lean_object* v_00_u03b2_192_, lean_object* v_a_193_, lean_object* v_x_194_){
_start:
{
uint8_t v___x_195_; 
v___x_195_ = l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0___redArg(v_a_193_, v_x_194_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0___boxed(lean_object* v_00_u03b2_196_, lean_object* v_a_197_, lean_object* v_x_198_){
_start:
{
uint8_t v_res_199_; lean_object* v_r_200_; 
v_res_199_ = l_Std_DHashMap_Internal_AssocList_contains___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__0(v_00_u03b2_196_, v_a_197_, v_x_198_);
lean_dec(v_x_198_);
lean_dec_ref(v_a_197_);
v_r_200_ = lean_box(v_res_199_);
return v_r_200_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1(lean_object* v_00_u03b2_201_, lean_object* v_data_202_){
_start:
{
lean_object* v___x_203_; 
v___x_203_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1___redArg(v_data_202_);
return v___x_203_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2(lean_object* v_00_u03b2_204_, lean_object* v_i_205_, lean_object* v_source_206_, lean_object* v_target_207_){
_start:
{
lean_object* v___x_208_; 
v___x_208_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2___redArg(v_i_205_, v_source_206_, v_target_207_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_209_, lean_object* v_x_210_, lean_object* v_x_211_){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00__private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems_spec__1_spec__2_spec__3___redArg(v_x_210_, v_x_211_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0(lean_object* v_uri_213_, lean_object* v_pos_214_, lean_object* v_caps_215_, lean_object* v_as_216_, size_t v_sz_217_, size_t v_i_218_, lean_object* v_b_219_, lean_object* v___y_220_){
_start:
{
lean_object* v_a_223_; lean_object* v_completions_227_; uint8_t v___x_232_; 
v___x_232_ = lean_usize_dec_lt(v_i_218_, v_sz_217_);
if (v___x_232_ == 0)
{
lean_object* v___x_233_; lean_object* v___x_234_; 
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v___x_233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_233_, 0, v_b_219_);
v___x_234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_234_, 0, v___x_233_);
return v___x_234_;
}
else
{
lean_object* v_a_235_; lean_object* v_fst_236_; lean_object* v_snd_237_; lean_object* v_allCompletions_238_; lean_object* v___x_239_; 
v_a_235_ = lean_array_uget_borrowed(v_as_216_, v_i_218_);
v_fst_236_ = lean_ctor_get(v_a_235_, 0);
v_snd_237_ = lean_ctor_get(v_a_235_, 1);
v_allCompletions_238_ = ((lean_object*)(l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__0));
v___x_239_ = l_Lean_Server_CancellableM_checkCancelled(v___y_220_);
if (lean_ptr_tag(v___x_239_) == 0)
{
lean_object* v_a_240_; 
v_a_240_ = lean_ctor_get(v___x_239_, 0);
lean_inc(v_a_240_);
lean_dec_ref_known(v___x_239_, 1);
if (lean_obj_tag(v_a_240_) == 0)
{
lean_object* v_a_241_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_241_ = lean_ctor_get(v_a_240_, 0);
lean_inc(v_a_241_);
lean_dec_ref_known(v_a_240_, 1);
v_a_223_ = v_a_241_;
goto v___jp_222_;
}
else
{
lean_object* v_info_242_; 
lean_dec_ref_known(v_a_240_, 1);
v_info_242_ = lean_ctor_get(v_fst_236_, 2);
switch(lean_ptr_tag(v_info_242_))
{
case 1:
{
lean_object* v_hoverInfo_243_; lean_object* v_ctx_244_; lean_object* v_stx_245_; lean_object* v_id_246_; uint8_t v_danglingDot_247_; lean_object* v_lctx_248_; lean_object* v___x_249_; 
v_hoverInfo_243_ = lean_ctor_get(v_fst_236_, 0);
v_ctx_244_ = lean_ctor_get(v_fst_236_, 1);
v_stx_245_ = lean_ctor_get(v_info_242_, 0);
v_id_246_ = lean_ctor_get(v_info_242_, 1);
v_danglingDot_247_ = lean_ctor_get_uint8(v_info_242_, sizeof(void*)*4);
v_lctx_248_ = lean_ctor_get(v_info_242_, 2);
lean_inc(v_hoverInfo_243_);
lean_inc(v_id_246_);
lean_inc(v_stx_245_);
lean_inc_ref(v_lctx_248_);
lean_inc_ref(v_ctx_244_);
lean_inc(v_snd_237_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
v___x_249_ = l_Lean_Server_Completion_idCompletion(v_uri_213_, v_pos_214_, v_snd_237_, v_ctx_244_, v_lctx_248_, v_stx_245_, v_id_246_, v_hoverInfo_243_, v_danglingDot_247_, v___y_220_);
if (lean_ptr_tag(v___x_249_) == 0)
{
lean_object* v_a_250_; 
v_a_250_ = lean_ctor_get(v___x_249_, 0);
lean_inc(v_a_250_);
lean_dec_ref_known(v___x_249_, 1);
if (lean_obj_tag(v_a_250_) == 0)
{
lean_object* v_a_251_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_251_ = lean_ctor_get(v_a_250_, 0);
lean_inc(v_a_251_);
lean_dec_ref_known(v_a_250_, 1);
v_a_223_ = v_a_251_;
goto v___jp_222_;
}
else
{
lean_object* v_a_252_; 
v_a_252_ = lean_ctor_get(v_a_250_, 0);
lean_inc(v_a_252_);
lean_dec_ref_known(v_a_250_, 1);
v_completions_227_ = v_a_252_;
goto v___jp_226_;
}
}
else
{
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
return v___x_249_;
}
}
case 0:
{
lean_object* v_ctx_253_; lean_object* v_termInfo_254_; lean_object* v___x_255_; 
v_ctx_253_ = lean_ctor_get(v_fst_236_, 1);
v_termInfo_254_ = lean_ctor_get(v_info_242_, 0);
lean_inc_ref(v_termInfo_254_);
lean_inc_ref(v_ctx_253_);
lean_inc(v_snd_237_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
v___x_255_ = l_Lean_Server_Completion_dotCompletion(v_uri_213_, v_pos_214_, v_snd_237_, v_ctx_253_, v_termInfo_254_, v___y_220_);
if (lean_ptr_tag(v___x_255_) == 0)
{
lean_object* v_a_256_; 
v_a_256_ = lean_ctor_get(v___x_255_, 0);
lean_inc(v_a_256_);
lean_dec_ref_known(v___x_255_, 1);
if (lean_obj_tag(v_a_256_) == 0)
{
lean_object* v_a_257_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_257_ = lean_ctor_get(v_a_256_, 0);
lean_inc(v_a_257_);
lean_dec_ref_known(v_a_256_, 1);
v_a_223_ = v_a_257_;
goto v___jp_222_;
}
else
{
lean_object* v_a_258_; 
v_a_258_ = lean_ctor_get(v_a_256_, 0);
lean_inc(v_a_258_);
lean_dec_ref_known(v_a_256_, 1);
v_completions_227_ = v_a_258_;
goto v___jp_226_;
}
}
else
{
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
return v___x_255_;
}
}
case 2:
{
lean_object* v_ctx_259_; lean_object* v_id_260_; lean_object* v_lctx_261_; lean_object* v_expectedType_x3f_262_; lean_object* v___x_263_; 
v_ctx_259_ = lean_ctor_get(v_fst_236_, 1);
v_id_260_ = lean_ctor_get(v_info_242_, 1);
v_lctx_261_ = lean_ctor_get(v_info_242_, 2);
v_expectedType_x3f_262_ = lean_ctor_get(v_info_242_, 3);
lean_inc(v_expectedType_x3f_262_);
lean_inc(v_id_260_);
lean_inc_ref(v_lctx_261_);
lean_inc_ref(v_ctx_259_);
lean_inc(v_snd_237_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
v___x_263_ = l_Lean_Server_Completion_dotIdCompletion(v_uri_213_, v_pos_214_, v_snd_237_, v_ctx_259_, v_lctx_261_, v_id_260_, v_expectedType_x3f_262_, v___y_220_);
if (lean_ptr_tag(v___x_263_) == 0)
{
lean_object* v_a_264_; 
v_a_264_ = lean_ctor_get(v___x_263_, 0);
lean_inc(v_a_264_);
lean_dec_ref_known(v___x_263_, 1);
if (lean_obj_tag(v_a_264_) == 0)
{
lean_object* v_a_265_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_265_ = lean_ctor_get(v_a_264_, 0);
lean_inc(v_a_265_);
lean_dec_ref_known(v_a_264_, 1);
v_a_223_ = v_a_265_;
goto v___jp_222_;
}
else
{
lean_object* v_a_266_; 
v_a_266_ = lean_ctor_get(v_a_264_, 0);
lean_inc(v_a_266_);
lean_dec_ref_known(v_a_264_, 1);
v_completions_227_ = v_a_266_;
goto v___jp_226_;
}
}
else
{
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
return v___x_263_;
}
}
case 3:
{
lean_object* v_ctx_267_; lean_object* v_id_268_; lean_object* v_lctx_269_; lean_object* v_structName_270_; lean_object* v___x_271_; 
v_ctx_267_ = lean_ctor_get(v_fst_236_, 1);
v_id_268_ = lean_ctor_get(v_info_242_, 1);
v_lctx_269_ = lean_ctor_get(v_info_242_, 2);
v_structName_270_ = lean_ctor_get(v_info_242_, 3);
lean_inc(v_structName_270_);
lean_inc(v_id_268_);
lean_inc_ref(v_lctx_269_);
lean_inc_ref(v_ctx_267_);
lean_inc(v_snd_237_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
v___x_271_ = l_Lean_Server_Completion_fieldIdCompletion(v_uri_213_, v_pos_214_, v_snd_237_, v_ctx_267_, v_lctx_269_, v_id_268_, v_structName_270_, v___y_220_);
if (lean_ptr_tag(v___x_271_) == 0)
{
lean_object* v_a_272_; 
v_a_272_ = lean_ctor_get(v___x_271_, 0);
lean_inc(v_a_272_);
lean_dec_ref_known(v___x_271_, 1);
if (lean_obj_tag(v_a_272_) == 0)
{
lean_object* v_a_273_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_273_ = lean_ctor_get(v_a_272_, 0);
lean_inc(v_a_273_);
lean_dec_ref_known(v_a_272_, 1);
v_a_223_ = v_a_273_;
goto v___jp_222_;
}
else
{
lean_object* v_a_274_; 
v_a_274_ = lean_ctor_get(v_a_272_, 0);
lean_inc(v_a_274_);
lean_dec_ref_known(v_a_272_, 1);
v_completions_227_ = v_a_274_;
goto v___jp_226_;
}
}
else
{
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
return v___x_271_;
}
}
case 5:
{
lean_object* v_ctx_275_; lean_object* v_stx_276_; lean_object* v___x_277_; 
v_ctx_275_ = lean_ctor_get(v_fst_236_, 1);
v_stx_276_ = lean_ctor_get(v_info_242_, 0);
lean_inc_ref(v_caps_215_);
lean_inc(v_stx_276_);
lean_inc_ref(v_ctx_275_);
lean_inc(v_snd_237_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
v___x_277_ = l_Lean_Server_Completion_optionCompletion(v_uri_213_, v_pos_214_, v_snd_237_, v_ctx_275_, v_stx_276_, v_caps_215_);
if (lean_ptr_tag(v___x_277_) == 0)
{
lean_object* v_a_278_; 
v_a_278_ = lean_ctor_get(v___x_277_, 0);
lean_inc(v_a_278_);
lean_dec_ref_known(v___x_277_, 1);
v_completions_227_ = v_a_278_;
goto v___jp_226_;
}
else
{
lean_object* v_a_279_; lean_object* v___x_281_; uint8_t v_isShared_282_; uint8_t v_isSharedCheck_286_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_279_ = lean_ctor_get(v___x_277_, 0);
v_isSharedCheck_286_ = !lean_is_exclusive(v___x_277_);
if (v_isSharedCheck_286_ == 0)
{
v___x_281_ = v___x_277_;
v_isShared_282_ = v_isSharedCheck_286_;
goto v_resetjp_280_;
}
else
{
lean_inc(v_a_279_);
lean_dec(v___x_277_);
v___x_281_ = lean_box(0);
v_isShared_282_ = v_isSharedCheck_286_;
goto v_resetjp_280_;
}
v_resetjp_280_:
{
lean_object* v___x_284_; 
if (v_isShared_282_ == 0)
{
v___x_284_ = v___x_281_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v_a_279_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
}
}
case 6:
{
lean_object* v_ctx_287_; lean_object* v_partialId_288_; lean_object* v___x_289_; 
v_ctx_287_ = lean_ctor_get(v_fst_236_, 1);
v_partialId_288_ = lean_ctor_get(v_info_242_, 1);
lean_inc_ref(v_caps_215_);
lean_inc(v_partialId_288_);
lean_inc_ref(v_ctx_287_);
lean_inc(v_snd_237_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
v___x_289_ = l_Lean_Server_Completion_errorNameCompletion(v_uri_213_, v_pos_214_, v_snd_237_, v_ctx_287_, v_partialId_288_, v_caps_215_);
if (lean_ptr_tag(v___x_289_) == 0)
{
lean_object* v_a_290_; 
v_a_290_ = lean_ctor_get(v___x_289_, 0);
lean_inc(v_a_290_);
lean_dec_ref_known(v___x_289_, 1);
v_completions_227_ = v_a_290_;
goto v___jp_226_;
}
else
{
lean_object* v_a_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_298_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_291_ = lean_ctor_get(v___x_289_, 0);
v_isSharedCheck_298_ = !lean_is_exclusive(v___x_289_);
if (v_isSharedCheck_298_ == 0)
{
v___x_293_ = v___x_289_;
v_isShared_294_ = v_isSharedCheck_298_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_a_291_);
lean_dec(v___x_289_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_298_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v___x_296_; 
if (v_isShared_294_ == 0)
{
v___x_296_ = v___x_293_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_a_291_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
}
}
case 7:
{
lean_object* v_id_x3f_299_; uint8_t v_danglingDot_300_; lean_object* v_scopeNames_301_; lean_object* v___x_302_; 
v_id_x3f_299_ = lean_ctor_get(v_info_242_, 1);
v_danglingDot_300_ = lean_ctor_get_uint8(v_info_242_, sizeof(void*)*3);
v_scopeNames_301_ = lean_ctor_get(v_info_242_, 2);
lean_inc(v_scopeNames_301_);
lean_inc(v_id_x3f_299_);
lean_inc(v_snd_237_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
v___x_302_ = l_Lean_Server_Completion_endSectionCompletion(v_uri_213_, v_pos_214_, v_snd_237_, v_id_x3f_299_, v_danglingDot_300_, v_scopeNames_301_);
if (lean_ptr_tag(v___x_302_) == 0)
{
lean_object* v_a_303_; 
v_a_303_ = lean_ctor_get(v___x_302_, 0);
lean_inc(v_a_303_);
lean_dec_ref_known(v___x_302_, 1);
v_completions_227_ = v_a_303_;
goto v___jp_226_;
}
else
{
lean_object* v_a_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_311_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_304_ = lean_ctor_get(v___x_302_, 0);
v_isSharedCheck_311_ = !lean_is_exclusive(v___x_302_);
if (v_isSharedCheck_311_ == 0)
{
v___x_306_ = v___x_302_;
v_isShared_307_ = v_isSharedCheck_311_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_a_304_);
lean_dec(v___x_302_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_311_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_309_; 
if (v_isShared_307_ == 0)
{
v___x_309_ = v___x_306_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v_a_304_);
v___x_309_ = v_reuseFailAlloc_310_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
return v___x_309_;
}
}
}
}
case 8:
{
lean_object* v_ctx_312_; lean_object* v___x_313_; 
v_ctx_312_ = lean_ctor_get(v_fst_236_, 1);
lean_inc_ref(v_ctx_312_);
lean_inc(v_snd_237_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
v___x_313_ = l_Lean_Server_Completion_tacticCompletion(v_uri_213_, v_pos_214_, v_snd_237_, v_ctx_312_);
if (lean_ptr_tag(v___x_313_) == 0)
{
lean_object* v_a_314_; 
v_a_314_ = lean_ctor_get(v___x_313_, 0);
lean_inc(v_a_314_);
lean_dec_ref_known(v___x_313_, 1);
v_completions_227_ = v_a_314_;
goto v___jp_226_;
}
else
{
lean_object* v_a_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_322_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_315_ = lean_ctor_get(v___x_313_, 0);
v_isSharedCheck_322_ = !lean_is_exclusive(v___x_313_);
if (v_isSharedCheck_322_ == 0)
{
v___x_317_ = v___x_313_;
v_isShared_318_ = v_isSharedCheck_322_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_a_315_);
lean_dec(v___x_313_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_322_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_320_; 
if (v_isShared_318_ == 0)
{
v___x_320_ = v___x_317_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_a_315_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
return v___x_320_;
}
}
}
}
default: 
{
v_completions_227_ = v_allCompletions_238_;
goto v___jp_226_;
}
}
}
}
else
{
lean_object* v_a_323_; lean_object* v___x_325_; uint8_t v_isShared_326_; uint8_t v_isSharedCheck_330_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_323_ = lean_ctor_get(v___x_239_, 0);
v_isSharedCheck_330_ = !lean_is_exclusive(v___x_239_);
if (v_isSharedCheck_330_ == 0)
{
v___x_325_ = v___x_239_;
v_isShared_326_ = v_isSharedCheck_330_;
goto v_resetjp_324_;
}
else
{
lean_inc(v_a_323_);
lean_dec(v___x_239_);
v___x_325_ = lean_box(0);
v_isShared_326_ = v_isSharedCheck_330_;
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
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v_a_323_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
}
}
v___jp_222_:
{
lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_224_, 0, v_a_223_);
v___x_225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
return v___x_225_;
}
v___jp_226_:
{
lean_object* v___x_228_; size_t v___x_229_; size_t v___x_230_; 
v___x_228_ = l_Array_append___redArg(v_b_219_, v_completions_227_);
lean_dec_ref(v_completions_227_);
v___x_229_ = ((size_t)1ULL);
v___x_230_ = lean_usize_add(v_i_218_, v___x_229_);
v_i_218_ = v___x_230_;
v_b_219_ = v___x_228_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0___boxed(lean_object* v_uri_331_, lean_object* v_pos_332_, lean_object* v_caps_333_, lean_object* v_as_334_, lean_object* v_sz_335_, lean_object* v_i_336_, lean_object* v_b_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
size_t v_sz_boxed_340_; size_t v_i_boxed_341_; lean_object* v_res_342_; 
v_sz_boxed_340_ = lean_unbox_usize(v_sz_335_);
lean_dec(v_sz_335_);
v_i_boxed_341_ = lean_unbox_usize(v_i_336_);
lean_dec(v_i_336_);
v_res_342_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0(v_uri_331_, v_pos_332_, v_caps_333_, v_as_334_, v_sz_boxed_340_, v_i_boxed_341_, v_b_337_, v___y_338_);
lean_dec_ref(v___y_338_);
lean_dec_ref(v_as_334_);
return v_res_342_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1(lean_object* v_uri_343_, lean_object* v_pos_344_, lean_object* v_caps_345_, lean_object* v_as_346_, size_t v_sz_347_, size_t v_i_348_, lean_object* v_b_349_, lean_object* v___y_350_){
_start:
{
uint8_t v___x_352_; 
v___x_352_ = lean_usize_dec_lt(v_i_348_, v_sz_347_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; lean_object* v___x_354_; 
lean_dec_ref(v_caps_345_);
lean_dec_ref(v_pos_344_);
lean_dec_ref(v_uri_343_);
v___x_353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_353_, 0, v_b_349_);
v___x_354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_354_, 0, v___x_353_);
return v___x_354_;
}
else
{
lean_object* v_a_355_; size_t v_sz_356_; size_t v___x_357_; lean_object* v___x_358_; 
v_a_355_ = lean_array_uget_borrowed(v_as_346_, v_i_348_);
v_sz_356_ = lean_array_size(v_a_355_);
v___x_357_ = ((size_t)0ULL);
lean_inc_ref(v_caps_345_);
lean_inc_ref(v_pos_344_);
lean_inc_ref(v_uri_343_);
v___x_358_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0(v_uri_343_, v_pos_344_, v_caps_345_, v_a_355_, v_sz_356_, v___x_357_, v_b_349_, v___y_350_);
if (lean_ptr_tag(v___x_358_) == 0)
{
lean_object* v_a_359_; 
v_a_359_ = lean_ctor_get(v___x_358_, 0);
if (lean_obj_tag(v_a_359_) == 0)
{
lean_dec_ref(v_caps_345_);
lean_dec_ref(v_pos_344_);
lean_dec_ref(v_uri_343_);
return v___x_358_;
}
else
{
lean_object* v_a_360_; lean_object* v___x_361_; lean_object* v___x_362_; uint8_t v___x_363_; 
v_a_360_ = lean_ctor_get(v_a_359_, 0);
v___x_361_ = lean_array_get_size(v_a_360_);
v___x_362_ = lean_unsigned_to_nat(0u);
v___x_363_ = lean_nat_dec_eq(v___x_361_, v___x_362_);
if (v___x_363_ == 0)
{
lean_dec_ref(v_caps_345_);
lean_dec_ref(v_pos_344_);
lean_dec_ref(v_uri_343_);
return v___x_358_;
}
else
{
size_t v___x_364_; size_t v___x_365_; 
lean_inc(v_a_360_);
lean_dec_ref_known(v___x_358_, 1);
v___x_364_ = ((size_t)1ULL);
v___x_365_ = lean_usize_add(v_i_348_, v___x_364_);
v_i_348_ = v___x_365_;
v_b_349_ = v_a_360_;
goto _start;
}
}
}
else
{
lean_dec_ref(v_caps_345_);
lean_dec_ref(v_pos_344_);
lean_dec_ref(v_uri_343_);
return v___x_358_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1___boxed(lean_object* v_uri_367_, lean_object* v_pos_368_, lean_object* v_caps_369_, lean_object* v_as_370_, lean_object* v_sz_371_, lean_object* v_i_372_, lean_object* v_b_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
size_t v_sz_boxed_376_; size_t v_i_boxed_377_; lean_object* v_res_378_; 
v_sz_boxed_376_ = lean_unbox_usize(v_sz_371_);
lean_dec(v_sz_371_);
v_i_boxed_377_ = lean_unbox_usize(v_i_372_);
lean_dec(v_i_372_);
v_res_378_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1(v_uri_367_, v_pos_368_, v_caps_369_, v_as_370_, v_sz_boxed_376_, v_i_boxed_377_, v_b_373_, v___y_374_);
lean_dec_ref(v___y_374_);
lean_dec_ref(v_as_370_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_find_x3f(lean_object* v_uri_379_, lean_object* v_pos_380_, lean_object* v_fileMap_381_, lean_object* v_hoverPos_382_, lean_object* v_cmdStx_383_, lean_object* v_infoTree_384_, lean_object* v_caps_385_, lean_object* v_a_386_){
_start:
{
lean_object* v___x_388_; lean_object* v_fst_389_; lean_object* v_snd_390_; lean_object* v_allCompletions_391_; size_t v_sz_392_; size_t v___x_393_; lean_object* v___x_394_; 
v___x_388_ = l_Lean_Server_Completion_findPrioritizedCompletionPartitionsAt(v_fileMap_381_, v_hoverPos_382_, v_cmdStx_383_, v_infoTree_384_);
v_fst_389_ = lean_ctor_get(v___x_388_, 0);
lean_inc(v_fst_389_);
v_snd_390_ = lean_ctor_get(v___x_388_, 1);
lean_inc(v_snd_390_);
lean_dec_ref(v___x_388_);
v_allCompletions_391_ = ((lean_object*)(l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__0));
v_sz_392_ = lean_array_size(v_fst_389_);
v___x_393_ = ((size_t)0ULL);
v___x_394_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1(v_uri_379_, v_pos_380_, v_caps_385_, v_fst_389_, v_sz_392_, v___x_393_, v_allCompletions_391_, v_a_386_);
lean_dec(v_fst_389_);
if (lean_ptr_tag(v___x_394_) == 0)
{
lean_object* v_a_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_428_; 
v_a_395_ = lean_ctor_get(v___x_394_, 0);
v_isSharedCheck_428_ = !lean_is_exclusive(v___x_394_);
if (v_isSharedCheck_428_ == 0)
{
v___x_397_ = v___x_394_;
v_isShared_398_ = v_isSharedCheck_428_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_a_395_);
lean_dec(v___x_394_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_428_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
if (lean_obj_tag(v_a_395_) == 0)
{
lean_object* v_a_399_; lean_object* v___x_401_; uint8_t v_isShared_402_; uint8_t v_isSharedCheck_409_; 
lean_dec(v_snd_390_);
v_a_399_ = lean_ctor_get(v_a_395_, 0);
v_isSharedCheck_409_ = !lean_is_exclusive(v_a_395_);
if (v_isSharedCheck_409_ == 0)
{
v___x_401_ = v_a_395_;
v_isShared_402_ = v_isSharedCheck_409_;
goto v_resetjp_400_;
}
else
{
lean_inc(v_a_399_);
lean_dec(v_a_395_);
v___x_401_ = lean_box(0);
v_isShared_402_ = v_isSharedCheck_409_;
goto v_resetjp_400_;
}
v_resetjp_400_:
{
lean_object* v___x_404_; 
if (v_isShared_402_ == 0)
{
v___x_404_ = v___x_401_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v_a_399_);
v___x_404_ = v_reuseFailAlloc_408_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
lean_object* v___x_406_; 
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 0, v___x_404_);
v___x_406_ = v___x_397_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v___x_404_);
v___x_406_ = v_reuseFailAlloc_407_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
return v___x_406_;
}
}
}
}
else
{
lean_object* v_a_410_; lean_object* v___x_412_; uint8_t v_isShared_413_; uint8_t v_isSharedCheck_427_; 
v_a_410_ = lean_ctor_get(v_a_395_, 0);
v_isSharedCheck_427_ = !lean_is_exclusive(v_a_395_);
if (v_isSharedCheck_427_ == 0)
{
v___x_412_ = v_a_395_;
v_isShared_413_ = v_isSharedCheck_427_;
goto v_resetjp_411_;
}
else
{
lean_inc(v_a_410_);
lean_dec(v_a_395_);
v___x_412_ = lean_box(0);
v_isShared_413_ = v_isSharedCheck_427_;
goto v_resetjp_411_;
}
v_resetjp_411_:
{
lean_object* v___x_414_; uint8_t v___y_416_; uint8_t v___x_424_; 
v___x_414_ = l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems(v_a_410_);
lean_dec(v_a_410_);
v___x_424_ = lean_unbox(v_snd_390_);
lean_dec(v_snd_390_);
if (v___x_424_ == 0)
{
uint8_t v___x_425_; 
v___x_425_ = 1;
v___y_416_ = v___x_425_;
goto v___jp_415_;
}
else
{
uint8_t v___x_426_; 
v___x_426_ = 0;
v___y_416_ = v___x_426_;
goto v___jp_415_;
}
v___jp_415_:
{
lean_object* v___x_417_; lean_object* v___x_419_; 
v___x_417_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_417_, 0, v___x_414_);
lean_ctor_set_uint8(v___x_417_, sizeof(void*)*1, v___y_416_);
if (v_isShared_413_ == 0)
{
lean_ctor_set(v___x_412_, 0, v___x_417_);
v___x_419_ = v___x_412_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_417_);
v___x_419_ = v_reuseFailAlloc_423_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
lean_object* v___x_421_; 
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 0, v___x_419_);
v___x_421_ = v___x_397_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v___x_419_);
v___x_421_ = v_reuseFailAlloc_422_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
return v___x_421_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_429_; lean_object* v___x_431_; uint8_t v_isShared_432_; uint8_t v_isSharedCheck_436_; 
lean_dec(v_snd_390_);
v_a_429_ = lean_ctor_get(v___x_394_, 0);
v_isSharedCheck_436_ = !lean_is_exclusive(v___x_394_);
if (v_isSharedCheck_436_ == 0)
{
v___x_431_ = v___x_394_;
v_isShared_432_ = v_isSharedCheck_436_;
goto v_resetjp_430_;
}
else
{
lean_inc(v_a_429_);
lean_dec(v___x_394_);
v___x_431_ = lean_box(0);
v_isShared_432_ = v_isSharedCheck_436_;
goto v_resetjp_430_;
}
v_resetjp_430_:
{
lean_object* v___x_434_; 
if (v_isShared_432_ == 0)
{
v___x_434_ = v___x_431_;
goto v_reusejp_433_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v_a_429_);
v___x_434_ = v_reuseFailAlloc_435_;
goto v_reusejp_433_;
}
v_reusejp_433_:
{
return v___x_434_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_find_x3f___boxed(lean_object* v_uri_437_, lean_object* v_pos_438_, lean_object* v_fileMap_439_, lean_object* v_hoverPos_440_, lean_object* v_cmdStx_441_, lean_object* v_infoTree_442_, lean_object* v_caps_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
lean_object* v_res_446_; 
v_res_446_ = l_Lean_Server_Completion_find_x3f(v_uri_437_, v_pos_438_, v_fileMap_439_, v_hoverPos_440_, v_cmdStx_441_, v_infoTree_442_, v_caps_443_, v_a_444_);
lean_dec_ref(v_a_444_);
return v_res_446_;
}
}
lean_object* runtime_initialize_Lean_Server_Completion_CompletionCollectors(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Completion(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Server_Completion_CompletionCollectors(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Completion(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Server_Completion_CompletionCollectors(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Completion(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Server_Completion_CompletionCollectors(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Completion(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Completion(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Completion(builtin);
}
#ifdef __cplusplus
}
#endif
