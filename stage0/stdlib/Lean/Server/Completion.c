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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Server_CancellableM_checkCancelled(lean_object*);
struct lean_results_1 l_Lean_Server_Completion_idCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Server_Completion_dotCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_Completion_dotIdCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_Completion_fieldIdCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_Completion_optionCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_Completion_errorNameCompletion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_Completion_endSectionCompletion(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Server_Completion_tacticCompletion(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0(lean_object* v_uri_213_, lean_object* v_pos_214_, lean_object* v_caps_215_, lean_object* v_as_216_, size_t v_sz_217_, size_t v_i_218_, lean_object* v_b_219_, lean_object* v___y_220_){
_start:
{
lean_object* v_a_223_; lean_object* v_completions_227_; uint8_t v___x_233_; 
v___x_233_ = lean_usize_dec_lt(v_i_218_, v_sz_217_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; uint8_t v_tag_235_; 
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v___x_234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_234_, 0, v_b_219_);
v_tag_235_ = 0;
struct lean_results_1 _res = {v___x_234_, v_tag_235_};
return _res;
}
else
{
lean_object* v_a_236_; lean_object* v_fst_237_; lean_object* v_snd_238_; lean_object* v_allCompletions_239_; lean_object* v___y_240_; uint8_t v___y_241_; 
v_a_236_ = lean_array_uget_borrowed(v_as_216_, v_i_218_);
v_fst_237_ = lean_ctor_get(v_a_236_, 0);
v_snd_238_ = lean_ctor_get(v_a_236_, 1);
v_allCompletions_239_ = ((lean_object*)(l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__0));
{
struct lean_results_1 _res = l_Lean_Server_CancellableM_checkCancelled(v___y_220_);
v___y_240_ = _res.v0;
v___y_241_ = _res.v1;
}
if (v___y_241_ == 0)
{
if (lean_obj_tag(v___y_240_) == 0)
{
lean_object* v_a_242_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_242_ = lean_ctor_get(v___y_240_, 0);
lean_inc(v_a_242_);
lean_dec_ref_known(v___y_240_, 1);
v_a_223_ = v_a_242_;
goto v___jp_222_;
}
else
{
lean_object* v_info_243_; 
lean_dec_ref_known(v___y_240_, 1);
v_info_243_ = lean_ctor_get(v_fst_237_, 2);
switch(lean_ptr_tag(v_info_243_))
{
case 1:
{
lean_object* v_hoverInfo_244_; lean_object* v_ctx_245_; lean_object* v_stx_246_; lean_object* v_id_247_; uint8_t v_danglingDot_248_; lean_object* v_lctx_249_; lean_object* v___y_250_; uint8_t v___y_251_; 
v_hoverInfo_244_ = lean_ctor_get(v_fst_237_, 0);
v_ctx_245_ = lean_ctor_get(v_fst_237_, 1);
v_stx_246_ = lean_ctor_get(v_info_243_, 0);
v_id_247_ = lean_ctor_get(v_info_243_, 1);
v_danglingDot_248_ = lean_ctor_get_uint8(v_info_243_, sizeof(void*)*4);
v_lctx_249_ = lean_ctor_get(v_info_243_, 2);
lean_inc(v_hoverInfo_244_);
lean_inc(v_id_247_);
lean_inc(v_stx_246_);
lean_inc_ref(v_lctx_249_);
lean_inc_ref(v_ctx_245_);
lean_inc(v_snd_238_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_idCompletion(v_uri_213_, v_pos_214_, v_snd_238_, v_ctx_245_, v_lctx_249_, v_stx_246_, v_id_247_, v_hoverInfo_244_, v_danglingDot_248_, v___y_220_);
v___y_250_ = _res.v0;
v___y_251_ = _res.v1;
}
if (v___y_251_ == 0)
{
if (lean_obj_tag(v___y_250_) == 0)
{
lean_object* v_a_252_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_252_ = lean_ctor_get(v___y_250_, 0);
lean_inc(v_a_252_);
lean_dec_ref_known(v___y_250_, 1);
v_a_223_ = v_a_252_;
goto v___jp_222_;
}
else
{
lean_object* v_a_253_; 
v_a_253_ = lean_ctor_get(v___y_250_, 0);
lean_inc(v_a_253_);
lean_dec_ref_known(v___y_250_, 1);
v_completions_227_ = v_a_253_;
goto v___jp_226_;
}
}
else
{
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
struct lean_results_1 _res = {v___y_250_, v___y_251_};
return _res;
}
}
case 0:
{
lean_object* v_ctx_254_; lean_object* v_termInfo_255_; lean_object* v___y_256_; uint8_t v___y_257_; 
v_ctx_254_ = lean_ctor_get(v_fst_237_, 1);
v_termInfo_255_ = lean_ctor_get(v_info_243_, 0);
lean_inc_ref(v_termInfo_255_);
lean_inc_ref(v_ctx_254_);
lean_inc(v_snd_238_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_dotCompletion(v_uri_213_, v_pos_214_, v_snd_238_, v_ctx_254_, v_termInfo_255_, v___y_220_);
v___y_256_ = _res.v0;
v___y_257_ = _res.v1;
}
if (v___y_257_ == 0)
{
if (lean_obj_tag(v___y_256_) == 0)
{
lean_object* v_a_258_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_258_ = lean_ctor_get(v___y_256_, 0);
lean_inc(v_a_258_);
lean_dec_ref_known(v___y_256_, 1);
v_a_223_ = v_a_258_;
goto v___jp_222_;
}
else
{
lean_object* v_a_259_; 
v_a_259_ = lean_ctor_get(v___y_256_, 0);
lean_inc(v_a_259_);
lean_dec_ref_known(v___y_256_, 1);
v_completions_227_ = v_a_259_;
goto v___jp_226_;
}
}
else
{
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
struct lean_results_1 _res = {v___y_256_, v___y_257_};
return _res;
}
}
case 2:
{
lean_object* v_ctx_260_; lean_object* v_id_261_; lean_object* v_lctx_262_; lean_object* v_expectedType_x3f_263_; lean_object* v___y_264_; uint8_t v___y_265_; 
v_ctx_260_ = lean_ctor_get(v_fst_237_, 1);
v_id_261_ = lean_ctor_get(v_info_243_, 1);
v_lctx_262_ = lean_ctor_get(v_info_243_, 2);
v_expectedType_x3f_263_ = lean_ctor_get(v_info_243_, 3);
lean_inc(v_expectedType_x3f_263_);
lean_inc(v_id_261_);
lean_inc_ref(v_lctx_262_);
lean_inc_ref(v_ctx_260_);
lean_inc(v_snd_238_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_dotIdCompletion(v_uri_213_, v_pos_214_, v_snd_238_, v_ctx_260_, v_lctx_262_, v_id_261_, v_expectedType_x3f_263_, v___y_220_);
v___y_264_ = _res.v0;
v___y_265_ = _res.v1;
}
if (v___y_265_ == 0)
{
if (lean_obj_tag(v___y_264_) == 0)
{
lean_object* v_a_266_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_266_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_a_266_);
lean_dec_ref_known(v___y_264_, 1);
v_a_223_ = v_a_266_;
goto v___jp_222_;
}
else
{
lean_object* v_a_267_; 
v_a_267_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_a_267_);
lean_dec_ref_known(v___y_264_, 1);
v_completions_227_ = v_a_267_;
goto v___jp_226_;
}
}
else
{
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
struct lean_results_1 _res = {v___y_264_, v___y_265_};
return _res;
}
}
case 3:
{
lean_object* v_ctx_268_; lean_object* v_id_269_; lean_object* v_lctx_270_; lean_object* v_structName_271_; lean_object* v___y_272_; uint8_t v___y_273_; 
v_ctx_268_ = lean_ctor_get(v_fst_237_, 1);
v_id_269_ = lean_ctor_get(v_info_243_, 1);
v_lctx_270_ = lean_ctor_get(v_info_243_, 2);
v_structName_271_ = lean_ctor_get(v_info_243_, 3);
lean_inc(v_structName_271_);
lean_inc(v_id_269_);
lean_inc_ref(v_lctx_270_);
lean_inc_ref(v_ctx_268_);
lean_inc(v_snd_238_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_fieldIdCompletion(v_uri_213_, v_pos_214_, v_snd_238_, v_ctx_268_, v_lctx_270_, v_id_269_, v_structName_271_, v___y_220_);
v___y_272_ = _res.v0;
v___y_273_ = _res.v1;
}
if (v___y_273_ == 0)
{
if (lean_obj_tag(v___y_272_) == 0)
{
lean_object* v_a_274_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_a_274_ = lean_ctor_get(v___y_272_, 0);
lean_inc(v_a_274_);
lean_dec_ref_known(v___y_272_, 1);
v_a_223_ = v_a_274_;
goto v___jp_222_;
}
else
{
lean_object* v_a_275_; 
v_a_275_ = lean_ctor_get(v___y_272_, 0);
lean_inc(v_a_275_);
lean_dec_ref_known(v___y_272_, 1);
v_completions_227_ = v_a_275_;
goto v___jp_226_;
}
}
else
{
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
struct lean_results_1 _res = {v___y_272_, v___y_273_};
return _res;
}
}
case 5:
{
lean_object* v_ctx_276_; lean_object* v_stx_277_; lean_object* v___y_278_; uint8_t v___y_279_; 
v_ctx_276_ = lean_ctor_get(v_fst_237_, 1);
v_stx_277_ = lean_ctor_get(v_info_243_, 0);
lean_inc_ref(v_caps_215_);
lean_inc(v_stx_277_);
lean_inc_ref(v_ctx_276_);
lean_inc(v_snd_238_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_optionCompletion(v_uri_213_, v_pos_214_, v_snd_238_, v_ctx_276_, v_stx_277_, v_caps_215_);
v___y_278_ = _res.v0;
v___y_279_ = _res.v1;
}
if (v___y_279_ == 0)
{
v_completions_227_ = v___y_278_;
goto v___jp_226_;
}
else
{
uint8_t v_tag_280_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_tag_280_ = 1;
struct lean_results_1 _res = {v___y_278_, v_tag_280_};
return _res;
}
}
case 6:
{
lean_object* v_ctx_281_; lean_object* v_partialId_282_; lean_object* v___y_283_; uint8_t v___y_284_; 
v_ctx_281_ = lean_ctor_get(v_fst_237_, 1);
v_partialId_282_ = lean_ctor_get(v_info_243_, 1);
lean_inc_ref(v_caps_215_);
lean_inc(v_partialId_282_);
lean_inc_ref(v_ctx_281_);
lean_inc(v_snd_238_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_errorNameCompletion(v_uri_213_, v_pos_214_, v_snd_238_, v_ctx_281_, v_partialId_282_, v_caps_215_);
v___y_283_ = _res.v0;
v___y_284_ = _res.v1;
}
if (v___y_284_ == 0)
{
v_completions_227_ = v___y_283_;
goto v___jp_226_;
}
else
{
uint8_t v_tag_285_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_tag_285_ = 1;
struct lean_results_1 _res = {v___y_283_, v_tag_285_};
return _res;
}
}
case 7:
{
lean_object* v_id_x3f_286_; uint8_t v_danglingDot_287_; lean_object* v_scopeNames_288_; lean_object* v___y_289_; uint8_t v___y_290_; 
v_id_x3f_286_ = lean_ctor_get(v_info_243_, 1);
v_danglingDot_287_ = lean_ctor_get_uint8(v_info_243_, sizeof(void*)*3);
v_scopeNames_288_ = lean_ctor_get(v_info_243_, 2);
lean_inc(v_scopeNames_288_);
lean_inc(v_id_x3f_286_);
lean_inc(v_snd_238_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_endSectionCompletion(v_uri_213_, v_pos_214_, v_snd_238_, v_id_x3f_286_, v_danglingDot_287_, v_scopeNames_288_);
v___y_289_ = _res.v0;
v___y_290_ = _res.v1;
}
if (v___y_290_ == 0)
{
v_completions_227_ = v___y_289_;
goto v___jp_226_;
}
else
{
uint8_t v_tag_291_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_tag_291_ = 1;
struct lean_results_1 _res = {v___y_289_, v_tag_291_};
return _res;
}
}
case 8:
{
lean_object* v_ctx_292_; lean_object* v___y_293_; uint8_t v___y_294_; 
v_ctx_292_ = lean_ctor_get(v_fst_237_, 1);
lean_inc_ref(v_ctx_292_);
lean_inc(v_snd_238_);
lean_inc_ref(v_pos_214_);
lean_inc_ref(v_uri_213_);
{
struct lean_results_1 _res = l_Lean_Server_Completion_tacticCompletion(v_uri_213_, v_pos_214_, v_snd_238_, v_ctx_292_);
v___y_293_ = _res.v0;
v___y_294_ = _res.v1;
}
if (v___y_294_ == 0)
{
v_completions_227_ = v___y_293_;
goto v___jp_226_;
}
else
{
uint8_t v_tag_295_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_tag_295_ = 1;
struct lean_results_1 _res = {v___y_293_, v_tag_295_};
return _res;
}
}
default: 
{
v_completions_227_ = v_allCompletions_239_;
goto v___jp_226_;
}
}
}
}
else
{
uint8_t v_tag_296_; 
lean_dec_ref(v_b_219_);
lean_dec_ref(v_caps_215_);
lean_dec_ref(v_pos_214_);
lean_dec_ref(v_uri_213_);
v_tag_296_ = 1;
struct lean_results_1 _res = {v___y_240_, v_tag_296_};
return _res;
}
}
v___jp_222_:
{
lean_object* v___x_224_; uint8_t v_tag_225_; 
v___x_224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_224_, 0, v_a_223_);
v_tag_225_ = 0;
struct lean_results_1 _res = {v___x_224_, v_tag_225_};
return _res;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0___boxed(lean_object* v_uri_297_, lean_object* v_pos_298_, lean_object* v_caps_299_, lean_object* v_as_300_, lean_object* v_sz_301_, lean_object* v_i_302_, lean_object* v_b_303_, lean_object* v___y_304_, lean_object* v___y_305_){
_start:
{
size_t v_sz_boxed_306_; size_t v_i_boxed_307_; lean_object* v_res_308_; 
v_sz_boxed_306_ = lean_unbox_usize(v_sz_301_);
lean_dec(v_sz_301_);
v_i_boxed_307_ = lean_unbox_usize(v_i_302_);
lean_dec(v_i_302_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0(v_uri_297_, v_pos_298_, v_caps_299_, v_as_300_, v_sz_boxed_306_, v_i_boxed_307_, v_b_303_, v___y_304_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
lean_dec_ref(v___y_304_);
lean_dec_ref(v_as_300_);
return v_res_308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1(lean_object* v_uri_309_, lean_object* v_pos_310_, lean_object* v_caps_311_, lean_object* v_as_312_, size_t v_sz_313_, size_t v_i_314_, lean_object* v_b_315_, lean_object* v___y_316_){
_start:
{
uint8_t v___x_318_; 
v___x_318_ = lean_usize_dec_lt(v_i_314_, v_sz_313_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; uint8_t v_tag_320_; 
lean_dec_ref(v_caps_311_);
lean_dec_ref(v_pos_310_);
lean_dec_ref(v_uri_309_);
v___x_319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_319_, 0, v_b_315_);
v_tag_320_ = 0;
struct lean_results_1 _res = {v___x_319_, v_tag_320_};
return _res;
}
else
{
lean_object* v_a_321_; size_t v_sz_322_; size_t v___x_323_; lean_object* v___y_324_; uint8_t v___y_325_; 
v_a_321_ = lean_array_uget_borrowed(v_as_312_, v_i_314_);
v_sz_322_ = lean_array_size(v_a_321_);
v___x_323_ = ((size_t)0ULL);
lean_inc_ref(v_caps_311_);
lean_inc_ref(v_pos_310_);
lean_inc_ref(v_uri_309_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__0(v_uri_309_, v_pos_310_, v_caps_311_, v_a_321_, v_sz_322_, v___x_323_, v_b_315_, v___y_316_);
v___y_324_ = _res.v0;
v___y_325_ = _res.v1;
}
if (v___y_325_ == 0)
{
if (lean_obj_tag(v___y_324_) == 0)
{
lean_dec_ref(v_caps_311_);
lean_dec_ref(v_pos_310_);
lean_dec_ref(v_uri_309_);
struct lean_results_1 _res = {v___y_324_, v___y_325_};
return _res;
}
else
{
lean_object* v_a_326_; lean_object* v___x_327_; lean_object* v___x_328_; uint8_t v___x_329_; 
v_a_326_ = lean_ctor_get(v___y_324_, 0);
v___x_327_ = lean_array_get_size(v_a_326_);
v___x_328_ = lean_unsigned_to_nat(0u);
v___x_329_ = lean_nat_dec_eq(v___x_327_, v___x_328_);
if (v___x_329_ == 0)
{
lean_dec_ref(v_caps_311_);
lean_dec_ref(v_pos_310_);
lean_dec_ref(v_uri_309_);
struct lean_results_1 _res = {v___y_324_, v___y_325_};
return _res;
}
else
{
size_t v___x_330_; size_t v___x_331_; 
lean_inc(v_a_326_);
lean_dec_ref_known(v___y_324_, 1);
v___x_330_ = ((size_t)1ULL);
v___x_331_ = lean_usize_add(v_i_314_, v___x_330_);
v_i_314_ = v___x_331_;
v_b_315_ = v_a_326_;
goto _start;
}
}
}
else
{
lean_dec_ref(v_caps_311_);
lean_dec_ref(v_pos_310_);
lean_dec_ref(v_uri_309_);
struct lean_results_1 _res = {v___y_324_, v___y_325_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1___boxed(lean_object* v_uri_334_, lean_object* v_pos_335_, lean_object* v_caps_336_, lean_object* v_as_337_, lean_object* v_sz_338_, lean_object* v_i_339_, lean_object* v_b_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
size_t v_sz_boxed_343_; size_t v_i_boxed_344_; lean_object* v_res_345_; 
v_sz_boxed_343_ = lean_unbox_usize(v_sz_338_);
lean_dec(v_sz_338_);
v_i_boxed_344_ = lean_unbox_usize(v_i_339_);
lean_dec(v_i_339_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1(v_uri_334_, v_pos_335_, v_caps_336_, v_as_337_, v_sz_boxed_343_, v_i_boxed_344_, v_b_340_, v___y_341_);
v_res_345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_345_, 0, _res.v0);
}
lean_dec_ref(v___y_341_);
lean_dec_ref(v_as_337_);
return v_res_345_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_find_x3f(lean_object* v_uri_346_, lean_object* v_pos_347_, lean_object* v_fileMap_348_, lean_object* v_hoverPos_349_, lean_object* v_cmdStx_350_, lean_object* v_infoTree_351_, lean_object* v_caps_352_, lean_object* v_a_353_){
_start:
{
lean_object* v___x_355_; lean_object* v_fst_356_; lean_object* v_snd_357_; lean_object* v_allCompletions_358_; size_t v_sz_359_; size_t v___x_360_; lean_object* v___y_361_; uint8_t v___y_362_; 
v___x_355_ = l_Lean_Server_Completion_findPrioritizedCompletionPartitionsAt(v_fileMap_348_, v_hoverPos_349_, v_cmdStx_350_, v_infoTree_351_);
v_fst_356_ = lean_ctor_get(v___x_355_, 0);
lean_inc(v_fst_356_);
v_snd_357_ = lean_ctor_get(v___x_355_, 1);
lean_inc(v_snd_357_);
lean_dec_ref(v___x_355_);
v_allCompletions_358_ = ((lean_object*)(l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems___closed__0));
v_sz_359_ = lean_array_size(v_fst_356_);
v___x_360_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_Completion_find_x3f_spec__1(v_uri_346_, v_pos_347_, v_caps_352_, v_fst_356_, v_sz_359_, v___x_360_, v_allCompletions_358_, v_a_353_);
v___y_361_ = _res.v0;
v___y_362_ = _res.v1;
}
lean_dec(v_fst_356_);
if (v___y_362_ == 0)
{
if (lean_obj_tag(v___y_361_) == 0)
{
lean_object* v_a_363_; lean_object* v___x_365_; uint8_t v_isShared_366_; uint8_t v_isSharedCheck_371_; 
lean_dec(v_snd_357_);
v_a_363_ = lean_ctor_get(v___y_361_, 0);
v_isSharedCheck_371_ = !lean_is_exclusive(v___y_361_);
if (v_isSharedCheck_371_ == 0)
{
v___x_365_ = v___y_361_;
v_isShared_366_ = v_isSharedCheck_371_;
goto v_resetjp_364_;
}
else
{
lean_inc(v_a_363_);
lean_dec(v___y_361_);
v___x_365_ = lean_box(0);
v_isShared_366_ = v_isSharedCheck_371_;
goto v_resetjp_364_;
}
v_resetjp_364_:
{
lean_object* v___x_368_; 
if (v_isShared_366_ == 0)
{
v___x_368_ = v___x_365_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v_a_363_);
v___x_368_ = v_reuseFailAlloc_370_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
uint8_t v_tag_369_; 
v_tag_369_ = 0;
struct lean_results_1 _res = {v___x_368_, v_tag_369_};
return _res;
}
}
}
else
{
lean_object* v_a_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_387_; 
v_a_372_ = lean_ctor_get(v___y_361_, 0);
v_isSharedCheck_387_ = !lean_is_exclusive(v___y_361_);
if (v_isSharedCheck_387_ == 0)
{
v___x_374_ = v___y_361_;
v_isShared_375_ = v_isSharedCheck_387_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_a_372_);
lean_dec(v___y_361_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_387_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
lean_object* v___x_376_; uint8_t v___y_378_; uint8_t v___x_384_; 
v___x_376_ = l___private_Lean_Server_Completion_0__Lean_Server_Completion_filterDuplicateCompletionItems(v_a_372_);
lean_dec(v_a_372_);
v___x_384_ = lean_unbox(v_snd_357_);
lean_dec(v_snd_357_);
if (v___x_384_ == 0)
{
uint8_t v___x_385_; 
v___x_385_ = 1;
v___y_378_ = v___x_385_;
goto v___jp_377_;
}
else
{
uint8_t v___x_386_; 
v___x_386_ = 0;
v___y_378_ = v___x_386_;
goto v___jp_377_;
}
v___jp_377_:
{
lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_379_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_379_, 0, v___x_376_);
lean_ctor_set_uint8(v___x_379_, sizeof(void*)*1, v___y_378_);
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 0, v___x_379_);
v___x_381_ = v___x_374_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v___x_379_);
v___x_381_ = v_reuseFailAlloc_383_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
uint8_t v_tag_382_; 
v_tag_382_ = 0;
struct lean_results_1 _res = {v___x_381_, v_tag_382_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_388_; 
lean_dec(v_snd_357_);
v_tag_388_ = 1;
struct lean_results_1 _res = {v___y_361_, v_tag_388_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_find_x3f___boxed(lean_object* v_uri_389_, lean_object* v_pos_390_, lean_object* v_fileMap_391_, lean_object* v_hoverPos_392_, lean_object* v_cmdStx_393_, lean_object* v_infoTree_394_, lean_object* v_caps_395_, lean_object* v_a_396_, lean_object* v_a_397_){
_start:
{
lean_object* v_res_398_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_find_x3f(v_uri_389_, v_pos_390_, v_fileMap_391_, v_hoverPos_392_, v_cmdStx_393_, v_infoTree_394_, v_caps_395_, v_a_396_);
v_res_398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_398_, 0, _res.v0);
}
lean_dec_ref(v_a_396_);
return v_res_398_;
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
