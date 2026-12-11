// Lean compiler output
// Module: Lean.Data.Markdown.Parser.Children
// Imports: import Init public import Lean.Data.Markdown.Block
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
size_t lean_array_size(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_Markdown_ListKind_sameKind(lean_object*, lean_object*);
static const lean_array_object l_Lean_Markdown_Children_empty___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Markdown_Children_empty___redArg___closed__0 = (const lean_object*)&l_Lean_Markdown_Children_empty___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Markdown_Children_empty___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Markdown_Children_empty___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Markdown_Children_empty___redArg___closed__1 = (const lean_object*)&l_Lean_Markdown_Children_empty___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_empty___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Markdown_Children_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_Children_empty___closed__0;
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_empty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_empty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instEmptyCollection___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instEmptyCollection(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instEmptyCollection___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instInhabited___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instInhabited___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_flushLists(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_flushLists___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_push(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_push___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_setPendingList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_setPendingList___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_takePendingList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_takePendingList___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_takePendingList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_takePendingList___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_Children_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_Children_isEmpty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_isEmpty___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_empty___redArg(){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = ((lean_object*)(l_Lean_Markdown_Children_empty___redArg___closed__1));
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_empty___redArg___boxed(lean_object* v___dummy_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lean_Markdown_Children_empty___redArg();
return v_res_9_;
}
}
static lean_object* _init_l_Lean_Markdown_Children_empty___closed__0(void){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = l_Lean_Markdown_Children_empty___redArg();
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_empty(lean_object* v_s_11_){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = lean_obj_once(&l_Lean_Markdown_Children_empty___closed__0, &l_Lean_Markdown_Children_empty___closed__0_once, _init_l_Lean_Markdown_Children_empty___closed__0);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_empty___boxed(lean_object* v_s_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Lean_Markdown_Children_empty(v_s_13_);
lean_dec_ref(v_s_13_);
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = lean_obj_once(&l_Lean_Markdown_Children_empty___closed__0, &l_Lean_Markdown_Children_empty___closed__0_once, _init_l_Lean_Markdown_Children_empty___closed__0);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instEmptyCollection___redArg___boxed(lean_object* v___dummy_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Lean_Markdown_Children_instEmptyCollection___redArg();
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instEmptyCollection(lean_object* v_s_19_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = lean_obj_once(&l_Lean_Markdown_Children_empty___closed__0, &l_Lean_Markdown_Children_empty___closed__0_once, _init_l_Lean_Markdown_Children_empty___closed__0);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instEmptyCollection___boxed(lean_object* v_s_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lean_Markdown_Children_instEmptyCollection(v_s_21_);
lean_dec_ref(v_s_21_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instInhabited___redArg(){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = lean_obj_once(&l_Lean_Markdown_Children_empty___closed__0, &l_Lean_Markdown_Children_empty___closed__0_once, _init_l_Lean_Markdown_Children_empty___closed__0);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instInhabited___redArg___boxed(lean_object* v___dummy_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l_Lean_Markdown_Children_instInhabited___redArg();
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instInhabited(lean_object* v_s_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = lean_obj_once(&l_Lean_Markdown_Children_empty___closed__0, &l_Lean_Markdown_Children_empty___closed__0_once, _init_l_Lean_Markdown_Children_empty___closed__0);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_instInhabited___boxed(lean_object* v_s_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Lean_Markdown_Children_instInhabited(v_s_29_);
lean_dec_ref(v_s_29_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0___redArg(size_t v_sz_31_, size_t v_i_32_, lean_object* v_bs_33_){
_start:
{
uint8_t v___x_34_; 
v___x_34_ = lean_usize_dec_lt(v_i_32_, v_sz_31_);
if (v___x_34_ == 0)
{
return v_bs_33_;
}
else
{
lean_object* v_v_35_; lean_object* v_marker_36_; lean_object* v_children_37_; lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_50_; 
v_v_35_ = lean_array_uget(v_bs_33_, v_i_32_);
v_marker_36_ = lean_ctor_get(v_v_35_, 0);
v_children_37_ = lean_ctor_get(v_v_35_, 1);
v_isSharedCheck_50_ = !lean_is_exclusive(v_v_35_);
if (v_isSharedCheck_50_ == 0)
{
v___x_39_ = v_v_35_;
v_isShared_40_ = v_isSharedCheck_50_;
goto v_resetjp_38_;
}
else
{
lean_inc(v_children_37_);
lean_inc(v_marker_36_);
lean_dec(v_v_35_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_50_;
goto v_resetjp_38_;
}
v_resetjp_38_:
{
lean_object* v___x_41_; lean_object* v_bs_x27_42_; lean_object* v___x_44_; 
v___x_41_ = lean_unsigned_to_nat(0u);
v_bs_x27_42_ = lean_array_uset(v_bs_33_, v_i_32_, v___x_41_);
if (v_isShared_40_ == 0)
{
lean_ctor_set_tag(v___x_39_, 8);
v___x_44_ = v___x_39_;
goto v_reusejp_43_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v_marker_36_);
lean_ctor_set(v_reuseFailAlloc_49_, 1, v_children_37_);
v___x_44_ = v_reuseFailAlloc_49_;
goto v_reusejp_43_;
}
v_reusejp_43_:
{
size_t v___x_45_; size_t v___x_46_; lean_object* v___x_47_; 
v___x_45_ = ((size_t)1ULL);
v___x_46_ = lean_usize_add(v_i_32_, v___x_45_);
v___x_47_ = lean_array_uset(v_bs_x27_42_, v_i_32_, v___x_44_);
v_i_32_ = v___x_46_;
v_bs_33_ = v___x_47_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0___redArg___boxed(lean_object* v_sz_51_, lean_object* v_i_52_, lean_object* v_bs_53_){
_start:
{
size_t v_sz_boxed_54_; size_t v_i_boxed_55_; lean_object* v_res_56_; 
v_sz_boxed_54_ = lean_unbox_usize(v_sz_51_);
lean_dec(v_sz_51_);
v_i_boxed_55_ = lean_unbox_usize(v_i_52_);
lean_dec(v_i_52_);
v_res_56_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0___redArg(v_sz_boxed_54_, v_i_boxed_55_, v_bs_53_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_flushLists(lean_object* v_s_57_, lean_object* v_c_58_){
_start:
{
lean_object* v_pendingList_x3f_59_; 
v_pendingList_x3f_59_ = lean_ctor_get(v_c_58_, 1);
if (lean_obj_tag(v_pendingList_x3f_59_) == 0)
{
lean_object* v_blocks_60_; lean_object* v___x_62_; uint8_t v_isShared_63_; uint8_t v_isSharedCheck_67_; 
lean_inc(v_pendingList_x3f_59_);
v_blocks_60_ = lean_ctor_get(v_c_58_, 0);
v_isSharedCheck_67_ = !lean_is_exclusive(v_c_58_);
if (v_isSharedCheck_67_ == 0)
{
lean_object* v_unused_68_; 
v_unused_68_ = lean_ctor_get(v_c_58_, 1);
lean_dec(v_unused_68_);
v___x_62_ = v_c_58_;
v_isShared_63_ = v_isSharedCheck_67_;
goto v_resetjp_61_;
}
else
{
lean_inc(v_blocks_60_);
lean_dec(v_c_58_);
v___x_62_ = lean_box(0);
v_isShared_63_ = v_isSharedCheck_67_;
goto v_resetjp_61_;
}
v_resetjp_61_:
{
lean_object* v___x_65_; 
if (v_isShared_63_ == 0)
{
v___x_65_ = v___x_62_;
goto v_reusejp_64_;
}
else
{
lean_object* v_reuseFailAlloc_66_; 
v_reuseFailAlloc_66_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_66_, 0, v_blocks_60_);
lean_ctor_set(v_reuseFailAlloc_66_, 1, v_pendingList_x3f_59_);
v___x_65_ = v_reuseFailAlloc_66_;
goto v_reusejp_64_;
}
v_reusejp_64_:
{
return v___x_65_;
}
}
}
else
{
lean_object* v_val_69_; lean_object* v_blocks_70_; lean_object* v___x_72_; uint8_t v_isShared_73_; uint8_t v_isSharedCheck_96_; 
v_val_69_ = lean_ctor_get(v_pendingList_x3f_59_, 0);
lean_inc(v_val_69_);
v_blocks_70_ = lean_ctor_get(v_c_58_, 0);
v_isSharedCheck_96_ = !lean_is_exclusive(v_c_58_);
if (v_isSharedCheck_96_ == 0)
{
lean_object* v_unused_97_; 
v_unused_97_ = lean_ctor_get(v_c_58_, 1);
lean_dec(v_unused_97_);
v___x_72_ = v_c_58_;
v_isShared_73_ = v_isSharedCheck_96_;
goto v_resetjp_71_;
}
else
{
lean_inc(v_blocks_70_);
lean_dec(v_c_58_);
v___x_72_ = lean_box(0);
v_isShared_73_ = v_isSharedCheck_96_;
goto v_resetjp_71_;
}
v_resetjp_71_:
{
lean_object* v_kind_74_; uint8_t v_loose_75_; lean_object* v_items_76_; lean_object* v___x_78_; uint8_t v_isShared_79_; uint8_t v_isSharedCheck_95_; 
v_kind_74_ = lean_ctor_get(v_val_69_, 0);
v_loose_75_ = lean_ctor_get_uint8(v_val_69_, sizeof(void*)*2);
v_items_76_ = lean_ctor_get(v_val_69_, 1);
v_isSharedCheck_95_ = !lean_is_exclusive(v_val_69_);
if (v_isSharedCheck_95_ == 0)
{
v___x_78_ = v_val_69_;
v_isShared_79_ = v_isSharedCheck_95_;
goto v_resetjp_77_;
}
else
{
lean_inc(v_items_76_);
lean_inc(v_kind_74_);
lean_dec(v_val_69_);
v___x_78_ = lean_box(0);
v_isShared_79_ = v_isSharedCheck_95_;
goto v_resetjp_77_;
}
v_resetjp_77_:
{
size_t v_sz_80_; size_t v___x_81_; lean_object* v_items_82_; uint8_t v___y_84_; 
v_sz_80_ = lean_array_size(v_items_76_);
v___x_81_ = ((size_t)0ULL);
v_items_82_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0___redArg(v_sz_80_, v___x_81_, v_items_76_);
if (v_loose_75_ == 0)
{
uint8_t v___x_93_; 
v___x_93_ = 1;
v___y_84_ = v___x_93_;
goto v___jp_83_;
}
else
{
uint8_t v___x_94_; 
v___x_94_ = 0;
v___y_84_ = v___x_94_;
goto v___jp_83_;
}
v___jp_83_:
{
lean_object* v___x_86_; 
if (v_isShared_79_ == 0)
{
lean_ctor_set_tag(v___x_78_, 7);
lean_ctor_set(v___x_78_, 1, v_items_82_);
v___x_86_ = v___x_78_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_92_; 
v_reuseFailAlloc_92_ = lean_alloc_ctor(7, 2, 1);
lean_ctor_set(v_reuseFailAlloc_92_, 0, v_kind_74_);
lean_ctor_set(v_reuseFailAlloc_92_, 1, v_items_82_);
v___x_86_ = v_reuseFailAlloc_92_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_90_; 
lean_ctor_set_uint8(v___x_86_, sizeof(void*)*2, v___y_84_);
v___x_87_ = lean_array_push(v_blocks_70_, v___x_86_);
v___x_88_ = lean_box(0);
if (v_isShared_73_ == 0)
{
lean_ctor_set(v___x_72_, 1, v___x_88_);
lean_ctor_set(v___x_72_, 0, v___x_87_);
v___x_90_ = v___x_72_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_91_; 
v_reuseFailAlloc_91_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_91_, 0, v___x_87_);
lean_ctor_set(v_reuseFailAlloc_91_, 1, v___x_88_);
v___x_90_ = v_reuseFailAlloc_91_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
return v___x_90_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_flushLists___boxed(lean_object* v_s_98_, lean_object* v_c_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Lean_Markdown_Children_flushLists(v_s_98_, v_c_99_);
lean_dec_ref(v_s_98_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0(lean_object* v_s_101_, size_t v_sz_102_, size_t v_i_103_, lean_object* v_bs_104_){
_start:
{
lean_object* v___x_105_; 
v___x_105_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0___redArg(v_sz_102_, v_i_103_, v_bs_104_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0___boxed(lean_object* v_s_106_, lean_object* v_sz_107_, lean_object* v_i_108_, lean_object* v_bs_109_){
_start:
{
size_t v_sz_boxed_110_; size_t v_i_boxed_111_; lean_object* v_res_112_; 
v_sz_boxed_110_ = lean_unbox_usize(v_sz_107_);
lean_dec(v_sz_107_);
v_i_boxed_111_ = lean_unbox_usize(v_i_108_);
lean_dec(v_i_108_);
v_res_112_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Children_flushLists_spec__0(v_s_106_, v_sz_boxed_110_, v_i_boxed_111_, v_bs_109_);
lean_dec_ref(v_s_106_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_push(lean_object* v_s_113_, lean_object* v_c_114_, lean_object* v_b_115_){
_start:
{
lean_object* v_c_116_; lean_object* v_blocks_117_; lean_object* v_pendingList_x3f_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_126_; 
v_c_116_ = l_Lean_Markdown_Children_flushLists(v_s_113_, v_c_114_);
v_blocks_117_ = lean_ctor_get(v_c_116_, 0);
v_pendingList_x3f_118_ = lean_ctor_get(v_c_116_, 1);
v_isSharedCheck_126_ = !lean_is_exclusive(v_c_116_);
if (v_isSharedCheck_126_ == 0)
{
v___x_120_ = v_c_116_;
v_isShared_121_ = v_isSharedCheck_126_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_pendingList_x3f_118_);
lean_inc(v_blocks_117_);
lean_dec(v_c_116_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_126_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v___x_122_; lean_object* v___x_124_; 
v___x_122_ = lean_array_push(v_blocks_117_, v_b_115_);
if (v_isShared_121_ == 0)
{
lean_ctor_set(v___x_120_, 0, v___x_122_);
v___x_124_ = v___x_120_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v___x_122_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v_pendingList_x3f_118_);
v___x_124_ = v_reuseFailAlloc_125_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
return v___x_124_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_push___boxed(lean_object* v_s_127_, lean_object* v_c_128_, lean_object* v_b_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_Lean_Markdown_Children_push(v_s_127_, v_c_128_, v_b_129_);
lean_dec_ref(v_s_127_);
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_setPendingList(lean_object* v_s_131_, lean_object* v_c_132_, lean_object* v_list_133_){
_start:
{
lean_object* v___x_134_; lean_object* v_blocks_135_; lean_object* v___x_137_; uint8_t v_isShared_138_; uint8_t v_isSharedCheck_143_; 
v___x_134_ = l_Lean_Markdown_Children_flushLists(v_s_131_, v_c_132_);
v_blocks_135_ = lean_ctor_get(v___x_134_, 0);
v_isSharedCheck_143_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_143_ == 0)
{
lean_object* v_unused_144_; 
v_unused_144_ = lean_ctor_get(v___x_134_, 1);
lean_dec(v_unused_144_);
v___x_137_ = v___x_134_;
v_isShared_138_ = v_isSharedCheck_143_;
goto v_resetjp_136_;
}
else
{
lean_inc(v_blocks_135_);
lean_dec(v___x_134_);
v___x_137_ = lean_box(0);
v_isShared_138_ = v_isSharedCheck_143_;
goto v_resetjp_136_;
}
v_resetjp_136_:
{
lean_object* v___x_139_; lean_object* v___x_141_; 
v___x_139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_139_, 0, v_list_133_);
if (v_isShared_138_ == 0)
{
lean_ctor_set(v___x_137_, 1, v___x_139_);
v___x_141_ = v___x_137_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v_blocks_135_);
lean_ctor_set(v_reuseFailAlloc_142_, 1, v___x_139_);
v___x_141_ = v_reuseFailAlloc_142_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
return v___x_141_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_setPendingList___boxed(lean_object* v_s_145_, lean_object* v_c_146_, lean_object* v_list_147_){
_start:
{
lean_object* v_res_148_; 
v_res_148_ = l_Lean_Markdown_Children_setPendingList(v_s_145_, v_c_146_, v_list_147_);
lean_dec_ref(v_s_145_);
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_takePendingList___redArg(lean_object* v_c_149_, lean_object* v_kind_150_){
_start:
{
lean_object* v_pendingList_x3f_151_; 
v_pendingList_x3f_151_ = lean_ctor_get(v_c_149_, 1);
lean_inc(v_pendingList_x3f_151_);
if (lean_obj_tag(v_pendingList_x3f_151_) == 0)
{
lean_object* v_blocks_152_; lean_object* v___x_154_; uint8_t v_isShared_155_; uint8_t v_isSharedCheck_160_; 
v_blocks_152_ = lean_ctor_get(v_c_149_, 0);
v_isSharedCheck_160_ = !lean_is_exclusive(v_c_149_);
if (v_isSharedCheck_160_ == 0)
{
lean_object* v_unused_161_; 
v_unused_161_ = lean_ctor_get(v_c_149_, 1);
lean_dec(v_unused_161_);
v___x_154_ = v_c_149_;
v_isShared_155_ = v_isSharedCheck_160_;
goto v_resetjp_153_;
}
else
{
lean_inc(v_blocks_152_);
lean_dec(v_c_149_);
v___x_154_ = lean_box(0);
v_isShared_155_ = v_isSharedCheck_160_;
goto v_resetjp_153_;
}
v_resetjp_153_:
{
lean_object* v___x_157_; 
if (v_isShared_155_ == 0)
{
v___x_157_ = v___x_154_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v_blocks_152_);
lean_ctor_set(v_reuseFailAlloc_159_, 1, v_pendingList_x3f_151_);
v___x_157_ = v_reuseFailAlloc_159_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
lean_object* v___x_158_; 
v___x_158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_158_, 0, v___x_157_);
lean_ctor_set(v___x_158_, 1, v_pendingList_x3f_151_);
return v___x_158_;
}
}
}
else
{
lean_object* v_val_162_; lean_object* v_blocks_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_179_; 
v_val_162_ = lean_ctor_get(v_pendingList_x3f_151_, 0);
v_blocks_163_ = lean_ctor_get(v_c_149_, 0);
v_isSharedCheck_179_ = !lean_is_exclusive(v_c_149_);
if (v_isSharedCheck_179_ == 0)
{
lean_object* v_unused_180_; 
v_unused_180_ = lean_ctor_get(v_c_149_, 1);
lean_dec(v_unused_180_);
v___x_165_ = v_c_149_;
v_isShared_166_ = v_isSharedCheck_179_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_blocks_163_);
lean_dec(v_c_149_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_179_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
lean_object* v_kind_167_; uint8_t v___x_168_; 
v_kind_167_ = lean_ctor_get(v_val_162_, 0);
v___x_168_ = l_Lean_Markdown_ListKind_sameKind(v_kind_167_, v_kind_150_);
if (v___x_168_ == 0)
{
lean_object* v___x_170_; 
if (v_isShared_166_ == 0)
{
v___x_170_ = v___x_165_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v_blocks_163_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v_pendingList_x3f_151_);
v___x_170_ = v_reuseFailAlloc_173_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_171_ = lean_box(0);
v___x_172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_172_, 0, v___x_170_);
lean_ctor_set(v___x_172_, 1, v___x_171_);
return v___x_172_;
}
}
else
{
lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_174_ = lean_box(0);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 1, v___x_174_);
v___x_176_ = v___x_165_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v_blocks_163_);
lean_ctor_set(v_reuseFailAlloc_178_, 1, v___x_174_);
v___x_176_ = v_reuseFailAlloc_178_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_object* v___x_177_; 
v___x_177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_177_, 0, v___x_176_);
lean_ctor_set(v___x_177_, 1, v_pendingList_x3f_151_);
return v___x_177_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_takePendingList___redArg___boxed(lean_object* v_c_181_, lean_object* v_kind_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = l_Lean_Markdown_Children_takePendingList___redArg(v_c_181_, v_kind_182_);
lean_dec_ref(v_kind_182_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_takePendingList(lean_object* v_s_184_, lean_object* v_c_185_, lean_object* v_kind_186_){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = l_Lean_Markdown_Children_takePendingList___redArg(v_c_185_, v_kind_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_takePendingList___boxed(lean_object* v_s_188_, lean_object* v_c_189_, lean_object* v_kind_190_){
_start:
{
lean_object* v_res_191_; 
v_res_191_ = l_Lean_Markdown_Children_takePendingList(v_s_188_, v_c_189_, v_kind_190_);
lean_dec_ref(v_kind_190_);
lean_dec_ref(v_s_188_);
return v_res_191_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_Children_isEmpty___redArg(lean_object* v_c_192_){
_start:
{
lean_object* v_blocks_193_; lean_object* v_pendingList_x3f_194_; lean_object* v___x_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v_blocks_193_ = lean_ctor_get(v_c_192_, 0);
v_pendingList_x3f_194_ = lean_ctor_get(v_c_192_, 1);
v___x_195_ = lean_array_get_size(v_blocks_193_);
v___x_196_ = lean_unsigned_to_nat(0u);
v___x_197_ = lean_nat_dec_eq(v___x_195_, v___x_196_);
if (v___x_197_ == 0)
{
return v___x_197_;
}
else
{
if (lean_obj_tag(v_pendingList_x3f_194_) == 0)
{
return v___x_197_;
}
else
{
uint8_t v___x_198_; 
v___x_198_ = 0;
return v___x_198_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_isEmpty___redArg___boxed(lean_object* v_c_199_){
_start:
{
uint8_t v_res_200_; lean_object* v_r_201_; 
v_res_200_ = l_Lean_Markdown_Children_isEmpty___redArg(v_c_199_);
lean_dec_ref(v_c_199_);
v_r_201_ = lean_box(v_res_200_);
return v_r_201_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_Children_isEmpty(lean_object* v_s_202_, lean_object* v_c_203_){
_start:
{
uint8_t v___x_204_; 
v___x_204_ = l_Lean_Markdown_Children_isEmpty___redArg(v_c_203_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Children_isEmpty___boxed(lean_object* v_s_205_, lean_object* v_c_206_){
_start:
{
uint8_t v_res_207_; lean_object* v_r_208_; 
v_res_207_ = l_Lean_Markdown_Children_isEmpty(v_s_205_, v_c_206_);
lean_dec_ref(v_c_206_);
lean_dec_ref(v_s_205_);
v_r_208_ = lean_box(v_res_207_);
return v_r_208_;
}
}
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Block(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_Parser_Children(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_Parser_Children(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Block(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_Parser_Children(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Block(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_Children(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_Parser_Children(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_Parser_Children(builtin);
}
#ifdef __cplusplus
}
#endif
