// Lean compiler output
// Module: Lean.Util.PtrSet
// Imports: public import Init.Data.Hashable public import Std.Data.HashSet.Basic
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
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* l_Nat_nextPowerOfTwo(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Std_DHashMap_Internal_AssocList_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_instHashablePtr___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instHashablePtr___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashablePtr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashablePtr___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashablePtr___redArg___closed__0 = (const lean_object*)&l_Lean_instHashablePtr___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instHashablePtr___redArg();
LEAN_EXPORT lean_object* l_Lean_instHashablePtr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instHashablePtr(lean_object*);
LEAN_EXPORT uint8_t l_Lean_instBEqPtr___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqPtr___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqPtr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqPtr___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqPtr___redArg___closed__0 = (const lean_object*)&l_Lean_instBEqPtr___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instBEqPtr___redArg();
LEAN_EXPORT lean_object* l_Lean_instBEqPtr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqPtr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPtrSet___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPtrSet___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPtrSet(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPtrSet___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrSet_insert___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrSet_insert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PtrSet_contains___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrSet_contains___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PtrSet_contains(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrSet_contains___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrSet_containsThenInsert___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrSet_containsThenInsert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPtrMap___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPtrMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPtrMap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkPtrMap___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrMap_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrMap_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PtrMap_contains___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrMap_contains___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PtrMap_contains(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrMap_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrMap_find_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrMap_find_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrMap_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PtrMap_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_instHashablePtr___redArg___lam__0(lean_object* v_a_1_){
_start:
{
size_t v___x_2_; uint64_t v___x_3_; uint64_t v___x_4_; uint64_t v___x_5_; 
v___x_2_ = lean_ptr_addr(v_a_1_);
v___x_3_ = lean_usize_to_uint64(v___x_2_);
v___x_4_ = 11ULL;
v___x_5_ = lean_uint64_mix_hash(v___x_3_, v___x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_instHashablePtr___redArg___lam__0___boxed(lean_object* v_a_6_){
_start:
{
uint64_t v_res_7_; lean_object* v_r_8_; 
v_res_7_ = l_Lean_instHashablePtr___redArg___lam__0(v_a_6_);
lean_dec(v_a_6_);
v_r_8_ = lean_box_uint64(v_res_7_);
return v_r_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_instHashablePtr___redArg(){
_start:
{
lean_object* v___f_11_; 
v___f_11_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
return v___f_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_instHashablePtr___redArg___boxed(lean_object* v___dummy_12_){
_start:
{
lean_object* v_res_13_; 
v_res_13_ = l_Lean_instHashablePtr___redArg();
return v_res_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_instHashablePtr(lean_object* v_00_u03b1_14_){
_start:
{
lean_object* v___f_15_; 
v___f_15_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
return v___f_15_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqPtr___redArg___lam__0(lean_object* v_a_16_, lean_object* v_b_17_){
_start:
{
size_t v___x_18_; size_t v___x_19_; uint8_t v___x_20_; 
v___x_18_ = lean_ptr_addr(v_a_16_);
v___x_19_ = lean_ptr_addr(v_b_17_);
v___x_20_ = lean_usize_dec_eq(v___x_18_, v___x_19_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqPtr___redArg___lam__0___boxed(lean_object* v_a_21_, lean_object* v_b_22_){
_start:
{
uint8_t v_res_23_; lean_object* v_r_24_; 
v_res_23_ = l_Lean_instBEqPtr___redArg___lam__0(v_a_21_, v_b_22_);
lean_dec(v_b_22_);
lean_dec(v_a_21_);
v_r_24_ = lean_box(v_res_23_);
return v_r_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqPtr___redArg(){
_start:
{
lean_object* v___f_27_; 
v___f_27_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
return v___f_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqPtr___redArg___boxed(lean_object* v___dummy_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = l_Lean_instBEqPtr___redArg();
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqPtr(lean_object* v_00_u03b1_30_){
_start:
{
lean_object* v___f_31_; 
v___f_31_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
return v___f_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPtrSet___redArg(lean_object* v_capacity_32_){
_start:
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_33_ = lean_unsigned_to_nat(0u);
v___x_34_ = lean_unsigned_to_nat(4u);
v___x_35_ = lean_nat_mul(v_capacity_32_, v___x_34_);
v___x_36_ = lean_unsigned_to_nat(3u);
v___x_37_ = lean_nat_div(v___x_35_, v___x_36_);
lean_dec(v___x_35_);
v___x_38_ = l_Nat_nextPowerOfTwo(v___x_37_);
lean_dec(v___x_37_);
v___x_39_ = lean_box(0);
v___x_40_ = lean_mk_array(v___x_38_, v___x_39_);
v___x_41_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_41_, 0, v___x_33_);
lean_ctor_set(v___x_41_, 1, v___x_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPtrSet___redArg___boxed(lean_object* v_capacity_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_Lean_mkPtrSet___redArg(v_capacity_42_);
lean_dec(v_capacity_42_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPtrSet(lean_object* v_00_u03b1_44_, lean_object* v_capacity_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = l_Lean_mkPtrSet___redArg(v_capacity_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPtrSet___boxed(lean_object* v_00_u03b1_47_, lean_object* v_capacity_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l_Lean_mkPtrSet(v_00_u03b1_47_, v_capacity_48_);
lean_dec(v_capacity_48_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrSet_insert___redArg(lean_object* v_s_50_, lean_object* v_a_51_){
_start:
{
lean_object* v___f_52_; lean_object* v___f_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___f_52_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___f_53_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v___x_54_ = lean_box(0);
v___x_55_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___f_52_, v___f_53_, v_s_50_, v_a_51_, v___x_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrSet_insert(lean_object* v_00_u03b1_56_, lean_object* v_s_57_, lean_object* v_a_58_){
_start:
{
lean_object* v___f_59_; lean_object* v___f_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___f_59_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___f_60_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v___x_61_ = lean_box(0);
v___x_62_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___f_59_, v___f_60_, v_s_57_, v_a_58_, v___x_61_);
return v___x_62_;
}
}
LEAN_EXPORT uint8_t l_Lean_PtrSet_contains___redArg(lean_object* v_s_63_, lean_object* v_a_64_){
_start:
{
lean_object* v___f_65_; lean_object* v___f_66_; uint8_t v___x_67_; 
v___f_65_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___f_66_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v___x_67_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_65_, v___f_66_, v_s_63_, v_a_64_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrSet_contains___redArg___boxed(lean_object* v_s_68_, lean_object* v_a_69_){
_start:
{
uint8_t v_res_70_; lean_object* v_r_71_; 
v_res_70_ = l_Lean_PtrSet_contains___redArg(v_s_68_, v_a_69_);
lean_dec_ref(v_s_68_);
v_r_71_ = lean_box(v_res_70_);
return v_r_71_;
}
}
LEAN_EXPORT uint8_t l_Lean_PtrSet_contains(lean_object* v_00_u03b1_72_, lean_object* v_s_73_, lean_object* v_a_74_){
_start:
{
lean_object* v___f_75_; lean_object* v___f_76_; uint8_t v___x_77_; 
v___f_75_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___f_76_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v___x_77_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_75_, v___f_76_, v_s_73_, v_a_74_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrSet_contains___boxed(lean_object* v_00_u03b1_78_, lean_object* v_s_79_, lean_object* v_a_80_){
_start:
{
uint8_t v_res_81_; lean_object* v_r_82_; 
v_res_81_ = l_Lean_PtrSet_contains(v_00_u03b1_78_, v_s_79_, v_a_80_);
lean_dec_ref(v_s_79_);
v_r_82_ = lean_box(v_res_81_);
return v_r_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrSet_containsThenInsert___redArg(lean_object* v_s_83_, lean_object* v_a_84_){
_start:
{
lean_object* v_size_85_; lean_object* v_buckets_86_; lean_object* v___f_87_; lean_object* v___x_88_; size_t v___x_89_; uint64_t v___x_90_; uint64_t v___x_91_; uint64_t v___x_92_; uint64_t v___x_93_; uint64_t v___x_94_; uint64_t v_fold_95_; uint64_t v___x_96_; uint64_t v___x_97_; uint64_t v___x_98_; size_t v___x_99_; size_t v___x_100_; size_t v___x_101_; size_t v___x_102_; size_t v___x_103_; lean_object* v_bkt_104_; uint8_t v___x_105_; 
v_size_85_ = lean_ctor_get(v_s_83_, 0);
v_buckets_86_ = lean_ctor_get(v_s_83_, 1);
v___f_87_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___x_88_ = lean_array_get_size(v_buckets_86_);
v___x_89_ = lean_ptr_addr(v_a_84_);
v___x_90_ = lean_usize_to_uint64(v___x_89_);
v___x_91_ = 11ULL;
v___x_92_ = lean_uint64_mix_hash(v___x_90_, v___x_91_);
v___x_93_ = 32ULL;
v___x_94_ = lean_uint64_shift_right(v___x_92_, v___x_93_);
v_fold_95_ = lean_uint64_xor(v___x_92_, v___x_94_);
v___x_96_ = 16ULL;
v___x_97_ = lean_uint64_shift_right(v_fold_95_, v___x_96_);
v___x_98_ = lean_uint64_xor(v_fold_95_, v___x_97_);
v___x_99_ = lean_uint64_to_usize(v___x_98_);
v___x_100_ = lean_usize_of_nat(v___x_88_);
v___x_101_ = ((size_t)1ULL);
v___x_102_ = lean_usize_sub(v___x_100_, v___x_101_);
v___x_103_ = lean_usize_land(v___x_99_, v___x_102_);
v_bkt_104_ = lean_array_uget_borrowed(v_buckets_86_, v___x_103_);
lean_inc(v_bkt_104_);
lean_inc(v_a_84_);
v___x_105_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v___f_87_, v_a_84_, v_bkt_104_);
if (v___x_105_ == 0)
{
lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_132_; 
lean_inc_ref(v_buckets_86_);
lean_inc(v_size_85_);
v_isSharedCheck_132_ = !lean_is_exclusive(v_s_83_);
if (v_isSharedCheck_132_ == 0)
{
lean_object* v_unused_133_; lean_object* v_unused_134_; 
v_unused_133_ = lean_ctor_get(v_s_83_, 1);
lean_dec(v_unused_133_);
v_unused_134_ = lean_ctor_get(v_s_83_, 0);
lean_dec(v_unused_134_);
v___x_107_ = v_s_83_;
v_isShared_108_ = v_isSharedCheck_132_;
goto v_resetjp_106_;
}
else
{
lean_dec(v_s_83_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_132_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v_size_x27_111_; lean_object* v___x_112_; lean_object* v_buckets_x27_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_109_ = lean_box(0);
v___x_110_ = lean_unsigned_to_nat(1u);
v_size_x27_111_ = lean_nat_add(v_size_85_, v___x_110_);
lean_dec(v_size_85_);
lean_inc(v_bkt_104_);
v___x_112_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_112_, 0, v_a_84_);
lean_ctor_set(v___x_112_, 1, v___x_109_);
lean_ctor_set(v___x_112_, 2, v_bkt_104_);
v_buckets_x27_113_ = lean_array_uset(v_buckets_86_, v___x_103_, v___x_112_);
v___x_114_ = lean_unsigned_to_nat(4u);
v___x_115_ = lean_nat_mul(v_size_x27_111_, v___x_114_);
v___x_116_ = lean_unsigned_to_nat(3u);
v___x_117_ = lean_nat_div(v___x_115_, v___x_116_);
lean_dec(v___x_115_);
v___x_118_ = lean_array_get_size(v_buckets_x27_113_);
v___x_119_ = lean_nat_dec_le(v___x_117_, v___x_118_);
lean_dec(v___x_117_);
if (v___x_119_ == 0)
{
lean_object* v___f_120_; lean_object* v_val_121_; lean_object* v___x_123_; 
v___f_120_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v_val_121_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v___f_120_, v_buckets_x27_113_);
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 1, v_val_121_);
lean_ctor_set(v___x_107_, 0, v_size_x27_111_);
v___x_123_ = v___x_107_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v_size_x27_111_);
lean_ctor_set(v_reuseFailAlloc_126_, 1, v_val_121_);
v___x_123_ = v_reuseFailAlloc_126_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_124_ = lean_box(v___x_105_);
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v___x_123_);
return v___x_125_;
}
}
else
{
lean_object* v___x_128_; 
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 1, v_buckets_x27_113_);
lean_ctor_set(v___x_107_, 0, v_size_x27_111_);
v___x_128_ = v___x_107_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v_size_x27_111_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_buckets_x27_113_);
v___x_128_ = v_reuseFailAlloc_131_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_129_ = lean_box(v___x_105_);
v___x_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
lean_ctor_set(v___x_130_, 1, v___x_128_);
return v___x_130_;
}
}
}
}
else
{
lean_object* v___x_135_; lean_object* v___x_136_; 
lean_dec(v_a_84_);
v___x_135_ = lean_box(v___x_105_);
v___x_136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_136_, 0, v___x_135_);
lean_ctor_set(v___x_136_, 1, v_s_83_);
return v___x_136_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PtrSet_containsThenInsert(lean_object* v_00_u03b1_137_, lean_object* v_s_138_, lean_object* v_a_139_){
_start:
{
lean_object* v_size_140_; lean_object* v_buckets_141_; lean_object* v___f_142_; lean_object* v___x_143_; size_t v___x_144_; uint64_t v___x_145_; uint64_t v___x_146_; uint64_t v___x_147_; uint64_t v___x_148_; uint64_t v___x_149_; uint64_t v_fold_150_; uint64_t v___x_151_; uint64_t v___x_152_; uint64_t v___x_153_; size_t v___x_154_; size_t v___x_155_; size_t v___x_156_; size_t v___x_157_; size_t v___x_158_; lean_object* v_bkt_159_; uint8_t v___x_160_; 
v_size_140_ = lean_ctor_get(v_s_138_, 0);
v_buckets_141_ = lean_ctor_get(v_s_138_, 1);
v___f_142_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___x_143_ = lean_array_get_size(v_buckets_141_);
v___x_144_ = lean_ptr_addr(v_a_139_);
v___x_145_ = lean_usize_to_uint64(v___x_144_);
v___x_146_ = 11ULL;
v___x_147_ = lean_uint64_mix_hash(v___x_145_, v___x_146_);
v___x_148_ = 32ULL;
v___x_149_ = lean_uint64_shift_right(v___x_147_, v___x_148_);
v_fold_150_ = lean_uint64_xor(v___x_147_, v___x_149_);
v___x_151_ = 16ULL;
v___x_152_ = lean_uint64_shift_right(v_fold_150_, v___x_151_);
v___x_153_ = lean_uint64_xor(v_fold_150_, v___x_152_);
v___x_154_ = lean_uint64_to_usize(v___x_153_);
v___x_155_ = lean_usize_of_nat(v___x_143_);
v___x_156_ = ((size_t)1ULL);
v___x_157_ = lean_usize_sub(v___x_155_, v___x_156_);
v___x_158_ = lean_usize_land(v___x_154_, v___x_157_);
v_bkt_159_ = lean_array_uget_borrowed(v_buckets_141_, v___x_158_);
lean_inc(v_bkt_159_);
lean_inc(v_a_139_);
v___x_160_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v___f_142_, v_a_139_, v_bkt_159_);
if (v___x_160_ == 0)
{
lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_187_; 
lean_inc_ref(v_buckets_141_);
lean_inc(v_size_140_);
v_isSharedCheck_187_ = !lean_is_exclusive(v_s_138_);
if (v_isSharedCheck_187_ == 0)
{
lean_object* v_unused_188_; lean_object* v_unused_189_; 
v_unused_188_ = lean_ctor_get(v_s_138_, 1);
lean_dec(v_unused_188_);
v_unused_189_ = lean_ctor_get(v_s_138_, 0);
lean_dec(v_unused_189_);
v___x_162_ = v_s_138_;
v_isShared_163_ = v_isSharedCheck_187_;
goto v_resetjp_161_;
}
else
{
lean_dec(v_s_138_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_187_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v_size_x27_166_; lean_object* v___x_167_; lean_object* v_buckets_x27_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
v___x_164_ = lean_box(0);
v___x_165_ = lean_unsigned_to_nat(1u);
v_size_x27_166_ = lean_nat_add(v_size_140_, v___x_165_);
lean_dec(v_size_140_);
lean_inc(v_bkt_159_);
v___x_167_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_167_, 0, v_a_139_);
lean_ctor_set(v___x_167_, 1, v___x_164_);
lean_ctor_set(v___x_167_, 2, v_bkt_159_);
v_buckets_x27_168_ = lean_array_uset(v_buckets_141_, v___x_158_, v___x_167_);
v___x_169_ = lean_unsigned_to_nat(4u);
v___x_170_ = lean_nat_mul(v_size_x27_166_, v___x_169_);
v___x_171_ = lean_unsigned_to_nat(3u);
v___x_172_ = lean_nat_div(v___x_170_, v___x_171_);
lean_dec(v___x_170_);
v___x_173_ = lean_array_get_size(v_buckets_x27_168_);
v___x_174_ = lean_nat_dec_le(v___x_172_, v___x_173_);
lean_dec(v___x_172_);
if (v___x_174_ == 0)
{
lean_object* v___f_175_; lean_object* v_val_176_; lean_object* v___x_178_; 
v___f_175_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v_val_176_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v___f_175_, v_buckets_x27_168_);
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 1, v_val_176_);
lean_ctor_set(v___x_162_, 0, v_size_x27_166_);
v___x_178_ = v___x_162_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v_size_x27_166_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v_val_176_);
v___x_178_ = v_reuseFailAlloc_181_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_179_ = lean_box(v___x_160_);
v___x_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_180_, 0, v___x_179_);
lean_ctor_set(v___x_180_, 1, v___x_178_);
return v___x_180_;
}
}
else
{
lean_object* v___x_183_; 
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 1, v_buckets_x27_168_);
lean_ctor_set(v___x_162_, 0, v_size_x27_166_);
v___x_183_ = v___x_162_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v_size_x27_166_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_buckets_x27_168_);
v___x_183_ = v_reuseFailAlloc_186_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_184_ = lean_box(v___x_160_);
v___x_185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_185_, 0, v___x_184_);
lean_ctor_set(v___x_185_, 1, v___x_183_);
return v___x_185_;
}
}
}
}
else
{
lean_object* v___x_190_; lean_object* v___x_191_; 
lean_dec(v_a_139_);
v___x_190_ = lean_box(v___x_160_);
v___x_191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_191_, 0, v___x_190_);
lean_ctor_set(v___x_191_, 1, v_s_138_);
return v___x_191_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkPtrMap___redArg(lean_object* v_capacity_192_){
_start:
{
lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_193_ = lean_unsigned_to_nat(0u);
v___x_194_ = lean_unsigned_to_nat(4u);
v___x_195_ = lean_nat_mul(v_capacity_192_, v___x_194_);
v___x_196_ = lean_unsigned_to_nat(3u);
v___x_197_ = lean_nat_div(v___x_195_, v___x_196_);
lean_dec(v___x_195_);
v___x_198_ = l_Nat_nextPowerOfTwo(v___x_197_);
lean_dec(v___x_197_);
v___x_199_ = lean_box(0);
v___x_200_ = lean_mk_array(v___x_198_, v___x_199_);
v___x_201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_201_, 0, v___x_193_);
lean_ctor_set(v___x_201_, 1, v___x_200_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPtrMap___redArg___boxed(lean_object* v_capacity_202_){
_start:
{
lean_object* v_res_203_; 
v_res_203_ = l_Lean_mkPtrMap___redArg(v_capacity_202_);
lean_dec(v_capacity_202_);
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPtrMap(lean_object* v_00_u03b1_204_, lean_object* v_00_u03b2_205_, lean_object* v_capacity_206_){
_start:
{
lean_object* v___x_207_; 
v___x_207_ = l_Lean_mkPtrMap___redArg(v_capacity_206_);
return v___x_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkPtrMap___boxed(lean_object* v_00_u03b1_208_, lean_object* v_00_u03b2_209_, lean_object* v_capacity_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l_Lean_mkPtrMap(v_00_u03b1_208_, v_00_u03b2_209_, v_capacity_210_);
lean_dec(v_capacity_210_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrMap_insert___redArg(lean_object* v_s_212_, lean_object* v_a_213_, lean_object* v_b_214_){
_start:
{
lean_object* v___f_215_; lean_object* v___f_216_; lean_object* v___x_217_; 
v___f_215_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___f_216_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v___x_217_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_215_, v___f_216_, v_s_212_, v_a_213_, v_b_214_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrMap_insert(lean_object* v_00_u03b1_218_, lean_object* v_00_u03b2_219_, lean_object* v_s_220_, lean_object* v_a_221_, lean_object* v_b_222_){
_start:
{
lean_object* v___f_223_; lean_object* v___f_224_; lean_object* v___x_225_; 
v___f_223_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___f_224_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v___x_225_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_223_, v___f_224_, v_s_220_, v_a_221_, v_b_222_);
return v___x_225_;
}
}
LEAN_EXPORT uint8_t l_Lean_PtrMap_contains___redArg(lean_object* v_s_226_, lean_object* v_a_227_){
_start:
{
lean_object* v___f_228_; lean_object* v___f_229_; uint8_t v___x_230_; 
v___f_228_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___f_229_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v___x_230_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_228_, v___f_229_, v_s_226_, v_a_227_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrMap_contains___redArg___boxed(lean_object* v_s_231_, lean_object* v_a_232_){
_start:
{
uint8_t v_res_233_; lean_object* v_r_234_; 
v_res_233_ = l_Lean_PtrMap_contains___redArg(v_s_231_, v_a_232_);
lean_dec_ref(v_s_231_);
v_r_234_ = lean_box(v_res_233_);
return v_r_234_;
}
}
LEAN_EXPORT uint8_t l_Lean_PtrMap_contains(lean_object* v_00_u03b1_235_, lean_object* v_00_u03b2_236_, lean_object* v_s_237_, lean_object* v_a_238_){
_start:
{
lean_object* v___f_239_; lean_object* v___f_240_; uint8_t v___x_241_; 
v___f_239_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___f_240_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v___x_241_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_239_, v___f_240_, v_s_237_, v_a_238_);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrMap_contains___boxed(lean_object* v_00_u03b1_242_, lean_object* v_00_u03b2_243_, lean_object* v_s_244_, lean_object* v_a_245_){
_start:
{
uint8_t v_res_246_; lean_object* v_r_247_; 
v_res_246_ = l_Lean_PtrMap_contains(v_00_u03b1_242_, v_00_u03b2_243_, v_s_244_, v_a_245_);
lean_dec_ref(v_s_244_);
v_r_247_ = lean_box(v_res_246_);
return v_r_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrMap_find_x3f___redArg(lean_object* v_s_248_, lean_object* v_a_249_){
_start:
{
lean_object* v___f_250_; lean_object* v___f_251_; lean_object* v___x_252_; 
v___f_250_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___f_251_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v___x_252_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_250_, v___f_251_, v_s_248_, v_a_249_);
return v___x_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrMap_find_x3f___redArg___boxed(lean_object* v_s_253_, lean_object* v_a_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l_Lean_PtrMap_find_x3f___redArg(v_s_253_, v_a_254_);
lean_dec_ref(v_s_253_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrMap_find_x3f(lean_object* v_00_u03b1_256_, lean_object* v_00_u03b2_257_, lean_object* v_s_258_, lean_object* v_a_259_){
_start:
{
lean_object* v___f_260_; lean_object* v___f_261_; lean_object* v___x_262_; 
v___f_260_ = ((lean_object*)(l_Lean_instBEqPtr___redArg___closed__0));
v___f_261_ = ((lean_object*)(l_Lean_instHashablePtr___redArg___closed__0));
v___x_262_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_260_, v___f_261_, v_s_258_, v_a_259_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l_Lean_PtrMap_find_x3f___boxed(lean_object* v_00_u03b1_263_, lean_object* v_00_u03b2_264_, lean_object* v_s_265_, lean_object* v_a_266_){
_start:
{
lean_object* v_res_267_; 
v_res_267_ = l_Lean_PtrMap_find_x3f(v_00_u03b1_263_, v_00_u03b2_264_, v_s_265_, v_a_266_);
lean_dec_ref(v_s_265_);
return v_res_267_;
}
}
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashSet_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_PtrSet(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_PtrSet(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Std_Data_HashSet_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_PtrSet(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_PtrSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_PtrSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_PtrSet(builtin);
}
#ifdef __cplusplus
}
#endif
