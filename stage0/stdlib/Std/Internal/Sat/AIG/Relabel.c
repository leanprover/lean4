// Lean compiler output
// Module: Std.Internal.Sat.AIG.Relabel
// Imports: public import Std.Internal.Sat.AIG.Lemmas import Init.ByCases import Init.Omega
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
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_relabel___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_relabel(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Std_Internal_Sat_AIG_relabel___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__0_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_relabel___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__1_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_relabel___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__2_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_relabel___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__3_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_relabel___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___closed__4 = (const lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__4_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_relabel___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___closed__5 = (const lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__5_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_relabel___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___closed__6 = (const lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__6_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_relabel___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__0_value),((lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__1_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___closed__7 = (const lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__7_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_relabel___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__7_value),((lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__2_value),((lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__3_value),((lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__4_value),((lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__5_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___closed__8 = (const lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__8_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_relabel___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__8_value),((lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__6_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___closed__9 = (const lean_object*)&l_Std_Internal_Sat_AIG_relabel___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_relabel___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_relabel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_relabel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Entrypoint_relabel___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Entrypoint_relabel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Entrypoint_relabel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_relabel___redArg(lean_object* v_r_1_, lean_object* v_decl_2_){
_start:
{
switch(lean_obj_tag(v_decl_2_))
{
case 0:
{
lean_object* v___x_3_; 
lean_dec(v_r_1_);
v___x_3_ = lean_box(0);
return v___x_3_;
}
case 1:
{
lean_object* v_idx_4_; lean_object* v___x_6_; uint8_t v_isShared_7_; uint8_t v_isSharedCheck_12_; 
v_idx_4_ = lean_ctor_get(v_decl_2_, 0);
v_isSharedCheck_12_ = !lean_is_exclusive(v_decl_2_);
if (v_isSharedCheck_12_ == 0)
{
v___x_6_ = v_decl_2_;
v_isShared_7_ = v_isSharedCheck_12_;
goto v_resetjp_5_;
}
else
{
lean_inc(v_idx_4_);
lean_dec(v_decl_2_);
v___x_6_ = lean_box(0);
v_isShared_7_ = v_isSharedCheck_12_;
goto v_resetjp_5_;
}
v_resetjp_5_:
{
lean_object* v___x_8_; lean_object* v___x_10_; 
v___x_8_ = lean_apply_1(v_r_1_, v_idx_4_);
if (v_isShared_7_ == 0)
{
lean_ctor_set(v___x_6_, 0, v___x_8_);
v___x_10_ = v___x_6_;
goto v_reusejp_9_;
}
else
{
lean_object* v_reuseFailAlloc_11_; 
v_reuseFailAlloc_11_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_11_, 0, v___x_8_);
v___x_10_ = v_reuseFailAlloc_11_;
goto v_reusejp_9_;
}
v_reusejp_9_:
{
return v___x_10_;
}
}
}
case 2:
{
lean_object* v_l_13_; lean_object* v_r_14_; lean_object* v___x_16_; uint8_t v_isShared_17_; uint8_t v_isSharedCheck_21_; 
lean_dec(v_r_1_);
v_l_13_ = lean_ctor_get(v_decl_2_, 0);
v_r_14_ = lean_ctor_get(v_decl_2_, 1);
v_isSharedCheck_21_ = !lean_is_exclusive(v_decl_2_);
if (v_isSharedCheck_21_ == 0)
{
v___x_16_ = v_decl_2_;
v_isShared_17_ = v_isSharedCheck_21_;
goto v_resetjp_15_;
}
else
{
lean_inc(v_r_14_);
lean_inc(v_l_13_);
lean_dec(v_decl_2_);
v___x_16_ = lean_box(0);
v_isShared_17_ = v_isSharedCheck_21_;
goto v_resetjp_15_;
}
v_resetjp_15_:
{
lean_object* v___x_19_; 
if (v_isShared_17_ == 0)
{
v___x_19_ = v___x_16_;
goto v_reusejp_18_;
}
else
{
lean_object* v_reuseFailAlloc_20_; 
v_reuseFailAlloc_20_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_20_, 0, v_l_13_);
lean_ctor_set(v_reuseFailAlloc_20_, 1, v_r_14_);
v___x_19_ = v_reuseFailAlloc_20_;
goto v_reusejp_18_;
}
v_reusejp_18_:
{
return v___x_19_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_relabel(lean_object* v_00_u03b1_22_, lean_object* v_00_u03b2_23_, lean_object* v_r_24_, lean_object* v_decl_25_){
_start:
{
lean_object* v___x_26_; 
v___x_26_ = l_Std_Internal_Sat_AIG_Decl_relabel___redArg(v_r_24_, v_decl_25_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_relabel___redArg___lam__0(lean_object* v_r_27_, lean_object* v_x_28_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = l_Std_Internal_Sat_AIG_Decl_relabel___redArg(v_r_27_, v_x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_relabel___redArg(lean_object* v_inst_49_, lean_object* v_inst_50_, lean_object* v_r_51_, lean_object* v_aig_52_){
_start:
{
lean_object* v_decls_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_66_; 
v_decls_53_ = lean_ctor_get(v_aig_52_, 0);
v_isSharedCheck_66_ = !lean_is_exclusive(v_aig_52_);
if (v_isSharedCheck_66_ == 0)
{
lean_object* v_unused_67_; 
v_unused_67_ = lean_ctor_get(v_aig_52_, 1);
lean_dec(v_unused_67_);
v___x_55_ = v_aig_52_;
v_isShared_56_ = v_isSharedCheck_66_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_decls_53_);
lean_dec(v_aig_52_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_66_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v___f_57_; lean_object* v___x_58_; size_t v_sz_59_; size_t v___x_60_; lean_object* v_decls_61_; lean_object* v___x_62_; lean_object* v___x_64_; 
v___f_57_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_relabel___redArg___lam__0), 2, 1);
lean_closure_set(v___f_57_, 0, v_r_51_);
v___x_58_ = ((lean_object*)(l_Std_Internal_Sat_AIG_relabel___redArg___closed__9));
v_sz_59_ = lean_array_size(v_decls_53_);
v___x_60_ = ((size_t)0ULL);
v_decls_61_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_58_, v___f_57_, v_sz_59_, v___x_60_, v_decls_53_);
v___x_62_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg(v_inst_49_, v_inst_50_, v_decls_61_);
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 1, v___x_62_);
lean_ctor_set(v___x_55_, 0, v_decls_61_);
v___x_64_ = v___x_55_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v_decls_61_);
lean_ctor_set(v_reuseFailAlloc_65_, 1, v___x_62_);
v___x_64_ = v_reuseFailAlloc_65_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
return v___x_64_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_relabel(lean_object* v_00_u03b1_68_, lean_object* v_inst_69_, lean_object* v_inst_70_, lean_object* v_00_u03b2_71_, lean_object* v_inst_72_, lean_object* v_inst_73_, lean_object* v_r_74_, lean_object* v_aig_75_, lean_object* v_hinj_76_){
_start:
{
lean_object* v___x_77_; 
v___x_77_ = l_Std_Internal_Sat_AIG_relabel___redArg(v_inst_72_, v_inst_73_, v_r_74_, v_aig_75_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_relabel___boxed(lean_object* v_00_u03b1_78_, lean_object* v_inst_79_, lean_object* v_inst_80_, lean_object* v_00_u03b2_81_, lean_object* v_inst_82_, lean_object* v_inst_83_, lean_object* v_r_84_, lean_object* v_aig_85_, lean_object* v_hinj_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = l_Std_Internal_Sat_AIG_relabel(v_00_u03b1_78_, v_inst_79_, v_inst_80_, v_00_u03b2_81_, v_inst_82_, v_inst_83_, v_r_84_, v_aig_85_, v_hinj_86_);
lean_dec_ref(v_inst_80_);
lean_dec_ref(v_inst_79_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Entrypoint_relabel___redArg(lean_object* v_inst_88_, lean_object* v_inst_89_, lean_object* v_r_90_, lean_object* v_entry_91_){
_start:
{
lean_object* v_ref_92_; lean_object* v_aig_93_; lean_object* v___x_95_; uint8_t v_isShared_96_; uint8_t v_isSharedCheck_110_; 
v_ref_92_ = lean_ctor_get(v_entry_91_, 1);
v_aig_93_ = lean_ctor_get(v_entry_91_, 0);
v_isSharedCheck_110_ = !lean_is_exclusive(v_entry_91_);
if (v_isSharedCheck_110_ == 0)
{
v___x_95_ = v_entry_91_;
v_isShared_96_ = v_isSharedCheck_110_;
goto v_resetjp_94_;
}
else
{
lean_inc(v_ref_92_);
lean_inc(v_aig_93_);
lean_dec(v_entry_91_);
v___x_95_ = lean_box(0);
v_isShared_96_ = v_isSharedCheck_110_;
goto v_resetjp_94_;
}
v_resetjp_94_:
{
lean_object* v_gate_97_; uint8_t v_invert_98_; lean_object* v___x_100_; uint8_t v_isShared_101_; uint8_t v_isSharedCheck_109_; 
v_gate_97_ = lean_ctor_get(v_ref_92_, 0);
v_invert_98_ = lean_ctor_get_uint8(v_ref_92_, sizeof(void*)*1);
v_isSharedCheck_109_ = !lean_is_exclusive(v_ref_92_);
if (v_isSharedCheck_109_ == 0)
{
v___x_100_ = v_ref_92_;
v_isShared_101_ = v_isSharedCheck_109_;
goto v_resetjp_99_;
}
else
{
lean_inc(v_gate_97_);
lean_dec(v_ref_92_);
v___x_100_ = lean_box(0);
v_isShared_101_ = v_isSharedCheck_109_;
goto v_resetjp_99_;
}
v_resetjp_99_:
{
lean_object* v___x_102_; lean_object* v___x_104_; 
v___x_102_ = l_Std_Internal_Sat_AIG_relabel___redArg(v_inst_88_, v_inst_89_, v_r_90_, v_aig_93_);
if (v_isShared_101_ == 0)
{
v___x_104_ = v___x_100_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_108_; 
v_reuseFailAlloc_108_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_108_, 0, v_gate_97_);
lean_ctor_set_uint8(v_reuseFailAlloc_108_, sizeof(void*)*1, v_invert_98_);
v___x_104_ = v_reuseFailAlloc_108_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
lean_object* v___x_106_; 
if (v_isShared_96_ == 0)
{
lean_ctor_set(v___x_95_, 1, v___x_104_);
lean_ctor_set(v___x_95_, 0, v___x_102_);
v___x_106_ = v___x_95_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v___x_102_);
lean_ctor_set(v_reuseFailAlloc_107_, 1, v___x_104_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
return v___x_106_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Entrypoint_relabel(lean_object* v_00_u03b1_111_, lean_object* v_inst_112_, lean_object* v_inst_113_, lean_object* v_00_u03b2_114_, lean_object* v_inst_115_, lean_object* v_inst_116_, lean_object* v_r_117_, lean_object* v_entry_118_, lean_object* v_hinj_119_){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = l_Std_Internal_Sat_AIG_Entrypoint_relabel___redArg(v_inst_115_, v_inst_116_, v_r_117_, v_entry_118_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Entrypoint_relabel___boxed(lean_object* v_00_u03b1_121_, lean_object* v_inst_122_, lean_object* v_inst_123_, lean_object* v_00_u03b2_124_, lean_object* v_inst_125_, lean_object* v_inst_126_, lean_object* v_r_127_, lean_object* v_entry_128_, lean_object* v_hinj_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_Std_Internal_Sat_AIG_Entrypoint_relabel(v_00_u03b1_121_, v_inst_122_, v_inst_123_, v_00_u03b2_124_, v_inst_125_, v_inst_126_, v_r_127_, v_entry_128_, v_hinj_129_);
lean_dec_ref(v_inst_123_);
lean_dec_ref(v_inst_122_);
return v_res_130_;
}
}
lean_object* runtime_initialize_Std_Internal_Sat_AIG_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Internal_Sat_AIG_Relabel(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Internal_Sat_AIG_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Internal_Sat_AIG_Relabel(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Internal_Sat_AIG_Lemmas(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Internal_Sat_AIG_Relabel(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Internal_Sat_AIG_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Sat_AIG_Relabel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Internal_Sat_AIG_Relabel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Internal_Sat_AIG_Relabel(builtin);
}
#ifdef __cplusplus
}
#endif
