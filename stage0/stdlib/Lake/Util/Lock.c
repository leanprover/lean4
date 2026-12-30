// Lean compiler output
// Module: Lake.Util.Lock
// Imports: public import Init.System.IO import Init.Data.ToString.Macro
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
lean_object* l_IO_sleep(uint32_t);
lean_object* lean_get_stderr();
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_FS_Stream_putStrLn(lean_object*, lean_object*);
lean_object* l_System_FilePath_parent(lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
uint32_t lean_io_process_get_pid();
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_IO_FS_Handle_putStrLn(lean_object*, lean_object*);
struct lean_results_1 l_IO_FS_createDirAll(lean_object*);
lean_object* l_instToStringString___lam__0___boxed(lean_object*);
struct lean_results_1 l_IO_eprintln___redArg(lean_object*, lean_object*);
lean_object* l_IO_FS_removeFile___boxed(lean_object*, lean_object*);
lean_object* l_instMonadExceptOfEIO___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "warning: waiting for prior `lake build` invocation to finish... (remove '"};
static const lean_object* l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___closed__0 = (const lean_object*)&l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___closed__0_value;
static const lean_string_object l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "' if stuck)"};
static const lean_object* l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___closed__1 = (const lean_object*)&l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_busyAcquireLockFile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_busyAcquireLockFile___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__1___boxed(lean_object*);
static const lean_string_object l_Lake_withLockFile___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "warning: `"};
static const lean_object* l_Lake_withLockFile___redArg___lam__2___closed__0 = (const lean_object*)&l_Lake_withLockFile___redArg___lam__2___closed__0_value;
static const lean_string_object l_Lake_withLockFile___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "` was deleted before the lock was released"};
static const lean_object* l_Lake_withLockFile___redArg___lam__2___closed__1 = (const lean_object*)&l_Lake_withLockFile___redArg___lam__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lake_withLockFile___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__3___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_withLockFile___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_withLockFile___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_withLockFile___redArg___closed__0 = (const lean_object*)&l_Lake_withLockFile___redArg___closed__0_value;
static const lean_closure_object l_Lake_withLockFile___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instToStringString___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_withLockFile___redArg___closed__1 = (const lean_object*)&l_Lake_withLockFile___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_withLockFile(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___lam__0(lean_object* v_lockFile_1_, lean_object* v_____r_2_){
_start:
{
uint8_t v___x_4_; lean_object* v___x_5_; 
v___x_4_ = 2;
v___x_5_ = lean_io_prim_handle_mk(v_lockFile_1_, v___x_4_);
if (lean_ptr_tag(v___x_5_) == 0)
{
lean_object* v_a_6_; uint32_t v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___y_10_; uint8_t v___y_11_; 
v_a_6_ = lean_ctor_get(v___x_5_, 0);
lean_inc(v_a_6_);
lean_dec_ref_known(v___x_5_, 1);
v___x_7_ = lean_io_process_get_pid();
v___x_8_ = lean_uint32_to_nat(v___x_7_);
v___x_9_ = l_Nat_reprFast(v___x_8_);
lean_dec(v___x_8_);
{
struct lean_results_1 _res = l_IO_FS_Handle_putStrLn(v_a_6_, v___x_9_);
v___y_10_ = _res.v0;
v___y_11_ = _res.v1;
}
lean_dec(v_a_6_);
struct lean_results_1 _res = {v___y_10_, v___y_11_};
return _res;
}
else
{
lean_object* v_a_12_; uint8_t v_tag_13_; 
v_a_12_ = lean_ctor_get(v___x_5_, 0);
lean_inc(v_a_12_);
lean_dec_ref_known(v___x_5_, 1);
v_tag_13_ = 1;
struct lean_results_1 _res = {v_a_12_, v_tag_13_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___lam__0___boxed(lean_object* v_lockFile_14_, lean_object* v_____r_15_, lean_object* v___y_16_){
_start:
{
lean_object* v_res_17_; 
{
struct lean_results_1 _res = l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___lam__0(v_lockFile_14_, v_____r_15_);
v_res_17_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_17_, 0, _res.v0);
}
lean_dec_ref(v_lockFile_14_);
return v_res_17_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop(lean_object* v_lockFile_20_, uint8_t v_firstTime_21_){
_start:
{
lean_object* v___y_30_; lean_object* v_a_31_; lean_object* v___y_42_; lean_object* v___x_44_; 
lean_inc_ref(v_lockFile_20_);
v___x_44_ = l_System_FilePath_parent(v_lockFile_20_);
if (!lean_is_scalar(v___x_44_))
{
lean_object* v_val_47_; lean_object* v___x_48_; 
v_val_47_ = lean_ctor_get(v___x_44_, 0);
lean_inc(v_val_47_);
lean_dec_ref_known(v___x_44_, 1);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v_val_47_);
v___x_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_48_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_48_) == 0)
{
lean_object* v_a_49_; lean_object* v___x_50_; 
v_a_49_ = lean_ctor_get(v___x_48_, 0);
lean_inc(v_a_49_);
lean_dec_ref_known(v___x_48_, 1);
{
struct lean_results_1 _res = l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___lam__0(v_lockFile_20_, v_a_49_);
v___x_50_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_50_, 0, _res.v0);
}
v___y_42_ = v___x_50_;
goto v___jp_41_;
}
else
{
lean_object* v_a_51_; 
v_a_51_ = lean_ctor_get(v___x_48_, 0);
lean_inc(v_a_51_);
v___y_30_ = v___x_48_;
v_a_31_ = v_a_51_;
goto v___jp_29_;
}
}
else
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___lam__0(v_lockFile_20_, v___x_45_);
v___x_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_46_, 0, _res.v0);
}
v___y_42_ = v___x_46_;
goto v___jp_41_;
}
v___jp_23_:
{
uint32_t v___x_24_; lean_object* v___x_25_; uint8_t v___x_26_; 
v___x_24_ = 300;
v___x_25_ = l_IO_sleep(v___x_24_);
v___x_26_ = 0;
v_firstTime_21_ = v___x_26_;
goto _start;
}
v___jp_29_:
{
if (lean_obj_tag(v_a_31_) == 0)
{
lean_dec_ref_known(v_a_31_, 2);
lean_dec_ref(v___y_30_);
if (v_firstTime_21_ == 0)
{
goto v___jp_23_;
}
else
{
lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___y_37_; uint8_t v___y_38_; 
v___x_32_ = lean_get_stderr();
v___x_33_ = ((lean_object*)(l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___closed__0));
v___x_34_ = lean_string_append(v___x_33_, v_lockFile_20_);
v___x_35_ = ((lean_object*)(l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___closed__1));
v___x_36_ = lean_string_append(v___x_34_, v___x_35_);
lean_inc_ref(v___x_32_);
{
struct lean_results_1 _res = l_IO_FS_Stream_putStrLn(v___x_32_, v___x_36_);
v___y_37_ = _res.v0;
v___y_38_ = _res.v1;
}
if (v___y_38_ == 0)
{
lean_object* v_flush_39_; lean_object* v___x_40_; 
lean_dec(v___y_37_);
v_flush_39_ = lean_ctor_get(v___x_32_, 0);
lean_inc_ref(v_flush_39_);
lean_dec_ref(v___x_32_);
v___x_40_ = lean_apply_1(v_flush_39_, lean_box(0));
if (lean_ptr_tag(v___x_40_) == 0)
{
lean_dec_ref_known(v___x_40_, 1);
goto v___jp_23_;
}
else
{
lean_dec_ref(v_lockFile_20_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_40_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_40_);
lean_dec_ref(v___x_40_);
return _res;
}
}
else
{
lean_dec_ref(v___x_32_);
lean_dec_ref(v_lockFile_20_);
struct lean_results_1 _res = {v___y_37_, v___y_38_};
return _res;
}
}
}
else
{
lean_dec(v_a_31_);
lean_dec_ref(v_lockFile_20_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_30_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_30_);
lean_dec_ref(v___y_30_);
return _res;
}
}
v___jp_41_:
{
if (lean_ptr_tag(v___y_42_) == 0)
{
lean_dec_ref(v_lockFile_20_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_42_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_42_);
lean_dec_ref(v___y_42_);
return _res;
}
else
{
lean_object* v_a_43_; 
v_a_43_ = lean_ctor_get(v___y_42_, 0);
lean_inc(v_a_43_);
v___y_30_ = v___y_42_;
v_a_31_ = v_a_43_;
goto v___jp_29_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop___boxed(lean_object* v_lockFile_52_, lean_object* v_firstTime_53_, lean_object* v_a_54_){
_start:
{
uint8_t v_firstTime_boxed_55_; lean_object* v_res_56_; 
v_firstTime_boxed_55_ = lean_unbox(v_firstTime_53_);
{
struct lean_results_1 _res = l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop(v_lockFile_52_, v_firstTime_boxed_55_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
return v_res_56_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_busyAcquireLockFile(lean_object* v_lockFile_57_){
_start:
{
uint8_t v___x_59_; 
v___x_59_ = 1;
return l___private_Lake_Util_Lock_0__Lake_busyAcquireLockFile_busyLoop(v_lockFile_57_, v___x_59_);
}
}
LEAN_EXPORT lean_object* l_Lake_busyAcquireLockFile___boxed(lean_object* v_lockFile_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l_Lake_busyAcquireLockFile(v_lockFile_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
return v_res_64_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__0(lean_object* v_act_65_, lean_object* v_____r_66_){
_start:
{
lean_inc(v_act_65_);
return v_act_65_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__0___boxed(lean_object* v_act_67_, lean_object* v_____r_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l_Lake_withLockFile___redArg___lam__0(v_act_67_, v_____r_68_);
lean_dec(v_act_67_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__1(lean_object* v_x_70_){
_start:
{
lean_object* v_fst_71_; 
v_fst_71_ = lean_ctor_get(v_x_70_, 0);
lean_inc(v_fst_71_);
return v_fst_71_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__1___boxed(lean_object* v_x_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = l_Lake_withLockFile___redArg___lam__1(v_x_72_);
lean_dec_ref(v_x_72_);
return v_res_73_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_withLockFile___redArg___lam__2(lean_object* v_lockFile_76_, lean_object* v___f_77_, lean_object* v_x_78_){
_start:
{
if (lean_obj_tag(v_x_78_) == 11)
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; 
lean_dec_ref_known(v_x_78_, 2);
v___x_80_ = ((lean_object*)(l_Lake_withLockFile___redArg___lam__2___closed__0));
v___x_81_ = lean_string_append(v___x_80_, v_lockFile_76_);
v___x_82_ = ((lean_object*)(l_Lake_withLockFile___redArg___lam__2___closed__1));
v___x_83_ = lean_string_append(v___x_81_, v___x_82_);
return l_IO_eprintln___redArg(v___f_77_, v___x_83_);
}
else
{
uint8_t v_tag_86_; 
lean_dec_ref(v___f_77_);
v_tag_86_ = 1;
struct lean_results_1 _res = {v_x_78_, v_tag_86_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__2___boxed(lean_object* v_lockFile_87_, lean_object* v___f_88_, lean_object* v_x_89_, lean_object* v___y_90_){
_start:
{
lean_object* v_res_91_; 
{
struct lean_results_1 _res = l_Lake_withLockFile___redArg___lam__2(v_lockFile_87_, v___f_88_, v_x_89_);
v_res_91_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_91_, 0, _res.v0);
}
lean_dec_ref(v_lockFile_87_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__3(lean_object* v___x_92_, lean_object* v_x_93_){
_start:
{
lean_inc(v___x_92_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg___lam__3___boxed(lean_object* v___x_94_, lean_object* v_x_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l_Lake_withLockFile___redArg___lam__3(v___x_94_, v_x_95_);
lean_dec(v_x_95_);
lean_dec(v___x_94_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLockFile___redArg(lean_object* v_inst_99_, lean_object* v_inst_100_, lean_object* v_inst_101_, lean_object* v_lockFile_102_, lean_object* v_act_103_){
_start:
{
lean_object* v_toApplicative_104_; lean_object* v_toFunctor_105_; lean_object* v_toBind_106_; lean_object* v_map_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___f_110_; lean_object* v___f_111_; lean_object* v___f_112_; lean_object* v___f_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v_this_116_; lean_object* v___x_117_; lean_object* v___f_118_; lean_object* v_y_119_; lean_object* v___x_120_; 
v_toApplicative_104_ = lean_ctor_get(v_inst_99_, 0);
v_toFunctor_105_ = lean_ctor_get(v_toApplicative_104_, 0);
lean_inc_ref(v_toFunctor_105_);
v_toBind_106_ = lean_ctor_get(v_inst_99_, 1);
lean_inc(v_toBind_106_);
lean_dec_ref(v_inst_99_);
v_map_107_ = lean_ctor_get(v_toFunctor_105_, 0);
lean_inc(v_map_107_);
lean_dec_ref(v_toFunctor_105_);
lean_inc_ref_n(v_lockFile_102_, 2);
v___x_108_ = lean_alloc_closure((void*)(l_Lake_busyAcquireLockFile___boxed), 2, 1);
lean_closure_set(v___x_108_, 0, v_lockFile_102_);
lean_inc(v_inst_101_);
v___x_109_ = lean_apply_2(v_inst_101_, lean_box(0), v___x_108_);
v___f_110_ = lean_alloc_closure((void*)(l_Lake_withLockFile___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_110_, 0, v_act_103_);
v___f_111_ = ((lean_object*)(l_Lake_withLockFile___redArg___closed__0));
v___f_112_ = ((lean_object*)(l_Lake_withLockFile___redArg___closed__1));
v___f_113_ = lean_alloc_closure((void*)(l_Lake_withLockFile___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_113_, 0, v_lockFile_102_);
lean_closure_set(v___f_113_, 1, v___f_112_);
v___x_114_ = lean_apply_4(v_toBind_106_, lean_box(0), lean_box(0), v___x_109_, v___f_110_);
v___x_115_ = lean_alloc_closure((void*)(l_IO_FS_removeFile___boxed), 2, 1);
lean_closure_set(v___x_115_, 0, v_lockFile_102_);
v_this_116_ = lean_alloc_closure((void*)(l_instMonadExceptOfEIO___aux__3___boxed), 5, 4);
lean_closure_set(v_this_116_, 0, lean_box(0));
lean_closure_set(v_this_116_, 1, lean_box(0));
lean_closure_set(v_this_116_, 2, v___x_115_);
lean_closure_set(v_this_116_, 3, v___f_113_);
v___x_117_ = lean_apply_2(v_inst_101_, lean_box(0), v_this_116_);
v___f_118_ = lean_alloc_closure((void*)(l_Lake_withLockFile___redArg___lam__3___boxed), 2, 1);
lean_closure_set(v___f_118_, 0, v___x_117_);
v_y_119_ = lean_apply_4(v_inst_100_, lean_box(0), lean_box(0), v___x_114_, v___f_118_);
v___x_120_ = lean_apply_4(v_map_107_, lean_box(0), lean_box(0), v___f_111_, v_y_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_Lake_withLockFile(lean_object* v_m_121_, lean_object* v_00_u03b1_122_, lean_object* v_inst_123_, lean_object* v_inst_124_, lean_object* v_inst_125_, lean_object* v_lockFile_126_, lean_object* v_act_127_){
_start:
{
lean_object* v_toApplicative_128_; lean_object* v_toFunctor_129_; lean_object* v_toBind_130_; lean_object* v_map_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___f_134_; lean_object* v___f_135_; lean_object* v___f_136_; lean_object* v___f_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v_this_140_; lean_object* v___x_141_; lean_object* v___f_142_; lean_object* v_y_143_; lean_object* v___x_144_; 
v_toApplicative_128_ = lean_ctor_get(v_inst_123_, 0);
v_toFunctor_129_ = lean_ctor_get(v_toApplicative_128_, 0);
lean_inc_ref(v_toFunctor_129_);
v_toBind_130_ = lean_ctor_get(v_inst_123_, 1);
lean_inc(v_toBind_130_);
lean_dec_ref(v_inst_123_);
v_map_131_ = lean_ctor_get(v_toFunctor_129_, 0);
lean_inc(v_map_131_);
lean_dec_ref(v_toFunctor_129_);
lean_inc_ref_n(v_lockFile_126_, 2);
v___x_132_ = lean_alloc_closure((void*)(l_Lake_busyAcquireLockFile___boxed), 2, 1);
lean_closure_set(v___x_132_, 0, v_lockFile_126_);
lean_inc(v_inst_125_);
v___x_133_ = lean_apply_2(v_inst_125_, lean_box(0), v___x_132_);
v___f_134_ = lean_alloc_closure((void*)(l_Lake_withLockFile___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_134_, 0, v_act_127_);
v___f_135_ = ((lean_object*)(l_Lake_withLockFile___redArg___closed__0));
v___f_136_ = ((lean_object*)(l_Lake_withLockFile___redArg___closed__1));
v___f_137_ = lean_alloc_closure((void*)(l_Lake_withLockFile___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_137_, 0, v_lockFile_126_);
lean_closure_set(v___f_137_, 1, v___f_136_);
v___x_138_ = lean_apply_4(v_toBind_130_, lean_box(0), lean_box(0), v___x_133_, v___f_134_);
v___x_139_ = lean_alloc_closure((void*)(l_IO_FS_removeFile___boxed), 2, 1);
lean_closure_set(v___x_139_, 0, v_lockFile_126_);
v_this_140_ = lean_alloc_closure((void*)(l_instMonadExceptOfEIO___aux__3___boxed), 5, 4);
lean_closure_set(v_this_140_, 0, lean_box(0));
lean_closure_set(v_this_140_, 1, lean_box(0));
lean_closure_set(v_this_140_, 2, v___x_139_);
lean_closure_set(v_this_140_, 3, v___f_137_);
v___x_141_ = lean_apply_2(v_inst_125_, lean_box(0), v_this_140_);
v___f_142_ = lean_alloc_closure((void*)(l_Lake_withLockFile___redArg___lam__3___boxed), 2, 1);
lean_closure_set(v___f_142_, 0, v___x_141_);
v_y_143_ = lean_apply_4(v_inst_124_, lean_box(0), lean_box(0), v___x_138_, v___f_142_);
v___x_144_ = lean_apply_4(v_map_131_, lean_box(0), lean_box(0), v___f_135_, v_y_143_);
return v___x_144_;
}
}
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Util_Lock(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Util_Lock(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Util_Lock(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Lock(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Util_Lock(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Util_Lock(builtin);
}
#ifdef __cplusplus
}
#endif
