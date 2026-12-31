// Lean compiler output
// Module: Lake.Util.IO
// Imports: public import Init.System.IO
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
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_rewind(lean_object*);
lean_object* lean_io_prim_handle_truncate(lean_object*);
lean_object* lean_io_prim_handle_write(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_flush(lean_object*);
lean_object* lean_io_rename_if_new(lean_object*, lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
lean_object* lean_io_remove_file(lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
lean_object* lean_io_prim_handle_lock(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_FS_Handle_readBinToEnd(lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
lean_object* lean_io_realpath(lean_object*);
lean_object* l_System_FilePath_normalize(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_IO_FS_DirEntry_path(lean_object*);
lean_object* lean_io_symlink_metadata(lean_object*);
uint8_t l_IO_FS_instBEqFileType_beq(uint8_t, uint8_t);
lean_object* lean_io_read_dir(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_io_remove_dir(lean_object*);
struct lean_results_1 l_IO_FS_readBinFile(lean_object*);
struct lean_results_1 l_IO_FS_writeBinFile(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_put_str(lean_object*, lean_object*);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
uint8_t l_System_FilePath_isDir(lean_object*);
struct lean_results_1 l_IO_FS_createDirAll(lean_object*);
lean_object* l_System_FilePath_parent(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_createParentDirs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_createParentDirs___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_removeFileIfExists(lean_object*);
LEAN_EXPORT lean_object* l_Lake_removeFileIfExists___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_writeFileIfNew(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_writeFileIfNew___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_writeBinFileIfNew(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_writeBinFileIfNew___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Util_IO_0__Lake_publishFileIfNew(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_IO_0__Lake_publishFileIfNew___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_writeBinFileAtomicIfNew___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "part.tmp"};
static const lean_object* l_Lake_writeBinFileAtomicIfNew___closed__0 = (const lean_object*)&l_Lake_writeBinFileAtomicIfNew___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_writeBinFileAtomicIfNew(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_writeBinFileAtomicIfNew___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_removeDirAllIfExists_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_removeDirAllIfExists(lean_object*);
LEAN_EXPORT lean_object* l_Lake_removeDirAllIfExists___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_removeDirAllIfExists_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_copyFile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_copyFile___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_copyDirAll_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_copyDirAll(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_copyDirAll___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_copyDirAll_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_resolvePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_resolvePath___closed__0 = (const lean_object*)&l_Lake_resolvePath___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_resolvePath(lean_object*);
LEAN_EXPORT lean_object* l_Lake_resolvePath___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_resolvePath_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_resolvePath_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_createParentDirs(lean_object* v_path_1_){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = l_System_FilePath_parent(v_path_1_);
if (!lean_is_scalar(v___x_3_))
{
lean_object* v_val_6_; 
v_val_6_ = lean_ctor_get(v___x_3_, 0);
lean_inc(v_val_6_);
lean_dec_ref_known(v___x_3_, 1);
return l_IO_FS_createDirAll(v_val_6_);
}
else
{
lean_object* v___x_4_; uint8_t v_tag_5_; 
v___x_4_ = lean_box(0);
v_tag_5_ = 0;
struct lean_results_1 _res = {v___x_4_, v_tag_5_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_createParentDirs___boxed(lean_object* v_path_9_, lean_object* v_a_10_){
_start:
{
lean_object* v_res_11_; 
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_path_9_);
v_res_11_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_11_, 0, _res.v0);
}
return v_res_11_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_removeFileIfExists(lean_object* v_path_12_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = lean_io_remove_file(v_path_12_);
if (lean_ptr_tag(v___x_14_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_14_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_14_);
lean_dec_ref(v___x_14_);
return _res;
}
else
{
lean_object* v_a_15_; 
v_a_15_ = lean_ctor_get(v___x_14_, 0);
if (lean_obj_tag(v_a_15_) == 11)
{
lean_object* v___x_16_; uint8_t v_tag_17_; 
lean_dec_ref_known(v___x_14_, 1);
v___x_16_ = lean_box(0);
v_tag_17_ = 0;
struct lean_results_1 _res = {v___x_16_, v_tag_17_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_14_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_14_);
lean_dec_ref(v___x_14_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_removeFileIfExists___boxed(lean_object* v_path_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v_path_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_path_18_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_writeFileIfNew(lean_object* v_path_21_, lean_object* v_content_22_){
_start:
{
uint8_t v___x_24_; lean_object* v___x_25_; 
v___x_24_ = 2;
v___x_25_ = lean_io_prim_handle_mk(v_path_21_, v___x_24_);
if (lean_ptr_tag(v___x_25_) == 0)
{
lean_object* v_a_26_; lean_object* v___x_27_; 
v_a_26_ = lean_ctor_get(v___x_25_, 0);
lean_inc(v_a_26_);
lean_dec_ref_known(v___x_25_, 1);
v___x_27_ = lean_io_prim_handle_put_str(v_a_26_, v_content_22_);
lean_dec(v_a_26_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_27_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_27_);
lean_dec_ref(v___x_27_);
return _res;
}
else
{
lean_object* v_a_28_; 
v_a_28_ = lean_ctor_get(v___x_25_, 0);
lean_inc(v_a_28_);
lean_dec_ref_known(v___x_25_, 1);
if (lean_obj_tag(v_a_28_) == 0)
{
lean_object* v___x_29_; uint8_t v_tag_30_; 
lean_dec_ref_known(v_a_28_, 2);
v___x_29_ = lean_box(0);
v_tag_30_ = 0;
struct lean_results_1 _res = {v___x_29_, v_tag_30_};
return _res;
}
else
{
uint8_t v_tag_31_; 
v_tag_31_ = 1;
struct lean_results_1 _res = {v_a_28_, v_tag_31_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_writeFileIfNew___boxed(lean_object* v_path_32_, lean_object* v_content_33_, lean_object* v_a_34_){
_start:
{
lean_object* v_res_35_; 
{
struct lean_results_1 _res = l_Lake_writeFileIfNew(v_path_32_, v_content_33_);
v_res_35_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_35_, 0, _res.v0);
}
lean_dec_ref(v_content_33_);
lean_dec_ref(v_path_32_);
return v_res_35_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_writeBinFileIfNew(lean_object* v_path_36_, lean_object* v_content_37_){
_start:
{
uint8_t v___x_39_; lean_object* v___x_40_; 
v___x_39_ = 2;
v___x_40_ = lean_io_prim_handle_mk(v_path_36_, v___x_39_);
if (lean_ptr_tag(v___x_40_) == 0)
{
lean_object* v_a_41_; lean_object* v___x_42_; 
v_a_41_ = lean_ctor_get(v___x_40_, 0);
lean_inc(v_a_41_);
lean_dec_ref_known(v___x_40_, 1);
v___x_42_ = lean_io_prim_handle_write(v_a_41_, v_content_37_);
lean_dec(v_a_41_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_42_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_42_);
lean_dec_ref(v___x_42_);
return _res;
}
else
{
lean_object* v_a_43_; 
v_a_43_ = lean_ctor_get(v___x_40_, 0);
lean_inc(v_a_43_);
lean_dec_ref_known(v___x_40_, 1);
if (lean_obj_tag(v_a_43_) == 0)
{
lean_object* v___x_44_; uint8_t v_tag_45_; 
lean_dec_ref_known(v_a_43_, 2);
v___x_44_ = lean_box(0);
v_tag_45_ = 0;
struct lean_results_1 _res = {v___x_44_, v_tag_45_};
return _res;
}
else
{
uint8_t v_tag_46_; 
v_tag_46_ = 1;
struct lean_results_1 _res = {v_a_43_, v_tag_46_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_writeBinFileIfNew___boxed(lean_object* v_path_47_, lean_object* v_content_48_, lean_object* v_a_49_){
_start:
{
lean_object* v_res_50_; 
{
struct lean_results_1 _res = l_Lake_writeBinFileIfNew(v_path_47_, v_content_48_);
v_res_50_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_50_, 0, _res.v0);
}
lean_dec_ref(v_content_48_);
lean_dec_ref(v_path_47_);
return v_res_50_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Util_IO_0__Lake_publishFileIfNew(lean_object* v_src_51_, lean_object* v_dst_52_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = lean_io_rename_if_new(v_src_51_, v_dst_52_);
if (lean_ptr_tag(v___x_54_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_54_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_54_);
lean_dec_ref(v___x_54_);
return _res;
}
else
{
lean_object* v_a_55_; uint8_t v___x_56_; 
v_a_55_ = lean_ctor_get(v___x_54_, 0);
lean_inc(v_a_55_);
lean_dec_ref_known(v___x_54_, 1);
v___x_56_ = l_System_FilePath_pathExists(v_dst_52_);
if (v___x_56_ == 0)
{
uint8_t v_tag_57_; 
v_tag_57_ = 1;
struct lean_results_1 _res = {v_a_55_, v_tag_57_};
return _res;
}
else
{
lean_object* v___x_58_; 
lean_dec(v_a_55_);
v___x_58_ = lean_io_remove_file(v_src_51_);
if (lean_ptr_tag(v___x_58_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_58_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_58_);
lean_dec_ref(v___x_58_);
return _res;
}
else
{
lean_object* v___x_59_; uint8_t v_tag_60_; 
lean_dec_ref_known(v___x_58_, 1);
v___x_59_ = lean_box(0);
v_tag_60_ = 0;
struct lean_results_1 _res = {v___x_59_, v_tag_60_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_IO_0__Lake_publishFileIfNew___boxed(lean_object* v_src_61_, lean_object* v_dst_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l___private_Lake_Util_IO_0__Lake_publishFileIfNew(v_src_61_, v_dst_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec_ref(v_dst_62_);
lean_dec_ref(v_src_61_);
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_writeBinFileAtomicIfNew(lean_object* v_path_66_, lean_object* v_content_67_){
_start:
{
lean_object* v___x_69_; lean_object* v_tmpFile_70_; lean_object* v___y_72_; uint8_t v___x_97_; lean_object* v___x_98_; 
v___x_69_ = ((lean_object*)(l_Lake_writeBinFileAtomicIfNew___closed__0));
lean_inc_ref(v_path_66_);
v_tmpFile_70_ = l_System_FilePath_addExtension(v_path_66_, v___x_69_);
v___x_97_ = 2;
v___x_98_ = lean_io_prim_handle_mk(v_tmpFile_70_, v___x_97_);
lean_dec_ref(v___x_98_);
goto v___jp_79_;
v___jp_71_:
{
lean_object* v___x_73_; 
v___x_73_ = lean_io_prim_handle_rewind(v___y_72_);
if (lean_ptr_tag(v___x_73_) == 0)
{
lean_object* v___x_74_; 
lean_dec_ref_known(v___x_73_, 1);
v___x_74_ = lean_io_prim_handle_truncate(v___y_72_);
if (lean_ptr_tag(v___x_74_) == 0)
{
lean_object* v___x_75_; 
lean_dec_ref_known(v___x_74_, 1);
v___x_75_ = lean_io_prim_handle_write(v___y_72_, v_content_67_);
if (lean_ptr_tag(v___x_75_) == 0)
{
lean_object* v___x_76_; 
lean_dec_ref_known(v___x_75_, 1);
v___x_76_ = lean_io_prim_handle_flush(v___y_72_);
lean_dec(v___y_72_);
if (lean_ptr_tag(v___x_76_) == 0)
{
lean_object* v___y_77_; uint8_t v___y_78_; 
lean_dec_ref_known(v___x_76_, 1);
{
struct lean_results_1 _res = l___private_Lake_Util_IO_0__Lake_publishFileIfNew(v_tmpFile_70_, v_path_66_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
lean_dec_ref(v_path_66_);
lean_dec_ref(v_tmpFile_70_);
struct lean_results_1 _res = {v___y_77_, v___y_78_};
return _res;
}
else
{
lean_dec_ref(v_tmpFile_70_);
lean_dec_ref(v_path_66_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_76_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_76_);
lean_dec_ref(v___x_76_);
return _res;
}
}
else
{
lean_dec(v___y_72_);
lean_dec_ref(v_tmpFile_70_);
lean_dec_ref(v_path_66_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_75_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_75_);
lean_dec_ref(v___x_75_);
return _res;
}
}
else
{
lean_dec(v___y_72_);
lean_dec_ref(v_tmpFile_70_);
lean_dec_ref(v_path_66_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_74_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_74_);
lean_dec_ref(v___x_74_);
return _res;
}
}
else
{
lean_dec(v___y_72_);
lean_dec_ref(v_tmpFile_70_);
lean_dec_ref(v_path_66_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_73_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_73_);
lean_dec_ref(v___x_73_);
return _res;
}
}
v___jp_79_:
{
uint8_t v___x_80_; lean_object* v___x_81_; 
v___x_80_ = 3;
v___x_81_ = lean_io_prim_handle_mk(v_tmpFile_70_, v___x_80_);
if (lean_ptr_tag(v___x_81_) == 0)
{
lean_object* v_a_82_; uint8_t v___x_83_; lean_object* v___x_84_; 
v_a_82_ = lean_ctor_get(v___x_81_, 0);
lean_inc(v_a_82_);
lean_dec_ref_known(v___x_81_, 1);
v___x_83_ = 1;
v___x_84_ = lean_io_prim_handle_lock(v_a_82_, v___x_83_);
if (lean_ptr_tag(v___x_84_) == 0)
{
uint8_t v___x_85_; 
lean_dec_ref_known(v___x_84_, 1);
v___x_85_ = l_System_FilePath_pathExists(v_path_66_);
if (v___x_85_ == 0)
{
lean_object* v___x_86_; 
v___x_86_ = lean_io_prim_handle_rewind(v_a_82_);
if (lean_ptr_tag(v___x_86_) == 0)
{
lean_object* v___y_87_; uint8_t v___y_88_; 
lean_dec_ref_known(v___x_86_, 1);
{
struct lean_results_1 _res = l_IO_FS_Handle_readBinToEnd(v_a_82_);
v___y_87_ = _res.v0;
v___y_88_ = _res.v1;
}
if (v___y_88_ == 0)
{
uint8_t v___x_89_; 
v___x_89_ = lean_sarray_dec_eq(v___y_87_, v_content_67_);
lean_dec(v___y_87_);
if (v___x_89_ == 0)
{
v___y_72_ = v_a_82_;
goto v___jp_71_;
}
else
{
lean_object* v___y_90_; uint8_t v___y_91_; 
lean_dec(v_a_82_);
{
struct lean_results_1 _res = l___private_Lake_Util_IO_0__Lake_publishFileIfNew(v_tmpFile_70_, v_path_66_);
v___y_90_ = _res.v0;
v___y_91_ = _res.v1;
}
lean_dec_ref(v_path_66_);
lean_dec_ref(v_tmpFile_70_);
struct lean_results_1 _res = {v___y_90_, v___y_91_};
return _res;
}
}
else
{
lean_dec(v___y_87_);
v___y_72_ = v_a_82_;
goto v___jp_71_;
}
}
else
{
lean_dec(v_a_82_);
lean_dec_ref(v_tmpFile_70_);
lean_dec_ref(v_path_66_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_86_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_86_);
lean_dec_ref(v___x_86_);
return _res;
}
}
else
{
lean_object* v___x_92_; 
lean_dec(v_a_82_);
lean_dec_ref(v_path_66_);
v___x_92_ = lean_io_remove_file(v_tmpFile_70_);
lean_dec_ref(v_tmpFile_70_);
if (lean_ptr_tag(v___x_92_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_92_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_92_);
lean_dec_ref(v___x_92_);
return _res;
}
else
{
lean_object* v___x_93_; uint8_t v_tag_94_; 
lean_dec_ref_known(v___x_92_, 1);
v___x_93_ = lean_box(0);
v_tag_94_ = 0;
struct lean_results_1 _res = {v___x_93_, v_tag_94_};
return _res;
}
}
}
else
{
lean_dec(v_a_82_);
lean_dec_ref(v_tmpFile_70_);
lean_dec_ref(v_path_66_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_84_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_84_);
lean_dec_ref(v___x_84_);
return _res;
}
}
else
{
lean_object* v_a_95_; uint8_t v_tag_96_; 
lean_dec_ref(v_tmpFile_70_);
lean_dec_ref(v_path_66_);
v_a_95_ = lean_ctor_get(v___x_81_, 0);
lean_inc(v_a_95_);
lean_dec_ref_known(v___x_81_, 1);
v_tag_96_ = 1;
struct lean_results_1 _res = {v_a_95_, v_tag_96_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_writeBinFileAtomicIfNew___boxed(lean_object* v_path_99_, lean_object* v_content_100_, lean_object* v_a_101_){
_start:
{
lean_object* v_res_102_; 
{
struct lean_results_1 _res = l_Lake_writeBinFileAtomicIfNew(v_path_99_, v_content_100_);
v_res_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_102_, 0, _res.v0);
}
lean_dec_ref(v_content_100_);
return v_res_102_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_removeDirAllIfExists_spec__0(lean_object* v_as_103_, size_t v_sz_104_, size_t v_i_105_, lean_object* v_b_106_){
_start:
{
lean_object* v_a_109_; uint8_t v___x_114_; 
v___x_114_ = lean_usize_dec_lt(v_i_105_, v_sz_104_);
if (v___x_114_ == 0)
{
uint8_t v_tag_115_; 
v_tag_115_ = 0;
struct lean_results_1 _res = {v_b_106_, v_tag_115_};
return _res;
}
else
{
lean_object* v___x_116_; lean_object* v_a_117_; lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_116_ = lean_box(0);
v_a_117_ = lean_array_uget_borrowed(v_as_103_, v_i_105_);
lean_inc(v_a_117_);
v___x_118_ = l_IO_FS_DirEntry_path(v_a_117_);
v___x_119_ = lean_io_symlink_metadata(v___x_118_);
if (lean_ptr_tag(v___x_119_) == 0)
{
lean_object* v_a_120_; uint8_t v_type_121_; uint8_t v___x_122_; uint8_t v___x_123_; 
v_a_120_ = lean_ctor_get(v___x_119_, 0);
lean_inc(v_a_120_);
lean_dec_ref_known(v___x_119_, 1);
v_type_121_ = lean_ctor_get_uint8(v_a_120_, sizeof(void*)*2 + 16);
lean_dec(v_a_120_);
v___x_122_ = 0;
v___x_123_ = l_IO_FS_instBEqFileType_beq(v_type_121_, v___x_122_);
if (v___x_123_ == 0)
{
lean_object* v___y_124_; uint8_t v___y_125_; 
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v___x_118_);
v___y_124_ = _res.v0;
v___y_125_ = _res.v1;
}
lean_dec_ref(v___x_118_);
if (v___y_125_ == 0)
{
lean_dec(v___y_124_);
v_a_109_ = v___x_116_;
goto v___jp_108_;
}
else
{
struct lean_results_1 _res = {v___y_124_, v___y_125_};
return _res;
}
}
else
{
lean_object* v___y_126_; uint8_t v___y_127_; 
{
struct lean_results_1 _res = l_Lake_removeDirAllIfExists(v___x_118_);
v___y_126_ = _res.v0;
v___y_127_ = _res.v1;
}
lean_dec_ref(v___x_118_);
if (v___y_127_ == 0)
{
lean_dec(v___y_126_);
v_a_109_ = v___x_116_;
goto v___jp_108_;
}
else
{
struct lean_results_1 _res = {v___y_126_, v___y_127_};
return _res;
}
}
}
else
{
lean_object* v_a_128_; 
lean_dec_ref(v___x_118_);
v_a_128_ = lean_ctor_get(v___x_119_, 0);
lean_inc(v_a_128_);
lean_dec_ref_known(v___x_119_, 1);
if (lean_obj_tag(v_a_128_) == 11)
{
lean_dec_ref_known(v_a_128_, 2);
v_a_109_ = v___x_116_;
goto v___jp_108_;
}
else
{
uint8_t v_tag_129_; 
v_tag_129_ = 1;
struct lean_results_1 _res = {v_a_128_, v_tag_129_};
return _res;
}
}
}
v___jp_108_:
{
size_t v___x_110_; size_t v___x_111_; 
v___x_110_ = ((size_t)1ULL);
v___x_111_ = lean_usize_add(v_i_105_, v___x_110_);
v_i_105_ = v___x_111_;
v_b_106_ = v_a_109_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_removeDirAllIfExists(lean_object* v_path_130_){
_start:
{
lean_object* v___x_132_; 
v___x_132_ = lean_io_read_dir(v_path_130_);
if (lean_ptr_tag(v___x_132_) == 0)
{
lean_object* v_a_133_; lean_object* v___x_134_; size_t v_sz_135_; size_t v___x_136_; lean_object* v___y_137_; uint8_t v___y_138_; 
v_a_133_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_a_133_);
lean_dec_ref_known(v___x_132_, 1);
v___x_134_ = lean_box(0);
v_sz_135_ = lean_array_size(v_a_133_);
v___x_136_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_removeDirAllIfExists_spec__0(v_a_133_, v_sz_135_, v___x_136_, v___x_134_);
v___y_137_ = _res.v0;
v___y_138_ = _res.v1;
}
lean_dec(v_a_133_);
if (v___y_138_ == 0)
{
lean_object* v___x_139_; 
lean_dec(v___y_137_);
v___x_139_ = lean_io_remove_dir(v_path_130_);
if (lean_ptr_tag(v___x_139_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_139_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_139_);
lean_dec_ref(v___x_139_);
return _res;
}
else
{
lean_object* v_a_140_; 
v_a_140_ = lean_ctor_get(v___x_139_, 0);
if (lean_obj_tag(v_a_140_) == 11)
{
uint8_t v_tag_141_; 
lean_dec_ref_known(v___x_139_, 1);
v_tag_141_ = 0;
struct lean_results_1 _res = {v___x_134_, v_tag_141_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_139_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_139_);
lean_dec_ref(v___x_139_);
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_137_, v___y_138_};
return _res;
}
}
else
{
lean_object* v_a_142_; 
v_a_142_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_a_142_);
lean_dec_ref_known(v___x_132_, 1);
if (lean_obj_tag(v_a_142_) == 11)
{
lean_object* v___x_143_; uint8_t v_tag_144_; 
lean_dec_ref_known(v_a_142_, 2);
v___x_143_ = lean_box(0);
v_tag_144_ = 0;
struct lean_results_1 _res = {v___x_143_, v_tag_144_};
return _res;
}
else
{
uint8_t v_tag_145_; 
v_tag_145_ = 1;
struct lean_results_1 _res = {v_a_142_, v_tag_145_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_removeDirAllIfExists___boxed(lean_object* v_path_146_, lean_object* v_a_147_){
_start:
{
lean_object* v_res_148_; 
{
struct lean_results_1 _res = l_Lake_removeDirAllIfExists(v_path_146_);
v_res_148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_148_, 0, _res.v0);
}
lean_dec_ref(v_path_146_);
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_removeDirAllIfExists_spec__0___boxed(lean_object* v_as_149_, lean_object* v_sz_150_, lean_object* v_i_151_, lean_object* v_b_152_, lean_object* v___y_153_){
_start:
{
size_t v_sz_boxed_154_; size_t v_i_boxed_155_; lean_object* v_res_156_; 
v_sz_boxed_154_ = lean_unbox_usize(v_sz_150_);
lean_dec(v_sz_150_);
v_i_boxed_155_ = lean_unbox_usize(v_i_151_);
lean_dec(v_i_151_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_removeDirAllIfExists_spec__0(v_as_149_, v_sz_boxed_154_, v_i_boxed_155_, v_b_152_);
v_res_156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_156_, 0, _res.v0);
}
lean_dec_ref(v_as_149_);
return v_res_156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_copyFile(lean_object* v_src_157_, lean_object* v_dst_158_){
_start:
{
lean_object* v___y_160_; uint8_t v___y_161_; 
{
struct lean_results_1 _res = l_IO_FS_readBinFile(v_src_157_);
v___y_160_ = _res.v0;
v___y_161_ = _res.v1;
}
if (v___y_161_ == 0)
{
lean_object* v___y_162_; uint8_t v___y_163_; 
{
struct lean_results_1 _res = l_IO_FS_writeBinFile(v_dst_158_, v___y_160_);
v___y_162_ = _res.v0;
v___y_163_ = _res.v1;
}
lean_dec(v___y_160_);
struct lean_results_1 _res = {v___y_162_, v___y_163_};
return _res;
}
else
{
uint8_t v_tag_164_; 
v_tag_164_ = 1;
struct lean_results_1 _res = {v___y_160_, v_tag_164_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_copyFile___boxed(lean_object* v_src_165_, lean_object* v_dst_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
{
struct lean_results_1 _res = l_Lake_copyFile(v_src_165_, v_dst_166_);
v_res_168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_168_, 0, _res.v0);
}
lean_dec_ref(v_dst_166_);
lean_dec_ref(v_src_165_);
return v_res_168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_copyDirAll_spec__0(lean_object* v_src_169_, lean_object* v_dst_170_, lean_object* v_as_171_, size_t v_sz_172_, size_t v_i_173_, lean_object* v_b_174_){
_start:
{
lean_object* v_a_177_; uint8_t v___x_182_; 
v___x_182_ = lean_usize_dec_lt(v_i_173_, v_sz_172_);
if (v___x_182_ == 0)
{
uint8_t v_tag_183_; 
lean_dec_ref(v_dst_170_);
lean_dec_ref(v_src_169_);
v_tag_183_ = 0;
struct lean_results_1 _res = {v_b_174_, v_tag_183_};
return _res;
}
else
{
lean_object* v_a_184_; lean_object* v_fileName_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; uint8_t v___x_189_; 
v_a_184_ = lean_array_uget_borrowed(v_as_171_, v_i_173_);
v_fileName_185_ = lean_ctor_get(v_a_184_, 1);
v___x_186_ = lean_box(0);
lean_inc_ref_n(v_fileName_185_, 2);
lean_inc_ref(v_src_169_);
v___x_187_ = l_System_FilePath_join(v_src_169_, v_fileName_185_);
lean_inc_ref(v_dst_170_);
v___x_188_ = l_System_FilePath_join(v_dst_170_, v_fileName_185_);
v___x_189_ = l_System_FilePath_isDir(v___x_187_);
if (v___x_189_ == 0)
{
lean_object* v___y_190_; uint8_t v___y_191_; 
{
struct lean_results_1 _res = l_Lake_copyFile(v___x_187_, v___x_188_);
v___y_190_ = _res.v0;
v___y_191_ = _res.v1;
}
lean_dec_ref(v___x_188_);
lean_dec_ref(v___x_187_);
if (v___y_191_ == 0)
{
lean_dec(v___y_190_);
v_a_177_ = v___x_186_;
goto v___jp_176_;
}
else
{
lean_dec_ref(v_dst_170_);
lean_dec_ref(v_src_169_);
struct lean_results_1 _res = {v___y_190_, v___y_191_};
return _res;
}
}
else
{
lean_object* v___y_192_; uint8_t v___y_193_; 
{
struct lean_results_1 _res = l_Lake_copyDirAll(v___x_187_, v___x_188_);
v___y_192_ = _res.v0;
v___y_193_ = _res.v1;
}
if (v___y_193_ == 0)
{
lean_dec(v___y_192_);
v_a_177_ = v___x_186_;
goto v___jp_176_;
}
else
{
lean_dec_ref(v_dst_170_);
lean_dec_ref(v_src_169_);
struct lean_results_1 _res = {v___y_192_, v___y_193_};
return _res;
}
}
}
v___jp_176_:
{
size_t v___x_178_; size_t v___x_179_; 
v___x_178_ = ((size_t)1ULL);
v___x_179_ = lean_usize_add(v_i_173_, v___x_178_);
v_i_173_ = v___x_179_;
v_b_174_ = v_a_177_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_copyDirAll(lean_object* v_src_194_, lean_object* v_dst_195_){
_start:
{
lean_object* v___y_197_; uint8_t v___y_198_; 
lean_inc_ref(v_dst_195_);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v_dst_195_);
v___y_197_ = _res.v0;
v___y_198_ = _res.v1;
}
if (v___y_198_ == 0)
{
lean_object* v___x_199_; 
lean_dec(v___y_197_);
v___x_199_ = lean_io_read_dir(v_src_194_);
if (lean_ptr_tag(v___x_199_) == 0)
{
lean_object* v_a_200_; lean_object* v___x_201_; size_t v_sz_202_; size_t v___x_203_; lean_object* v___y_204_; uint8_t v___y_205_; 
v_a_200_ = lean_ctor_get(v___x_199_, 0);
lean_inc(v_a_200_);
lean_dec_ref_known(v___x_199_, 1);
v___x_201_ = lean_box(0);
v_sz_202_ = lean_array_size(v_a_200_);
v___x_203_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_copyDirAll_spec__0(v_src_194_, v_dst_195_, v_a_200_, v_sz_202_, v___x_203_, v___x_201_);
v___y_204_ = _res.v0;
v___y_205_ = _res.v1;
}
lean_dec(v_a_200_);
if (v___y_205_ == 0)
{
uint8_t v_tag_206_; 
lean_dec(v___y_204_);
v_tag_206_ = 0;
struct lean_results_1 _res = {v___x_201_, v_tag_206_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_204_, v___y_205_};
return _res;
}
}
else
{
lean_object* v_a_207_; uint8_t v_tag_208_; 
lean_dec_ref(v_dst_195_);
lean_dec_ref(v_src_194_);
v_a_207_ = lean_ctor_get(v___x_199_, 0);
lean_inc(v_a_207_);
lean_dec_ref_known(v___x_199_, 1);
v_tag_208_ = 1;
struct lean_results_1 _res = {v_a_207_, v_tag_208_};
return _res;
}
}
else
{
lean_dec_ref(v_dst_195_);
lean_dec_ref(v_src_194_);
struct lean_results_1 _res = {v___y_197_, v___y_198_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_copyDirAll___boxed(lean_object* v_src_209_, lean_object* v_dst_210_, lean_object* v_a_211_){
_start:
{
lean_object* v_res_212_; 
{
struct lean_results_1 _res = l_Lake_copyDirAll(v_src_209_, v_dst_210_);
v_res_212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_212_, 0, _res.v0);
}
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_copyDirAll_spec__0___boxed(lean_object* v_src_213_, lean_object* v_dst_214_, lean_object* v_as_215_, lean_object* v_sz_216_, lean_object* v_i_217_, lean_object* v_b_218_, lean_object* v___y_219_){
_start:
{
size_t v_sz_boxed_220_; size_t v_i_boxed_221_; lean_object* v_res_222_; 
v_sz_boxed_220_ = lean_unbox_usize(v_sz_216_);
lean_dec(v_sz_216_);
v_i_boxed_221_ = lean_unbox_usize(v_i_217_);
lean_dec(v_i_217_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_copyDirAll_spec__0(v_src_213_, v_dst_214_, v_as_215_, v_sz_boxed_220_, v_i_boxed_221_, v_b_218_);
v_res_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_222_, 0, _res.v0);
}
lean_dec_ref(v_as_215_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l_Lake_resolvePath(lean_object* v_path_224_){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = lean_io_realpath(v_path_224_);
if (lean_ptr_tag(v___x_226_) == 0)
{
lean_object* v_a_227_; uint8_t v___x_228_; 
v_a_227_ = lean_ctor_get(v___x_226_, 0);
lean_inc(v_a_227_);
lean_dec_ref_known(v___x_226_, 1);
v___x_228_ = l_System_FilePath_pathExists(v_a_227_);
if (v___x_228_ == 0)
{
lean_object* v___x_229_; 
lean_dec(v_a_227_);
v___x_229_ = ((lean_object*)(l_Lake_resolvePath___closed__0));
return v___x_229_;
}
else
{
lean_object* v___x_230_; 
v___x_230_ = l_System_FilePath_normalize(v_a_227_);
return v___x_230_;
}
}
else
{
lean_object* v___x_231_; 
lean_dec_ref_known(v___x_226_, 1);
v___x_231_ = ((lean_object*)(l_Lake_resolvePath___closed__0));
return v___x_231_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_resolvePath___boxed(lean_object* v_path_232_, lean_object* v_a_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l_Lake_resolvePath(v_path_232_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l_Lake_resolvePath_x3f(lean_object* v_path_235_){
_start:
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; uint8_t v___x_240_; 
v___x_237_ = l_Lake_resolvePath(v_path_235_);
v___x_238_ = lean_string_utf8_byte_size(v___x_237_);
v___x_239_ = lean_unsigned_to_nat(0u);
v___x_240_ = lean_nat_dec_eq(v___x_238_, v___x_239_);
if (v___x_240_ == 0)
{
lean_object* v___x_241_; 
v___x_241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_241_, 0, v___x_237_);
return v___x_241_;
}
else
{
lean_object* v___x_242_; 
lean_dec_ref(v___x_237_);
v___x_242_ = lean_box(0);
return v___x_242_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_resolvePath_x3f___boxed(lean_object* v_path_243_, lean_object* v_a_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l_Lake_resolvePath_x3f(v_path_243_);
return v_res_245_;
}
}
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Util_IO(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Util_IO(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_IO(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Util_IO(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Util_IO(builtin);
}
#ifdef __cplusplus
}
#endif
