// Lean compiler output
// Module: Lean.Util.LakePath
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
lean_object* lean_io_getenv(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_appDir();
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
static const lean_string_object l_Lean_determineLakePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LAKE"};
static const lean_object* l_Lean_determineLakePath___closed__0 = (const lean_object*)&l_Lean_determineLakePath___closed__0_value;
static const lean_string_object l_Lean_determineLakePath___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "LEAN_SYSROOT"};
static const lean_object* l_Lean_determineLakePath___closed__1 = (const lean_object*)&l_Lean_determineLakePath___closed__1_value;
static const lean_string_object l_Lean_determineLakePath___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lake"};
static const lean_object* l_Lean_determineLakePath___closed__2 = (const lean_object*)&l_Lean_determineLakePath___closed__2_value;
static const lean_string_object l_Lean_determineLakePath___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "bin"};
static const lean_object* l_Lean_determineLakePath___closed__3 = (const lean_object*)&l_Lean_determineLakePath___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_determineLakePath();
LEAN_EXPORT lean_object* l_Lean_determineLakePath___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_determineLakePath(){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; 
v___x_6_ = ((lean_object*)(l_Lean_determineLakePath___closed__0));
v___x_7_ = lean_io_getenv(v___x_6_);
if (!lean_is_scalar(v___x_7_))
{
lean_object* v_val_21_; uint8_t v_tag_22_; 
v_val_21_ = lean_ctor_get(v___x_7_, 0);
lean_inc(v_val_21_);
lean_dec_ref_known(v___x_7_, 1);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_val_21_, v_tag_22_};
return _res;
}
else
{
lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_8_ = ((lean_object*)(l_Lean_determineLakePath___closed__1));
v___x_9_ = lean_io_getenv(v___x_8_);
if (!lean_is_scalar(v___x_9_))
{
lean_object* v_val_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v_tag_20_; 
v_val_15_ = lean_ctor_get(v___x_9_, 0);
lean_inc(v_val_15_);
lean_dec_ref_known(v___x_9_, 1);
v___x_16_ = ((lean_object*)(l_Lean_determineLakePath___closed__3));
v___x_17_ = l_System_FilePath_join(v_val_15_, v___x_16_);
v___x_18_ = ((lean_object*)(l_Lean_determineLakePath___closed__2));
v___x_19_ = l_System_FilePath_join(v___x_17_, v___x_18_);
v_tag_20_ = 0;
struct lean_results_1 _res = {v___x_19_, v_tag_20_};
return _res;
}
else
{
lean_object* v___y_10_; uint8_t v___y_11_; 
{
struct lean_results_1 _res = l_IO_appDir();
v___y_10_ = _res.v0;
v___y_11_ = _res.v1;
}
if (v___y_11_ == 0)
{
lean_object* v___x_12_; lean_object* v___x_13_; uint8_t v_tag_14_; 
v___x_12_ = ((lean_object*)(l_Lean_determineLakePath___closed__2));
v___x_13_ = l_System_FilePath_join(v___y_10_, v___x_12_);
v_tag_14_ = 0;
struct lean_results_1 _res = {v___x_13_, v_tag_14_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_10_, v___y_11_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_determineLakePath___boxed(lean_object* v_a_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l_Lean_determineLakePath();
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
return v_res_24_;
}
}
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_LakePath(uint8_t builtin) {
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
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_LakePath(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_IO(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_LakePath(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_LakePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_LakePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_LakePath(builtin);
}
#ifdef __cplusplus
}
#endif
