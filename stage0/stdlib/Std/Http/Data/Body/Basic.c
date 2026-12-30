// Lean compiler output
// Module: Std.Http.Data.Body.Basic
// Imports: public import Std.Async public import Std.Async.ContextAsync public import Std.Http.Data.Chunk public import Std.Http.Data.Headers public import Std.Http.Data.Body.Length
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
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_String_toUTF8(lean_object*);
static const lean_closure_object l_Std_Http_Body_instToByteArrayByteArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Http_Body_instToByteArrayByteArray___closed__0 = (const lean_object*)&l_Std_Http_Body_instToByteArrayByteArray___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instToByteArrayByteArray = (const lean_object*)&l_Std_Http_Body_instToByteArrayByteArray___closed__0_value;
static const lean_closure_object l_Std_Http_Body_instToByteArrayString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_toUTF8, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_instToByteArrayString___closed__0 = (const lean_object*)&l_Std_Http_Body_instToByteArrayString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instToByteArrayString = (const lean_object*)&l_Std_Http_Body_instToByteArrayString___closed__0_value;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Std_Http_Body_instFromByteArrayByteArray___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_instFromByteArrayByteArray___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_Body_instFromByteArrayByteArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_instFromByteArrayByteArray___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_instFromByteArrayByteArray___closed__0 = (const lean_object*)&l_Std_Http_Body_instFromByteArrayByteArray___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instFromByteArrayByteArray = (const lean_object*)&l_Std_Http_Body_instFromByteArrayByteArray___closed__0_value;
static const lean_string_object l_Std_Http_Body_instFromByteArrayString___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "invalid UTF-8 encoding"};
static const lean_object* l_Std_Http_Body_instFromByteArrayString___lam__0___closed__0 = (const lean_object*)&l_Std_Http_Body_instFromByteArrayString___lam__0___closed__0_value;
static const lean_ctor_object l_Std_Http_Body_instFromByteArrayString___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Http_Body_instFromByteArrayString___lam__0___closed__0_value)}};
static const lean_object* l_Std_Http_Body_instFromByteArrayString___lam__0___closed__1 = (const lean_object*)&l_Std_Http_Body_instFromByteArrayString___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_Http_Body_instFromByteArrayString___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Body_instFromByteArrayString___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Http_Body_instFromByteArrayString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Body_instFromByteArrayString___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Body_instFromByteArrayString___closed__0 = (const lean_object*)&l_Std_Http_Body_instFromByteArrayString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Body_instFromByteArrayString = (const lean_object*)&l_Std_Http_Body_instFromByteArrayString___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Std_Http_Body_instFromByteArrayByteArray___lam__0(lean_object* v_a_5_){
_start:
{
uint8_t v_tag_6_; 
v_tag_6_ = 1;
struct lean_results_1 _res = {v_a_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instFromByteArrayByteArray___lam__0___boxed(lean_object* v_a_7_){
_start:
{
lean_object* v_res_8_; 
{
struct lean_results_1 _res = l_Std_Http_Body_instFromByteArrayByteArray___lam__0(v_a_7_);
v_res_8_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_8_, 0, _res.v0);
}
return v_res_8_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Http_Body_instFromByteArrayString___lam__0(lean_object* v_bs_14_){
_start:
{
uint8_t v___x_15_; 
v___x_15_ = lean_string_validate_utf8(v_bs_14_);
if (v___x_15_ == 0)
{
lean_object* v___x_16_; 
lean_dec_ref(v_bs_14_);
v___x_16_ = ((lean_object*)(l_Std_Http_Body_instFromByteArrayString___lam__0___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_16_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_16_);
lean_dec_ref(v___x_16_);
return _res;
}
else
{
lean_object* v___x_17_; uint8_t v_tag_18_; 
v___x_17_ = lean_string_from_utf8_unchecked(v_bs_14_);
v_tag_18_ = 1;
struct lean_results_1 _res = {v___x_17_, v_tag_18_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Body_instFromByteArrayString___lam__0___boxed(lean_object* v_bs_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Std_Http_Body_instFromByteArrayString___lam__0(v_bs_19_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
return v_res_20_;
}
}
lean_object* runtime_initialize_Std_Async(uint8_t builtin);
lean_object* runtime_initialize_Std_Async_ContextAsync(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_Chunk(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_Headers(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Data_Body_Length(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Data_Body_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Async(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Async_ContextAsync(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Chunk(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Headers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Body_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Data_Body_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Async(uint8_t builtin);
lean_object* initialize_Std_Async_ContextAsync(uint8_t builtin);
lean_object* initialize_Std_Http_Data_Chunk(uint8_t builtin);
lean_object* initialize_Std_Http_Data_Headers(uint8_t builtin);
lean_object* initialize_Std_Http_Data_Body_Length(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Data_Body_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Async(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Async_ContextAsync(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_Chunk(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_Headers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Data_Body_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Body_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Data_Body_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Data_Body_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
