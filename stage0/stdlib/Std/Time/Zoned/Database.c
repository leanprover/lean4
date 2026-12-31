// Lean compiler output
// Module: Std.Time.Zoned.Database
// Imports: public import Std.Time.Zoned.Database.Basic public import Std.Time.Zoned.Database.TZdb public import Std.Time.Zoned.Database.Windows public import Std.Time.DateTime import Init.System.Platform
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
extern uint8_t l_System_Platform_isWindows;
extern lean_object* l_Std_Time_Database_TZdb_default;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Std_Time_Database_TZdb_getZoneRules(lean_object*, lean_object*);
struct lean_results_1 l_Std_Time_Database_Windows_getZoneRules(lean_object*);
struct lean_results_1 l_Std_Time_Database_TZdb_getLocalZoneRules(lean_object*);
uint64_t lean_int64_of_nat(lean_object*);
uint64_t lean_int64_neg(uint64_t);
lean_object* lean_get_windows_local_timezone_id_at(uint64_t);
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_defaultGetZoneRules(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Database_defaultGetZoneRules___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_Database_defaultGetLocalZoneRules___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Std_Time_Database_defaultGetLocalZoneRules___closed__0;
static lean_once_cell_t l_Std_Time_Database_defaultGetLocalZoneRules___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Std_Time_Database_defaultGetLocalZoneRules___closed__1;
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_defaultGetLocalZoneRules();
LEAN_EXPORT lean_object* l_Std_Time_Database_defaultGetLocalZoneRules___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_defaultGetZoneRules(lean_object* v_name_1_){
_start:
{
uint8_t v___x_3_; 
v___x_3_ = l_System_Platform_isWindows;
if (v___x_3_ == 0)
{
lean_object* v___x_4_; 
v___x_4_ = l_Std_Time_Database_TZdb_default;
return l_Std_Time_Database_TZdb_getZoneRules(v___x_4_, v_name_1_);
}
else
{
lean_object* v___y_7_; uint8_t v___y_8_; 
{
struct lean_results_1 _res = l_Std_Time_Database_Windows_getZoneRules(v_name_1_);
v___y_7_ = _res.v0;
v___y_8_ = _res.v1;
}
lean_dec_ref(v_name_1_);
struct lean_results_1 _res = {v___y_7_, v___y_8_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_defaultGetZoneRules___boxed(lean_object* v_name_9_, lean_object* v_a_10_){
_start:
{
lean_object* v_res_11_; 
{
struct lean_results_1 _res = l_Std_Time_Database_defaultGetZoneRules(v_name_9_);
v_res_11_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_11_, 0, _res.v0);
}
return v_res_11_;
}
}
static uint64_t _init_l_Std_Time_Database_defaultGetLocalZoneRules___closed__0(void){
_start:
{
lean_object* v___x_12_; uint64_t v___x_13_; 
v___x_12_ = lean_unsigned_to_nat(2147483648u);
v___x_13_ = lean_int64_of_nat(v___x_12_);
lean_dec(v___x_12_);
return v___x_13_;
}
}
static uint64_t _init_l_Std_Time_Database_defaultGetLocalZoneRules___closed__1(void){
_start:
{
uint64_t v___x_14_; uint64_t v___x_15_; 
v___x_14_ = lean_uint64_once(&l_Std_Time_Database_defaultGetLocalZoneRules___closed__0, &l_Std_Time_Database_defaultGetLocalZoneRules___closed__0_once, _init_l_Std_Time_Database_defaultGetLocalZoneRules___closed__0);
v___x_15_ = lean_int64_neg(v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_Time_Database_defaultGetLocalZoneRules(){
_start:
{
uint8_t v___x_17_; 
v___x_17_ = l_System_Platform_isWindows;
if (v___x_17_ == 0)
{
lean_object* v___x_18_; 
v___x_18_ = l_Std_Time_Database_TZdb_default;
return l_Std_Time_Database_TZdb_getLocalZoneRules(v___x_18_);
}
else
{
uint64_t v___x_21_; lean_object* v___x_22_; 
v___x_21_ = lean_uint64_once(&l_Std_Time_Database_defaultGetLocalZoneRules___closed__1, &l_Std_Time_Database_defaultGetLocalZoneRules___closed__1_once, _init_l_Std_Time_Database_defaultGetLocalZoneRules___closed__1);
v___x_22_ = lean_get_windows_local_timezone_id_at(v___x_21_);
if (lean_ptr_tag(v___x_22_) == 0)
{
lean_object* v_a_23_; lean_object* v___y_24_; uint8_t v___y_25_; 
v_a_23_ = lean_ctor_get(v___x_22_, 0);
lean_inc(v_a_23_);
lean_dec_ref_known(v___x_22_, 1);
{
struct lean_results_1 _res = l_Std_Time_Database_Windows_getZoneRules(v_a_23_);
v___y_24_ = _res.v0;
v___y_25_ = _res.v1;
}
lean_dec(v_a_23_);
struct lean_results_1 _res = {v___y_24_, v___y_25_};
return _res;
}
else
{
lean_object* v_a_26_; uint8_t v_tag_27_; 
v_a_26_ = lean_ctor_get(v___x_22_, 0);
lean_inc(v_a_26_);
lean_dec_ref_known(v___x_22_, 1);
v_tag_27_ = 1;
struct lean_results_1 _res = {v_a_26_, v_tag_27_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Database_defaultGetLocalZoneRules___boxed(lean_object* v_a_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Std_Time_Database_defaultGetLocalZoneRules();
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
return v_res_29_;
}
}
lean_object* runtime_initialize_Std_Time_Zoned_Database_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Zoned_Database_TZdb(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Zoned_Database_Windows(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_DateTime(uint8_t builtin);
lean_object* runtime_initialize_Init_System_Platform(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Time_Zoned_Database(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Time_Zoned_Database_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_Database_TZdb(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_Database_Windows(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_DateTime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Time_Zoned_Database(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Time_Zoned_Database_Basic(uint8_t builtin);
lean_object* initialize_Std_Time_Zoned_Database_TZdb(uint8_t builtin);
lean_object* initialize_Std_Time_Zoned_Database_Windows(uint8_t builtin);
lean_object* initialize_Std_Time_DateTime(uint8_t builtin);
lean_object* initialize_Init_System_Platform(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Time_Zoned_Database(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Time_Zoned_Database_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Zoned_Database_TZdb(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Zoned_Database_Windows(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_DateTime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned_Database(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Time_Zoned_Database(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Time_Zoned_Database(builtin);
}
#ifdef __cplusplus
}
#endif
