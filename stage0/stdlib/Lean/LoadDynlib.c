// Lean compiler output
// Module: Lean.LoadDynlib
// Imports: public import Init.System.IO import Init.Data.String.TakeDrop import Init.Data.ToString.Macro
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
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_runtime_mark_persistent(lean_object*);
lean_object* lean_io_realpath(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_System_FilePath_fileStem(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_LoadDynlib_0__Lean_DynlibImpl;
LEAN_EXPORT lean_object* l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___redArg();
LEAN_EXPORT lean_object* l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___boxed(lean_object*);
lean_object* lean_dynlib_load(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Dynlib_load___boxed(lean_object*, lean_object*);
lean_object* lean_dynlib_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Dynlib_get_x3f___boxed(lean_object*, lean_object*);
lean_object* lean_dynlib_symbol_run_as_init(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Dynlib_Symbol_runAsInit___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_load_dynlib(lean_object*);
LEAN_EXPORT lean_object* l_Lean_loadDynlib___boxed(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Slice_dropSuffix___at___00Lean_loadPlugin_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_shared"};
static const lean_object* l_String_Slice_dropSuffix___at___00Lean_loadPlugin_spec__1___closed__0 = (const lean_object*)&l_String_Slice_dropSuffix___at___00Lean_loadPlugin_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00Lean_loadPlugin_spec__1(lean_object*);
static const lean_string_object l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lib"};
static const lean_object* l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix___at___00Lean_loadPlugin_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix___at___00Lean_loadPlugin_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_loadPlugin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "error loading plugin, initializer not found '"};
static const lean_object* l_Lean_loadPlugin___closed__0 = (const lean_object*)&l_Lean_loadPlugin___closed__0_value;
static const lean_string_object l_Lean_loadPlugin___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_loadPlugin___closed__1 = (const lean_object*)&l_Lean_loadPlugin___closed__1_value;
static const lean_string_object l_Lean_loadPlugin___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "error, plugin has invalid file name '"};
static const lean_object* l_Lean_loadPlugin___closed__2 = (const lean_object*)&l_Lean_loadPlugin___closed__2_value;
static const lean_string_object l_Lean_loadPlugin___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "initialize_"};
static const lean_object* l_Lean_loadPlugin___closed__3 = (const lean_object*)&l_Lean_loadPlugin___closed__3_value;
LEAN_EXPORT lean_object* lean_load_plugin(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_loadPlugin___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0___boxed(lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_LoadDynlib_0__Lean_DynlibImpl(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_box(0);
return v___x_1_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___redArg(){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = lean_box(0);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___redArg___boxed(lean_object* v___dummy_4_){
_start:
{
lean_object* v_res_5_; 
v_res_5_ = l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___redArg();
return v_res_5_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl(lean_object* v_dynlib_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_box(0);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl___boxed(lean_object* v_dynlib_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l___private_Lean_LoadDynlib_0__Lean_Dynlib_SymbolImpl(v_dynlib_8_);
lean_dec(v_dynlib_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Dynlib_load___boxed(lean_object* v_path_12_, lean_object* v_a_00___x40___internal___hyg_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = lean_dynlib_load(v_path_12_);
lean_dec_ref(v_path_12_);
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Dynlib_get_x3f___boxed(lean_object* v_dynlib_17_, lean_object* v_sym_18_){
_start:
{
lean_object* v_res_19_; 
v_res_19_ = lean_dynlib_get(v_dynlib_17_, v_sym_18_);
lean_dec_ref(v_sym_18_);
lean_dec(v_dynlib_17_);
return v_res_19_;
}
}
LEAN_EXPORT lean_object* l_Lean_Dynlib_Symbol_runAsInit___boxed(lean_object* v_dynlib_23_, lean_object* v_sym_24_, lean_object* v_a_00___x40___internal___hyg_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = lean_dynlib_symbol_run_as_init(v_dynlib_23_, v_sym_24_);
lean_dec(v_sym_24_);
lean_dec(v_dynlib_23_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* lean_load_dynlib(lean_object* v_path_27_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = lean_dynlib_load(v_path_27_);
lean_dec_ref(v_path_27_);
if (lean_ptr_tag(v___x_29_) == 0)
{
lean_object* v_a_30_; lean_object* v___x_32_; uint8_t v_isShared_33_; uint8_t v_isSharedCheck_39_; 
v_a_30_ = lean_ctor_get(v___x_29_, 0);
v_isSharedCheck_39_ = !lean_is_exclusive(v___x_29_);
if (v_isSharedCheck_39_ == 0)
{
v___x_32_ = v___x_29_;
v_isShared_33_ = v_isSharedCheck_39_;
goto v_resetjp_31_;
}
else
{
lean_inc(v_a_30_);
lean_dec(v___x_29_);
v___x_32_ = lean_box(0);
v_isShared_33_ = v_isSharedCheck_39_;
goto v_resetjp_31_;
}
v_resetjp_31_:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_37_; 
v___x_34_ = lean_runtime_mark_persistent(v_a_30_);
lean_dec(v___x_34_);
v___x_35_ = lean_box(0);
if (v_isShared_33_ == 0)
{
lean_ctor_set(v___x_32_, 0, v___x_35_);
v___x_37_ = v___x_32_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_38_; 
v_reuseFailAlloc_38_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_38_, 0, v___x_35_);
v___x_37_ = v_reuseFailAlloc_38_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
return v___x_37_;
}
}
}
else
{
lean_object* v_a_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_47_; 
v_a_40_ = lean_ctor_get(v___x_29_, 0);
v_isSharedCheck_47_ = !lean_is_exclusive(v___x_29_);
if (v_isSharedCheck_47_ == 0)
{
v___x_42_ = v___x_29_;
v_isShared_43_ = v_isSharedCheck_47_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_a_40_);
lean_dec(v___x_29_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_47_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v___x_45_; 
if (v_isShared_43_ == 0)
{
v___x_45_ = v___x_42_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v_a_40_);
v___x_45_ = v_reuseFailAlloc_46_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
return v___x_45_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_loadDynlib___boxed(lean_object* v_path_48_, lean_object* v_a_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = lean_load_dynlib(v_path_48_);
return v_res_50_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__3(lean_object* v_dynlib_51_, lean_object* v_sym_52_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = lean_dynlib_symbol_run_as_init(v_dynlib_51_, v_sym_52_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_54_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_54_);
lean_dec_ref(v___x_54_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__3___boxed(lean_object* v_dynlib_55_, lean_object* v_sym_56_, lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l___private_Lean_LoadDynlib_0__Lean_loadPlugin_unsafe__3(v_dynlib_55_, v_sym_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v_sym_56_);
lean_dec(v_dynlib_55_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00Lean_loadPlugin_spec__1(lean_object* v_s_60_){
_start:
{
lean_object* v_str_61_; lean_object* v_startInclusive_62_; lean_object* v_endExclusive_63_; lean_object* v___x_64_; lean_object* v___x_65_; uint8_t v___x_66_; 
v_str_61_ = lean_ctor_get(v_s_60_, 0);
v_startInclusive_62_ = lean_ctor_get(v_s_60_, 1);
v_endExclusive_63_ = lean_ctor_get(v_s_60_, 2);
v___x_64_ = lean_unsigned_to_nat(7u);
v___x_65_ = lean_nat_sub(v_endExclusive_63_, v_startInclusive_62_);
v___x_66_ = lean_nat_dec_le(v___x_64_, v___x_65_);
if (v___x_66_ == 0)
{
lean_dec(v___x_65_);
return v_s_60_;
}
else
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; uint8_t v___x_71_; 
v___x_67_ = ((lean_object*)(l_String_Slice_dropSuffix___at___00Lean_loadPlugin_spec__1___closed__0));
v___x_68_ = lean_unsigned_to_nat(0u);
v___x_69_ = lean_nat_sub(v___x_65_, v___x_64_);
lean_dec(v___x_65_);
v___x_70_ = lean_nat_add(v_startInclusive_62_, v___x_69_);
v___x_71_ = lean_string_memcmp(v_str_61_, v___x_67_, v___x_70_, v___x_68_, v___x_64_);
lean_dec(v___x_70_);
if (v___x_71_ == 0)
{
lean_dec(v___x_69_);
return v_s_60_;
}
else
{
lean_object* v___x_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_80_; 
lean_inc(v_startInclusive_62_);
lean_inc_ref(v_str_61_);
v___x_72_ = l_String_Slice_pos_x21(v_s_60_, v___x_69_);
lean_dec(v___x_69_);
v_isSharedCheck_80_ = !lean_is_exclusive(v_s_60_);
if (v_isSharedCheck_80_ == 0)
{
lean_object* v_unused_81_; lean_object* v_unused_82_; lean_object* v_unused_83_; 
v_unused_81_ = lean_ctor_get(v_s_60_, 2);
lean_dec(v_unused_81_);
v_unused_82_ = lean_ctor_get(v_s_60_, 1);
lean_dec(v_unused_82_);
v_unused_83_ = lean_ctor_get(v_s_60_, 0);
lean_dec(v_unused_83_);
v___x_74_ = v_s_60_;
v_isShared_75_ = v_isSharedCheck_80_;
goto v_resetjp_73_;
}
else
{
lean_dec(v_s_60_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_80_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_76_; lean_object* v___x_78_; 
v___x_76_ = lean_nat_add(v_startInclusive_62_, v___x_72_);
lean_dec(v___x_72_);
if (v_isShared_75_ == 0)
{
lean_ctor_set(v___x_74_, 2, v___x_76_);
v___x_78_ = v___x_74_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v_str_61_);
lean_ctor_set(v_reuseFailAlloc_79_, 1, v_startInclusive_62_);
lean_ctor_set(v_reuseFailAlloc_79_, 2, v___x_76_);
v___x_78_ = v_reuseFailAlloc_79_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
return v___x_78_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0___redArg(lean_object* v_s_85_){
_start:
{
lean_object* v_str_86_; lean_object* v_startInclusive_87_; lean_object* v_endExclusive_88_; lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; 
v_str_86_ = lean_ctor_get(v_s_85_, 0);
v_startInclusive_87_ = lean_ctor_get(v_s_85_, 1);
v_endExclusive_88_ = lean_ctor_get(v_s_85_, 2);
v___x_89_ = lean_unsigned_to_nat(3u);
v___x_90_ = lean_nat_sub(v_endExclusive_88_, v_startInclusive_87_);
v___x_91_ = lean_nat_dec_le(v___x_89_, v___x_90_);
lean_dec(v___x_90_);
if (v___x_91_ == 0)
{
return v_s_85_;
}
else
{
lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_92_ = ((lean_object*)(l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0___redArg___closed__0));
v___x_93_ = lean_unsigned_to_nat(0u);
v___x_94_ = lean_string_memcmp(v_str_86_, v___x_92_, v_startInclusive_87_, v___x_93_, v___x_89_);
if (v___x_94_ == 0)
{
return v_s_85_;
}
else
{
lean_object* v___x_95_; lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_103_; 
lean_inc(v_endExclusive_88_);
lean_inc(v_startInclusive_87_);
lean_inc_ref(v_str_86_);
v___x_95_ = l_String_Slice_pos_x21(v_s_85_, v___x_89_);
v_isSharedCheck_103_ = !lean_is_exclusive(v_s_85_);
if (v_isSharedCheck_103_ == 0)
{
lean_object* v_unused_104_; lean_object* v_unused_105_; lean_object* v_unused_106_; 
v_unused_104_ = lean_ctor_get(v_s_85_, 2);
lean_dec(v_unused_104_);
v_unused_105_ = lean_ctor_get(v_s_85_, 1);
lean_dec(v_unused_105_);
v_unused_106_ = lean_ctor_get(v_s_85_, 0);
lean_dec(v_unused_106_);
v___x_97_ = v_s_85_;
v_isShared_98_ = v_isSharedCheck_103_;
goto v_resetjp_96_;
}
else
{
lean_dec(v_s_85_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_103_;
goto v_resetjp_96_;
}
v_resetjp_96_:
{
lean_object* v___x_99_; lean_object* v___x_101_; 
v___x_99_ = lean_nat_add(v_startInclusive_87_, v___x_95_);
lean_dec(v___x_95_);
lean_dec(v_startInclusive_87_);
if (v_isShared_98_ == 0)
{
lean_ctor_set(v___x_97_, 1, v___x_99_);
v___x_101_ = v___x_97_;
goto v_reusejp_100_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v_str_86_);
lean_ctor_set(v_reuseFailAlloc_102_, 1, v___x_99_);
lean_ctor_set(v_reuseFailAlloc_102_, 2, v_endExclusive_88_);
v___x_101_ = v_reuseFailAlloc_102_;
goto v_reusejp_100_;
}
v_reusejp_100_:
{
return v___x_101_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix___at___00Lean_loadPlugin_spec__0(lean_object* v_s_107_, lean_object* v_pat_108_){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_109_ = lean_unsigned_to_nat(0u);
v___x_110_ = lean_string_utf8_byte_size(v_s_107_);
v___x_111_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_111_, 0, v_s_107_);
lean_ctor_set(v___x_111_, 1, v___x_109_);
lean_ctor_set(v___x_111_, 2, v___x_110_);
v___x_112_ = l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0___redArg(v___x_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix___at___00Lean_loadPlugin_spec__0___boxed(lean_object* v_s_113_, lean_object* v_pat_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l_String_dropPrefix___at___00Lean_loadPlugin_spec__0(v_s_113_, v_pat_114_);
lean_dec_ref(v_pat_114_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* lean_load_plugin(lean_object* v_path_120_, lean_object* v_initFn_x3f_121_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = lean_io_realpath(v_path_120_);
if (lean_ptr_tag(v___x_123_) == 0)
{
lean_object* v_a_124_; lean_object* v___x_126_; uint8_t v_isShared_127_; uint8_t v_isSharedCheck_173_; 
v_a_124_ = lean_ctor_get(v___x_123_, 0);
v_isSharedCheck_173_ = !lean_is_exclusive(v___x_123_);
if (v_isSharedCheck_173_ == 0)
{
v___x_126_ = v___x_123_;
v_isShared_127_ = v_isSharedCheck_173_;
goto v_resetjp_125_;
}
else
{
lean_inc(v_a_124_);
lean_dec(v___x_123_);
v___x_126_ = lean_box(0);
v_isShared_127_ = v_isSharedCheck_173_;
goto v_resetjp_125_;
}
v_resetjp_125_:
{
lean_object* v_a_129_; 
if (!lean_is_scalar(v_initFn_x3f_121_))
{
lean_object* v_val_172_; 
lean_del_object(v___x_126_);
v_val_172_ = lean_ctor_get(v_initFn_x3f_121_, 0);
lean_inc(v_val_172_);
lean_dec_ref_known(v_initFn_x3f_121_, 1);
v_a_129_ = v_val_172_;
goto v___jp_128_;
}
else
{
lean_object* v___x_156_; 
lean_inc(v_a_124_);
v___x_156_ = l_System_FilePath_fileStem(v_a_124_);
if (!lean_is_scalar(v___x_156_))
{
lean_object* v_val_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
lean_del_object(v___x_126_);
v_val_165_ = lean_ctor_get(v___x_156_, 0);
lean_inc(v_val_165_);
lean_dec_ref_known(v___x_156_, 1);
v___x_166_ = ((lean_object*)(l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0___redArg___closed__0));
v___x_167_ = l_String_dropPrefix___at___00Lean_loadPlugin_spec__0(v_val_165_, v___x_166_);
v___x_168_ = l_String_Slice_dropSuffix___at___00Lean_loadPlugin_spec__1(v___x_167_);
v___x_169_ = ((lean_object*)(l_Lean_loadPlugin___closed__3));
v___x_170_ = l_String_Slice_toString(v___x_168_);
lean_dec_ref(v___x_168_);
v___x_171_ = lean_string_append(v___x_169_, v___x_170_);
lean_dec_ref(v___x_170_);
v_a_129_ = v___x_171_;
goto v___jp_128_;
}
else
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_163_; 
v___x_157_ = ((lean_object*)(l_Lean_loadPlugin___closed__2));
v___x_158_ = lean_string_append(v___x_157_, v_a_124_);
lean_dec(v_a_124_);
v___x_159_ = ((lean_object*)(l_Lean_loadPlugin___closed__1));
v___x_160_ = lean_string_append(v___x_158_, v___x_159_);
v___x_161_ = lean_mk_io_user_error(v___x_160_);
if (v_isShared_127_ == 0)
{
lean_ctor_set_tag(v___x_126_, 1);
lean_ctor_set(v___x_126_, 0, v___x_161_);
v___x_163_ = v___x_126_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___x_161_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
}
v___jp_128_:
{
lean_object* v___x_130_; 
v___x_130_ = lean_dynlib_load(v_a_124_);
lean_dec(v_a_124_);
if (lean_ptr_tag(v___x_130_) == 0)
{
lean_object* v_a_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_147_; 
v_a_131_ = lean_ctor_get(v___x_130_, 0);
v_isSharedCheck_147_ = !lean_is_exclusive(v___x_130_);
if (v_isSharedCheck_147_ == 0)
{
v___x_133_ = v___x_130_;
v_isShared_134_ = v_isSharedCheck_147_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_a_131_);
lean_dec(v___x_130_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_147_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v___x_135_; 
v___x_135_ = lean_dynlib_get(v_a_131_, v_a_129_);
if (!lean_is_scalar(v___x_135_))
{
lean_object* v_val_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
lean_del_object(v___x_133_);
lean_dec_ref(v_a_129_);
v_val_144_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_val_144_);
lean_dec_ref_known(v___x_135_, 1);
lean_inc(v_a_131_);
v___x_145_ = lean_runtime_mark_persistent(v_a_131_);
lean_dec(v___x_145_);
v___x_146_ = lean_dynlib_symbol_run_as_init(v_a_131_, v_val_144_);
lean_dec(v_val_144_);
lean_dec(v_a_131_);
return v___x_146_;
}
else
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_142_; 
lean_dec(v_a_131_);
v___x_136_ = ((lean_object*)(l_Lean_loadPlugin___closed__0));
v___x_137_ = lean_string_append(v___x_136_, v_a_129_);
lean_dec_ref(v_a_129_);
v___x_138_ = ((lean_object*)(l_Lean_loadPlugin___closed__1));
v___x_139_ = lean_string_append(v___x_137_, v___x_138_);
v___x_140_ = lean_mk_io_user_error(v___x_139_);
if (v_isShared_134_ == 0)
{
lean_ctor_set_tag(v___x_133_, 1);
lean_ctor_set(v___x_133_, 0, v___x_140_);
v___x_142_ = v___x_133_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_143_; 
v_reuseFailAlloc_143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_143_, 0, v___x_140_);
v___x_142_ = v_reuseFailAlloc_143_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
return v___x_142_;
}
}
}
}
else
{
lean_object* v_a_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_155_; 
lean_dec_ref(v_a_129_);
v_a_148_ = lean_ctor_get(v___x_130_, 0);
v_isSharedCheck_155_ = !lean_is_exclusive(v___x_130_);
if (v_isSharedCheck_155_ == 0)
{
v___x_150_ = v___x_130_;
v_isShared_151_ = v_isSharedCheck_155_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_a_148_);
lean_dec(v___x_130_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_155_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_153_; 
if (v_isShared_151_ == 0)
{
v___x_153_ = v___x_150_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v_a_148_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
}
}
}
else
{
lean_object* v_a_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_181_; 
lean_dec(v_initFn_x3f_121_);
v_a_174_ = lean_ctor_get(v___x_123_, 0);
v_isSharedCheck_181_ = !lean_is_exclusive(v___x_123_);
if (v_isSharedCheck_181_ == 0)
{
v___x_176_ = v___x_123_;
v_isShared_177_ = v_isSharedCheck_181_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_a_174_);
lean_dec(v___x_123_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_181_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v___x_179_; 
if (v_isShared_177_ == 0)
{
v___x_179_ = v___x_176_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_180_; 
v_reuseFailAlloc_180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_180_, 0, v_a_174_);
v___x_179_ = v_reuseFailAlloc_180_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
return v___x_179_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_loadPlugin___boxed(lean_object* v_path_182_, lean_object* v_initFn_x3f_183_, lean_object* v_a_184_){
_start:
{
lean_object* v_res_185_; 
v_res_185_ = lean_load_plugin(v_path_182_, v_initFn_x3f_183_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0(lean_object* v_pat_186_, lean_object* v_s_187_){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0___redArg(v_s_187_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0___boxed(lean_object* v_pat_189_, lean_object* v_s_190_){
_start:
{
lean_object* v_res_191_; 
v_res_191_ = l_String_Slice_dropPrefix___at___00String_dropPrefix___at___00Lean_loadPlugin_spec__0_spec__0(v_pat_189_, v_s_190_);
lean_dec_ref(v_pat_189_);
return v_res_191_;
}
}
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_LoadDynlib(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_LoadDynlib_0__Lean_DynlibImpl = _init_l___private_Lean_LoadDynlib_0__Lean_DynlibImpl();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_LoadDynlib(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_LoadDynlib(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_LoadDynlib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_LoadDynlib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_LoadDynlib(builtin);
}
#ifdef __cplusplus
}
#endif
