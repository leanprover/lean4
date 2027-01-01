// Lean compiler output
// Module: Lean.DocString
// Imports: public import Lean.DocString.Extension public import Lean.DocString.Markdown public import Lean.DocString.Links public import Lean.Parser.Tactic.Doc public import Lean.Parser.Term.Doc public import Lean.ResolveName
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
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Parser_Tactic_Doc_getTacticExtensionString(lean_object*, lean_object*);
lean_object* l_Lean_Parser_Term_Doc_getRecommendedSpellingString(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_findSimpleDocString_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_rewriteManualLinks(lean_object*);
lean_object* l_Lean_Parser_Tactic_Doc_alternativeOfTactic(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findDocString_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDocString_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findDocString_x3f(lean_object* v_env_1_, lean_object* v_declName_2_, uint8_t v_includeBuiltin_3_, lean_object* v_options_4_, lean_object* v_currNamespace_5_, lean_object* v_openDecls_6_){
_start:
{
lean_object* v___y_9_; lean_object* v___x_27_; 
lean_inc(v_declName_2_);
v___x_27_ = l_Lean_Parser_Tactic_Doc_alternativeOfTactic(v_env_1_, v_declName_2_);
if (!lean_is_scalar(v___x_27_))
{
lean_object* v_val_28_; 
lean_dec(v_declName_2_);
v_val_28_ = lean_ctor_get(v___x_27_, 0);
lean_inc(v_val_28_);
lean_dec_ref_known(v___x_27_, 1);
v___y_9_ = v_val_28_;
goto v___jp_8_;
}
else
{
v___y_9_ = v_declName_2_;
goto v___jp_8_;
}
v___jp_8_:
{
lean_object* v_exts_10_; lean_object* v_spellings_11_; lean_object* v___x_12_; lean_object* v___y_13_; uint8_t v___y_14_; 
lean_inc_n(v___y_9_, 2);
v_exts_10_ = l_Lean_Parser_Tactic_Doc_getTacticExtensionString(v_env_1_, v___y_9_);
v_spellings_11_ = l_Lean_Parser_Term_Doc_getRecommendedSpellingString(v_env_1_, v___y_9_);
v___x_12_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_findSimpleDocString_x3f(v_env_1_, v___y_9_, v_includeBuiltin_3_, v_options_4_, v_currNamespace_5_, v_openDecls_6_, v___x_12_);
v___y_13_ = _res.v0;
v___y_14_ = _res.v1;
}
if (v___y_14_ == 0)
{
if (!lean_is_scalar(v___y_13_))
{
lean_object* v_val_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_26_; 
v_val_15_ = lean_ctor_get(v___y_13_, 0);
v_isSharedCheck_26_ = !lean_is_exclusive(v___y_13_);
if (v_isSharedCheck_26_ == 0)
{
v___x_17_ = v___y_13_;
v_isShared_18_ = v_isSharedCheck_26_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_val_15_);
lean_dec(v___y_13_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_26_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_23_; 
v___x_19_ = lean_string_append(v_val_15_, v_exts_10_);
lean_dec_ref(v_exts_10_);
v___x_20_ = lean_string_append(v___x_19_, v_spellings_11_);
lean_dec_ref(v_spellings_11_);
v___x_21_ = l_Lean_rewriteManualLinks(v___x_20_);
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v___x_21_);
v___x_23_ = v___x_17_;
goto v_reusejp_22_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v___x_21_);
v___x_23_ = v_reuseFailAlloc_25_;
goto v_reusejp_22_;
}
v_reusejp_22_:
{
uint8_t v_tag_24_; 
v_tag_24_ = 0;
struct lean_results_1 _res = {v___x_23_, v_tag_24_};
return _res;
}
}
}
else
{
lean_dec_ref(v_spellings_11_);
lean_dec_ref(v_exts_10_);
struct lean_results_1 _res = {v___y_13_, v___y_14_};
return _res;
}
}
else
{
lean_dec_ref(v_spellings_11_);
lean_dec_ref(v_exts_10_);
struct lean_results_1 _res = {v___y_13_, v___y_14_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDocString_x3f___boxed(lean_object* v_env_29_, lean_object* v_declName_30_, lean_object* v_includeBuiltin_31_, lean_object* v_options_32_, lean_object* v_currNamespace_33_, lean_object* v_openDecls_34_, lean_object* v_a_35_){
_start:
{
uint8_t v_includeBuiltin_boxed_36_; lean_object* v_res_37_; 
v_includeBuiltin_boxed_36_ = lean_unbox(v_includeBuiltin_31_);
{
struct lean_results_1 _res = l_Lean_findDocString_x3f(v_env_29_, v_declName_30_, v_includeBuiltin_boxed_36_, v_options_32_, v_currNamespace_33_, v_openDecls_34_);
v_res_37_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_37_, 0, _res.v0);
}
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__0(lean_object* v_____do__lift_38_, lean_object* v_declName_39_, uint8_t v_includeBuiltin_40_, lean_object* v_____do__lift_41_, lean_object* v_inst_42_, lean_object* v_____do__lift_43_){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_44_ = l_Lean_Options_empty;
v___x_45_ = lean_box(v_includeBuiltin_40_);
v___x_46_ = lean_alloc_closure((void*)(l_Lean_findDocString_x3f___boxed), 7, 6);
lean_closure_set(v___x_46_, 0, v_____do__lift_38_);
lean_closure_set(v___x_46_, 1, v_declName_39_);
lean_closure_set(v___x_46_, 2, v___x_45_);
lean_closure_set(v___x_46_, 3, v___x_44_);
lean_closure_set(v___x_46_, 4, v_____do__lift_41_);
lean_closure_set(v___x_46_, 5, v_____do__lift_43_);
v___x_47_ = lean_apply_2(v_inst_42_, lean_box(0), v___x_46_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__0___boxed(lean_object* v_____do__lift_48_, lean_object* v_declName_49_, lean_object* v_includeBuiltin_50_, lean_object* v_____do__lift_51_, lean_object* v_inst_52_, lean_object* v_____do__lift_53_){
_start:
{
uint8_t v_includeBuiltin_boxed_54_; lean_object* v_res_55_; 
v_includeBuiltin_boxed_54_ = lean_unbox(v_includeBuiltin_50_);
v_res_55_ = l_Lean_findMarkdownDocString_x3f___redArg___lam__0(v_____do__lift_48_, v_declName_49_, v_includeBuiltin_boxed_54_, v_____do__lift_51_, v_inst_52_, v_____do__lift_53_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__1(lean_object* v_____do__lift_56_, lean_object* v_declName_57_, uint8_t v_includeBuiltin_58_, lean_object* v_inst_59_, lean_object* v_toBind_60_, lean_object* v_getOpenDecls_61_, lean_object* v_____do__lift_62_){
_start:
{
lean_object* v___x_63_; lean_object* v___f_64_; lean_object* v___x_65_; 
v___x_63_ = lean_box(v_includeBuiltin_58_);
v___f_64_ = lean_alloc_closure((void*)(l_Lean_findMarkdownDocString_x3f___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_64_, 0, v_____do__lift_56_);
lean_closure_set(v___f_64_, 1, v_declName_57_);
lean_closure_set(v___f_64_, 2, v___x_63_);
lean_closure_set(v___f_64_, 3, v_____do__lift_62_);
lean_closure_set(v___f_64_, 4, v_inst_59_);
v___x_65_ = lean_apply_4(v_toBind_60_, lean_box(0), lean_box(0), v_getOpenDecls_61_, v___f_64_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__1___boxed(lean_object* v_____do__lift_66_, lean_object* v_declName_67_, lean_object* v_includeBuiltin_68_, lean_object* v_inst_69_, lean_object* v_toBind_70_, lean_object* v_getOpenDecls_71_, lean_object* v_____do__lift_72_){
_start:
{
uint8_t v_includeBuiltin_boxed_73_; lean_object* v_res_74_; 
v_includeBuiltin_boxed_73_ = lean_unbox(v_includeBuiltin_68_);
v_res_74_ = l_Lean_findMarkdownDocString_x3f___redArg___lam__1(v_____do__lift_66_, v_declName_67_, v_includeBuiltin_boxed_73_, v_inst_69_, v_toBind_70_, v_getOpenDecls_71_, v_____do__lift_72_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__2(lean_object* v_inst_75_, lean_object* v_declName_76_, uint8_t v_includeBuiltin_77_, lean_object* v_inst_78_, lean_object* v_toBind_79_, lean_object* v_____do__lift_80_){
_start:
{
lean_object* v_getCurrNamespace_81_; lean_object* v_getOpenDecls_82_; lean_object* v___x_83_; lean_object* v___f_84_; lean_object* v___x_85_; 
v_getCurrNamespace_81_ = lean_ctor_get(v_inst_75_, 0);
lean_inc(v_getCurrNamespace_81_);
v_getOpenDecls_82_ = lean_ctor_get(v_inst_75_, 1);
lean_inc(v_getOpenDecls_82_);
lean_dec_ref(v_inst_75_);
v___x_83_ = lean_box(v_includeBuiltin_77_);
lean_inc(v_toBind_79_);
v___f_84_ = lean_alloc_closure((void*)(l_Lean_findMarkdownDocString_x3f___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_84_, 0, v_____do__lift_80_);
lean_closure_set(v___f_84_, 1, v_declName_76_);
lean_closure_set(v___f_84_, 2, v___x_83_);
lean_closure_set(v___f_84_, 3, v_inst_78_);
lean_closure_set(v___f_84_, 4, v_toBind_79_);
lean_closure_set(v___f_84_, 5, v_getOpenDecls_82_);
v___x_85_ = lean_apply_4(v_toBind_79_, lean_box(0), lean_box(0), v_getCurrNamespace_81_, v___f_84_);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___lam__2___boxed(lean_object* v_inst_86_, lean_object* v_declName_87_, lean_object* v_includeBuiltin_88_, lean_object* v_inst_89_, lean_object* v_toBind_90_, lean_object* v_____do__lift_91_){
_start:
{
uint8_t v_includeBuiltin_boxed_92_; lean_object* v_res_93_; 
v_includeBuiltin_boxed_92_ = lean_unbox(v_includeBuiltin_88_);
v_res_93_ = l_Lean_findMarkdownDocString_x3f___redArg___lam__2(v_inst_86_, v_declName_87_, v_includeBuiltin_boxed_92_, v_inst_89_, v_toBind_90_, v_____do__lift_91_);
return v_res_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg(lean_object* v_inst_94_, lean_object* v_inst_95_, lean_object* v_inst_96_, lean_object* v_inst_97_, lean_object* v_declName_98_, uint8_t v_includeBuiltin_99_){
_start:
{
lean_object* v_toBind_100_; lean_object* v_getEnv_101_; lean_object* v___x_102_; lean_object* v___f_103_; lean_object* v___x_104_; 
v_toBind_100_ = lean_ctor_get(v_inst_94_, 1);
lean_inc_n(v_toBind_100_, 2);
lean_dec_ref(v_inst_94_);
v_getEnv_101_ = lean_ctor_get(v_inst_95_, 0);
lean_inc(v_getEnv_101_);
lean_dec_ref(v_inst_95_);
v___x_102_ = lean_box(v_includeBuiltin_99_);
v___f_103_ = lean_alloc_closure((void*)(l_Lean_findMarkdownDocString_x3f___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_103_, 0, v_inst_96_);
lean_closure_set(v___f_103_, 1, v_declName_98_);
lean_closure_set(v___f_103_, 2, v___x_102_);
lean_closure_set(v___f_103_, 3, v_inst_97_);
lean_closure_set(v___f_103_, 4, v_toBind_100_);
v___x_104_ = lean_apply_4(v_toBind_100_, lean_box(0), lean_box(0), v_getEnv_101_, v___f_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___redArg___boxed(lean_object* v_inst_105_, lean_object* v_inst_106_, lean_object* v_inst_107_, lean_object* v_inst_108_, lean_object* v_declName_109_, lean_object* v_includeBuiltin_110_){
_start:
{
uint8_t v_includeBuiltin_boxed_111_; lean_object* v_res_112_; 
v_includeBuiltin_boxed_111_ = lean_unbox(v_includeBuiltin_110_);
v_res_112_ = l_Lean_findMarkdownDocString_x3f___redArg(v_inst_105_, v_inst_106_, v_inst_107_, v_inst_108_, v_declName_109_, v_includeBuiltin_boxed_111_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f(lean_object* v_m_113_, lean_object* v_inst_114_, lean_object* v_inst_115_, lean_object* v_inst_116_, lean_object* v_inst_117_, lean_object* v_declName_118_, uint8_t v_includeBuiltin_119_){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = l_Lean_findMarkdownDocString_x3f___redArg(v_inst_114_, v_inst_115_, v_inst_116_, v_inst_117_, v_declName_118_, v_includeBuiltin_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___boxed(lean_object* v_m_121_, lean_object* v_inst_122_, lean_object* v_inst_123_, lean_object* v_inst_124_, lean_object* v_inst_125_, lean_object* v_declName_126_, lean_object* v_includeBuiltin_127_){
_start:
{
uint8_t v_includeBuiltin_boxed_128_; lean_object* v_res_129_; 
v_includeBuiltin_boxed_128_ = lean_unbox(v_includeBuiltin_127_);
v_res_129_ = l_Lean_findMarkdownDocString_x3f(v_m_121_, v_inst_122_, v_inst_123_, v_inst_124_, v_inst_125_, v_declName_126_, v_includeBuiltin_boxed_128_);
return v_res_129_;
}
}
lean_object* runtime_initialize_Lean_DocString_Extension(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_Markdown(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_Links(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Tactic_Doc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Term_Doc(uint8_t builtin);
lean_object* runtime_initialize_Lean_ResolveName(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_DocString(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_DocString_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Markdown(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Links(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Tactic_Doc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Term_Doc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ResolveName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_DocString(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_DocString_Extension(uint8_t builtin);
lean_object* initialize_Lean_DocString_Markdown(uint8_t builtin);
lean_object* initialize_Lean_DocString_Links(uint8_t builtin);
lean_object* initialize_Lean_Parser_Tactic_Doc(uint8_t builtin);
lean_object* initialize_Lean_Parser_Term_Doc(uint8_t builtin);
lean_object* initialize_Lean_ResolveName(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_DocString(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_DocString_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_Markdown(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_Links(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Tactic_Doc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Term_Doc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ResolveName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_DocString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_DocString(builtin);
}
#ifdef __cplusplus
}
#endif
