// Lean compiler output
// Module: Lean.Elab.BuiltinDo.Basic
// Imports: public import Lean.Elab.Do.Basic meta import Lean.Parser.Do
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFVarFromUserName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_addLocalVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_withLCtxKeepingMutVarDefs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_elabDoElem(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkHole(lean_object*, uint8_t);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoIdDecl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoIdDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoIdDecl___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoIdDecl___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoIdDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoIdDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoIdDecl___lam__0(lean_object* v___x_1_, lean_object* v_x_2_, lean_object* v_k_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v___y_12_; uint8_t v___y_13_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFVarFromUserName(v___x_1_, v___y_7_, v___y_8_, v___y_9_, v___y_10_);
v___y_12_ = _res.v0;
v___y_13_ = _res.v1;
}
if (v___y_13_ == 0)
{
lean_object* v___y_14_; uint8_t v___y_15_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_addLocalVarInfo(v_x_2_, v___y_12_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_);
v___y_14_ = _res.v0;
v___y_15_ = _res.v1;
}
if (v___y_15_ == 0)
{
lean_object* v___x_16_; 
lean_dec(v___y_14_);
lean_inc(v___y_10_);
lean_inc_ref(v___y_9_);
lean_inc(v___y_8_);
lean_inc_ref(v___y_7_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc_ref(v___y_4_);
v___x_16_ = lean_apply_8(v_k_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_16_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_16_);
lean_dec_ref(v___x_16_);
return _res;
}
else
{
uint8_t v_tag_17_; 
lean_dec_ref(v_k_3_);
v_tag_17_ = 1;
struct lean_results_1 _res = {v___y_14_, v_tag_17_};
return _res;
}
}
else
{
lean_dec_ref(v_k_3_);
lean_dec(v_x_2_);
struct lean_results_1 _res = {v___y_12_, v___y_13_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoIdDecl___lam__0___boxed(lean_object* v___x_18_, lean_object* v_x_19_, lean_object* v_k_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoIdDecl___lam__0(v___x_18_, v_x_19_, v_k_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec_ref(v___y_21_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoIdDecl___lam__1(lean_object* v_ref_30_, lean_object* v_lctx_31_, lean_object* v_a_32_, lean_object* v___x_33_, lean_object* v___f_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
lean_object* v_toCold_43_; lean_object* v_currRecDepth_44_; lean_object* v_ref_45_; uint16_t v_optionFlags_46_; uint8_t v_suppressElabErrors_47_; uint8_t v_checkDeprecated_48_; uint8_t v_isRecordingDeps_49_; lean_object* v_ref_50_; lean_object* v___x_51_; lean_object* v___y_52_; uint8_t v___y_53_; 
v_toCold_43_ = lean_ctor_get(v___y_40_, 0);
v_currRecDepth_44_ = lean_ctor_get(v___y_40_, 1);
v_ref_45_ = lean_ctor_get(v___y_40_, 2);
v_optionFlags_46_ = lean_ctor_get_uint16(v___y_40_, sizeof(void*)*3);
v_suppressElabErrors_47_ = lean_ctor_get_uint8(v___y_40_, sizeof(void*)*3 + 2);
v_checkDeprecated_48_ = lean_ctor_get_uint8(v___y_40_, sizeof(void*)*3 + 3);
v_isRecordingDeps_49_ = lean_ctor_get_uint8(v___y_40_, sizeof(void*)*3 + 4);
v_ref_50_ = l_Lean_replaceRef(v_ref_30_, v_ref_45_);
lean_inc(v_currRecDepth_44_);
lean_inc_ref(v_toCold_43_);
v___x_51_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_51_, 0, v_toCold_43_);
lean_ctor_set(v___x_51_, 1, v_currRecDepth_44_);
lean_ctor_set(v___x_51_, 2, v_ref_50_);
lean_ctor_set_uint16(v___x_51_, sizeof(void*)*3, v_optionFlags_46_);
lean_ctor_set_uint8(v___x_51_, sizeof(void*)*3 + 2, v_suppressElabErrors_47_);
lean_ctor_set_uint8(v___x_51_, sizeof(void*)*3 + 3, v_checkDeprecated_48_);
lean_ctor_set_uint8(v___x_51_, sizeof(void*)*3 + 4, v_isRecordingDeps_49_);
lean_inc_ref(v_a_32_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_withLCtxKeepingMutVarDefs___redArg(v_lctx_31_, v_a_32_, v___x_33_, v___f_34_, v___y_35_, v___y_36_, v___y_37_, v___y_38_, v___y_39_, v___x_51_, v___y_41_);
v___y_52_ = _res.v0;
v___y_53_ = _res.v1;
}
lean_dec_ref_known(v___x_51_, 3);
struct lean_results_1 _res = {v___y_52_, v___y_53_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoIdDecl___lam__1___boxed(lean_object* v_ref_54_, lean_object* v_lctx_55_, lean_object* v_a_56_, lean_object* v___x_57_, lean_object* v___f_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
lean_object* v_res_67_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoIdDecl___lam__1(v_ref_54_, v_lctx_55_, v_a_56_, v___x_57_, v___f_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_);
v_res_67_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_67_, 0, _res.v0);
}
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
lean_dec_ref(v___y_59_);
lean_dec_ref(v_a_56_);
lean_dec(v_ref_54_);
return v_res_67_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoIdDecl(lean_object* v_x_68_, lean_object* v_xType_x3f_69_, lean_object* v_rhs_70_, lean_object* v_k_71_, uint8_t v_kind_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_){
_start:
{
lean_object* v___y_82_; 
if (!lean_is_scalar(v_xType_x3f_69_))
{
lean_object* v_val_96_; 
v_val_96_ = lean_ctor_get(v_xType_x3f_69_, 0);
lean_inc(v_val_96_);
lean_dec_ref_known(v_xType_x3f_69_, 1);
v___y_82_ = v_val_96_;
goto v___jp_81_;
}
else
{
uint8_t v___x_94_; lean_object* v___x_95_; 
v___x_94_ = 0;
v___x_95_ = l_Lean_mkHole(v_x_68_, v___x_94_);
v___y_82_ = v___x_95_;
goto v___jp_81_;
}
v___jp_81_:
{
lean_object* v___y_83_; uint8_t v___y_84_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabType(v___y_82_, v_a_74_, v_a_75_, v_a_76_, v_a_77_, v_a_78_, v_a_79_);
v___y_83_ = _res.v0;
v___y_84_ = _res.v1;
}
if (v___y_84_ == 0)
{
lean_object* v_lctx_85_; lean_object* v_ref_86_; lean_object* v___x_87_; lean_object* v___f_88_; lean_object* v___f_89_; lean_object* v___x_90_; uint8_t v___x_91_; 
v_lctx_85_ = lean_ctor_get(v_a_76_, 2);
v_ref_86_ = lean_ctor_get(v_a_78_, 2);
v___x_87_ = l_Lean_TSyntax_getId(v_x_68_);
lean_inc_n(v___x_87_, 2);
v___f_88_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoIdDecl___lam__0___boxed), 11, 3);
lean_closure_set(v___f_88_, 0, v___x_87_);
lean_closure_set(v___f_88_, 1, v_x_68_);
lean_closure_set(v___f_88_, 2, v_k_71_);
lean_inc_ref(v_a_73_);
lean_inc_ref(v_lctx_85_);
lean_inc(v_ref_86_);
v___f_89_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoIdDecl___lam__1___boxed), 13, 5);
lean_closure_set(v___f_89_, 0, v_ref_86_);
lean_closure_set(v___f_89_, 1, v_lctx_85_);
lean_closure_set(v___f_89_, 2, v_a_73_);
lean_closure_set(v___f_89_, 3, v___x_87_);
lean_closure_set(v___f_89_, 4, v___f_88_);
v___x_90_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_90_, 0, v___x_87_);
lean_ctor_set(v___x_90_, 1, v___y_83_);
lean_ctor_set(v___x_90_, 2, v___f_89_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*3, v_kind_72_);
v___x_91_ = 1;
return l_Lean_Elab_Do_elabDoElem(v_rhs_70_, v___x_90_, v___x_91_, v_a_73_, v_a_74_, v_a_75_, v_a_76_, v_a_77_, v_a_78_, v_a_79_);
}
else
{
lean_dec_ref(v_k_71_);
lean_dec(v_rhs_70_);
lean_dec(v_x_68_);
struct lean_results_1 _res = {v___y_83_, v___y_84_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoIdDecl___boxed(lean_object* v_x_97_, lean_object* v_xType_x3f_98_, lean_object* v_rhs_99_, lean_object* v_k_100_, lean_object* v_kind_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
uint8_t v_kind_boxed_110_; lean_object* v_res_111_; 
v_kind_boxed_110_ = lean_unbox(v_kind_101_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoIdDecl(v_x_97_, v_xType_x3f_98_, v_rhs_99_, v_k_100_, v_kind_boxed_110_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_);
v_res_111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_111_, 0, _res.v0);
}
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
lean_dec_ref(v_a_102_);
return v_res_111_;
}
}
lean_object* runtime_initialize_Lean_Elab_Do_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_BuiltinDo_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Do_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Do(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_BuiltinDo_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Do_Basic(uint8_t builtin);
lean_object* initialize_Lean_Parser_Do(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_BuiltinDo_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Do_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_BuiltinDo_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_BuiltinDo_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_BuiltinDo_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
