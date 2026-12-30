// Lean compiler output
// Module: Lean.Server.Completion.CompletionResolution
// Imports: public import Lean.Data.Lsp public import Lean.Server.Completion.CompletionInfoSelection public import Lean.Linter.Deprecated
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
struct lean_results_1 l_Lean_Meta_ppExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_findCompletionInfosAt(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Elab_CompletionInfo_lctx(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_addParenHeuristic(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Lean_Options_empty;
struct lean_results_1 l_Lean_findDocString_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
extern lean_object* l_Lean_Linter_instInhabitedDeprecationEntry_default;
extern lean_object* l_Lean_Linter_deprecatedAttr;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* lean_local_ctx_find(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_CompletionItem_resolve___lam__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_CompletionItem_resolve___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_CompletionItem_resolve___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_CompletionItem_resolve___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_CompletionItem_resolve___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Lsp_CompletionItem_resolve___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_CompletionItem_resolve___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_CompletionItem_resolve___closed__0 = (const lean_object*)&l_Lean_Lsp_CompletionItem_resolve___closed__0_value;
static const lean_string_object l_Lean_Lsp_CompletionItem_resolve___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\n\n"};
static const lean_object* l_Lean_Lsp_CompletionItem_resolve___closed__1 = (const lean_object*)&l_Lean_Lsp_CompletionItem_resolve___closed__1_value;
static const lean_string_object l_Lean_Lsp_CompletionItem_resolve___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Lean_Lsp_CompletionItem_resolve___closed__2 = (const lean_object*)&l_Lean_Lsp_CompletionItem_resolve___closed__2_value;
static const lean_string_object l_Lean_Lsp_CompletionItem_resolve___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "(some "};
static const lean_object* l_Lean_Lsp_CompletionItem_resolve___closed__3 = (const lean_object*)&l_Lean_Lsp_CompletionItem_resolve___closed__3_value;
static const lean_string_object l_Lean_Lsp_CompletionItem_resolve___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Lsp_CompletionItem_resolve___closed__4 = (const lean_object*)&l_Lean_Lsp_CompletionItem_resolve___closed__4_value;
static const lean_closure_object l_Lean_Lsp_CompletionItem_resolve___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Lsp_CompletionItem_resolve___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_CompletionItem_resolve___closed__5 = (const lean_object*)&l_Lean_Lsp_CompletionItem_resolve___closed__5_value;
static const lean_string_object l_Lean_Lsp_CompletionItem_resolve___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Lsp_CompletionItem_resolve___closed__6 = (const lean_object*)&l_Lean_Lsp_CompletionItem_resolve___closed__6_value;
static const lean_string_object l_Lean_Lsp_CompletionItem_resolve___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "` has been deprecated, use `"};
static const lean_object* l_Lean_Lsp_CompletionItem_resolve___closed__7 = (const lean_object*)&l_Lean_Lsp_CompletionItem_resolve___closed__7_value;
static const lean_string_object l_Lean_Lsp_CompletionItem_resolve___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "` instead."};
static const lean_object* l_Lean_Lsp_CompletionItem_resolve___closed__8 = (const lean_object*)&l_Lean_Lsp_CompletionItem_resolve___closed__8_value;
static const lean_string_object l_Lean_Lsp_CompletionItem_resolve___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` has been deprecated."};
static const lean_object* l_Lean_Lsp_CompletionItem_resolve___closed__9 = (const lean_object*)&l_Lean_Lsp_CompletionItem_resolve___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_CompletionItem_resolve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_CompletionItem_resolve___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_resolveCompletionItem_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_resolveCompletionItem_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___x_8_; 
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc_ref(v___y_3_);
v___x_8_ = lean_apply_6(v_k_1_, v_b_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_8_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_8_);
lean_dec_ref(v___x_8_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg___lam__0___boxed(lean_object* v_k_9_, lean_object* v_b_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_){
_start:
{
lean_object* v_res_16_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg___lam__0(v_k_9_, v_b_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_);
v_res_16_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_16_, 0, _res.v0);
}
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
lean_dec(v___y_12_);
lean_dec_ref(v___y_11_);
return v_res_16_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg(lean_object* v_name_17_, uint8_t v_bi_18_, lean_object* v_type_19_, lean_object* v_k_20_, uint8_t v_kind_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v___f_27_; lean_object* v___y_28_; uint8_t v___y_29_; 
v___f_27_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_27_, 0, v_k_20_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_17_, v_bi_18_, v_type_19_, v___f_27_, v_kind_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
v___y_28_ = _res.v0;
v___y_29_ = _res.v1;
}
if (v___y_29_ == 0)
{
uint8_t v_tag_30_; 
v_tag_30_ = 0;
struct lean_results_1 _res = {v___y_28_, v_tag_30_};
return _res;
}
else
{
uint8_t v_tag_31_; 
v_tag_31_ = 1;
struct lean_results_1 _res = {v___y_28_, v_tag_31_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg___boxed(lean_object* v_name_32_, lean_object* v_bi_33_, lean_object* v_type_34_, lean_object* v_k_35_, lean_object* v_kind_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
uint8_t v_bi_boxed_42_; uint8_t v_kind_boxed_43_; lean_object* v_res_44_; 
v_bi_boxed_42_ = lean_unbox(v_bi_33_);
v_kind_boxed_43_ = lean_unbox(v_kind_36_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg(v_name_32_, v_bi_boxed_42_, v_type_34_, v_k_35_, v_kind_boxed_43_, v___y_37_, v___y_38_, v___y_39_, v___y_40_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
return v_res_44_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0(lean_object* v_00_u03b1_45_, lean_object* v_name_46_, uint8_t v_bi_47_, lean_object* v_type_48_, lean_object* v_k_49_, uint8_t v_kind_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg(v_name_46_, v_bi_47_, v_type_48_, v_k_49_, v_kind_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___boxed(lean_object* v_00_u03b1_58_, lean_object* v_name_59_, lean_object* v_bi_60_, lean_object* v_type_61_, lean_object* v_k_62_, lean_object* v_kind_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_){
_start:
{
uint8_t v_bi_boxed_69_; uint8_t v_kind_boxed_70_; lean_object* v_res_71_; 
v_bi_boxed_69_ = lean_unbox(v_bi_60_);
v_kind_boxed_70_ = lean_unbox(v_kind_63_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0(v_00_u03b1_58_, v_name_59_, v_bi_boxed_69_, v_type_61_, v_k_62_, v_kind_boxed_70_, v___y_64_, v___y_65_, v___y_66_, v___y_67_);
v_res_71_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_71_, 0, _res.v0);
}
lean_dec(v___y_67_);
lean_dec_ref(v___y_66_);
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg___lam__0___boxed(lean_object* v_body_72_, lean_object* v_k_73_, lean_object* v_arg_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg___lam__0(v_body_72_, v_k_73_, v_arg_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
lean_dec(v___y_76_);
lean_dec_ref(v___y_75_);
lean_dec_ref(v_arg_74_);
lean_dec_ref(v_body_72_);
return v_res_80_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg(lean_object* v_e_81_, lean_object* v_k_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_){
_start:
{
if (lean_ptr_tag(v_e_81_) == 7)
{
lean_object* v_binderName_88_; lean_object* v_binderType_89_; lean_object* v_body_90_; uint8_t v_binderInfo_91_; uint8_t v___x_92_; uint8_t v___x_93_; 
v_binderName_88_ = lean_ctor_get(v_e_81_, 0);
v_binderType_89_ = lean_ctor_get(v_e_81_, 1);
v_body_90_ = lean_ctor_get(v_e_81_, 2);
v_binderInfo_91_ = lean_ctor_get_uint8(v_e_81_, sizeof(void*)*3 + 8);
v___x_92_ = 1;
v___x_93_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_91_, v___x_92_);
if (v___x_93_ == 0)
{
lean_object* v___x_94_; 
lean_inc(v_a_86_);
lean_inc_ref(v_a_85_);
lean_inc(v_a_84_);
lean_inc_ref(v_a_83_);
v___x_94_ = lean_apply_6(v_k_82_, v_e_81_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_94_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_94_);
lean_dec_ref(v___x_94_);
return _res;
}
else
{
lean_object* v___f_95_; uint8_t v___x_96_; 
lean_inc_ref(v_body_90_);
lean_inc_ref(v_binderType_89_);
lean_inc(v_binderName_88_);
lean_dec_ref_known(v_e_81_, 3);
v___f_95_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_95_, 0, v_body_90_);
lean_closure_set(v___f_95_, 1, v_k_82_);
v___x_96_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix_spec__0___redArg(v_binderName_88_, v_binderInfo_91_, v_binderType_89_, v___f_95_, v___x_96_, v_a_83_, v_a_84_, v_a_85_, v_a_86_);
}
}
else
{
lean_object* v___x_99_; 
lean_inc(v_a_86_);
lean_inc_ref(v_a_85_);
lean_inc(v_a_84_);
lean_inc_ref(v_a_83_);
v___x_99_ = lean_apply_6(v_k_82_, v_e_81_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_99_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_99_);
lean_dec_ref(v___x_99_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg___lam__0(lean_object* v_body_100_, lean_object* v_k_101_, lean_object* v_arg_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
lean_object* v___x_108_; 
v___x_108_ = lean_expr_instantiate1(v_body_100_, v_arg_102_);
return l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg(v___x_108_, v_k_101_, v___y_103_, v___y_104_, v___y_105_, v___y_106_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg___boxed(lean_object* v_e_111_, lean_object* v_k_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_){
_start:
{
lean_object* v_res_118_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg(v_e_111_, v_k_112_, v_a_113_, v_a_114_, v_a_115_, v_a_116_);
v_res_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_118_, 0, _res.v0);
}
lean_dec(v_a_116_);
lean_dec_ref(v_a_115_);
lean_dec(v_a_114_);
lean_dec_ref(v_a_113_);
return v_res_118_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix(lean_object* v_00_u03b1_119_, lean_object* v_e_120_, lean_object* v_k_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_){
_start:
{
return l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg(v_e_120_, v_k_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___boxed(lean_object* v_00_u03b1_129_, lean_object* v_e_130_, lean_object* v_k_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_){
_start:
{
lean_object* v_res_137_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix(v_00_u03b1_129_, v_e_130_, v_k_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_);
v_res_137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_137_, 0, _res.v0);
}
lean_dec(v_a_135_);
lean_dec_ref(v_a_134_);
lean_dec(v_a_133_);
lean_dec_ref(v_a_132_);
return v_res_137_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0___redArg(lean_object* v_declName_138_, uint8_t v_includeBuiltin_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
lean_object* v___x_143_; lean_object* v_toCold_144_; lean_object* v_env_145_; lean_object* v_ref_146_; lean_object* v_currNamespace_147_; lean_object* v_openDecls_148_; lean_object* v___x_149_; lean_object* v___y_150_; uint8_t v___y_151_; 
v___x_143_ = lean_st_ref_get(v___y_141_);
v_toCold_144_ = lean_ctor_get(v___y_140_, 0);
v_env_145_ = lean_ctor_get(v___x_143_, 0);
lean_inc_ref(v_env_145_);
lean_dec(v___x_143_);
v_ref_146_ = lean_ctor_get(v___y_140_, 2);
v_currNamespace_147_ = lean_ctor_get(v_toCold_144_, 4);
v_openDecls_148_ = lean_ctor_get(v_toCold_144_, 5);
v___x_149_ = l_Lean_Options_empty;
lean_inc(v_openDecls_148_);
lean_inc(v_currNamespace_147_);
{
struct lean_results_1 _res = l_Lean_findDocString_x3f(v_env_145_, v_declName_138_, v_includeBuiltin_139_, v___x_149_, v_currNamespace_147_, v_openDecls_148_);
v___y_150_ = _res.v0;
v___y_151_ = _res.v1;
}
if (v___y_151_ == 0)
{
uint8_t v_tag_152_; 
v_tag_152_ = 0;
struct lean_results_1 _res = {v___y_150_, v_tag_152_};
return _res;
}
else
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v_tag_157_; 
v___x_153_ = lean_io_error_to_string(v___y_150_);
v___x_154_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
v___x_155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_155_, 0, v___x_154_);
lean_inc(v_ref_146_);
v___x_156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_156_, 0, v_ref_146_);
lean_ctor_set(v___x_156_, 1, v___x_155_);
v_tag_157_ = 1;
struct lean_results_1 _res = {v___x_156_, v_tag_157_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0___redArg___boxed(lean_object* v_declName_158_, lean_object* v_includeBuiltin_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_){
_start:
{
uint8_t v_includeBuiltin_boxed_163_; lean_object* v_res_164_; 
v_includeBuiltin_boxed_163_ = lean_unbox(v_includeBuiltin_159_);
{
struct lean_results_1 _res = l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0___redArg(v_declName_158_, v_includeBuiltin_boxed_163_, v___y_160_, v___y_161_);
v_res_164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_164_, 0, _res.v0);
}
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
return v_res_164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0(lean_object* v_declName_165_, uint8_t v_includeBuiltin_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_){
_start:
{
return l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0___redArg(v_declName_165_, v_includeBuiltin_166_, v___y_169_, v___y_170_);
}
}
LEAN_EXPORT lean_object* l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0___boxed(lean_object* v_declName_174_, lean_object* v_includeBuiltin_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_){
_start:
{
uint8_t v_includeBuiltin_boxed_181_; lean_object* v_res_182_; 
v_includeBuiltin_boxed_181_ = lean_unbox(v_includeBuiltin_175_);
{
struct lean_results_1 _res = l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0(v_declName_174_, v_includeBuiltin_boxed_181_, v___y_176_, v___y_177_, v___y_178_, v___y_179_);
v_res_182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_182_, 0, _res.v0);
}
lean_dec(v___y_179_);
lean_dec_ref(v___y_178_);
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_CompletionItem_resolve___lam__0(lean_object* v_docValue_183_){
_start:
{
uint8_t v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_184_ = 1;
v___x_185_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_185_, 0, v_docValue_183_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*1, v___x_184_);
v___x_186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_186_, 0, v___x_185_);
return v___x_186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_CompletionItem_resolve___lam__1(lean_object* v_typeWithoutImplicits_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_){
_start:
{
lean_object* v___y_193_; uint8_t v___y_194_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_typeWithoutImplicits_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
v___y_193_ = _res.v0;
v___y_194_ = _res.v1;
}
if (v___y_194_ == 0)
{
lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; uint8_t v_tag_198_; 
v___x_195_ = l_Std_Format_defWidth;
v___x_196_ = lean_unsigned_to_nat(0u);
v___x_197_ = l_Std_Format_pretty(v___y_193_, v___x_195_, v___x_196_, v___x_196_);
v_tag_198_ = 0;
struct lean_results_1 _res = {v___x_197_, v_tag_198_};
return _res;
}
else
{
uint8_t v_tag_199_; 
v_tag_199_ = 1;
struct lean_results_1 _res = {v___y_193_, v_tag_199_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_CompletionItem_resolve___lam__1___boxed(lean_object* v_typeWithoutImplicits_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l_Lean_Lsp_CompletionItem_resolve___lam__1(v_typeWithoutImplicits_200_, v___y_201_, v___y_202_, v___y_203_, v___y_204_);
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_CompletionItem_resolve___lam__2(lean_object* v_documentation_x3f_207_, lean_object* v___f_208_, lean_object* v_docStringPrefix_209_){
_start:
{
if (!lean_is_scalar(v_docStringPrefix_209_))
{
lean_object* v_val_210_; lean_object* v___x_211_; 
v_val_210_ = lean_ctor_get(v_docStringPrefix_209_, 0);
lean_inc(v_val_210_);
lean_dec_ref_known(v_docStringPrefix_209_, 1);
v___x_211_ = lean_apply_1(v___f_208_, v_val_210_);
return v___x_211_;
}
else
{
lean_dec_ref(v___f_208_);
lean_inc(v_documentation_x3f_207_);
return v_documentation_x3f_207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_CompletionItem_resolve___lam__2___boxed(lean_object* v_documentation_x3f_212_, lean_object* v___f_213_, lean_object* v_docStringPrefix_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Lean_Lsp_CompletionItem_resolve___lam__2(v_documentation_x3f_212_, v___f_213_, v_docStringPrefix_214_);
lean_dec(v_documentation_x3f_212_);
return v_res_215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_CompletionItem_resolve(lean_object* v_item_226_, lean_object* v_id_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_){
_start:
{
lean_object* v___y_234_; lean_object* v___y_235_; lean_object* v___y_236_; lean_object* v___y_237_; lean_object* v___y_238_; lean_object* v___y_239_; lean_object* v___y_240_; lean_object* v___y_241_; lean_object* v___f_244_; lean_object* v___y_246_; lean_object* v___y_247_; lean_object* v___y_248_; lean_object* v___y_249_; lean_object* v___y_250_; lean_object* v___y_251_; lean_object* v___y_252_; lean_object* v___y_253_; lean_object* v___y_254_; lean_object* v___y_260_; lean_object* v___y_261_; lean_object* v___y_262_; lean_object* v___y_263_; lean_object* v___y_264_; lean_object* v___y_265_; lean_object* v___y_266_; lean_object* v___y_267_; lean_object* v___y_268_; lean_object* v___y_269_; lean_object* v_docString_x3f_270_; lean_object* v___y_285_; lean_object* v___y_286_; lean_object* v___y_287_; lean_object* v___y_288_; lean_object* v___y_289_; lean_object* v___y_290_; lean_object* v___y_291_; lean_object* v___y_292_; lean_object* v___y_293_; lean_object* v___y_294_; lean_object* v___y_295_; uint8_t v___y_296_; lean_object* v___y_297_; lean_object* v___y_304_; lean_object* v___y_305_; lean_object* v___y_306_; lean_object* v___y_307_; lean_object* v___y_308_; lean_object* v___y_309_; lean_object* v___y_310_; lean_object* v___y_311_; lean_object* v___y_312_; lean_object* v___y_313_; lean_object* v___y_314_; uint8_t v___y_315_; lean_object* v___y_316_; lean_object* v___f_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v_env_321_; lean_object* v_item_323_; lean_object* v_label_324_; lean_object* v_detail_x3f_325_; lean_object* v_documentation_x3f_326_; lean_object* v_kind_x3f_327_; lean_object* v_textEdit_x3f_328_; lean_object* v_sortText_x3f_329_; lean_object* v_data_x3f_330_; lean_object* v_tags_x3f_331_; lean_object* v___y_332_; lean_object* v___y_333_; lean_object* v_label_378_; lean_object* v_detail_x3f_379_; lean_object* v_documentation_x3f_380_; lean_object* v_kind_x3f_381_; lean_object* v_textEdit_x3f_382_; lean_object* v_sortText_x3f_383_; lean_object* v_data_x3f_384_; lean_object* v_tags_x3f_385_; lean_object* v_a_387_; lean_object* v_val_390_; 
v___f_244_ = ((lean_object*)(l_Lean_Lsp_CompletionItem_resolve___closed__0));
v___f_318_ = ((lean_object*)(l_Lean_Lsp_CompletionItem_resolve___closed__5));
v___x_319_ = l_Lean_Linter_instInhabitedDeprecationEntry_default;
v___x_320_ = lean_st_ref_get(v_a_231_);
v_env_321_ = lean_ctor_get(v___x_320_, 0);
lean_inc_ref(v_env_321_);
lean_dec(v___x_320_);
v_label_378_ = lean_ctor_get(v_item_226_, 0);
lean_inc_ref(v_label_378_);
v_detail_x3f_379_ = lean_ctor_get(v_item_226_, 1);
lean_inc(v_detail_x3f_379_);
v_documentation_x3f_380_ = lean_ctor_get(v_item_226_, 2);
lean_inc(v_documentation_x3f_380_);
v_kind_x3f_381_ = lean_ctor_get(v_item_226_, 3);
lean_inc(v_kind_x3f_381_);
v_textEdit_x3f_382_ = lean_ctor_get(v_item_226_, 4);
lean_inc(v_textEdit_x3f_382_);
v_sortText_x3f_383_ = lean_ctor_get(v_item_226_, 5);
lean_inc(v_sortText_x3f_383_);
v_data_x3f_384_ = lean_ctor_get(v_item_226_, 6);
lean_inc(v_data_x3f_384_);
v_tags_x3f_385_ = lean_ctor_get(v_item_226_, 7);
lean_inc(v_tags_x3f_385_);
if (!lean_is_scalar(v_detail_x3f_379_))
{
v_item_323_ = v_item_226_;
v_label_324_ = v_label_378_;
v_detail_x3f_325_ = v_detail_x3f_379_;
v_documentation_x3f_326_ = v_documentation_x3f_380_;
v_kind_x3f_327_ = v_kind_x3f_381_;
v_textEdit_x3f_328_ = v_textEdit_x3f_382_;
v_sortText_x3f_329_ = v_sortText_x3f_383_;
v_data_x3f_330_ = v_data_x3f_384_;
v_tags_x3f_331_ = v_tags_x3f_385_;
v___y_332_ = v_a_230_;
v___y_333_ = v_a_231_;
goto v___jp_322_;
}
else
{
lean_dec_ref(v_item_226_);
if (lean_ptr_tag(v_id_227_) == 0)
{
lean_object* v_declName_395_; uint8_t v___x_396_; lean_object* v___x_397_; 
v_declName_395_ = lean_ctor_get(v_id_227_, 0);
v___x_396_ = 0;
v___x_397_ = l_Lean_Environment_find_x3f(v_env_321_, v_declName_395_, v___x_396_);
if (!lean_is_scalar(v___x_397_))
{
lean_object* v_val_398_; lean_object* v___x_399_; 
v_val_398_ = lean_ctor_get(v___x_397_, 0);
lean_inc(v_val_398_);
lean_dec_ref_known(v___x_397_, 1);
v___x_399_ = l_Lean_ConstantInfo_type(v_val_398_);
lean_dec(v_val_398_);
v_val_390_ = v___x_399_;
goto v___jp_389_;
}
else
{
v_a_387_ = v_detail_x3f_379_;
goto v___jp_386_;
}
}
else
{
lean_object* v_id_400_; lean_object* v_lctx_401_; lean_object* v___x_402_; 
v_id_400_ = lean_ctor_get(v_id_227_, 0);
v_lctx_401_ = lean_ctor_get(v_a_228_, 2);
v___x_402_ = lean_local_ctx_find(v_lctx_401_, v_id_400_);
if (!lean_is_scalar(v___x_402_))
{
lean_object* v_val_403_; lean_object* v___x_404_; 
v_val_403_ = lean_ctor_get(v___x_402_, 0);
lean_inc(v_val_403_);
lean_dec_ref_known(v___x_402_, 1);
v___x_404_ = l_Lean_LocalDecl_type(v_val_403_);
lean_dec(v_val_403_);
v_val_390_ = v___x_404_;
goto v___jp_389_;
}
else
{
v_a_387_ = v_detail_x3f_379_;
goto v___jp_386_;
}
}
}
v___jp_233_:
{
lean_object* v___x_242_; uint8_t v_tag_243_; 
v___x_242_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_242_, 0, v___y_237_);
lean_ctor_set(v___x_242_, 1, v___y_240_);
lean_ctor_set(v___x_242_, 2, v___y_241_);
lean_ctor_set(v___x_242_, 3, v___y_234_);
lean_ctor_set(v___x_242_, 4, v___y_235_);
lean_ctor_set(v___x_242_, 5, v___y_239_);
lean_ctor_set(v___x_242_, 6, v___y_236_);
lean_ctor_set(v___x_242_, 7, v___y_238_);
v_tag_243_ = 0;
struct lean_results_1 _res = {v___x_242_, v_tag_243_};
return _res;
}
v___jp_245_:
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_255_ = ((lean_object*)(l_Lean_Lsp_CompletionItem_resolve___closed__1));
v___x_256_ = lean_string_append(v___y_254_, v___x_255_);
v___x_257_ = lean_string_append(v___x_256_, v___y_253_);
lean_dec_ref(v___y_253_);
v___x_258_ = l_Lean_Lsp_CompletionItem_resolve___lam__0(v___x_257_);
v___y_234_ = v___y_246_;
v___y_235_ = v___y_247_;
v___y_236_ = v___y_248_;
v___y_237_ = v___y_249_;
v___y_238_ = v___y_250_;
v___y_239_ = v___y_252_;
v___y_240_ = v___y_251_;
v___y_241_ = v___x_258_;
goto v___jp_233_;
}
v___jp_259_:
{
if (!lean_is_scalar(v___y_265_))
{
lean_dec(v___y_267_);
if (!lean_is_scalar(v_docString_x3f_270_))
{
lean_object* v_val_274_; 
lean_dec_ref(v___y_261_);
v_val_274_ = lean_ctor_get(v___y_265_, 0);
lean_inc(v_val_274_);
lean_dec_ref_known(v___y_265_, 1);
if (!lean_is_scalar(v_val_274_))
{
lean_object* v_val_277_; lean_object* v_val_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; 
v_val_277_ = lean_ctor_get(v_docString_x3f_270_, 0);
lean_inc(v_val_277_);
lean_dec_ref_known(v_docString_x3f_270_, 1);
v_val_278_ = lean_ctor_get(v_val_274_, 0);
lean_inc(v_val_278_);
lean_dec_ref_known(v_val_274_, 1);
v___x_279_ = ((lean_object*)(l_Lean_Lsp_CompletionItem_resolve___closed__3));
v___x_280_ = l_addParenHeuristic(v_val_278_);
v___x_281_ = lean_string_append(v___x_279_, v___x_280_);
lean_dec_ref(v___x_280_);
v___x_282_ = ((lean_object*)(l_Lean_Lsp_CompletionItem_resolve___closed__4));
v___x_283_ = lean_string_append(v___x_281_, v___x_282_);
v___y_246_ = v___y_260_;
v___y_247_ = v___y_262_;
v___y_248_ = v___y_263_;
v___y_249_ = v___y_264_;
v___y_250_ = v___y_266_;
v___y_251_ = v___y_268_;
v___y_252_ = v___y_269_;
v___y_253_ = v_val_277_;
v___y_254_ = v___x_283_;
goto v___jp_245_;
}
else
{
lean_object* v_val_275_; lean_object* v___x_276_; 
v_val_275_ = lean_ctor_get(v_docString_x3f_270_, 0);
lean_inc(v_val_275_);
lean_dec_ref_known(v_docString_x3f_270_, 1);
v___x_276_ = ((lean_object*)(l_Lean_Lsp_CompletionItem_resolve___closed__2));
v___y_246_ = v___y_260_;
v___y_247_ = v___y_262_;
v___y_248_ = v___y_263_;
v___y_249_ = v___y_264_;
v___y_250_ = v___y_266_;
v___y_251_ = v___y_268_;
v___y_252_ = v___y_269_;
v___y_253_ = v_val_275_;
v___y_254_ = v___x_276_;
goto v___jp_245_;
}
}
else
{
lean_object* v_val_272_; lean_object* v___x_273_; 
v_val_272_ = lean_ctor_get(v___y_265_, 0);
lean_inc(v_val_272_);
lean_dec_ref_known(v___y_265_, 1);
v___x_273_ = lean_apply_1(v___y_261_, v_val_272_);
v___y_234_ = v___y_260_;
v___y_235_ = v___y_262_;
v___y_236_ = v___y_263_;
v___y_237_ = v___y_264_;
v___y_238_ = v___y_266_;
v___y_239_ = v___y_269_;
v___y_240_ = v___y_268_;
v___y_241_ = v___x_273_;
goto v___jp_233_;
}
}
else
{
if (lean_obj_tag(v_docString_x3f_270_) == 0)
{
lean_dec_ref(v___y_261_);
v___y_234_ = v___y_260_;
v___y_235_ = v___y_262_;
v___y_236_ = v___y_263_;
v___y_237_ = v___y_264_;
v___y_238_ = v___y_266_;
v___y_239_ = v___y_269_;
v___y_240_ = v___y_268_;
v___y_241_ = v___y_267_;
goto v___jp_233_;
}
else
{
lean_object* v___x_271_; 
lean_dec(v___y_267_);
v___x_271_ = lean_apply_1(v___y_261_, v_docString_x3f_270_);
v___y_234_ = v___y_260_;
v___y_235_ = v___y_262_;
v___y_236_ = v___y_263_;
v___y_237_ = v___y_264_;
v___y_238_ = v___y_266_;
v___y_239_ = v___y_269_;
v___y_240_ = v___y_268_;
v___y_241_ = v___x_271_;
goto v___jp_233_;
}
}
}
v___jp_284_:
{
if (lean_ptr_tag(v_id_227_) == 0)
{
lean_object* v_declName_298_; lean_object* v___y_299_; uint8_t v___y_300_; 
v_declName_298_ = lean_ctor_get(v_id_227_, 0);
lean_inc(v_declName_298_);
lean_dec_ref_known(v_id_227_, 1);
{
struct lean_results_1 _res = l_Lean_findMarkdownDocString_x3f___at___00Lean_Lsp_CompletionItem_resolve_spec__0___redArg(v_declName_298_, v___y_296_, v___y_295_, v___y_294_);
v___y_299_ = _res.v0;
v___y_300_ = _res.v1;
}
if (v___y_300_ == 0)
{
v___y_260_ = v___y_285_;
v___y_261_ = v___y_290_;
v___y_262_ = v___y_291_;
v___y_263_ = v___y_292_;
v___y_264_ = v___y_286_;
v___y_265_ = v___y_297_;
v___y_266_ = v___y_293_;
v___y_267_ = v___y_287_;
v___y_268_ = v___y_288_;
v___y_269_ = v___y_289_;
v_docString_x3f_270_ = v___y_299_;
goto v___jp_259_;
}
else
{
uint8_t v_tag_301_; 
lean_dec(v___y_297_);
lean_dec(v___y_293_);
lean_dec(v___y_292_);
lean_dec(v___y_291_);
lean_dec_ref(v___y_290_);
lean_dec(v___y_289_);
lean_dec(v___y_288_);
lean_dec(v___y_287_);
lean_dec_ref(v___y_286_);
lean_dec(v___y_285_);
v_tag_301_ = 1;
struct lean_results_1 _res = {v___y_299_, v_tag_301_};
return _res;
}
}
else
{
lean_object* v___x_302_; 
lean_dec_ref(v_id_227_);
v___x_302_ = lean_box(0);
v___y_260_ = v___y_285_;
v___y_261_ = v___y_290_;
v___y_262_ = v___y_291_;
v___y_263_ = v___y_292_;
v___y_264_ = v___y_286_;
v___y_265_ = v___y_297_;
v___y_266_ = v___y_293_;
v___y_267_ = v___y_287_;
v___y_268_ = v___y_288_;
v___y_269_ = v___y_289_;
v_docString_x3f_270_ = v___x_302_;
goto v___jp_259_;
}
}
v___jp_303_:
{
lean_object* v___x_317_; 
v___x_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_317_, 0, v___y_316_);
v___y_285_ = v___y_304_;
v___y_286_ = v___y_305_;
v___y_287_ = v___y_306_;
v___y_288_ = v___y_307_;
v___y_289_ = v___y_308_;
v___y_290_ = v___y_309_;
v___y_291_ = v___y_310_;
v___y_292_ = v___y_311_;
v___y_293_ = v___y_312_;
v___y_294_ = v___y_313_;
v___y_295_ = v___y_314_;
v___y_296_ = v___y_315_;
v___y_297_ = v___x_317_;
goto v___jp_284_;
}
v___jp_322_:
{
if (!lean_is_scalar(v_documentation_x3f_326_))
{
uint8_t v_tag_377_; 
lean_dec_ref_known(v_documentation_x3f_326_, 1);
lean_dec(v_tags_x3f_331_);
lean_dec(v_data_x3f_330_);
lean_dec(v_sortText_x3f_329_);
lean_dec(v_textEdit_x3f_328_);
lean_dec(v_kind_x3f_327_);
lean_dec(v_detail_x3f_325_);
lean_dec_ref(v_label_324_);
lean_dec_ref(v_env_321_);
lean_dec_ref(v_id_227_);
v_tag_377_ = 0;
struct lean_results_1 _res = {v_item_323_, v_tag_377_};
return _res;
}
else
{
lean_object* v___f_334_; uint8_t v___x_335_; 
lean_dec_ref(v_item_323_);
v___f_334_ = lean_alloc_closure((void*)(l_Lean_Lsp_CompletionItem_resolve___lam__2___boxed), 3, 2);
lean_closure_set(v___f_334_, 0, v_documentation_x3f_326_);
lean_closure_set(v___f_334_, 1, v___f_244_);
v___x_335_ = 1;
if (lean_ptr_tag(v_id_227_) == 0)
{
lean_object* v_declName_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v_declName_336_ = lean_ctor_get(v_id_227_, 0);
v___x_337_ = l_Lean_Linter_deprecatedAttr;
v___x_338_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_321_, v_declName_336_);
lean_inc(v_declName_336_);
v___x_339_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_319_, v___x_337_, v_env_321_, v_declName_336_, v___x_338_);
lean_dec(v___x_338_);
lean_dec_ref(v_env_321_);
if (lean_obj_tag(v___x_339_) == 1)
{
lean_object* v_val_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_374_; 
v_val_340_ = lean_ctor_get(v___x_339_, 0);
v_isSharedCheck_374_ = !lean_is_exclusive(v___x_339_);
if (v_isSharedCheck_374_ == 0)
{
v___x_342_ = v___x_339_;
v_isShared_343_ = v_isSharedCheck_374_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_val_340_);
lean_dec(v___x_339_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_374_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v_text_x3f_344_; 
v_text_x3f_344_ = lean_ctor_get(v_val_340_, 1);
if (lean_obj_tag(v_text_x3f_344_) == 1)
{
lean_object* v___x_346_; 
lean_inc_ref(v_text_x3f_344_);
lean_dec(v_val_340_);
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 0, v_text_x3f_344_);
v___x_346_ = v___x_342_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v_text_x3f_344_);
v___x_346_ = v_reuseFailAlloc_347_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
v___y_285_ = v_kind_x3f_327_;
v___y_286_ = v_label_324_;
v___y_287_ = v_documentation_x3f_326_;
v___y_288_ = v_detail_x3f_325_;
v___y_289_ = v_sortText_x3f_329_;
v___y_290_ = v___f_334_;
v___y_291_ = v_textEdit_x3f_328_;
v___y_292_ = v_data_x3f_330_;
v___y_293_ = v_tags_x3f_331_;
v___y_294_ = v___y_333_;
v___y_295_ = v___y_332_;
v___y_296_ = v___x_335_;
v___y_297_ = v___x_346_;
goto v___jp_284_;
}
}
else
{
lean_object* v_newName_x3f_348_; 
v_newName_x3f_348_ = lean_ctor_get(v_val_340_, 0);
lean_inc(v_newName_x3f_348_);
lean_dec(v_val_340_);
if (lean_obj_tag(v_newName_x3f_348_) == 1)
{
lean_object* v_val_349_; lean_object* v___x_351_; uint8_t v_isShared_352_; uint8_t v_isSharedCheck_365_; 
lean_del_object(v___x_342_);
v_val_349_ = lean_ctor_get(v_newName_x3f_348_, 0);
v_isSharedCheck_365_ = !lean_is_exclusive(v_newName_x3f_348_);
if (v_isSharedCheck_365_ == 0)
{
v___x_351_ = v_newName_x3f_348_;
v_isShared_352_ = v_isSharedCheck_365_;
goto v_resetjp_350_;
}
else
{
lean_inc(v_val_349_);
lean_dec(v_newName_x3f_348_);
v___x_351_ = lean_box(0);
v_isShared_352_ = v_isSharedCheck_365_;
goto v_resetjp_350_;
}
v_resetjp_350_:
{
lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_363_; 
v___x_353_ = ((lean_object*)(l_Lean_Lsp_CompletionItem_resolve___closed__6));
lean_inc(v_declName_336_);
v___x_354_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_336_, v___x_335_);
v___x_355_ = lean_string_append(v___x_353_, v___x_354_);
lean_dec_ref(v___x_354_);
v___x_356_ = ((lean_object*)(l_Lean_Lsp_CompletionItem_resolve___closed__7));
v___x_357_ = lean_string_append(v___x_355_, v___x_356_);
v___x_358_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_349_, v___x_335_);
v___x_359_ = lean_string_append(v___x_357_, v___x_358_);
lean_dec_ref(v___x_358_);
v___x_360_ = ((lean_object*)(l_Lean_Lsp_CompletionItem_resolve___closed__8));
v___x_361_ = lean_string_append(v___x_359_, v___x_360_);
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 0, v___x_361_);
v___x_363_ = v___x_351_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v___x_361_);
v___x_363_ = v_reuseFailAlloc_364_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
v___y_304_ = v_kind_x3f_327_;
v___y_305_ = v_label_324_;
v___y_306_ = v_documentation_x3f_326_;
v___y_307_ = v_detail_x3f_325_;
v___y_308_ = v_sortText_x3f_329_;
v___y_309_ = v___f_334_;
v___y_310_ = v_textEdit_x3f_328_;
v___y_311_ = v_data_x3f_330_;
v___y_312_ = v_tags_x3f_331_;
v___y_313_ = v___y_333_;
v___y_314_ = v___y_332_;
v___y_315_ = v___x_335_;
v___y_316_ = v___x_363_;
goto v___jp_303_;
}
}
}
else
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_372_; 
lean_dec(v_newName_x3f_348_);
v___x_366_ = ((lean_object*)(l_Lean_Lsp_CompletionItem_resolve___closed__6));
lean_inc(v_declName_336_);
v___x_367_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_336_, v___x_335_);
v___x_368_ = lean_string_append(v___x_366_, v___x_367_);
lean_dec_ref(v___x_367_);
v___x_369_ = ((lean_object*)(l_Lean_Lsp_CompletionItem_resolve___closed__9));
v___x_370_ = lean_string_append(v___x_368_, v___x_369_);
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 0, v___x_370_);
v___x_372_ = v___x_342_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v___x_370_);
v___x_372_ = v_reuseFailAlloc_373_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
v___y_304_ = v_kind_x3f_327_;
v___y_305_ = v_label_324_;
v___y_306_ = v_documentation_x3f_326_;
v___y_307_ = v_detail_x3f_325_;
v___y_308_ = v_sortText_x3f_329_;
v___y_309_ = v___f_334_;
v___y_310_ = v_textEdit_x3f_328_;
v___y_311_ = v_data_x3f_330_;
v___y_312_ = v_tags_x3f_331_;
v___y_313_ = v___y_333_;
v___y_314_ = v___y_332_;
v___y_315_ = v___x_335_;
v___y_316_ = v___x_372_;
goto v___jp_303_;
}
}
}
}
}
else
{
lean_object* v___x_375_; 
lean_dec(v___x_339_);
v___x_375_ = lean_box(0);
v___y_285_ = v_kind_x3f_327_;
v___y_286_ = v_label_324_;
v___y_287_ = v_documentation_x3f_326_;
v___y_288_ = v_detail_x3f_325_;
v___y_289_ = v_sortText_x3f_329_;
v___y_290_ = v___f_334_;
v___y_291_ = v_textEdit_x3f_328_;
v___y_292_ = v_data_x3f_330_;
v___y_293_ = v_tags_x3f_331_;
v___y_294_ = v___y_333_;
v___y_295_ = v___y_332_;
v___y_296_ = v___x_335_;
v___y_297_ = v___x_375_;
goto v___jp_284_;
}
}
else
{
lean_object* v___x_376_; 
lean_dec_ref(v_env_321_);
v___x_376_ = lean_box(0);
v___y_285_ = v_kind_x3f_327_;
v___y_286_ = v_label_324_;
v___y_287_ = v_documentation_x3f_326_;
v___y_288_ = v_detail_x3f_325_;
v___y_289_ = v_sortText_x3f_329_;
v___y_290_ = v___f_334_;
v___y_291_ = v_textEdit_x3f_328_;
v___y_292_ = v_data_x3f_330_;
v___y_293_ = v_tags_x3f_331_;
v___y_294_ = v___y_333_;
v___y_295_ = v___y_332_;
v___y_296_ = v___x_335_;
v___y_297_ = v___x_376_;
goto v___jp_284_;
}
}
}
v___jp_386_:
{
lean_object* v___x_388_; 
lean_inc(v_tags_x3f_385_);
lean_inc(v_data_x3f_384_);
lean_inc(v_sortText_x3f_383_);
lean_inc(v_textEdit_x3f_382_);
lean_inc(v_kind_x3f_381_);
lean_inc(v_documentation_x3f_380_);
lean_inc(v_a_387_);
lean_inc_ref(v_label_378_);
v___x_388_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_388_, 0, v_label_378_);
lean_ctor_set(v___x_388_, 1, v_a_387_);
lean_ctor_set(v___x_388_, 2, v_documentation_x3f_380_);
lean_ctor_set(v___x_388_, 3, v_kind_x3f_381_);
lean_ctor_set(v___x_388_, 4, v_textEdit_x3f_382_);
lean_ctor_set(v___x_388_, 5, v_sortText_x3f_383_);
lean_ctor_set(v___x_388_, 6, v_data_x3f_384_);
lean_ctor_set(v___x_388_, 7, v_tags_x3f_385_);
v_item_323_ = v___x_388_;
v_label_324_ = v_label_378_;
v_detail_x3f_325_ = v_a_387_;
v_documentation_x3f_326_ = v_documentation_x3f_380_;
v_kind_x3f_327_ = v_kind_x3f_381_;
v_textEdit_x3f_328_ = v_textEdit_x3f_382_;
v_sortText_x3f_329_ = v_sortText_x3f_383_;
v_data_x3f_330_ = v_data_x3f_384_;
v_tags_x3f_331_ = v_tags_x3f_385_;
v___y_332_ = v_a_230_;
v___y_333_ = v_a_231_;
goto v___jp_322_;
}
v___jp_389_:
{
lean_object* v___y_391_; uint8_t v___y_392_; 
{
struct lean_results_1 _res = l___private_Lean_Server_Completion_CompletionResolution_0__Lean_Lsp_consumeImplicitPrefix___redArg(v_val_390_, v___f_318_, v_a_228_, v_a_229_, v_a_230_, v_a_231_);
v___y_391_ = _res.v0;
v___y_392_ = _res.v1;
}
if (v___y_392_ == 0)
{
lean_object* v___x_393_; 
v___x_393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_393_, 0, v___y_391_);
v_a_387_ = v___x_393_;
goto v___jp_386_;
}
else
{
uint8_t v_tag_394_; 
lean_dec(v_tags_x3f_385_);
lean_dec(v_data_x3f_384_);
lean_dec(v_sortText_x3f_383_);
lean_dec(v_textEdit_x3f_382_);
lean_dec(v_kind_x3f_381_);
lean_dec(v_documentation_x3f_380_);
lean_dec_ref(v_label_378_);
lean_dec_ref(v_env_321_);
lean_dec_ref(v_id_227_);
v_tag_394_ = 1;
struct lean_results_1 _res = {v___y_391_, v_tag_394_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_CompletionItem_resolve___boxed(lean_object* v_item_405_, lean_object* v_id_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_){
_start:
{
lean_object* v_res_412_; 
{
struct lean_results_1 _res = l_Lean_Lsp_CompletionItem_resolve(v_item_405_, v_id_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_);
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
lean_dec(v_a_410_);
lean_dec_ref(v_a_409_);
lean_dec(v_a_408_);
lean_dec_ref(v_a_407_);
return v_res_412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_Completion_resolveCompletionItem_x3f(lean_object* v_fileMap_413_, lean_object* v_hoverPos_414_, lean_object* v_cmdStx_415_, lean_object* v_infoTree_416_, lean_object* v_item_417_, lean_object* v_id_418_, lean_object* v_completionInfoPos_419_){
_start:
{
lean_object* v___x_421_; lean_object* v_fst_422_; lean_object* v___x_423_; uint8_t v___x_424_; 
v___x_421_ = l_Lean_Server_Completion_findCompletionInfosAt(v_fileMap_413_, v_hoverPos_414_, v_cmdStx_415_, v_infoTree_416_);
v_fst_422_ = lean_ctor_get(v___x_421_, 0);
lean_inc(v_fst_422_);
lean_dec_ref(v___x_421_);
v___x_423_ = lean_array_get_size(v_fst_422_);
v___x_424_ = lean_nat_dec_lt(v_completionInfoPos_419_, v___x_423_);
if (v___x_424_ == 0)
{
uint8_t v_tag_425_; 
lean_dec(v_fst_422_);
lean_dec_ref(v_id_418_);
v_tag_425_ = 0;
struct lean_results_1 _res = {v_item_417_, v_tag_425_};
return _res;
}
else
{
lean_object* v___x_426_; lean_object* v_ctx_427_; lean_object* v_info_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_426_ = lean_array_fget(v_fst_422_, v_completionInfoPos_419_);
lean_dec(v_fst_422_);
v_ctx_427_ = lean_ctor_get(v___x_426_, 1);
lean_inc_ref(v_ctx_427_);
v_info_428_ = lean_ctor_get(v___x_426_, 2);
lean_inc_ref(v_info_428_);
lean_dec(v___x_426_);
v___x_429_ = l_Lean_Elab_CompletionInfo_lctx(v_info_428_);
lean_dec_ref(v_info_428_);
v___x_430_ = lean_alloc_closure((void*)(l_Lean_Lsp_CompletionItem_resolve___boxed), 7, 2);
lean_closure_set(v___x_430_, 0, v_item_417_);
lean_closure_set(v___x_430_, 1, v_id_418_);
return l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_427_, v___x_429_, v___x_430_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_resolveCompletionItem_x3f___boxed(lean_object* v_fileMap_433_, lean_object* v_hoverPos_434_, lean_object* v_cmdStx_435_, lean_object* v_infoTree_436_, lean_object* v_item_437_, lean_object* v_id_438_, lean_object* v_completionInfoPos_439_, lean_object* v_a_440_){
_start:
{
lean_object* v_res_441_; 
{
struct lean_results_1 _res = l_Lean_Server_Completion_resolveCompletionItem_x3f(v_fileMap_433_, v_hoverPos_434_, v_cmdStx_435_, v_infoTree_436_, v_item_437_, v_id_438_, v_completionInfoPos_439_);
v_res_441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_441_, 0, _res.v0);
}
lean_dec(v_completionInfoPos_439_);
return v_res_441_;
}
}
lean_object* runtime_initialize_Lean_Data_Lsp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Completion_CompletionInfoSelection(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Deprecated(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Completion_CompletionResolution(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Lsp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Completion_CompletionInfoSelection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Deprecated(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Completion_CompletionResolution(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Lsp(uint8_t builtin);
lean_object* initialize_Lean_Server_Completion_CompletionInfoSelection(uint8_t builtin);
lean_object* initialize_Lean_Linter_Deprecated(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Completion_CompletionResolution(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Lsp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Completion_CompletionInfoSelection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Deprecated(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Completion_CompletionResolution(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Completion_CompletionResolution(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Completion_CompletionResolution(builtin);
}
#ifdef __cplusplus
}
#endif
