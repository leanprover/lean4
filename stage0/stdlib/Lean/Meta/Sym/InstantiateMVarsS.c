// Lean compiler output
// Module: Lean.Meta.Sym.InstantiateMVarsS
// Imports: public import Lean.Meta.Sym.SymM import Lean.Meta.Sym.InstantiateS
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
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getExprAssignmentCore_x3f(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_betaS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateRevRangeS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateMVarsS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
uint8_t v_tag_5_; 
v_tag_5_ = 0;
struct lean_results_1 _res = {v_e_1_, v_tag_5_};
return _res;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1_, v_mctx_7_);
v_fst_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fst_9_);
v_snd_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_snd_10_);
lean_dec_ref(v___x_8_);
v___x_11_ = lean_st_ref_take(v___y_2_);
v_cache_12_ = lean_ctor_get(v___x_11_, 1);
v_zetaDeltaFVarIds_13_ = lean_ctor_get(v___x_11_, 2);
v_postponed_14_ = lean_ctor_get(v___x_11_, 3);
v_diag_15_ = lean_ctor_get(v___x_11_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_24_ == 0)
{
lean_object* v_unused_25_; 
v_unused_25_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_25_);
v___x_17_ = v___x_11_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_diag_15_);
lean_inc(v_postponed_14_);
lean_inc(v_zetaDeltaFVarIds_13_);
lean_inc(v_cache_12_);
lean_dec(v___x_11_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v_snd_10_);
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_snd_10_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_cache_12_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_zetaDeltaFVarIds_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v_postponed_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v_diag_15_);
v___x_20_ = v_reuseFailAlloc_23_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fst_9_, v_tag_22_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0___redArg(v_e_30_, v___y_34_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0___boxed(lean_object* v_e_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0(v_e_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_);
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
lean_dec(v___y_46_);
lean_dec_ref(v___y_45_);
lean_dec(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsS(lean_object* v_e_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_){
_start:
{
uint8_t v___x_57_; 
v___x_57_ = l_Lean_Expr_hasMVar(v_e_49_);
if (v___x_57_ == 0)
{
uint8_t v_tag_58_; 
v_tag_58_ = 0;
struct lean_results_1 _res = {v_e_49_, v_tag_58_};
return _res;
}
else
{
lean_object* v___y_59_; uint8_t v___y_60_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0___redArg(v_e_49_, v_a_53_);
v___y_59_ = _res.v0;
v___y_60_ = _res.v1;
}
return l_Lean_Meta_Sym_shareCommon(v___y_59_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateMVarsS___boxed(lean_object* v_e_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_){
_start:
{
lean_object* v_res_71_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v_e_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_);
v_res_71_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_71_, 0, _res.v0);
}
lean_dec(v_a_69_);
lean_dec_ref(v_a_68_);
lean_dec(v_a_67_);
lean_dec_ref(v_a_66_);
lean_dec(v_a_65_);
lean_dec_ref(v_a_64_);
return v_res_71_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS(lean_object* v_e_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_){
_start:
{
lean_object* v___x_80_; uint8_t v___x_81_; 
v___x_80_ = l_Lean_Expr_getAppFn(v_e_72_);
v___x_81_ = l_Lean_Expr_isMVar(v___x_80_);
lean_dec_ref(v___x_80_);
if (v___x_81_ == 0)
{
uint8_t v_tag_82_; 
v_tag_82_ = 0;
struct lean_results_1 _res = {v_e_72_, v_tag_82_};
return _res;
}
else
{
return l_Lean_Meta_Sym_instantiateMVarsS(v_e_72_, v_a_73_, v_a_74_, v_a_75_, v_a_76_, v_a_77_, v_a_78_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS___boxed(lean_object* v_e_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS(v_e_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v_a_91_);
lean_dec_ref(v_a_90_);
lean_dec(v_a_89_);
lean_dec_ref(v_a_88_);
lean_dec(v_a_87_);
lean_dec_ref(v_a_86_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0___redArg(lean_object* v_mvarId_94_, lean_object* v___y_95_){
_start:
{
lean_object* v___x_97_; lean_object* v_mctx_98_; lean_object* v___x_99_; uint8_t v_tag_100_; 
v___x_97_ = lean_st_ref_get(v___y_95_);
v_mctx_98_ = lean_ctor_get(v___x_97_, 0);
lean_inc_ref(v_mctx_98_);
lean_dec(v___x_97_);
v___x_99_ = l_Lean_MetavarContext_getExprAssignmentCore_x3f(v_mctx_98_, v_mvarId_94_);
lean_dec_ref(v_mctx_98_);
v_tag_100_ = 0;
struct lean_results_1 _res = {v___x_99_, v_tag_100_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0___redArg___boxed(lean_object* v_mvarId_101_, lean_object* v___y_102_, lean_object* v___y_103_){
_start:
{
lean_object* v_res_104_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0___redArg(v_mvarId_101_, v___y_102_);
v_res_104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_104_, 0, _res.v0);
}
lean_dec(v___y_102_);
lean_dec(v_mvarId_101_);
return v_res_104_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0(lean_object* v_mvarId_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
return l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0___redArg(v_mvarId_105_, v___y_109_);
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0___boxed(lean_object* v_mvarId_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_){
_start:
{
lean_object* v_res_123_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0(v_mvarId_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_);
v_res_123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_123_, 0, _res.v0);
}
lean_dec(v___y_121_);
lean_dec_ref(v___y_120_);
lean_dec(v___y_119_);
lean_dec_ref(v___y_118_);
lean_dec(v___y_117_);
lean_dec_ref(v___y_116_);
lean_dec(v_mvarId_115_);
return v_res_123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1___redArg(lean_object* v_mvarId_124_, lean_object* v___y_125_){
_start:
{
lean_object* v___x_127_; lean_object* v_mctx_128_; lean_object* v___x_129_; uint8_t v_tag_130_; 
v___x_127_ = lean_st_ref_get(v___y_125_);
v_mctx_128_ = lean_ctor_get(v___x_127_, 0);
lean_inc_ref(v_mctx_128_);
lean_dec(v___x_127_);
v___x_129_ = l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(v_mctx_128_, v_mvarId_124_);
lean_dec_ref(v_mctx_128_);
v_tag_130_ = 0;
struct lean_results_1 _res = {v___x_129_, v_tag_130_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1___redArg___boxed(lean_object* v_mvarId_131_, lean_object* v___y_132_, lean_object* v___y_133_){
_start:
{
lean_object* v_res_134_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1___redArg(v_mvarId_131_, v___y_132_);
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
lean_dec(v___y_132_);
lean_dec(v_mvarId_131_);
return v_res_134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1(lean_object* v_mvarId_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
return l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1___redArg(v_mvarId_135_, v___y_139_);
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1___boxed(lean_object* v_mvarId_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_){
_start:
{
lean_object* v_res_153_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1(v_mvarId_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_);
v_res_153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_153_, 0, _res.v0);
}
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
lean_dec(v___y_149_);
lean_dec_ref(v___y_148_);
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
lean_dec(v_mvarId_145_);
return v_res_153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f(lean_object* v_e_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
lean_object* v___x_164_; 
v___x_164_ = l_Lean_Expr_getAppFn(v_e_156_);
if (lean_ptr_tag(v___x_164_) == 2)
{
lean_object* v_mvarId_165_; lean_object* v___y_166_; uint8_t v___y_167_; 
v_mvarId_165_ = lean_ctor_get(v___x_164_, 0);
lean_inc(v_mvarId_165_);
lean_dec_ref_known(v___x_164_, 1);
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__0___redArg(v_mvarId_165_, v_a_160_);
v___y_166_ = _res.v0;
v___y_167_ = _res.v1;
}
if (lean_obj_tag(v___y_166_) == 1)
{
lean_object* v_val_168_; lean_object* v___x_170_; uint8_t v_isShared_171_; uint8_t v_isSharedCheck_188_; 
lean_dec(v_mvarId_165_);
v_val_168_ = lean_ctor_get(v___y_166_, 0);
v_isSharedCheck_188_ = !lean_is_exclusive(v___y_166_);
if (v_isSharedCheck_188_ == 0)
{
v___x_170_ = v___y_166_;
v_isShared_171_ = v_isSharedCheck_188_;
goto v_resetjp_169_;
}
else
{
lean_inc(v_val_168_);
lean_dec(v___y_166_);
v___x_170_ = lean_box(0);
v_isShared_171_ = v_isSharedCheck_188_;
goto v_resetjp_169_;
}
v_resetjp_169_:
{
lean_object* v___y_172_; uint8_t v___y_173_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v_val_168_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v___y_172_ = _res.v0;
v___y_173_ = _res.v1;
}
if (v___y_173_ == 0)
{
lean_object* v___y_175_; uint8_t v___x_183_; 
v___x_183_ = l_Lean_Expr_isApp(v_e_156_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; 
v___x_184_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f___closed__0));
v___y_175_ = v___x_184_;
goto v___jp_174_;
}
else
{
lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_185_ = l_Lean_Expr_getAppNumArgs(v_e_156_);
v___x_186_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_185_, v_e_156_);
lean_dec(v___x_185_);
v___y_175_ = v___x_186_;
goto v___jp_174_;
}
v___jp_174_:
{
lean_object* v___y_176_; uint8_t v___y_177_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_betaS(v___y_172_, v___y_175_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v___y_176_ = _res.v0;
v___y_177_ = _res.v1;
}
if (v___y_177_ == 0)
{
lean_object* v___x_179_; 
if (v_isShared_171_ == 0)
{
lean_ctor_set(v___x_170_, 0, v___y_176_);
v___x_179_ = v___x_170_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v___y_176_);
v___x_179_ = v_reuseFailAlloc_181_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
uint8_t v_tag_180_; 
v_tag_180_ = 0;
struct lean_results_1 _res = {v___x_179_, v_tag_180_};
return _res;
}
}
else
{
uint8_t v_tag_182_; 
lean_del_object(v___x_170_);
v_tag_182_ = 1;
struct lean_results_1 _res = {v___y_176_, v_tag_182_};
return _res;
}
}
}
else
{
uint8_t v_tag_187_; 
lean_del_object(v___x_170_);
v_tag_187_ = 1;
struct lean_results_1 _res = {v___y_172_, v_tag_187_};
return _res;
}
}
}
else
{
lean_object* v___y_189_; uint8_t v___y_190_; 
lean_dec(v___y_166_);
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f_spec__1___redArg(v_mvarId_165_, v_a_160_);
v___y_189_ = _res.v0;
v___y_190_ = _res.v1;
}
lean_dec(v_mvarId_165_);
if (lean_obj_tag(v___y_189_) == 1)
{
lean_object* v_val_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_230_; 
v_val_191_ = lean_ctor_get(v___y_189_, 0);
v_isSharedCheck_230_ = !lean_is_exclusive(v___y_189_);
if (v_isSharedCheck_230_ == 0)
{
v___x_193_ = v___y_189_;
v_isShared_194_ = v_isSharedCheck_230_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_val_191_);
lean_dec(v___y_189_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_230_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v_fvars_195_; lean_object* v_mvarIdPending_196_; lean_object* v___y_198_; uint8_t v___x_226_; 
v_fvars_195_ = lean_ctor_get(v_val_191_, 0);
lean_inc_ref(v_fvars_195_);
v_mvarIdPending_196_ = lean_ctor_get(v_val_191_, 1);
lean_inc(v_mvarIdPending_196_);
lean_dec(v_val_191_);
v___x_226_ = l_Lean_Expr_isApp(v_e_156_);
if (v___x_226_ == 0)
{
lean_object* v___x_227_; 
v___x_227_ = ((lean_object*)(l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f___closed__0));
v___y_198_ = v___x_227_;
goto v___jp_197_;
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = l_Lean_Expr_getAppNumArgs(v_e_156_);
v___x_229_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_228_, v_e_156_);
lean_dec(v___x_228_);
v___y_198_ = v___x_229_;
goto v___jp_197_;
}
v___jp_197_:
{
lean_object* v___x_199_; lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_199_ = lean_array_get_size(v___y_198_);
v___x_200_ = lean_array_get_size(v_fvars_195_);
v___x_201_ = lean_nat_dec_lt(v___x_199_, v___x_200_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; lean_object* v___y_203_; uint8_t v___y_204_; uint8_t v___x_205_; 
v___x_202_ = l_Lean_mkMVar(v_mvarIdPending_196_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Sym_instantiateMVarsS_spec__0___redArg(v___x_202_, v_a_160_);
v___y_203_ = _res.v0;
v___y_204_ = _res.v1;
}
v___x_205_ = l_Lean_Expr_hasExprMVar(v___y_203_);
if (v___x_205_ == 0)
{
lean_object* v___x_206_; lean_object* v___y_207_; uint8_t v___y_208_; 
v___x_206_ = lean_expr_abstract(v___y_203_, v_fvars_195_);
lean_dec_ref(v_fvars_195_);
lean_dec(v___y_203_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_206_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v___y_207_ = _res.v0;
v___y_208_ = _res.v1;
}
if (v___y_208_ == 0)
{
lean_object* v___x_209_; lean_object* v___y_210_; uint8_t v___y_211_; 
v___x_209_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v___y_198_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevRangeS(v___y_207_, v___x_209_, v___x_200_, v___y_198_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
if (v___y_211_ == 0)
{
lean_object* v___x_212_; lean_object* v___y_213_; uint8_t v___y_214_; 
v___x_212_ = l_Array_extract___redArg(v___y_198_, v___x_200_, v___x_199_);
lean_dec_ref(v___y_198_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_betaS(v___y_210_, v___x_212_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v___y_213_ = _res.v0;
v___y_214_ = _res.v1;
}
if (v___y_214_ == 0)
{
lean_object* v___x_216_; 
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 0, v___y_213_);
v___x_216_ = v___x_193_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v___y_213_);
v___x_216_ = v_reuseFailAlloc_218_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
uint8_t v_tag_217_; 
v_tag_217_ = 0;
struct lean_results_1 _res = {v___x_216_, v_tag_217_};
return _res;
}
}
else
{
uint8_t v_tag_219_; 
lean_del_object(v___x_193_);
v_tag_219_ = 1;
struct lean_results_1 _res = {v___y_213_, v_tag_219_};
return _res;
}
}
else
{
uint8_t v_tag_220_; 
lean_dec_ref(v___y_198_);
lean_del_object(v___x_193_);
v_tag_220_ = 1;
struct lean_results_1 _res = {v___y_210_, v_tag_220_};
return _res;
}
}
else
{
uint8_t v_tag_221_; 
lean_dec_ref(v___y_198_);
lean_del_object(v___x_193_);
v_tag_221_ = 1;
struct lean_results_1 _res = {v___y_207_, v_tag_221_};
return _res;
}
}
else
{
lean_object* v___x_222_; uint8_t v_tag_223_; 
lean_dec(v___y_203_);
lean_dec_ref(v___y_198_);
lean_dec_ref(v_fvars_195_);
lean_del_object(v___x_193_);
v___x_222_ = lean_box(0);
v_tag_223_ = 0;
struct lean_results_1 _res = {v___x_222_, v_tag_223_};
return _res;
}
}
else
{
lean_object* v___x_224_; uint8_t v_tag_225_; 
lean_dec_ref(v___y_198_);
lean_dec(v_mvarIdPending_196_);
lean_dec_ref(v_fvars_195_);
lean_del_object(v___x_193_);
v___x_224_ = lean_box(0);
v_tag_225_ = 0;
struct lean_results_1 _res = {v___x_224_, v_tag_225_};
return _res;
}
}
}
}
else
{
lean_object* v___x_231_; uint8_t v_tag_232_; 
lean_dec(v___y_189_);
v___x_231_ = lean_box(0);
v_tag_232_ = 0;
struct lean_results_1 _res = {v___x_231_, v_tag_232_};
return _res;
}
}
}
else
{
lean_object* v___x_233_; uint8_t v_tag_234_; 
lean_dec_ref(v___x_164_);
v___x_233_ = lean_box(0);
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_233_, v_tag_234_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f___boxed(lean_object* v_e_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_){
_start:
{
lean_object* v_res_243_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f(v_e_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_, v_a_240_, v_a_241_);
v_res_243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_243_, 0, _res.v0);
}
lean_dec(v_a_241_);
lean_dec_ref(v_a_240_);
lean_dec(v_a_239_);
lean_dec_ref(v_a_238_);
lean_dec(v_a_237_);
lean_dec_ref(v_a_236_);
lean_dec_ref(v_e_235_);
return v_res_243_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
}
#ifdef __cplusplus
}
#endif
