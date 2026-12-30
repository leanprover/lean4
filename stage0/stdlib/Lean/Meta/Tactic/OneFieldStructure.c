// Lean compiler output
// Module: Lean.Meta.Tactic.OneFieldStructure
// Imports: public import Lean.Meta.Basic import Lean.Meta.WHNF import Lean.Structure import Lean.ProjFns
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
struct lean_results_1 l_Lean_Meta_mkProjFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_isClass(lean_object*, lean_object*);
lean_object* l_Lean_getNonRecStructureCtor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_inv(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_OneFieldStructure_Bijection_mkApp(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0;
static const lean_closure_object l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__1 = (const lean_object*)&l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__2 = (const lean_object*)&l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__3 = (const lean_object*)&l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__4 = (const lean_object*)&l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__0_value;
static const lean_string_object l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__1 = (const lean_object*)&l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__1_value;
static const lean_string_object l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__2 = (const lean_object*)&l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_inv(lean_object* v_b_1_){
_start:
{
uint8_t v_isCtor_2_; 
v_isCtor_2_ = lean_ctor_get_uint8(v_b_1_, sizeof(void*)*3);
if (v_isCtor_2_ == 0)
{
lean_object* v_ctorVal_3_; lean_object* v_us_4_; lean_object* v_params_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_13_; 
v_ctorVal_3_ = lean_ctor_get(v_b_1_, 0);
v_us_4_ = lean_ctor_get(v_b_1_, 1);
v_params_5_ = lean_ctor_get(v_b_1_, 2);
v_isSharedCheck_13_ = !lean_is_exclusive(v_b_1_);
if (v_isSharedCheck_13_ == 0)
{
v___x_7_ = v_b_1_;
v_isShared_8_ = v_isSharedCheck_13_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_params_5_);
lean_inc(v_us_4_);
lean_inc(v_ctorVal_3_);
lean_dec(v_b_1_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_13_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
uint8_t v___x_9_; lean_object* v___x_11_; 
v___x_9_ = 1;
if (v_isShared_8_ == 0)
{
v___x_11_ = v___x_7_;
goto v_reusejp_10_;
}
else
{
lean_object* v_reuseFailAlloc_12_; 
v_reuseFailAlloc_12_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_12_, 0, v_ctorVal_3_);
lean_ctor_set(v_reuseFailAlloc_12_, 1, v_us_4_);
lean_ctor_set(v_reuseFailAlloc_12_, 2, v_params_5_);
v___x_11_ = v_reuseFailAlloc_12_;
goto v_reusejp_10_;
}
v_reusejp_10_:
{
lean_ctor_set_uint8(v___x_11_, sizeof(void*)*3, v___x_9_);
return v___x_11_;
}
}
}
else
{
lean_object* v_ctorVal_14_; lean_object* v_us_15_; lean_object* v_params_16_; lean_object* v___x_18_; uint8_t v_isShared_19_; uint8_t v_isSharedCheck_24_; 
v_ctorVal_14_ = lean_ctor_get(v_b_1_, 0);
v_us_15_ = lean_ctor_get(v_b_1_, 1);
v_params_16_ = lean_ctor_get(v_b_1_, 2);
v_isSharedCheck_24_ = !lean_is_exclusive(v_b_1_);
if (v_isSharedCheck_24_ == 0)
{
v___x_18_ = v_b_1_;
v_isShared_19_ = v_isSharedCheck_24_;
goto v_resetjp_17_;
}
else
{
lean_inc(v_params_16_);
lean_inc(v_us_15_);
lean_inc(v_ctorVal_14_);
lean_dec(v_b_1_);
v___x_18_ = lean_box(0);
v_isShared_19_ = v_isSharedCheck_24_;
goto v_resetjp_17_;
}
v_resetjp_17_:
{
uint8_t v___x_20_; lean_object* v___x_22_; 
v___x_20_ = 0;
if (v_isShared_19_ == 0)
{
v___x_22_ = v___x_18_;
goto v_reusejp_21_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_ctorVal_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_us_15_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_params_16_);
v___x_22_ = v_reuseFailAlloc_23_;
goto v_reusejp_21_;
}
v_reusejp_21_:
{
lean_ctor_set_uint8(v___x_22_, sizeof(void*)*3, v___x_20_);
return v___x_22_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(lean_object* v_b_25_, lean_object* v_e_26_, lean_object* v_a_27_){
_start:
{
uint8_t v_isCtor_29_; 
v_isCtor_29_ = lean_ctor_get_uint8(v_b_25_, sizeof(void*)*3);
if (v_isCtor_29_ == 0)
{
lean_object* v_ctorVal_30_; lean_object* v_us_31_; lean_object* v_params_32_; lean_object* v___x_33_; lean_object* v___y_34_; uint8_t v___y_35_; 
v_ctorVal_30_ = lean_ctor_get(v_b_25_, 0);
lean_inc_ref(v_ctorVal_30_);
v_us_31_ = lean_ctor_get(v_b_25_, 1);
lean_inc(v_us_31_);
v_params_32_ = lean_ctor_get(v_b_25_, 2);
lean_inc_ref(v_params_32_);
lean_dec_ref(v_b_25_);
v___x_33_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_mkProjFn___redArg(v_ctorVal_30_, v_us_31_, v_params_32_, v___x_33_, v_e_26_, v_a_27_);
v___y_34_ = _res.v0;
v___y_35_ = _res.v1;
}
lean_dec_ref(v_params_32_);
struct lean_results_1 _res = {v___y_34_, v___y_35_};
return _res;
}
else
{
lean_object* v_ctorVal_36_; lean_object* v_toConstantVal_37_; lean_object* v_us_38_; lean_object* v_params_39_; lean_object* v_name_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v_tag_44_; 
v_ctorVal_36_ = lean_ctor_get(v_b_25_, 0);
v_toConstantVal_37_ = lean_ctor_get(v_ctorVal_36_, 0);
lean_inc_ref(v_toConstantVal_37_);
v_us_38_ = lean_ctor_get(v_b_25_, 1);
lean_inc(v_us_38_);
v_params_39_ = lean_ctor_get(v_b_25_, 2);
lean_inc_ref(v_params_39_);
lean_dec_ref(v_b_25_);
v_name_40_ = lean_ctor_get(v_toConstantVal_37_, 0);
lean_inc(v_name_40_);
lean_dec_ref(v_toConstantVal_37_);
v___x_41_ = l_Lean_mkConst(v_name_40_, v_us_38_);
v___x_42_ = l_Lean_mkAppN(v___x_41_, v_params_39_);
lean_dec_ref(v_params_39_);
v___x_43_ = l_Lean_Expr_app___override(v___x_42_, v_e_26_);
v_tag_44_ = 0;
struct lean_results_1 _res = {v___x_43_, v_tag_44_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg___boxed(lean_object* v_b_45_, lean_object* v_e_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
{
struct lean_results_1 _res = l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(v_b_45_, v_e_46_, v_a_47_);
v_res_49_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_49_, 0, _res.v0);
}
lean_dec(v_a_47_);
return v_res_49_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_OneFieldStructure_Bijection_mkApp(lean_object* v_b_50_, lean_object* v_e_51_, lean_object* v_a_52_, lean_object* v_a_53_){
_start:
{
return l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(v_b_50_, v_e_51_, v_a_53_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___boxed(lean_object* v_b_57_, lean_object* v_e_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
lean_object* v_res_62_; 
{
struct lean_results_1 _res = l_Lean_Meta_OneFieldStructure_Bijection_mkApp(v_b_57_, v_e_58_, v_a_59_, v_a_60_);
v_res_62_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_62_, 0, _res.v0);
}
lean_dec(v_a_60_);
lean_dec_ref(v_a_59_);
return v_res_62_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f(lean_object* v_b_63_, lean_object* v_e_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
lean_object* v_e_76_; uint8_t v___x_77_; 
v_e_76_ = l_Lean_Expr_consumeMData(v_e_64_);
v___x_77_ = l_Lean_Expr_isApp(v_e_76_);
if (v___x_77_ == 0)
{
if (lean_ptr_tag(v_e_76_) == 11)
{
lean_object* v_typeName_78_; lean_object* v_idx_79_; lean_object* v_struct_80_; lean_object* v___x_81_; uint8_t v___x_82_; 
v_typeName_78_ = lean_ctor_get(v_e_76_, 0);
lean_inc(v_typeName_78_);
v_idx_79_ = lean_ctor_get(v_e_76_, 1);
lean_inc(v_idx_79_);
v_struct_80_ = lean_ctor_get(v_e_76_, 2);
lean_inc_ref(v_struct_80_);
lean_dec_ref_known(v_e_76_, 3);
v___x_81_ = lean_unsigned_to_nat(0u);
v___x_82_ = lean_nat_dec_eq(v_idx_79_, v___x_81_);
lean_dec(v_idx_79_);
if (v___x_82_ == 0)
{
lean_dec_ref(v_struct_80_);
lean_dec(v_typeName_78_);
lean_dec_ref(v_b_63_);
goto v___jp_70_;
}
else
{
uint8_t v_isCtor_83_; 
v_isCtor_83_ = lean_ctor_get_uint8(v_b_63_, sizeof(void*)*3);
if (v_isCtor_83_ == 0)
{
lean_object* v_ctorVal_84_; lean_object* v_us_85_; lean_object* v_params_86_; lean_object* v_induct_87_; uint8_t v___x_88_; 
v_ctorVal_84_ = lean_ctor_get(v_b_63_, 0);
lean_inc_ref(v_ctorVal_84_);
v_us_85_ = lean_ctor_get(v_b_63_, 1);
lean_inc(v_us_85_);
v_params_86_ = lean_ctor_get(v_b_63_, 2);
lean_inc_ref(v_params_86_);
lean_dec_ref(v_b_63_);
v_induct_87_ = lean_ctor_get(v_ctorVal_84_, 1);
lean_inc(v_induct_87_);
lean_dec_ref(v_ctorVal_84_);
v___x_88_ = lean_name_eq(v_typeName_78_, v_induct_87_);
lean_dec(v_typeName_78_);
if (v___x_88_ == 0)
{
lean_dec(v_induct_87_);
lean_dec_ref(v_params_86_);
lean_dec(v_us_85_);
lean_dec_ref(v_struct_80_);
goto v___jp_73_;
}
else
{
lean_object* v___x_89_; 
lean_inc_ref(v_struct_80_);
v___x_89_ = lean_infer_type(v_struct_80_, v_a_65_, v_a_66_, v_a_67_, v_a_68_);
if (lean_ptr_tag(v___x_89_) == 0)
{
lean_object* v_a_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_104_; 
v_a_90_ = lean_ctor_get(v___x_89_, 0);
v_isSharedCheck_104_ = !lean_is_exclusive(v___x_89_);
if (v_isSharedCheck_104_ == 0)
{
v___x_92_ = v___x_89_;
v_isShared_93_ = v_isSharedCheck_104_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_a_90_);
lean_dec(v___x_89_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_104_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
lean_object* v___y_94_; uint8_t v___y_95_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_90_, v_a_65_, v_a_66_, v_a_67_, v_a_68_);
v___y_94_ = _res.v0;
v___y_95_ = _res.v1;
}
if (v___y_95_ == 0)
{
lean_object* v___x_96_; lean_object* v___x_97_; uint8_t v___x_98_; 
v___x_96_ = l_Lean_mkConst(v_induct_87_, v_us_85_);
v___x_97_ = l_Lean_mkAppN(v___x_96_, v_params_86_);
lean_dec_ref(v_params_86_);
v___x_98_ = lean_expr_eqv(v___y_94_, v___x_97_);
lean_dec_ref(v___x_97_);
lean_dec(v___y_94_);
if (v___x_98_ == 0)
{
lean_del_object(v___x_92_);
lean_dec_ref(v_struct_80_);
goto v___jp_73_;
}
else
{
lean_object* v___x_100_; 
if (v_isShared_93_ == 0)
{
lean_ctor_set_tag(v___x_92_, 1);
lean_ctor_set(v___x_92_, 0, v_struct_80_);
v___x_100_ = v___x_92_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v_struct_80_);
v___x_100_ = v_reuseFailAlloc_102_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
uint8_t v_tag_101_; 
v_tag_101_ = 0;
struct lean_results_1 _res = {v___x_100_, v_tag_101_};
return _res;
}
}
}
else
{
uint8_t v_tag_103_; 
lean_del_object(v___x_92_);
lean_dec(v_induct_87_);
lean_dec_ref(v_params_86_);
lean_dec(v_us_85_);
lean_dec_ref(v_struct_80_);
v_tag_103_ = 1;
struct lean_results_1 _res = {v___y_94_, v_tag_103_};
return _res;
}
}
}
else
{
lean_object* v_a_105_; uint8_t v_tag_106_; 
lean_dec(v_induct_87_);
lean_dec_ref(v_params_86_);
lean_dec(v_us_85_);
lean_dec_ref(v_struct_80_);
v_a_105_ = lean_ctor_get(v___x_89_, 0);
lean_inc(v_a_105_);
lean_dec_ref_known(v___x_89_, 1);
v_tag_106_ = 1;
struct lean_results_1 _res = {v_a_105_, v_tag_106_};
return _res;
}
}
}
else
{
lean_dec_ref(v_struct_80_);
lean_dec(v_typeName_78_);
lean_dec_ref(v_b_63_);
goto v___jp_73_;
}
}
}
else
{
lean_dec_ref(v_e_76_);
lean_dec_ref(v_b_63_);
goto v___jp_70_;
}
}
else
{
lean_object* v_x_107_; lean_object* v___y_108_; uint8_t v___y_109_; 
v_x_107_ = l_Lean_Expr_appArg_x21(v_e_76_);
lean_inc_ref(v_x_107_);
{
struct lean_results_1 _res = l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(v_b_63_, v_x_107_, v_a_68_);
v___y_108_ = _res.v0;
v___y_109_ = _res.v1;
}
if (v___y_109_ == 0)
{
uint8_t v___x_110_; 
v___x_110_ = lean_expr_eqv(v___y_108_, v_e_76_);
lean_dec_ref(v_e_76_);
lean_dec(v___y_108_);
if (v___x_110_ == 0)
{
lean_object* v___x_111_; uint8_t v_tag_112_; 
lean_dec_ref(v_x_107_);
v___x_111_ = lean_box(0);
v_tag_112_ = 0;
struct lean_results_1 _res = {v___x_111_, v_tag_112_};
return _res;
}
else
{
lean_object* v___x_113_; uint8_t v_tag_114_; 
v___x_113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_113_, 0, v_x_107_);
v_tag_114_ = 0;
struct lean_results_1 _res = {v___x_113_, v_tag_114_};
return _res;
}
}
else
{
uint8_t v_tag_115_; 
lean_dec_ref(v_x_107_);
lean_dec_ref(v_e_76_);
v_tag_115_ = 1;
struct lean_results_1 _res = {v___y_108_, v_tag_115_};
return _res;
}
}
v___jp_70_:
{
lean_object* v___x_71_; uint8_t v_tag_72_; 
v___x_71_ = lean_box(0);
v_tag_72_ = 0;
struct lean_results_1 _res = {v___x_71_, v_tag_72_};
return _res;
}
v___jp_73_:
{
lean_object* v___x_74_; uint8_t v_tag_75_; 
v___x_74_ = lean_box(0);
v_tag_75_ = 0;
struct lean_results_1 _res = {v___x_74_, v_tag_75_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f___boxed(lean_object* v_b_116_, lean_object* v_e_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_){
_start:
{
lean_object* v_res_123_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f(v_b_116_, v_e_117_, v_a_118_, v_a_119_, v_a_120_, v_a_121_);
v_res_123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_123_, 0, _res.v0);
}
lean_dec(v_a_121_);
lean_dec_ref(v_a_120_);
lean_dec(v_a_119_);
lean_dec_ref(v_a_118_);
lean_dec_ref(v_e_117_);
return v_res_123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify(lean_object* v_b_124_, lean_object* v_e_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_){
_start:
{
lean_object* v___x_131_; lean_object* v___y_132_; uint8_t v___y_133_; 
lean_inc_ref(v_b_124_);
v___x_131_ = l_Lean_Meta_OneFieldStructure_Bijection_inv(v_b_124_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f(v___x_131_, v_e_125_, v_a_126_, v_a_127_, v_a_128_, v_a_129_);
v___y_132_ = _res.v0;
v___y_133_ = _res.v1;
}
if (v___y_133_ == 0)
{
if (lean_obj_tag(v___y_132_) == 1)
{
lean_object* v_val_134_; uint8_t v_tag_135_; 
lean_dec_ref(v_e_125_);
lean_dec_ref(v_b_124_);
v_val_134_ = lean_ctor_get(v___y_132_, 0);
lean_inc(v_val_134_);
lean_dec_ref_known(v___y_132_, 1);
v_tag_135_ = 0;
struct lean_results_1 _res = {v_val_134_, v_tag_135_};
return _res;
}
else
{
lean_dec(v___y_132_);
return l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(v_b_124_, v_e_125_, v_a_129_);
}
}
else
{
uint8_t v_tag_138_; 
lean_dec_ref(v_e_125_);
lean_dec_ref(v_b_124_);
v_tag_138_ = 1;
struct lean_results_1 _res = {v___y_132_, v_tag_138_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify___boxed(lean_object* v_b_139_, lean_object* v_e_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify(v_b_139_, v_e_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v_a_144_);
lean_dec_ref(v_a_143_);
lean_dec(v_a_142_);
lean_dec_ref(v_a_141_);
return v_res_146_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(lean_object* v_structName_147_, lean_object* v_a_148_){
_start:
{
lean_object* v___x_150_; lean_object* v_env_151_; uint8_t v___x_152_; 
v___x_150_ = lean_st_ref_get(v_a_148_);
v_env_151_ = lean_ctor_get(v___x_150_, 0);
lean_inc_ref(v_env_151_);
lean_dec(v___x_150_);
v___x_152_ = l_Lean_isClass(v_env_151_, v_structName_147_);
if (v___x_152_ == 0)
{
lean_object* v___x_153_; 
v___x_153_ = l_Lean_getNonRecStructureCtor_x3f(v_env_151_, v_structName_147_);
lean_dec_ref(v_env_151_);
if (lean_obj_tag(v___x_153_) == 1)
{
lean_object* v_val_154_; lean_object* v_numFields_155_; lean_object* v___x_156_; uint8_t v___x_157_; 
v_val_154_ = lean_ctor_get(v___x_153_, 0);
v_numFields_155_ = lean_ctor_get(v_val_154_, 4);
v___x_156_ = lean_unsigned_to_nat(1u);
v___x_157_ = lean_nat_dec_eq(v_numFields_155_, v___x_156_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; uint8_t v_tag_159_; 
lean_dec_ref_known(v___x_153_, 1);
v___x_158_ = lean_box(0);
v_tag_159_ = 0;
struct lean_results_1 _res = {v___x_158_, v_tag_159_};
return _res;
}
else
{
uint8_t v_tag_160_; 
v_tag_160_ = 0;
struct lean_results_1 _res = {v___x_153_, v_tag_160_};
return _res;
}
}
else
{
lean_object* v___x_161_; uint8_t v_tag_162_; 
lean_dec(v___x_153_);
v___x_161_ = lean_box(0);
v_tag_162_ = 0;
struct lean_results_1 _res = {v___x_161_, v_tag_162_};
return _res;
}
}
else
{
lean_object* v___x_163_; uint8_t v_tag_164_; 
lean_dec_ref(v_env_151_);
v___x_163_ = lean_box(0);
v_tag_164_ = 0;
struct lean_results_1 _res = {v___x_163_, v_tag_164_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg___boxed(lean_object* v_structName_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_structName_165_, v_a_166_);
v_res_168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_168_, 0, _res.v0);
}
lean_dec(v_a_166_);
lean_dec(v_structName_165_);
return v_res_168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f(lean_object* v_structName_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
return l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_structName_169_, v_a_171_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___boxed(lean_object* v_structName_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f(v_structName_175_, v_a_176_, v_a_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
lean_dec(v_structName_175_);
return v_res_179_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(uint8_t v_isCtor_180_, lean_object* v_ctorVal_181_, lean_object* v_us_182_, lean_object* v_params_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_){
_start:
{
lean_object* v_toConstantVal_193_; lean_object* v_induct_194_; lean_object* v_numParams_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v_toConstantVal_193_ = lean_ctor_get(v_ctorVal_181_, 0);
v_induct_194_ = lean_ctor_get(v_ctorVal_181_, 1);
v_numParams_195_ = lean_ctor_get(v_ctorVal_181_, 3);
v___x_196_ = lean_array_get_size(v_params_183_);
v___x_197_ = lean_nat_dec_eq(v_numParams_195_, v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; uint8_t v_tag_199_; 
lean_dec_ref(v_params_183_);
lean_dec(v_us_182_);
lean_dec_ref(v_ctorVal_181_);
v___x_198_ = lean_box(0);
v_tag_199_ = 0;
struct lean_results_1 _res = {v___x_198_, v_tag_199_};
return _res;
}
else
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___y_202_; uint8_t v___y_203_; 
lean_inc(v_us_182_);
lean_inc(v_induct_194_);
v___x_200_ = l_Lean_Expr_const___override(v_induct_194_, v_us_182_);
v___x_201_ = l_Lean_mkAppN(v___x_200_, v_params_183_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_201_, v_a_184_, v_a_185_, v_a_186_, v_a_187_);
v___y_202_ = _res.v0;
v___y_203_ = _res.v1;
}
if (v___y_203_ == 0)
{
uint8_t v___x_204_; 
v___x_204_ = lean_unbox(v___y_202_);
lean_dec(v___y_202_);
if (v___x_204_ == 0)
{
goto v___jp_189_;
}
else
{
lean_object* v_name_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v_name_205_ = lean_ctor_get(v_toConstantVal_193_, 0);
lean_inc(v_us_182_);
lean_inc(v_name_205_);
v___x_206_ = l_Lean_mkConst(v_name_205_, v_us_182_);
v___x_207_ = lean_infer_type(v___x_206_, v_a_184_, v_a_185_, v_a_186_, v_a_187_);
if (lean_ptr_tag(v___x_207_) == 0)
{
lean_object* v_a_208_; lean_object* v___y_209_; uint8_t v___y_210_; 
v_a_208_ = lean_ctor_get(v___x_207_, 0);
lean_inc(v_a_208_);
lean_dec_ref_known(v___x_207_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_a_208_, v_params_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_);
v___y_209_ = _res.v0;
v___y_210_ = _res.v1;
}
if (v___y_210_ == 0)
{
lean_object* v___y_211_; uint8_t v___y_212_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___y_209_, v_a_184_, v_a_185_, v_a_186_, v_a_187_);
v___y_211_ = _res.v0;
v___y_212_ = _res.v1;
}
if (v___y_212_ == 0)
{
if (lean_obj_tag(v___y_211_) == 7)
{
lean_object* v_binderType_213_; lean_object* v___y_214_; uint8_t v___y_215_; 
v_binderType_213_ = lean_ctor_get(v___y_211_, 1);
lean_inc_ref(v_binderType_213_);
lean_dec_ref_known(v___y_211_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_binderType_213_, v_a_184_, v_a_185_, v_a_186_, v_a_187_);
v___y_214_ = _res.v0;
v___y_215_ = _res.v1;
}
if (v___y_215_ == 0)
{
uint8_t v___x_216_; 
v___x_216_ = lean_unbox(v___y_214_);
lean_dec(v___y_214_);
if (v___x_216_ == 0)
{
lean_object* v___x_217_; uint8_t v_tag_218_; 
lean_dec_ref(v_params_183_);
lean_dec(v_us_182_);
lean_dec_ref(v_ctorVal_181_);
v___x_217_ = lean_box(0);
v_tag_218_ = 0;
struct lean_results_1 _res = {v___x_217_, v_tag_218_};
return _res;
}
else
{
goto v___jp_189_;
}
}
else
{
uint8_t v_tag_219_; 
lean_dec_ref(v_params_183_);
lean_dec(v_us_182_);
lean_dec_ref(v_ctorVal_181_);
v_tag_219_ = 1;
struct lean_results_1 _res = {v___y_214_, v_tag_219_};
return _res;
}
}
else
{
lean_object* v___x_220_; uint8_t v_tag_221_; 
lean_dec(v___y_211_);
lean_dec_ref(v_params_183_);
lean_dec(v_us_182_);
lean_dec_ref(v_ctorVal_181_);
v___x_220_ = lean_box(0);
v_tag_221_ = 0;
struct lean_results_1 _res = {v___x_220_, v_tag_221_};
return _res;
}
}
else
{
uint8_t v_tag_222_; 
lean_dec_ref(v_params_183_);
lean_dec(v_us_182_);
lean_dec_ref(v_ctorVal_181_);
v_tag_222_ = 1;
struct lean_results_1 _res = {v___y_211_, v_tag_222_};
return _res;
}
}
else
{
uint8_t v_tag_223_; 
lean_dec_ref(v_params_183_);
lean_dec(v_us_182_);
lean_dec_ref(v_ctorVal_181_);
v_tag_223_ = 1;
struct lean_results_1 _res = {v___y_209_, v_tag_223_};
return _res;
}
}
else
{
lean_object* v_a_224_; uint8_t v_tag_225_; 
lean_dec_ref(v_params_183_);
lean_dec(v_us_182_);
lean_dec_ref(v_ctorVal_181_);
v_a_224_ = lean_ctor_get(v___x_207_, 0);
lean_inc(v_a_224_);
lean_dec_ref_known(v___x_207_, 1);
v_tag_225_ = 1;
struct lean_results_1 _res = {v_a_224_, v_tag_225_};
return _res;
}
}
}
else
{
uint8_t v_tag_226_; 
lean_dec_ref(v_params_183_);
lean_dec(v_us_182_);
lean_dec_ref(v_ctorVal_181_);
v_tag_226_ = 1;
struct lean_results_1 _res = {v___y_202_, v_tag_226_};
return _res;
}
}
v___jp_189_:
{
lean_object* v___x_190_; lean_object* v___x_191_; uint8_t v_tag_192_; 
v___x_190_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_190_, 0, v_ctorVal_181_);
lean_ctor_set(v___x_190_, 1, v_us_182_);
lean_ctor_set(v___x_190_, 2, v_params_183_);
lean_ctor_set_uint8(v___x_190_, sizeof(void*)*3, v_isCtor_180_);
v___x_191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_191_, 0, v___x_190_);
v_tag_192_ = 0;
struct lean_results_1 _res = {v___x_191_, v_tag_192_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f___boxed(lean_object* v_isCtor_227_, lean_object* v_ctorVal_228_, lean_object* v_us_229_, lean_object* v_params_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_){
_start:
{
uint8_t v_isCtor_boxed_236_; lean_object* v_res_237_; 
v_isCtor_boxed_236_ = lean_unbox(v_isCtor_227_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v_isCtor_boxed_236_, v_ctorVal_228_, v_us_229_, v_params_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_);
v_res_237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_237_, 0, _res.v0);
}
lean_dec(v_a_234_);
lean_dec_ref(v_a_233_);
lean_dec(v_a_232_);
lean_dec_ref(v_a_231_);
return v_res_237_;
}
}
static lean_object* _init_l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_238_; 
v___x_238_ = l_instMonadEIO___redArg();
return v___x_238_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(lean_object* v_msg_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_){
_start:
{
lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v_toApplicative_251_; lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_312_; 
v___x_249_ = lean_obj_once(&l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0, &l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0);
v___x_250_ = l_StateRefT_x27_instMonad___redArg(v___x_249_);
v_toApplicative_251_ = lean_ctor_get(v___x_250_, 0);
v_isSharedCheck_312_ = !lean_is_exclusive(v___x_250_);
if (v_isSharedCheck_312_ == 0)
{
lean_object* v_unused_313_; 
v_unused_313_ = lean_ctor_get(v___x_250_, 1);
lean_dec(v_unused_313_);
v___x_253_ = v___x_250_;
v_isShared_254_ = v_isSharedCheck_312_;
goto v_resetjp_252_;
}
else
{
lean_inc(v_toApplicative_251_);
lean_dec(v___x_250_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_312_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
lean_object* v_toFunctor_255_; lean_object* v_toSeq_256_; lean_object* v_toSeqLeft_257_; lean_object* v_toSeqRight_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_310_; 
v_toFunctor_255_ = lean_ctor_get(v_toApplicative_251_, 0);
v_toSeq_256_ = lean_ctor_get(v_toApplicative_251_, 2);
v_toSeqLeft_257_ = lean_ctor_get(v_toApplicative_251_, 3);
v_toSeqRight_258_ = lean_ctor_get(v_toApplicative_251_, 4);
v_isSharedCheck_310_ = !lean_is_exclusive(v_toApplicative_251_);
if (v_isSharedCheck_310_ == 0)
{
lean_object* v_unused_311_; 
v_unused_311_ = lean_ctor_get(v_toApplicative_251_, 1);
lean_dec(v_unused_311_);
v___x_260_ = v_toApplicative_251_;
v_isShared_261_ = v_isSharedCheck_310_;
goto v_resetjp_259_;
}
else
{
lean_inc(v_toSeqRight_258_);
lean_inc(v_toSeqLeft_257_);
lean_inc(v_toSeq_256_);
lean_inc(v_toFunctor_255_);
lean_dec(v_toApplicative_251_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_310_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
lean_object* v___f_262_; lean_object* v___f_263_; lean_object* v___f_264_; lean_object* v___f_265_; lean_object* v___x_266_; lean_object* v___f_267_; lean_object* v___f_268_; lean_object* v___f_269_; lean_object* v___x_271_; 
v___f_262_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__1));
v___f_263_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_255_);
v___f_264_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_264_, 0, v_toFunctor_255_);
v___f_265_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_265_, 0, v_toFunctor_255_);
v___x_266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_266_, 0, v___f_264_);
lean_ctor_set(v___x_266_, 1, v___f_265_);
v___f_267_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_267_, 0, v_toSeqRight_258_);
v___f_268_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_268_, 0, v_toSeqLeft_257_);
v___f_269_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_269_, 0, v_toSeq_256_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 4, v___f_267_);
lean_ctor_set(v___x_260_, 3, v___f_268_);
lean_ctor_set(v___x_260_, 2, v___f_269_);
lean_ctor_set(v___x_260_, 1, v___f_262_);
lean_ctor_set(v___x_260_, 0, v___x_266_);
v___x_271_ = v___x_260_;
goto v_reusejp_270_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v___f_262_);
lean_ctor_set(v_reuseFailAlloc_309_, 2, v___f_269_);
lean_ctor_set(v_reuseFailAlloc_309_, 3, v___f_268_);
lean_ctor_set(v_reuseFailAlloc_309_, 4, v___f_267_);
v___x_271_ = v_reuseFailAlloc_309_;
goto v_reusejp_270_;
}
v_reusejp_270_:
{
lean_object* v___x_273_; 
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 1, v___f_263_);
lean_ctor_set(v___x_253_, 0, v___x_271_);
v___x_273_ = v___x_253_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v___x_271_);
lean_ctor_set(v_reuseFailAlloc_308_, 1, v___f_263_);
v___x_273_ = v_reuseFailAlloc_308_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
lean_object* v___x_274_; lean_object* v_toApplicative_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_306_; 
v___x_274_ = l_StateRefT_x27_instMonad___redArg(v___x_273_);
v_toApplicative_275_ = lean_ctor_get(v___x_274_, 0);
v_isSharedCheck_306_ = !lean_is_exclusive(v___x_274_);
if (v_isSharedCheck_306_ == 0)
{
lean_object* v_unused_307_; 
v_unused_307_ = lean_ctor_get(v___x_274_, 1);
lean_dec(v_unused_307_);
v___x_277_ = v___x_274_;
v_isShared_278_ = v_isSharedCheck_306_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_toApplicative_275_);
lean_dec(v___x_274_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_306_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v_toFunctor_279_; lean_object* v_toSeq_280_; lean_object* v_toSeqLeft_281_; lean_object* v_toSeqRight_282_; lean_object* v___x_284_; uint8_t v_isShared_285_; uint8_t v_isSharedCheck_304_; 
v_toFunctor_279_ = lean_ctor_get(v_toApplicative_275_, 0);
v_toSeq_280_ = lean_ctor_get(v_toApplicative_275_, 2);
v_toSeqLeft_281_ = lean_ctor_get(v_toApplicative_275_, 3);
v_toSeqRight_282_ = lean_ctor_get(v_toApplicative_275_, 4);
v_isSharedCheck_304_ = !lean_is_exclusive(v_toApplicative_275_);
if (v_isSharedCheck_304_ == 0)
{
lean_object* v_unused_305_; 
v_unused_305_ = lean_ctor_get(v_toApplicative_275_, 1);
lean_dec(v_unused_305_);
v___x_284_ = v_toApplicative_275_;
v_isShared_285_ = v_isSharedCheck_304_;
goto v_resetjp_283_;
}
else
{
lean_inc(v_toSeqRight_282_);
lean_inc(v_toSeqLeft_281_);
lean_inc(v_toSeq_280_);
lean_inc(v_toFunctor_279_);
lean_dec(v_toApplicative_275_);
v___x_284_ = lean_box(0);
v_isShared_285_ = v_isSharedCheck_304_;
goto v_resetjp_283_;
}
v_resetjp_283_:
{
lean_object* v___f_286_; lean_object* v___f_287_; lean_object* v___f_288_; lean_object* v___f_289_; lean_object* v___x_290_; lean_object* v___f_291_; lean_object* v___f_292_; lean_object* v___f_293_; lean_object* v___x_295_; 
v___f_286_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__3));
v___f_287_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__4));
lean_inc_ref(v_toFunctor_279_);
v___f_288_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_288_, 0, v_toFunctor_279_);
v___f_289_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_289_, 0, v_toFunctor_279_);
v___x_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_290_, 0, v___f_288_);
lean_ctor_set(v___x_290_, 1, v___f_289_);
v___f_291_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_291_, 0, v_toSeqRight_282_);
v___f_292_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_292_, 0, v_toSeqLeft_281_);
v___f_293_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_293_, 0, v_toSeq_280_);
if (v_isShared_285_ == 0)
{
lean_ctor_set(v___x_284_, 4, v___f_291_);
lean_ctor_set(v___x_284_, 3, v___f_292_);
lean_ctor_set(v___x_284_, 2, v___f_293_);
lean_ctor_set(v___x_284_, 1, v___f_286_);
lean_ctor_set(v___x_284_, 0, v___x_290_);
v___x_295_ = v___x_284_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v___x_290_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v___f_286_);
lean_ctor_set(v_reuseFailAlloc_303_, 2, v___f_293_);
lean_ctor_set(v_reuseFailAlloc_303_, 3, v___f_292_);
lean_ctor_set(v_reuseFailAlloc_303_, 4, v___f_291_);
v___x_295_ = v_reuseFailAlloc_303_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
lean_object* v___x_297_; 
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 1, v___f_287_);
lean_ctor_set(v___x_277_, 0, v___x_295_);
v___x_297_ = v___x_277_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_295_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v___f_287_);
v___x_297_ = v_reuseFailAlloc_302_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_2676__overap_300_; lean_object* v___x_301_; 
v___x_298_ = lean_box(0);
v___x_299_ = l_instInhabitedOfMonad___redArg(v___x_297_, v___x_298_);
v___x_2676__overap_300_ = lean_panic_fn_borrowed(v___x_299_, v_msg_243_);
lean_dec(v___x_299_);
lean_inc(v___y_247_);
lean_inc_ref(v___y_246_);
lean_inc(v___y_245_);
lean_inc_ref(v___y_244_);
v___x_301_ = lean_apply_5(v___x_2676__overap_300_, v___y_244_, v___y_245_, v___y_246_, v___y_247_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_301_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_301_);
lean_dec_ref(v___x_301_);
return _res;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___boxed(lean_object* v_msg_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_){
_start:
{
lean_object* v_res_320_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(v_msg_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_);
v_res_320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_320_, 0, _res.v0);
}
lean_dec(v___y_318_);
lean_dec_ref(v___y_317_);
lean_dec(v___y_316_);
lean_dec_ref(v___y_315_);
return v_res_320_;
}
}
static lean_object* _init_l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3(void){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_324_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__2));
v___x_325_ = lean_unsigned_to_nat(11u);
v___x_326_ = lean_unsigned_to_nat(122u);
v___x_327_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__1));
v___x_328_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__0));
v___x_329_ = l_mkPanicMessageWithDecl(v___x_328_, v___x_327_, v___x_326_, v___x_325_, v___x_324_);
return v___x_329_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(lean_object* v_constName_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v___x_336_; lean_object* v_env_340_; uint8_t v___x_341_; lean_object* v___x_342_; 
v___x_336_ = lean_st_ref_get(v___y_334_);
v_env_340_ = lean_ctor_get(v___x_336_, 0);
lean_inc_ref(v_env_340_);
lean_dec(v___x_336_);
v___x_341_ = 0;
v___x_342_ = l_Lean_Environment_findAsync_x3f(v_env_340_, v_constName_330_, v___x_341_);
lean_dec_ref(v_env_340_);
if (lean_obj_tag(v___x_342_) == 1)
{
lean_object* v_val_343_; lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_357_; 
v_val_343_ = lean_ctor_get(v___x_342_, 0);
v_isSharedCheck_357_ = !lean_is_exclusive(v___x_342_);
if (v_isSharedCheck_357_ == 0)
{
v___x_345_ = v___x_342_;
v_isShared_346_ = v_isSharedCheck_357_;
goto v_resetjp_344_;
}
else
{
lean_inc(v_val_343_);
lean_dec(v___x_342_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_357_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
uint8_t v_kind_347_; 
v_kind_347_ = lean_ctor_get_uint8(v_val_343_, sizeof(void*)*3);
if (v_kind_347_ == 6)
{
lean_object* v___x_348_; 
v___x_348_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_343_);
if (lean_ptr_tag(v___x_348_) == 6)
{
lean_object* v_val_349_; lean_object* v___x_351_; 
v_val_349_ = lean_ctor_get(v___x_348_, 0);
lean_inc_ref(v_val_349_);
lean_dec_ref_known(v___x_348_, 1);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 0, v_val_349_);
v___x_351_ = v___x_345_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v_val_349_);
v___x_351_ = v_reuseFailAlloc_353_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
uint8_t v_tag_352_; 
v_tag_352_ = 0;
struct lean_results_1 _res = {v___x_351_, v_tag_352_};
return _res;
}
}
else
{
lean_object* v___x_354_; 
lean_dec_ref(v___x_348_);
lean_del_object(v___x_345_);
v___x_354_ = lean_obj_once(&l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3, &l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3_once, _init_l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3);
return l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(v___x_354_, v___y_331_, v___y_332_, v___y_333_, v___y_334_);
}
}
else
{
lean_del_object(v___x_345_);
lean_dec(v_val_343_);
goto v___jp_337_;
}
}
}
else
{
lean_dec(v___x_342_);
goto v___jp_337_;
}
v___jp_337_:
{
lean_object* v___x_338_; uint8_t v_tag_339_; 
v___x_338_ = lean_box(0);
v_tag_339_ = 0;
struct lean_results_1 _res = {v___x_338_, v_tag_339_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___boxed(lean_object* v_constName_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
lean_object* v_res_364_; 
{
struct lean_results_1 _res = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_constName_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_);
v_res_364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_364_, 0, _res.v0);
}
lean_dec(v___y_362_);
lean_dec_ref(v___y_361_);
lean_dec(v___y_360_);
lean_dec_ref(v___y_359_);
lean_dec(v_constName_358_);
return v_res_364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(lean_object* v_e_367_, lean_object* v_outer_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_){
_start:
{
lean_object* v_e_377_; 
v_e_377_ = l_Lean_Expr_consumeMData(v_e_367_);
lean_dec_ref(v_e_367_);
switch(lean_ptr_tag(v_e_377_))
{
case 1:
{
lean_object* v_fvarId_378_; lean_object* v___x_379_; lean_object* v___x_380_; uint8_t v_tag_381_; 
v_fvarId_378_ = lean_ctor_get(v_e_377_, 0);
lean_inc(v_fvarId_378_);
lean_dec_ref_known(v_e_377_, 1);
v___x_379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_379_, 0, v_fvarId_378_);
lean_ctor_set(v___x_379_, 1, v_outer_368_);
v___x_380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_380_, 0, v___x_379_);
v_tag_381_ = 0;
struct lean_results_1 _res = {v___x_380_, v_tag_381_};
return _res;
}
case 11:
{
lean_object* v_typeName_382_; lean_object* v_idx_383_; lean_object* v_struct_384_; lean_object* v___x_385_; uint8_t v___x_386_; 
v_typeName_382_ = lean_ctor_get(v_e_377_, 0);
lean_inc(v_typeName_382_);
v_idx_383_ = lean_ctor_get(v_e_377_, 1);
lean_inc(v_idx_383_);
v_struct_384_ = lean_ctor_get(v_e_377_, 2);
lean_inc_ref(v_struct_384_);
lean_dec_ref_known(v_e_377_, 3);
v___x_385_ = lean_unsigned_to_nat(0u);
v___x_386_ = lean_nat_dec_eq(v_idx_383_, v___x_385_);
lean_dec(v_idx_383_);
if (v___x_386_ == 0)
{
lean_dec_ref(v_struct_384_);
lean_dec(v_typeName_382_);
lean_dec(v_outer_368_);
goto v___jp_374_;
}
else
{
lean_object* v___y_387_; uint8_t v___y_388_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_typeName_382_, v_a_372_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
if (v___y_388_ == 0)
{
if (lean_obj_tag(v___y_387_) == 1)
{
lean_object* v_val_389_; lean_object* v___x_390_; 
v_val_389_ = lean_ctor_get(v___y_387_, 0);
lean_inc(v_val_389_);
lean_dec_ref_known(v___y_387_, 1);
lean_inc_ref(v_struct_384_);
v___x_390_ = lean_infer_type(v_struct_384_, v_a_369_, v_a_370_, v_a_371_, v_a_372_);
if (lean_ptr_tag(v___x_390_) == 0)
{
lean_object* v_a_391_; lean_object* v___y_392_; uint8_t v___y_393_; 
v_a_391_ = lean_ctor_get(v___x_390_, 0);
lean_inc(v_a_391_);
lean_dec_ref_known(v___x_390_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_391_, v_a_369_, v_a_370_, v_a_371_, v_a_372_);
v___y_392_ = _res.v0;
v___y_393_ = _res.v1;
}
if (v___y_393_ == 0)
{
lean_object* v___x_394_; 
v___x_394_ = l_Lean_Expr_getAppFn(v___y_392_);
if (lean_ptr_tag(v___x_394_) == 4)
{
lean_object* v_declName_395_; lean_object* v_us_396_; uint8_t v___y_398_; lean_object* v___y_399_; uint8_t v___x_409_; 
v_declName_395_ = lean_ctor_get(v___x_394_, 0);
lean_inc(v_declName_395_);
v_us_396_ = lean_ctor_get(v___x_394_, 1);
lean_inc(v_us_396_);
lean_dec_ref_known(v___x_394_, 2);
v___x_409_ = lean_name_eq(v_declName_395_, v_typeName_382_);
lean_dec(v_typeName_382_);
lean_dec(v_declName_395_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; uint8_t v_tag_411_; 
lean_dec(v_us_396_);
lean_dec(v___y_392_);
lean_dec(v_val_389_);
lean_dec_ref(v_struct_384_);
lean_dec(v_outer_368_);
v___x_410_ = lean_box(0);
v_tag_411_ = 0;
struct lean_results_1 _res = {v___x_410_, v_tag_411_};
return _res;
}
else
{
uint8_t v___x_412_; uint8_t v___x_413_; 
v___x_412_ = 0;
v___x_413_ = l_Lean_Expr_isApp(v___y_392_);
if (v___x_413_ == 0)
{
lean_object* v___x_414_; 
lean_dec(v___y_392_);
v___x_414_ = ((lean_object*)(l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0));
v___y_398_ = v___x_412_;
v___y_399_ = v___x_414_;
goto v___jp_397_;
}
else
{
lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_415_ = l_Lean_Expr_getAppNumArgs(v___y_392_);
v___x_416_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_415_, v___y_392_);
lean_dec(v___y_392_);
lean_dec(v___x_415_);
v___y_398_ = v___x_412_;
v___y_399_ = v___x_416_;
goto v___jp_397_;
}
}
v___jp_397_:
{
lean_object* v___y_400_; uint8_t v___y_401_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v___y_398_, v_val_389_, v_us_396_, v___y_399_, v_a_369_, v_a_370_, v_a_371_, v_a_372_);
v___y_400_ = _res.v0;
v___y_401_ = _res.v1;
}
if (v___y_401_ == 0)
{
if (lean_obj_tag(v___y_400_) == 1)
{
lean_object* v_val_402_; lean_object* v___x_403_; 
v_val_402_ = lean_ctor_get(v___y_400_, 0);
lean_inc(v_val_402_);
lean_dec_ref_known(v___y_400_, 1);
v___x_403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_403_, 0, v_val_402_);
lean_ctor_set(v___x_403_, 1, v_outer_368_);
v_e_367_ = v_struct_384_;
v_outer_368_ = v___x_403_;
goto _start;
}
else
{
lean_object* v___x_406_; uint8_t v_tag_407_; 
lean_dec(v___y_400_);
lean_dec_ref(v_struct_384_);
lean_dec(v_outer_368_);
v___x_406_ = lean_box(0);
v_tag_407_ = 0;
struct lean_results_1 _res = {v___x_406_, v_tag_407_};
return _res;
}
}
else
{
uint8_t v_tag_408_; 
lean_dec_ref(v_struct_384_);
lean_dec(v_outer_368_);
v_tag_408_ = 1;
struct lean_results_1 _res = {v___y_400_, v_tag_408_};
return _res;
}
}
}
else
{
lean_object* v___x_417_; uint8_t v_tag_418_; 
lean_dec_ref(v___x_394_);
lean_dec(v___y_392_);
lean_dec(v_val_389_);
lean_dec_ref(v_struct_384_);
lean_dec(v_typeName_382_);
lean_dec(v_outer_368_);
v___x_417_ = lean_box(0);
v_tag_418_ = 0;
struct lean_results_1 _res = {v___x_417_, v_tag_418_};
return _res;
}
}
else
{
uint8_t v_tag_419_; 
lean_dec(v_val_389_);
lean_dec_ref(v_struct_384_);
lean_dec(v_typeName_382_);
lean_dec(v_outer_368_);
v_tag_419_ = 1;
struct lean_results_1 _res = {v___y_392_, v_tag_419_};
return _res;
}
}
else
{
lean_object* v_a_420_; uint8_t v_tag_421_; 
lean_dec(v_val_389_);
lean_dec_ref(v_struct_384_);
lean_dec(v_typeName_382_);
lean_dec(v_outer_368_);
v_a_420_ = lean_ctor_get(v___x_390_, 0);
lean_inc(v_a_420_);
lean_dec_ref_known(v___x_390_, 1);
v_tag_421_ = 1;
struct lean_results_1 _res = {v_a_420_, v_tag_421_};
return _res;
}
}
else
{
lean_object* v___x_422_; uint8_t v_tag_423_; 
lean_dec(v___y_387_);
lean_dec_ref(v_struct_384_);
lean_dec(v_typeName_382_);
lean_dec(v_outer_368_);
v___x_422_ = lean_box(0);
v_tag_423_ = 0;
struct lean_results_1 _res = {v___x_422_, v_tag_423_};
return _res;
}
}
else
{
uint8_t v_tag_424_; 
lean_dec_ref(v_struct_384_);
lean_dec(v_typeName_382_);
lean_dec(v_outer_368_);
v_tag_424_ = 1;
struct lean_results_1 _res = {v___y_387_, v_tag_424_};
return _res;
}
}
}
case 5:
{
lean_object* v___x_425_; 
v___x_425_ = l_Lean_Expr_getAppFn(v_e_377_);
if (lean_ptr_tag(v___x_425_) == 4)
{
lean_object* v_declName_426_; lean_object* v_us_427_; lean_object* v___x_428_; lean_object* v___y_430_; uint8_t v_isCtor_431_; lean_object* v_ctorVal_432_; lean_object* v___y_433_; lean_object* v___y_434_; lean_object* v___y_435_; lean_object* v___y_436_; lean_object* v___y_465_; uint8_t v___x_485_; 
v_declName_426_ = lean_ctor_get(v___x_425_, 0);
lean_inc(v_declName_426_);
v_us_427_ = lean_ctor_get(v___x_425_, 1);
lean_inc(v_us_427_);
lean_dec_ref_known(v___x_425_, 2);
v___x_428_ = l_Lean_instInhabitedExpr;
v___x_485_ = l_Lean_Expr_isApp(v_e_377_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; 
lean_dec_ref_known(v_e_377_, 2);
v___x_486_ = ((lean_object*)(l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0));
v___y_465_ = v___x_486_;
goto v___jp_464_;
}
else
{
lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_487_ = l_Lean_Expr_getAppNumArgs(v_e_377_);
v___x_488_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_487_, v_e_377_);
lean_dec_ref_known(v_e_377_, 2);
lean_dec(v___x_487_);
v___y_465_ = v___x_488_;
goto v___jp_464_;
}
v___jp_429_:
{
lean_object* v_induct_437_; lean_object* v_numParams_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
v_induct_437_ = lean_ctor_get(v_ctorVal_432_, 1);
lean_inc(v_induct_437_);
v_numParams_438_ = lean_ctor_get(v_ctorVal_432_, 3);
lean_inc(v_numParams_438_);
lean_dec_ref(v_ctorVal_432_);
v___x_439_ = lean_array_get_size(v___y_430_);
v___x_440_ = lean_unsigned_to_nat(1u);
v___x_441_ = lean_nat_add(v_numParams_438_, v___x_440_);
lean_dec(v_numParams_438_);
v___x_442_ = lean_nat_dec_eq(v___x_439_, v___x_441_);
lean_dec(v___x_441_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; uint8_t v_tag_444_; 
lean_dec(v_induct_437_);
lean_dec_ref(v___y_430_);
lean_dec(v_us_427_);
lean_dec(v_outer_368_);
v___x_443_ = lean_box(0);
v_tag_444_ = 0;
struct lean_results_1 _res = {v___x_443_, v_tag_444_};
return _res;
}
else
{
lean_object* v___y_445_; uint8_t v___y_446_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_induct_437_, v___y_436_);
v___y_445_ = _res.v0;
v___y_446_ = _res.v1;
}
lean_dec(v_induct_437_);
if (v___y_446_ == 0)
{
if (lean_obj_tag(v___y_445_) == 1)
{
lean_object* v_val_447_; lean_object* v_numParams_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___y_451_; uint8_t v___y_452_; 
v_val_447_ = lean_ctor_get(v___y_445_, 0);
lean_inc(v_val_447_);
lean_dec_ref_known(v___y_445_, 1);
v_numParams_448_ = lean_ctor_get(v_val_447_, 3);
lean_inc_n(v_numParams_448_, 2);
v___x_449_ = lean_unsigned_to_nat(0u);
v___x_450_ = l_Array_extract___redArg(v___y_430_, v___x_449_, v_numParams_448_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v_isCtor_431_, v_val_447_, v_us_427_, v___x_450_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
if (lean_obj_tag(v___y_451_) == 1)
{
lean_object* v_val_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v_val_453_ = lean_ctor_get(v___y_451_, 0);
lean_inc(v_val_453_);
lean_dec_ref_known(v___y_451_, 1);
v___x_454_ = lean_array_get(v___x_428_, v___y_430_, v_numParams_448_);
lean_dec(v_numParams_448_);
lean_dec_ref(v___y_430_);
v___x_455_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_455_, 0, v_val_453_);
lean_ctor_set(v___x_455_, 1, v_outer_368_);
v_e_367_ = v___x_454_;
v_outer_368_ = v___x_455_;
v_a_369_ = v___y_433_;
v_a_370_ = v___y_434_;
v_a_371_ = v___y_435_;
v_a_372_ = v___y_436_;
goto _start;
}
else
{
lean_object* v___x_458_; uint8_t v_tag_459_; 
lean_dec(v___y_451_);
lean_dec(v_numParams_448_);
lean_dec_ref(v___y_430_);
lean_dec(v_outer_368_);
v___x_458_ = lean_box(0);
v_tag_459_ = 0;
struct lean_results_1 _res = {v___x_458_, v_tag_459_};
return _res;
}
}
else
{
uint8_t v_tag_460_; 
lean_dec(v_numParams_448_);
lean_dec_ref(v___y_430_);
lean_dec(v_outer_368_);
v_tag_460_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_460_};
return _res;
}
}
else
{
lean_object* v___x_461_; uint8_t v_tag_462_; 
lean_dec(v___y_445_);
lean_dec_ref(v___y_430_);
lean_dec(v_us_427_);
lean_dec(v_outer_368_);
v___x_461_ = lean_box(0);
v_tag_462_ = 0;
struct lean_results_1 _res = {v___x_461_, v_tag_462_};
return _res;
}
}
else
{
uint8_t v_tag_463_; 
lean_dec_ref(v___y_430_);
lean_dec(v_us_427_);
lean_dec(v_outer_368_);
v_tag_463_ = 1;
struct lean_results_1 _res = {v___y_445_, v_tag_463_};
return _res;
}
}
}
v___jp_464_:
{
lean_object* v___x_466_; lean_object* v_env_467_; lean_object* v___x_468_; 
v___x_466_ = lean_st_ref_get(v_a_372_);
v_env_467_ = lean_ctor_get(v___x_466_, 0);
lean_inc_ref(v_env_467_);
lean_dec(v___x_466_);
lean_inc(v_declName_426_);
v___x_468_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_467_, v_declName_426_);
lean_dec_ref(v_env_467_);
if (lean_obj_tag(v___x_468_) == 1)
{
lean_object* v_val_469_; lean_object* v_ctorName_470_; lean_object* v___y_471_; uint8_t v___y_472_; 
lean_dec(v_declName_426_);
v_val_469_ = lean_ctor_get(v___x_468_, 0);
lean_inc(v_val_469_);
lean_dec_ref_known(v___x_468_, 1);
v_ctorName_470_ = lean_ctor_get(v_val_469_, 0);
lean_inc(v_ctorName_470_);
lean_dec(v_val_469_);
{
struct lean_results_1 _res = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_ctorName_470_, v_a_369_, v_a_370_, v_a_371_, v_a_372_);
v___y_471_ = _res.v0;
v___y_472_ = _res.v1;
}
lean_dec(v_ctorName_470_);
if (v___y_472_ == 0)
{
if (lean_obj_tag(v___y_471_) == 1)
{
lean_object* v_val_473_; uint8_t v___x_474_; 
v_val_473_ = lean_ctor_get(v___y_471_, 0);
lean_inc(v_val_473_);
lean_dec_ref_known(v___y_471_, 1);
v___x_474_ = 0;
v___y_430_ = v___y_465_;
v_isCtor_431_ = v___x_474_;
v_ctorVal_432_ = v_val_473_;
v___y_433_ = v_a_369_;
v___y_434_ = v_a_370_;
v___y_435_ = v_a_371_;
v___y_436_ = v_a_372_;
goto v___jp_429_;
}
else
{
lean_object* v___x_475_; uint8_t v_tag_476_; 
lean_dec(v___y_471_);
lean_dec_ref(v___y_465_);
lean_dec(v_us_427_);
lean_dec(v_outer_368_);
v___x_475_ = lean_box(0);
v_tag_476_ = 0;
struct lean_results_1 _res = {v___x_475_, v_tag_476_};
return _res;
}
}
else
{
uint8_t v_tag_477_; 
lean_dec_ref(v___y_465_);
lean_dec(v_us_427_);
lean_dec(v_outer_368_);
v_tag_477_ = 1;
struct lean_results_1 _res = {v___y_471_, v_tag_477_};
return _res;
}
}
else
{
lean_object* v___y_478_; uint8_t v___y_479_; 
lean_dec(v___x_468_);
{
struct lean_results_1 _res = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_declName_426_, v_a_369_, v_a_370_, v_a_371_, v_a_372_);
v___y_478_ = _res.v0;
v___y_479_ = _res.v1;
}
lean_dec(v_declName_426_);
if (v___y_479_ == 0)
{
if (lean_obj_tag(v___y_478_) == 1)
{
lean_object* v_val_480_; uint8_t v___x_481_; 
v_val_480_ = lean_ctor_get(v___y_478_, 0);
lean_inc(v_val_480_);
lean_dec_ref_known(v___y_478_, 1);
v___x_481_ = 1;
v___y_430_ = v___y_465_;
v_isCtor_431_ = v___x_481_;
v_ctorVal_432_ = v_val_480_;
v___y_433_ = v_a_369_;
v___y_434_ = v_a_370_;
v___y_435_ = v_a_371_;
v___y_436_ = v_a_372_;
goto v___jp_429_;
}
else
{
lean_object* v___x_482_; uint8_t v_tag_483_; 
lean_dec(v___y_478_);
lean_dec_ref(v___y_465_);
lean_dec(v_us_427_);
lean_dec(v_outer_368_);
v___x_482_ = lean_box(0);
v_tag_483_ = 0;
struct lean_results_1 _res = {v___x_482_, v_tag_483_};
return _res;
}
}
else
{
uint8_t v_tag_484_; 
lean_dec_ref(v___y_465_);
lean_dec(v_us_427_);
lean_dec(v_outer_368_);
v_tag_484_ = 1;
struct lean_results_1 _res = {v___y_478_, v_tag_484_};
return _res;
}
}
}
}
else
{
lean_object* v___x_489_; uint8_t v_tag_490_; 
lean_dec_ref_known(v_e_377_, 2);
lean_dec_ref(v___x_425_);
lean_dec(v_outer_368_);
v___x_489_ = lean_box(0);
v_tag_490_ = 0;
struct lean_results_1 _res = {v___x_489_, v_tag_490_};
return _res;
}
}
default: 
{
lean_dec_ref(v_e_377_);
lean_dec(v_outer_368_);
goto v___jp_374_;
}
}
v___jp_374_:
{
lean_object* v___x_375_; uint8_t v_tag_376_; 
v___x_375_ = lean_box(0);
v_tag_376_ = 0;
struct lean_results_1 _res = {v___x_375_, v_tag_376_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___boxed(lean_object* v_e_491_, lean_object* v_outer_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
{
struct lean_results_1 _res = l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(v_e_491_, v_outer_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v_res_498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_498_, 0, _res.v0);
}
lean_dec(v_a_496_);
lean_dec_ref(v_a_495_);
lean_dec(v_a_494_);
lean_dec_ref(v_a_493_);
return v_res_498_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* runtime_initialize_Lean_Structure(uint8_t builtin);
lean_object* runtime_initialize_Lean_ProjFns(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_OneFieldStructure(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_OneFieldStructure(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* initialize_Lean_Structure(uint8_t builtin);
lean_object* initialize_Lean_ProjFns(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_OneFieldStructure(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_OneFieldStructure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_OneFieldStructure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_OneFieldStructure(builtin);
}
#ifdef __cplusplus
}
#endif
