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
lean_object* l_Lean_Meta_mkProjFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_inv(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__0_value;
static const lean_string_object l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__1 = (const lean_object*)&l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__1_value;
static const lean_string_object l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__2 = (const lean_object*)&l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(lean_object* v_b_25_, lean_object* v_e_26_, lean_object* v_a_27_){
_start:
{
uint8_t v_isCtor_29_; 
v_isCtor_29_ = lean_ctor_get_uint8(v_b_25_, sizeof(void*)*3);
if (v_isCtor_29_ == 0)
{
lean_object* v_ctorVal_30_; lean_object* v_us_31_; lean_object* v_params_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
v_ctorVal_30_ = lean_ctor_get(v_b_25_, 0);
lean_inc_ref(v_ctorVal_30_);
v_us_31_ = lean_ctor_get(v_b_25_, 1);
lean_inc(v_us_31_);
v_params_32_ = lean_ctor_get(v_b_25_, 2);
lean_inc_ref(v_params_32_);
lean_dec_ref(v_b_25_);
v___x_33_ = lean_unsigned_to_nat(0u);
v___x_34_ = l_Lean_Meta_mkProjFn___redArg(v_ctorVal_30_, v_us_31_, v_params_32_, v___x_33_, v_e_26_, v_a_27_);
lean_dec_ref(v_params_32_);
return v___x_34_;
}
else
{
lean_object* v_ctorVal_35_; lean_object* v_toConstantVal_36_; lean_object* v_us_37_; lean_object* v_params_38_; lean_object* v_name_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v_ctorVal_35_ = lean_ctor_get(v_b_25_, 0);
v_toConstantVal_36_ = lean_ctor_get(v_ctorVal_35_, 0);
lean_inc_ref(v_toConstantVal_36_);
v_us_37_ = lean_ctor_get(v_b_25_, 1);
lean_inc(v_us_37_);
v_params_38_ = lean_ctor_get(v_b_25_, 2);
lean_inc_ref(v_params_38_);
lean_dec_ref(v_b_25_);
v_name_39_ = lean_ctor_get(v_toConstantVal_36_, 0);
lean_inc(v_name_39_);
lean_dec_ref(v_toConstantVal_36_);
v___x_40_ = l_Lean_mkConst(v_name_39_, v_us_37_);
v___x_41_ = l_Lean_mkAppN(v___x_40_, v_params_38_);
lean_dec_ref(v_params_38_);
v___x_42_ = l_Lean_Expr_app___override(v___x_41_, v_e_26_);
v___x_43_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_43_, 0, v___x_42_);
return v___x_43_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg___boxed(lean_object* v_b_44_, lean_object* v_e_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
v_res_48_ = l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(v_b_44_, v_e_45_, v_a_46_);
lean_dec(v_a_46_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp(lean_object* v_b_49_, lean_object* v_e_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(v_b_49_, v_e_50_, v_a_52_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___boxed(lean_object* v_b_55_, lean_object* v_e_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v_res_60_; 
v_res_60_ = l_Lean_Meta_OneFieldStructure_Bijection_mkApp(v_b_55_, v_e_56_, v_a_57_, v_a_58_);
lean_dec(v_a_58_);
lean_dec_ref(v_a_57_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f(lean_object* v_b_61_, lean_object* v_e_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_){
_start:
{
lean_object* v_e_74_; uint8_t v___x_75_; 
v_e_74_ = l_Lean_Expr_consumeMData(v_e_62_);
v___x_75_ = l_Lean_Expr_isApp(v_e_74_);
if (v___x_75_ == 0)
{
if (lean_obj_tag(v_e_74_) == 11)
{
lean_object* v_typeName_76_; lean_object* v_idx_77_; lean_object* v_struct_78_; lean_object* v___x_79_; uint8_t v___x_80_; 
v_typeName_76_ = lean_ctor_get(v_e_74_, 0);
lean_inc(v_typeName_76_);
v_idx_77_ = lean_ctor_get(v_e_74_, 1);
lean_inc(v_idx_77_);
v_struct_78_ = lean_ctor_get(v_e_74_, 2);
lean_inc_ref(v_struct_78_);
lean_dec_ref_known(v_e_74_, 3);
v___x_79_ = lean_unsigned_to_nat(0u);
v___x_80_ = lean_nat_dec_eq(v_idx_77_, v___x_79_);
lean_dec(v_idx_77_);
if (v___x_80_ == 0)
{
lean_dec_ref(v_struct_78_);
lean_dec(v_typeName_76_);
lean_dec_ref(v_b_61_);
goto v___jp_68_;
}
else
{
uint8_t v_isCtor_81_; 
v_isCtor_81_ = lean_ctor_get_uint8(v_b_61_, sizeof(void*)*3);
if (v_isCtor_81_ == 0)
{
lean_object* v_ctorVal_82_; lean_object* v_us_83_; lean_object* v_params_84_; lean_object* v_induct_85_; uint8_t v___x_86_; 
v_ctorVal_82_ = lean_ctor_get(v_b_61_, 0);
lean_inc_ref(v_ctorVal_82_);
v_us_83_ = lean_ctor_get(v_b_61_, 1);
lean_inc(v_us_83_);
v_params_84_ = lean_ctor_get(v_b_61_, 2);
lean_inc_ref(v_params_84_);
lean_dec_ref(v_b_61_);
v_induct_85_ = lean_ctor_get(v_ctorVal_82_, 1);
lean_inc(v_induct_85_);
lean_dec_ref(v_ctorVal_82_);
v___x_86_ = lean_name_eq(v_typeName_76_, v_induct_85_);
lean_dec(v_typeName_76_);
if (v___x_86_ == 0)
{
lean_dec(v_induct_85_);
lean_dec_ref(v_params_84_);
lean_dec(v_us_83_);
lean_dec_ref(v_struct_78_);
goto v___jp_71_;
}
else
{
lean_object* v___x_87_; 
lean_inc_ref(v_struct_78_);
v___x_87_ = lean_infer_type(v_struct_78_, v_a_63_, v_a_64_, v_a_65_, v_a_66_);
if (lean_obj_tag(v___x_87_) == 0)
{
lean_object* v_a_88_; lean_object* v___x_89_; 
v_a_88_ = lean_ctor_get(v___x_87_, 0);
lean_inc(v_a_88_);
lean_dec_ref_known(v___x_87_, 1);
v___x_89_ = l_Lean_Meta_whnfD(v_a_88_, v_a_63_, v_a_64_, v_a_65_, v_a_66_);
if (lean_obj_tag(v___x_89_) == 0)
{
lean_object* v_a_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_101_; 
v_a_90_ = lean_ctor_get(v___x_89_, 0);
v_isSharedCheck_101_ = !lean_is_exclusive(v___x_89_);
if (v_isSharedCheck_101_ == 0)
{
v___x_92_ = v___x_89_;
v_isShared_93_ = v_isSharedCheck_101_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_a_90_);
lean_dec(v___x_89_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_101_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
lean_object* v___x_94_; lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_94_ = l_Lean_mkConst(v_induct_85_, v_us_83_);
v___x_95_ = l_Lean_mkAppN(v___x_94_, v_params_84_);
lean_dec_ref(v_params_84_);
v___x_96_ = lean_expr_eqv(v_a_90_, v___x_95_);
lean_dec_ref(v___x_95_);
lean_dec(v_a_90_);
if (v___x_96_ == 0)
{
lean_del_object(v___x_92_);
lean_dec_ref(v_struct_78_);
goto v___jp_71_;
}
else
{
lean_object* v___x_97_; lean_object* v___x_99_; 
v___x_97_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_97_, 0, v_struct_78_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 0, v___x_97_);
v___x_99_ = v___x_92_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v___x_97_);
v___x_99_ = v_reuseFailAlloc_100_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
return v___x_99_;
}
}
}
}
else
{
lean_object* v_a_102_; lean_object* v___x_104_; uint8_t v_isShared_105_; uint8_t v_isSharedCheck_109_; 
lean_dec(v_induct_85_);
lean_dec_ref(v_params_84_);
lean_dec(v_us_83_);
lean_dec_ref(v_struct_78_);
v_a_102_ = lean_ctor_get(v___x_89_, 0);
v_isSharedCheck_109_ = !lean_is_exclusive(v___x_89_);
if (v_isSharedCheck_109_ == 0)
{
v___x_104_ = v___x_89_;
v_isShared_105_ = v_isSharedCheck_109_;
goto v_resetjp_103_;
}
else
{
lean_inc(v_a_102_);
lean_dec(v___x_89_);
v___x_104_ = lean_box(0);
v_isShared_105_ = v_isSharedCheck_109_;
goto v_resetjp_103_;
}
v_resetjp_103_:
{
lean_object* v___x_107_; 
if (v_isShared_105_ == 0)
{
v___x_107_ = v___x_104_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_108_; 
v_reuseFailAlloc_108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_108_, 0, v_a_102_);
v___x_107_ = v_reuseFailAlloc_108_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
return v___x_107_;
}
}
}
}
else
{
lean_object* v_a_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_117_; 
lean_dec(v_induct_85_);
lean_dec_ref(v_params_84_);
lean_dec(v_us_83_);
lean_dec_ref(v_struct_78_);
v_a_110_ = lean_ctor_get(v___x_87_, 0);
v_isSharedCheck_117_ = !lean_is_exclusive(v___x_87_);
if (v_isSharedCheck_117_ == 0)
{
v___x_112_ = v___x_87_;
v_isShared_113_ = v_isSharedCheck_117_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_a_110_);
lean_dec(v___x_87_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_117_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v___x_115_; 
if (v_isShared_113_ == 0)
{
v___x_115_ = v___x_112_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v_a_110_);
v___x_115_ = v_reuseFailAlloc_116_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
return v___x_115_;
}
}
}
}
}
else
{
lean_dec_ref(v_struct_78_);
lean_dec(v_typeName_76_);
lean_dec_ref(v_b_61_);
goto v___jp_71_;
}
}
}
else
{
lean_dec_ref(v_e_74_);
lean_dec_ref(v_b_61_);
goto v___jp_68_;
}
}
else
{
lean_object* v_x_118_; lean_object* v___x_119_; 
v_x_118_ = l_Lean_Expr_appArg_x21(v_e_74_);
lean_inc_ref(v_x_118_);
v___x_119_ = l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(v_b_61_, v_x_118_, v_a_66_);
if (lean_obj_tag(v___x_119_) == 0)
{
lean_object* v_a_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_133_; 
v_a_120_ = lean_ctor_get(v___x_119_, 0);
v_isSharedCheck_133_ = !lean_is_exclusive(v___x_119_);
if (v_isSharedCheck_133_ == 0)
{
v___x_122_ = v___x_119_;
v_isShared_123_ = v_isSharedCheck_133_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_a_120_);
lean_dec(v___x_119_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_133_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
uint8_t v___x_124_; 
v___x_124_ = lean_expr_eqv(v_a_120_, v_e_74_);
lean_dec_ref(v_e_74_);
lean_dec(v_a_120_);
if (v___x_124_ == 0)
{
lean_object* v___x_125_; lean_object* v___x_127_; 
lean_dec_ref(v_x_118_);
v___x_125_ = lean_box(0);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 0, v___x_125_);
v___x_127_ = v___x_122_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v___x_125_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
return v___x_127_;
}
}
else
{
lean_object* v___x_129_; lean_object* v___x_131_; 
v___x_129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_129_, 0, v_x_118_);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 0, v___x_129_);
v___x_131_ = v___x_122_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v___x_129_);
v___x_131_ = v_reuseFailAlloc_132_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
return v___x_131_;
}
}
}
}
else
{
lean_object* v_a_134_; lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_141_; 
lean_dec_ref(v_x_118_);
lean_dec_ref(v_e_74_);
v_a_134_ = lean_ctor_get(v___x_119_, 0);
v_isSharedCheck_141_ = !lean_is_exclusive(v___x_119_);
if (v_isSharedCheck_141_ == 0)
{
v___x_136_ = v___x_119_;
v_isShared_137_ = v_isSharedCheck_141_;
goto v_resetjp_135_;
}
else
{
lean_inc(v_a_134_);
lean_dec(v___x_119_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_141_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v___x_139_; 
if (v_isShared_137_ == 0)
{
v___x_139_ = v___x_136_;
goto v_reusejp_138_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v_a_134_);
v___x_139_ = v_reuseFailAlloc_140_;
goto v_reusejp_138_;
}
v_reusejp_138_:
{
return v___x_139_;
}
}
}
}
v___jp_68_:
{
lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_69_ = lean_box(0);
v___x_70_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_70_, 0, v___x_69_);
return v___x_70_;
}
v___jp_71_:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_box(0);
v___x_73_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_73_, 0, v___x_72_);
return v___x_73_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f___boxed(lean_object* v_b_142_, lean_object* v_e_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f(v_b_142_, v_e_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_);
lean_dec(v_a_147_);
lean_dec_ref(v_a_146_);
lean_dec(v_a_145_);
lean_dec_ref(v_a_144_);
lean_dec_ref(v_e_143_);
return v_res_149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify(lean_object* v_b_150_, lean_object* v_e_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; 
lean_inc_ref(v_b_150_);
v___x_157_ = l_Lean_Meta_OneFieldStructure_Bijection_inv(v_b_150_);
v___x_158_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_Bijection_unapply_x3f(v___x_157_, v_e_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_);
if (lean_obj_tag(v___x_158_) == 0)
{
lean_object* v_a_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_168_; 
v_a_159_ = lean_ctor_get(v___x_158_, 0);
v_isSharedCheck_168_ = !lean_is_exclusive(v___x_158_);
if (v_isSharedCheck_168_ == 0)
{
v___x_161_ = v___x_158_;
v_isShared_162_ = v_isSharedCheck_168_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_a_159_);
lean_dec(v___x_158_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_168_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
if (lean_obj_tag(v_a_159_) == 1)
{
lean_object* v_val_163_; lean_object* v___x_165_; 
lean_dec_ref(v_e_151_);
lean_dec_ref(v_b_150_);
v_val_163_ = lean_ctor_get(v_a_159_, 0);
lean_inc(v_val_163_);
lean_dec_ref_known(v_a_159_, 1);
if (v_isShared_162_ == 0)
{
lean_ctor_set(v___x_161_, 0, v_val_163_);
v___x_165_ = v___x_161_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_val_163_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
return v___x_165_;
}
}
else
{
lean_object* v___x_167_; 
lean_del_object(v___x_161_);
lean_dec(v_a_159_);
v___x_167_ = l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(v_b_150_, v_e_151_, v_a_155_);
return v___x_167_;
}
}
}
else
{
lean_object* v_a_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_176_; 
lean_dec_ref(v_e_151_);
lean_dec_ref(v_b_150_);
v_a_169_ = lean_ctor_get(v___x_158_, 0);
v_isSharedCheck_176_ = !lean_is_exclusive(v___x_158_);
if (v_isSharedCheck_176_ == 0)
{
v___x_171_ = v___x_158_;
v_isShared_172_ = v_isSharedCheck_176_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_a_169_);
lean_dec(v___x_158_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_176_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v___x_174_; 
if (v_isShared_172_ == 0)
{
v___x_174_ = v___x_171_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v_a_169_);
v___x_174_ = v_reuseFailAlloc_175_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
return v___x_174_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify___boxed(lean_object* v_b_177_, lean_object* v_e_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify(v_b_177_, v_e_178_, v_a_179_, v_a_180_, v_a_181_, v_a_182_);
lean_dec(v_a_182_);
lean_dec_ref(v_a_181_);
lean_dec(v_a_180_);
lean_dec_ref(v_a_179_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(lean_object* v_structName_185_, lean_object* v_a_186_){
_start:
{
lean_object* v___x_188_; lean_object* v_env_189_; uint8_t v___x_190_; 
v___x_188_ = lean_st_ref_get(v_a_186_);
v_env_189_ = lean_ctor_get(v___x_188_, 0);
lean_inc_ref_n(v_env_189_, 2);
lean_dec(v___x_188_);
v___x_190_ = l_Lean_isClass(v_env_189_, v_structName_185_);
if (v___x_190_ == 0)
{
lean_object* v___x_191_; 
v___x_191_ = l_Lean_getNonRecStructureCtor_x3f(v_env_189_, v_structName_185_);
if (lean_obj_tag(v___x_191_) == 1)
{
lean_object* v_val_192_; lean_object* v_numFields_193_; lean_object* v___x_194_; uint8_t v___x_195_; 
v_val_192_ = lean_ctor_get(v___x_191_, 0);
v_numFields_193_ = lean_ctor_get(v_val_192_, 4);
v___x_194_ = lean_unsigned_to_nat(1u);
v___x_195_ = lean_nat_dec_eq(v_numFields_193_, v___x_194_);
if (v___x_195_ == 0)
{
lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_203_; 
v_isSharedCheck_203_ = !lean_is_exclusive(v___x_191_);
if (v_isSharedCheck_203_ == 0)
{
lean_object* v_unused_204_; 
v_unused_204_ = lean_ctor_get(v___x_191_, 0);
lean_dec(v_unused_204_);
v___x_197_ = v___x_191_;
v_isShared_198_ = v_isSharedCheck_203_;
goto v_resetjp_196_;
}
else
{
lean_dec(v___x_191_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_203_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___x_199_; lean_object* v___x_201_; 
v___x_199_ = lean_box(0);
if (v_isShared_198_ == 0)
{
lean_ctor_set_tag(v___x_197_, 0);
lean_ctor_set(v___x_197_, 0, v___x_199_);
v___x_201_ = v___x_197_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_199_);
v___x_201_ = v_reuseFailAlloc_202_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
return v___x_201_;
}
}
}
else
{
lean_object* v___x_205_; 
v___x_205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_205_, 0, v___x_191_);
return v___x_205_;
}
}
else
{
lean_object* v___x_206_; lean_object* v___x_207_; 
lean_dec(v___x_191_);
v___x_206_ = lean_box(0);
v___x_207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_207_, 0, v___x_206_);
return v___x_207_;
}
}
else
{
lean_object* v___x_208_; lean_object* v___x_209_; 
lean_dec_ref(v_env_189_);
lean_dec(v_structName_185_);
v___x_208_ = lean_box(0);
v___x_209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_209_, 0, v___x_208_);
return v___x_209_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg___boxed(lean_object* v_structName_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
v_res_213_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_structName_210_, v_a_211_);
lean_dec(v_a_211_);
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f(lean_object* v_structName_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v___x_218_; 
v___x_218_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_structName_214_, v_a_216_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___boxed(lean_object* v_structName_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_res_223_; 
v_res_223_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f(v_structName_219_, v_a_220_, v_a_221_);
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(uint8_t v_isCtor_224_, lean_object* v_ctorVal_225_, lean_object* v_us_226_, lean_object* v_params_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_){
_start:
{
lean_object* v_toConstantVal_237_; lean_object* v_induct_238_; lean_object* v_numParams_239_; lean_object* v___x_240_; uint8_t v___x_241_; 
v_toConstantVal_237_ = lean_ctor_get(v_ctorVal_225_, 0);
v_induct_238_ = lean_ctor_get(v_ctorVal_225_, 1);
v_numParams_239_ = lean_ctor_get(v_ctorVal_225_, 3);
v___x_240_ = lean_array_get_size(v_params_227_);
v___x_241_ = lean_nat_dec_eq(v_numParams_239_, v___x_240_);
if (v___x_241_ == 0)
{
lean_object* v___x_242_; lean_object* v___x_243_; 
lean_dec_ref(v_params_227_);
lean_dec(v_us_226_);
lean_dec_ref(v_ctorVal_225_);
v___x_242_ = lean_box(0);
v___x_243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_243_, 0, v___x_242_);
return v___x_243_;
}
else
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
lean_inc(v_us_226_);
lean_inc(v_induct_238_);
v___x_244_ = l_Lean_Expr_const___override(v_induct_238_, v_us_226_);
v___x_245_ = l_Lean_mkAppN(v___x_244_, v_params_227_);
v___x_246_ = l_Lean_Meta_isProp(v___x_245_, v_a_228_, v_a_229_, v_a_230_, v_a_231_);
if (lean_obj_tag(v___x_246_) == 0)
{
lean_object* v_a_247_; uint8_t v___x_248_; 
v_a_247_ = lean_ctor_get(v___x_246_, 0);
lean_inc(v_a_247_);
lean_dec_ref_known(v___x_246_, 1);
v___x_248_ = lean_unbox(v_a_247_);
lean_dec(v_a_247_);
if (v___x_248_ == 0)
{
goto v___jp_233_;
}
else
{
lean_object* v_name_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
v_name_249_ = lean_ctor_get(v_toConstantVal_237_, 0);
lean_inc(v_us_226_);
lean_inc(v_name_249_);
v___x_250_ = l_Lean_mkConst(v_name_249_, v_us_226_);
v___x_251_ = lean_infer_type(v___x_250_, v_a_228_, v_a_229_, v_a_230_, v_a_231_);
if (lean_obj_tag(v___x_251_) == 0)
{
lean_object* v_a_252_; lean_object* v___x_253_; 
v_a_252_ = lean_ctor_get(v___x_251_, 0);
lean_inc(v_a_252_);
lean_dec_ref_known(v___x_251_, 1);
v___x_253_ = l_Lean_Meta_instantiateForall(v_a_252_, v_params_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_);
if (lean_obj_tag(v___x_253_) == 0)
{
lean_object* v_a_254_; lean_object* v___x_255_; 
v_a_254_ = lean_ctor_get(v___x_253_, 0);
lean_inc(v_a_254_);
lean_dec_ref_known(v___x_253_, 1);
v___x_255_ = l_Lean_Meta_whnfD(v_a_254_, v_a_228_, v_a_229_, v_a_230_, v_a_231_);
if (lean_obj_tag(v___x_255_) == 0)
{
lean_object* v_a_256_; lean_object* v___x_258_; uint8_t v_isShared_259_; uint8_t v_isSharedCheck_284_; 
v_a_256_ = lean_ctor_get(v___x_255_, 0);
v_isSharedCheck_284_ = !lean_is_exclusive(v___x_255_);
if (v_isSharedCheck_284_ == 0)
{
v___x_258_ = v___x_255_;
v_isShared_259_ = v_isSharedCheck_284_;
goto v_resetjp_257_;
}
else
{
lean_inc(v_a_256_);
lean_dec(v___x_255_);
v___x_258_ = lean_box(0);
v_isShared_259_ = v_isSharedCheck_284_;
goto v_resetjp_257_;
}
v_resetjp_257_:
{
if (lean_obj_tag(v_a_256_) == 7)
{
lean_object* v_binderType_260_; lean_object* v___x_261_; 
lean_del_object(v___x_258_);
v_binderType_260_ = lean_ctor_get(v_a_256_, 1);
lean_inc_ref(v_binderType_260_);
lean_dec_ref_known(v_a_256_, 3);
v___x_261_ = l_Lean_Meta_isProp(v_binderType_260_, v_a_228_, v_a_229_, v_a_230_, v_a_231_);
if (lean_obj_tag(v___x_261_) == 0)
{
lean_object* v_a_262_; lean_object* v___x_264_; uint8_t v_isShared_265_; uint8_t v_isSharedCheck_271_; 
v_a_262_ = lean_ctor_get(v___x_261_, 0);
v_isSharedCheck_271_ = !lean_is_exclusive(v___x_261_);
if (v_isSharedCheck_271_ == 0)
{
v___x_264_ = v___x_261_;
v_isShared_265_ = v_isSharedCheck_271_;
goto v_resetjp_263_;
}
else
{
lean_inc(v_a_262_);
lean_dec(v___x_261_);
v___x_264_ = lean_box(0);
v_isShared_265_ = v_isSharedCheck_271_;
goto v_resetjp_263_;
}
v_resetjp_263_:
{
uint8_t v___x_266_; 
v___x_266_ = lean_unbox(v_a_262_);
lean_dec(v_a_262_);
if (v___x_266_ == 0)
{
lean_object* v___x_267_; lean_object* v___x_269_; 
lean_dec_ref(v_params_227_);
lean_dec(v_us_226_);
lean_dec_ref(v_ctorVal_225_);
v___x_267_ = lean_box(0);
if (v_isShared_265_ == 0)
{
lean_ctor_set(v___x_264_, 0, v___x_267_);
v___x_269_ = v___x_264_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v___x_267_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
else
{
lean_del_object(v___x_264_);
goto v___jp_233_;
}
}
}
else
{
lean_object* v_a_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_279_; 
lean_dec_ref(v_params_227_);
lean_dec(v_us_226_);
lean_dec_ref(v_ctorVal_225_);
v_a_272_ = lean_ctor_get(v___x_261_, 0);
v_isSharedCheck_279_ = !lean_is_exclusive(v___x_261_);
if (v_isSharedCheck_279_ == 0)
{
v___x_274_ = v___x_261_;
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_a_272_);
lean_dec(v___x_261_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_277_; 
if (v_isShared_275_ == 0)
{
v___x_277_ = v___x_274_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v_a_272_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
}
}
else
{
lean_object* v___x_280_; lean_object* v___x_282_; 
lean_dec(v_a_256_);
lean_dec_ref(v_params_227_);
lean_dec(v_us_226_);
lean_dec_ref(v_ctorVal_225_);
v___x_280_ = lean_box(0);
if (v_isShared_259_ == 0)
{
lean_ctor_set(v___x_258_, 0, v___x_280_);
v___x_282_ = v___x_258_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_280_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
}
}
else
{
lean_object* v_a_285_; lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_292_; 
lean_dec_ref(v_params_227_);
lean_dec(v_us_226_);
lean_dec_ref(v_ctorVal_225_);
v_a_285_ = lean_ctor_get(v___x_255_, 0);
v_isSharedCheck_292_ = !lean_is_exclusive(v___x_255_);
if (v_isSharedCheck_292_ == 0)
{
v___x_287_ = v___x_255_;
v_isShared_288_ = v_isSharedCheck_292_;
goto v_resetjp_286_;
}
else
{
lean_inc(v_a_285_);
lean_dec(v___x_255_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_292_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
lean_object* v___x_290_; 
if (v_isShared_288_ == 0)
{
v___x_290_ = v___x_287_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v_a_285_);
v___x_290_ = v_reuseFailAlloc_291_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
return v___x_290_;
}
}
}
}
else
{
lean_object* v_a_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_300_; 
lean_dec_ref(v_params_227_);
lean_dec(v_us_226_);
lean_dec_ref(v_ctorVal_225_);
v_a_293_ = lean_ctor_get(v___x_253_, 0);
v_isSharedCheck_300_ = !lean_is_exclusive(v___x_253_);
if (v_isSharedCheck_300_ == 0)
{
v___x_295_ = v___x_253_;
v_isShared_296_ = v_isSharedCheck_300_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_a_293_);
lean_dec(v___x_253_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_300_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
lean_object* v___x_298_; 
if (v_isShared_296_ == 0)
{
v___x_298_ = v___x_295_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_a_293_);
v___x_298_ = v_reuseFailAlloc_299_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
return v___x_298_;
}
}
}
}
else
{
lean_object* v_a_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_308_; 
lean_dec_ref(v_params_227_);
lean_dec(v_us_226_);
lean_dec_ref(v_ctorVal_225_);
v_a_301_ = lean_ctor_get(v___x_251_, 0);
v_isSharedCheck_308_ = !lean_is_exclusive(v___x_251_);
if (v_isSharedCheck_308_ == 0)
{
v___x_303_ = v___x_251_;
v_isShared_304_ = v_isSharedCheck_308_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_a_301_);
lean_dec(v___x_251_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_308_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
lean_object* v___x_306_; 
if (v_isShared_304_ == 0)
{
v___x_306_ = v___x_303_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v_a_301_);
v___x_306_ = v_reuseFailAlloc_307_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
return v___x_306_;
}
}
}
}
}
else
{
lean_object* v_a_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_316_; 
lean_dec_ref(v_params_227_);
lean_dec(v_us_226_);
lean_dec_ref(v_ctorVal_225_);
v_a_309_ = lean_ctor_get(v___x_246_, 0);
v_isSharedCheck_316_ = !lean_is_exclusive(v___x_246_);
if (v_isSharedCheck_316_ == 0)
{
v___x_311_ = v___x_246_;
v_isShared_312_ = v_isSharedCheck_316_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_a_309_);
lean_dec(v___x_246_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_316_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v___x_314_; 
if (v_isShared_312_ == 0)
{
v___x_314_ = v___x_311_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_a_309_);
v___x_314_ = v_reuseFailAlloc_315_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
return v___x_314_;
}
}
}
}
v___jp_233_:
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_234_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_234_, 0, v_ctorVal_225_);
lean_ctor_set(v___x_234_, 1, v_us_226_);
lean_ctor_set(v___x_234_, 2, v_params_227_);
lean_ctor_set_uint8(v___x_234_, sizeof(void*)*3, v_isCtor_224_);
v___x_235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
v___x_236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_236_, 0, v___x_235_);
return v___x_236_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f___boxed(lean_object* v_isCtor_317_, lean_object* v_ctorVal_318_, lean_object* v_us_319_, lean_object* v_params_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_){
_start:
{
uint8_t v_isCtor_boxed_326_; lean_object* v_res_327_; 
v_isCtor_boxed_326_ = lean_unbox(v_isCtor_317_);
v_res_327_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v_isCtor_boxed_326_, v_ctorVal_318_, v_us_319_, v_params_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
lean_dec(v_a_324_);
lean_dec_ref(v_a_323_);
lean_dec(v_a_322_);
lean_dec_ref(v_a_321_);
return v_res_327_;
}
}
static lean_object* _init_l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_328_; 
v___x_328_ = l_instMonadEIO___redArg();
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(lean_object* v_msg_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_){
_start:
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v_toApplicative_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_402_; 
v___x_339_ = lean_obj_once(&l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0, &l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0);
v___x_340_ = l_StateRefT_x27_instMonad___redArg(v___x_339_);
v_toApplicative_341_ = lean_ctor_get(v___x_340_, 0);
v_isSharedCheck_402_ = !lean_is_exclusive(v___x_340_);
if (v_isSharedCheck_402_ == 0)
{
lean_object* v_unused_403_; 
v_unused_403_ = lean_ctor_get(v___x_340_, 1);
lean_dec(v_unused_403_);
v___x_343_ = v___x_340_;
v_isShared_344_ = v_isSharedCheck_402_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_toApplicative_341_);
lean_dec(v___x_340_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_402_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v_toFunctor_345_; lean_object* v_toSeq_346_; lean_object* v_toSeqLeft_347_; lean_object* v_toSeqRight_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_400_; 
v_toFunctor_345_ = lean_ctor_get(v_toApplicative_341_, 0);
v_toSeq_346_ = lean_ctor_get(v_toApplicative_341_, 2);
v_toSeqLeft_347_ = lean_ctor_get(v_toApplicative_341_, 3);
v_toSeqRight_348_ = lean_ctor_get(v_toApplicative_341_, 4);
v_isSharedCheck_400_ = !lean_is_exclusive(v_toApplicative_341_);
if (v_isSharedCheck_400_ == 0)
{
lean_object* v_unused_401_; 
v_unused_401_ = lean_ctor_get(v_toApplicative_341_, 1);
lean_dec(v_unused_401_);
v___x_350_ = v_toApplicative_341_;
v_isShared_351_ = v_isSharedCheck_400_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_toSeqRight_348_);
lean_inc(v_toSeqLeft_347_);
lean_inc(v_toSeq_346_);
lean_inc(v_toFunctor_345_);
lean_dec(v_toApplicative_341_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_400_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___f_352_; lean_object* v___f_353_; lean_object* v___f_354_; lean_object* v___f_355_; lean_object* v___x_356_; lean_object* v___f_357_; lean_object* v___f_358_; lean_object* v___f_359_; lean_object* v___x_361_; 
v___f_352_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__1));
v___f_353_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_345_);
v___f_354_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_354_, 0, v_toFunctor_345_);
v___f_355_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_355_, 0, v_toFunctor_345_);
v___x_356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_356_, 0, v___f_354_);
lean_ctor_set(v___x_356_, 1, v___f_355_);
v___f_357_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_357_, 0, v_toSeqRight_348_);
v___f_358_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_358_, 0, v_toSeqLeft_347_);
v___f_359_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_359_, 0, v_toSeq_346_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 4, v___f_357_);
lean_ctor_set(v___x_350_, 3, v___f_358_);
lean_ctor_set(v___x_350_, 2, v___f_359_);
lean_ctor_set(v___x_350_, 1, v___f_352_);
lean_ctor_set(v___x_350_, 0, v___x_356_);
v___x_361_ = v___x_350_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v___x_356_);
lean_ctor_set(v_reuseFailAlloc_399_, 1, v___f_352_);
lean_ctor_set(v_reuseFailAlloc_399_, 2, v___f_359_);
lean_ctor_set(v_reuseFailAlloc_399_, 3, v___f_358_);
lean_ctor_set(v_reuseFailAlloc_399_, 4, v___f_357_);
v___x_361_ = v_reuseFailAlloc_399_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
lean_object* v___x_363_; 
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 1, v___f_353_);
lean_ctor_set(v___x_343_, 0, v___x_361_);
v___x_363_ = v___x_343_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v___x_361_);
lean_ctor_set(v_reuseFailAlloc_398_, 1, v___f_353_);
v___x_363_ = v_reuseFailAlloc_398_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
lean_object* v___x_364_; lean_object* v_toApplicative_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_396_; 
v___x_364_ = l_StateRefT_x27_instMonad___redArg(v___x_363_);
v_toApplicative_365_ = lean_ctor_get(v___x_364_, 0);
v_isSharedCheck_396_ = !lean_is_exclusive(v___x_364_);
if (v_isSharedCheck_396_ == 0)
{
lean_object* v_unused_397_; 
v_unused_397_ = lean_ctor_get(v___x_364_, 1);
lean_dec(v_unused_397_);
v___x_367_ = v___x_364_;
v_isShared_368_ = v_isSharedCheck_396_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_toApplicative_365_);
lean_dec(v___x_364_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_396_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
lean_object* v_toFunctor_369_; lean_object* v_toSeq_370_; lean_object* v_toSeqLeft_371_; lean_object* v_toSeqRight_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_394_; 
v_toFunctor_369_ = lean_ctor_get(v_toApplicative_365_, 0);
v_toSeq_370_ = lean_ctor_get(v_toApplicative_365_, 2);
v_toSeqLeft_371_ = lean_ctor_get(v_toApplicative_365_, 3);
v_toSeqRight_372_ = lean_ctor_get(v_toApplicative_365_, 4);
v_isSharedCheck_394_ = !lean_is_exclusive(v_toApplicative_365_);
if (v_isSharedCheck_394_ == 0)
{
lean_object* v_unused_395_; 
v_unused_395_ = lean_ctor_get(v_toApplicative_365_, 1);
lean_dec(v_unused_395_);
v___x_374_ = v_toApplicative_365_;
v_isShared_375_ = v_isSharedCheck_394_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_toSeqRight_372_);
lean_inc(v_toSeqLeft_371_);
lean_inc(v_toSeq_370_);
lean_inc(v_toFunctor_369_);
lean_dec(v_toApplicative_365_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_394_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
lean_object* v___f_376_; lean_object* v___f_377_; lean_object* v___f_378_; lean_object* v___f_379_; lean_object* v___x_380_; lean_object* v___f_381_; lean_object* v___f_382_; lean_object* v___f_383_; lean_object* v___x_385_; 
v___f_376_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__3));
v___f_377_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__4));
lean_inc_ref(v_toFunctor_369_);
v___f_378_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_378_, 0, v_toFunctor_369_);
v___f_379_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_379_, 0, v_toFunctor_369_);
v___x_380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_380_, 0, v___f_378_);
lean_ctor_set(v___x_380_, 1, v___f_379_);
v___f_381_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_381_, 0, v_toSeqRight_372_);
v___f_382_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_382_, 0, v_toSeqLeft_371_);
v___f_383_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_383_, 0, v_toSeq_370_);
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 4, v___f_381_);
lean_ctor_set(v___x_374_, 3, v___f_382_);
lean_ctor_set(v___x_374_, 2, v___f_383_);
lean_ctor_set(v___x_374_, 1, v___f_376_);
lean_ctor_set(v___x_374_, 0, v___x_380_);
v___x_385_ = v___x_374_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v___x_380_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v___f_376_);
lean_ctor_set(v_reuseFailAlloc_393_, 2, v___f_383_);
lean_ctor_set(v_reuseFailAlloc_393_, 3, v___f_382_);
lean_ctor_set(v_reuseFailAlloc_393_, 4, v___f_381_);
v___x_385_ = v_reuseFailAlloc_393_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
lean_object* v___x_387_; 
if (v_isShared_368_ == 0)
{
lean_ctor_set(v___x_367_, 1, v___f_377_);
lean_ctor_set(v___x_367_, 0, v___x_385_);
v___x_387_ = v___x_367_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_392_, 1, v___f_377_);
v___x_387_ = v_reuseFailAlloc_392_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_3792__overap_390_; lean_object* v___x_391_; 
v___x_388_ = lean_box(0);
v___x_389_ = l_instInhabitedOfMonad___redArg(v___x_387_, v___x_388_);
v___x_3792__overap_390_ = lean_panic_fn_borrowed(v___x_389_, v_msg_333_);
lean_dec(v___x_389_);
lean_inc(v___y_337_);
lean_inc_ref(v___y_336_);
lean_inc(v___y_335_);
lean_inc_ref(v___y_334_);
v___x_391_ = lean_apply_5(v___x_3792__overap_390_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, lean_box(0));
return v___x_391_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___boxed(lean_object* v_msg_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(v_msg_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_);
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
return v_res_410_;
}
}
static lean_object* _init_l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_414_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__2));
v___x_415_ = lean_unsigned_to_nat(11u);
v___x_416_ = lean_unsigned_to_nat(122u);
v___x_417_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__1));
v___x_418_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__0));
v___x_419_ = l_mkPanicMessageWithDecl(v___x_418_, v___x_417_, v___x_416_, v___x_415_, v___x_414_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(lean_object* v_constName_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
lean_object* v___x_426_; lean_object* v_env_430_; uint8_t v___x_431_; lean_object* v___x_432_; 
v___x_426_ = lean_st_ref_get(v___y_424_);
v_env_430_ = lean_ctor_get(v___x_426_, 0);
lean_inc_ref(v_env_430_);
lean_dec(v___x_426_);
v___x_431_ = 0;
v___x_432_ = l_Lean_Environment_findAsync_x3f(v_env_430_, v_constName_420_, v___x_431_);
if (lean_obj_tag(v___x_432_) == 1)
{
lean_object* v_val_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_452_; 
v_val_433_ = lean_ctor_get(v___x_432_, 0);
v_isSharedCheck_452_ = !lean_is_exclusive(v___x_432_);
if (v_isSharedCheck_452_ == 0)
{
v___x_435_ = v___x_432_;
v_isShared_436_ = v_isSharedCheck_452_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_val_433_);
lean_dec(v___x_432_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_452_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
uint8_t v_kind_437_; 
v_kind_437_ = lean_ctor_get_uint8(v_val_433_, sizeof(void*)*3);
if (v_kind_437_ == 6)
{
lean_object* v___x_438_; 
v___x_438_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_433_);
if (lean_obj_tag(v___x_438_) == 6)
{
lean_object* v_val_439_; lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_449_; 
v_val_439_ = lean_ctor_get(v___x_438_, 0);
v_isSharedCheck_449_ = !lean_is_exclusive(v___x_438_);
if (v_isSharedCheck_449_ == 0)
{
v___x_441_ = v___x_438_;
v_isShared_442_ = v_isSharedCheck_449_;
goto v_resetjp_440_;
}
else
{
lean_inc(v_val_439_);
lean_dec(v___x_438_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_449_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v___x_444_; 
if (v_isShared_436_ == 0)
{
lean_ctor_set(v___x_435_, 0, v_val_439_);
v___x_444_ = v___x_435_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v_val_439_);
v___x_444_ = v_reuseFailAlloc_448_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
lean_object* v___x_446_; 
if (v_isShared_442_ == 0)
{
lean_ctor_set_tag(v___x_441_, 0);
lean_ctor_set(v___x_441_, 0, v___x_444_);
v___x_446_ = v___x_441_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v___x_444_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
return v___x_446_;
}
}
}
}
else
{
lean_object* v___x_450_; lean_object* v___x_451_; 
lean_dec_ref(v___x_438_);
lean_del_object(v___x_435_);
v___x_450_ = lean_obj_once(&l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3, &l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3_once, _init_l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3);
v___x_451_ = l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(v___x_450_, v___y_421_, v___y_422_, v___y_423_, v___y_424_);
return v___x_451_;
}
}
else
{
lean_del_object(v___x_435_);
lean_dec(v_val_433_);
goto v___jp_427_;
}
}
}
else
{
lean_dec(v___x_432_);
goto v___jp_427_;
}
v___jp_427_:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = lean_box(0);
v___x_429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_429_, 0, v___x_428_);
return v___x_429_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___boxed(lean_object* v_constName_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_){
_start:
{
lean_object* v_res_459_; 
v_res_459_ = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_constName_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_);
lean_dec(v___y_457_);
lean_dec_ref(v___y_456_);
lean_dec(v___y_455_);
lean_dec_ref(v___y_454_);
return v_res_459_;
}
}
static lean_object* _init_l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0(void){
_start:
{
lean_object* v___x_460_; lean_object* v_dummy_461_; 
v___x_460_ = lean_box(0);
v_dummy_461_ = l_Lean_Expr_sort___override(v___x_460_);
return v_dummy_461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(lean_object* v_e_462_, lean_object* v_outer_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_){
_start:
{
lean_object* v_e_472_; 
v_e_472_ = l_Lean_Expr_consumeMData(v_e_462_);
lean_dec_ref(v_e_462_);
switch(lean_obj_tag(v_e_472_))
{
case 1:
{
lean_object* v_fvarId_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
v_fvarId_473_ = lean_ctor_get(v_e_472_, 0);
lean_inc(v_fvarId_473_);
lean_dec_ref_known(v_e_472_, 1);
v___x_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_474_, 0, v_fvarId_473_);
lean_ctor_set(v___x_474_, 1, v_outer_463_);
v___x_475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_475_, 0, v___x_474_);
v___x_476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_476_, 0, v___x_475_);
return v___x_476_;
}
case 11:
{
lean_object* v_typeName_477_; lean_object* v_idx_478_; lean_object* v_struct_479_; lean_object* v___x_480_; uint8_t v___x_481_; 
v_typeName_477_ = lean_ctor_get(v_e_472_, 0);
lean_inc(v_typeName_477_);
v_idx_478_ = lean_ctor_get(v_e_472_, 1);
lean_inc(v_idx_478_);
v_struct_479_ = lean_ctor_get(v_e_472_, 2);
lean_inc_ref(v_struct_479_);
lean_dec_ref_known(v_e_472_, 3);
v___x_480_ = lean_unsigned_to_nat(0u);
v___x_481_ = lean_nat_dec_eq(v_idx_478_, v___x_480_);
lean_dec(v_idx_478_);
if (v___x_481_ == 0)
{
lean_dec_ref(v_struct_479_);
lean_dec(v_typeName_477_);
lean_dec(v_outer_463_);
goto v___jp_469_;
}
else
{
lean_object* v___x_482_; 
lean_inc(v_typeName_477_);
v___x_482_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_typeName_477_, v_a_467_);
if (lean_obj_tag(v___x_482_) == 0)
{
lean_object* v_a_483_; lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_556_; 
v_a_483_ = lean_ctor_get(v___x_482_, 0);
v_isSharedCheck_556_ = !lean_is_exclusive(v___x_482_);
if (v_isSharedCheck_556_ == 0)
{
v___x_485_ = v___x_482_;
v_isShared_486_ = v_isSharedCheck_556_;
goto v_resetjp_484_;
}
else
{
lean_inc(v_a_483_);
lean_dec(v___x_482_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_556_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
if (lean_obj_tag(v_a_483_) == 1)
{
lean_object* v_val_487_; lean_object* v___x_488_; 
lean_del_object(v___x_485_);
v_val_487_ = lean_ctor_get(v_a_483_, 0);
lean_inc(v_val_487_);
lean_dec_ref_known(v_a_483_, 1);
lean_inc_ref(v_struct_479_);
v___x_488_ = lean_infer_type(v_struct_479_, v_a_464_, v_a_465_, v_a_466_, v_a_467_);
if (lean_obj_tag(v___x_488_) == 0)
{
lean_object* v_a_489_; lean_object* v___x_490_; 
v_a_489_ = lean_ctor_get(v___x_488_, 0);
lean_inc(v_a_489_);
lean_dec_ref_known(v___x_488_, 1);
v___x_490_ = l_Lean_Meta_whnfD(v_a_489_, v_a_464_, v_a_465_, v_a_466_, v_a_467_);
if (lean_obj_tag(v___x_490_) == 0)
{
lean_object* v_a_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_535_; 
v_a_491_ = lean_ctor_get(v___x_490_, 0);
v_isSharedCheck_535_ = !lean_is_exclusive(v___x_490_);
if (v_isSharedCheck_535_ == 0)
{
v___x_493_ = v___x_490_;
v_isShared_494_ = v_isSharedCheck_535_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_a_491_);
lean_dec(v___x_490_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_535_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_495_; 
v___x_495_ = l_Lean_Expr_getAppFn(v_a_491_);
if (lean_obj_tag(v___x_495_) == 4)
{
lean_object* v_declName_496_; lean_object* v_us_497_; uint8_t v___x_498_; 
v_declName_496_ = lean_ctor_get(v___x_495_, 0);
lean_inc(v_declName_496_);
v_us_497_ = lean_ctor_get(v___x_495_, 1);
lean_inc(v_us_497_);
lean_dec_ref_known(v___x_495_, 2);
v___x_498_ = lean_name_eq(v_declName_496_, v_typeName_477_);
lean_dec(v_typeName_477_);
lean_dec(v_declName_496_);
if (v___x_498_ == 0)
{
lean_object* v___x_499_; lean_object* v___x_501_; 
lean_dec(v_us_497_);
lean_dec(v_a_491_);
lean_dec(v_val_487_);
lean_dec_ref(v_struct_479_);
lean_dec(v_outer_463_);
v___x_499_ = lean_box(0);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 0, v___x_499_);
v___x_501_ = v___x_493_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v___x_499_);
v___x_501_ = v_reuseFailAlloc_502_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
return v___x_501_;
}
}
else
{
uint8_t v___x_503_; lean_object* v_dummy_504_; lean_object* v_nargs_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
lean_del_object(v___x_493_);
v___x_503_ = 0;
v_dummy_504_ = lean_obj_once(&l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0, &l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0_once, _init_l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0);
v_nargs_505_ = l_Lean_Expr_getAppNumArgs(v_a_491_);
lean_inc(v_nargs_505_);
v___x_506_ = lean_mk_array(v_nargs_505_, v_dummy_504_);
v___x_507_ = lean_unsigned_to_nat(1u);
v___x_508_ = lean_nat_sub(v_nargs_505_, v___x_507_);
lean_dec(v_nargs_505_);
v___x_509_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_491_, v___x_506_, v___x_508_);
v___x_510_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v___x_503_, v_val_487_, v_us_497_, v___x_509_, v_a_464_, v_a_465_, v_a_466_, v_a_467_);
if (lean_obj_tag(v___x_510_) == 0)
{
lean_object* v_a_511_; lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_522_; 
v_a_511_ = lean_ctor_get(v___x_510_, 0);
v_isSharedCheck_522_ = !lean_is_exclusive(v___x_510_);
if (v_isSharedCheck_522_ == 0)
{
v___x_513_ = v___x_510_;
v_isShared_514_ = v_isSharedCheck_522_;
goto v_resetjp_512_;
}
else
{
lean_inc(v_a_511_);
lean_dec(v___x_510_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_522_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
if (lean_obj_tag(v_a_511_) == 1)
{
lean_object* v_val_515_; lean_object* v___x_516_; 
lean_del_object(v___x_513_);
v_val_515_ = lean_ctor_get(v_a_511_, 0);
lean_inc(v_val_515_);
lean_dec_ref_known(v_a_511_, 1);
v___x_516_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_516_, 0, v_val_515_);
lean_ctor_set(v___x_516_, 1, v_outer_463_);
v_e_462_ = v_struct_479_;
v_outer_463_ = v___x_516_;
goto _start;
}
else
{
lean_object* v___x_518_; lean_object* v___x_520_; 
lean_dec(v_a_511_);
lean_dec_ref(v_struct_479_);
lean_dec(v_outer_463_);
v___x_518_ = lean_box(0);
if (v_isShared_514_ == 0)
{
lean_ctor_set(v___x_513_, 0, v___x_518_);
v___x_520_ = v___x_513_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_518_);
v___x_520_ = v_reuseFailAlloc_521_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
return v___x_520_;
}
}
}
}
else
{
lean_object* v_a_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_530_; 
lean_dec_ref(v_struct_479_);
lean_dec(v_outer_463_);
v_a_523_ = lean_ctor_get(v___x_510_, 0);
v_isSharedCheck_530_ = !lean_is_exclusive(v___x_510_);
if (v_isSharedCheck_530_ == 0)
{
v___x_525_ = v___x_510_;
v_isShared_526_ = v_isSharedCheck_530_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_a_523_);
lean_dec(v___x_510_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_530_;
goto v_resetjp_524_;
}
v_resetjp_524_:
{
lean_object* v___x_528_; 
if (v_isShared_526_ == 0)
{
v___x_528_ = v___x_525_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_a_523_);
v___x_528_ = v_reuseFailAlloc_529_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
return v___x_528_;
}
}
}
}
}
else
{
lean_object* v___x_531_; lean_object* v___x_533_; 
lean_dec_ref(v___x_495_);
lean_dec(v_a_491_);
lean_dec(v_val_487_);
lean_dec_ref(v_struct_479_);
lean_dec(v_typeName_477_);
lean_dec(v_outer_463_);
v___x_531_ = lean_box(0);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 0, v___x_531_);
v___x_533_ = v___x_493_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___x_531_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
return v___x_533_;
}
}
}
}
else
{
lean_object* v_a_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_543_; 
lean_dec(v_val_487_);
lean_dec_ref(v_struct_479_);
lean_dec(v_typeName_477_);
lean_dec(v_outer_463_);
v_a_536_ = lean_ctor_get(v___x_490_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_490_);
if (v_isSharedCheck_543_ == 0)
{
v___x_538_ = v___x_490_;
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_a_536_);
lean_dec(v___x_490_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_541_; 
if (v_isShared_539_ == 0)
{
v___x_541_ = v___x_538_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v_a_536_);
v___x_541_ = v_reuseFailAlloc_542_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
return v___x_541_;
}
}
}
}
else
{
lean_object* v_a_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_551_; 
lean_dec(v_val_487_);
lean_dec_ref(v_struct_479_);
lean_dec(v_typeName_477_);
lean_dec(v_outer_463_);
v_a_544_ = lean_ctor_get(v___x_488_, 0);
v_isSharedCheck_551_ = !lean_is_exclusive(v___x_488_);
if (v_isSharedCheck_551_ == 0)
{
v___x_546_ = v___x_488_;
v_isShared_547_ = v_isSharedCheck_551_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_a_544_);
lean_dec(v___x_488_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_551_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_549_; 
if (v_isShared_547_ == 0)
{
v___x_549_ = v___x_546_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v_a_544_);
v___x_549_ = v_reuseFailAlloc_550_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
return v___x_549_;
}
}
}
}
else
{
lean_object* v___x_552_; lean_object* v___x_554_; 
lean_dec(v_a_483_);
lean_dec_ref(v_struct_479_);
lean_dec(v_typeName_477_);
lean_dec(v_outer_463_);
v___x_552_ = lean_box(0);
if (v_isShared_486_ == 0)
{
lean_ctor_set(v___x_485_, 0, v___x_552_);
v___x_554_ = v___x_485_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v___x_552_);
v___x_554_ = v_reuseFailAlloc_555_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
return v___x_554_;
}
}
}
}
else
{
lean_object* v_a_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_564_; 
lean_dec_ref(v_struct_479_);
lean_dec(v_typeName_477_);
lean_dec(v_outer_463_);
v_a_557_ = lean_ctor_get(v___x_482_, 0);
v_isSharedCheck_564_ = !lean_is_exclusive(v___x_482_);
if (v_isSharedCheck_564_ == 0)
{
v___x_559_ = v___x_482_;
v_isShared_560_ = v_isSharedCheck_564_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_a_557_);
lean_dec(v___x_482_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_564_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
lean_object* v___x_562_; 
if (v_isShared_560_ == 0)
{
v___x_562_ = v___x_559_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v_a_557_);
v___x_562_ = v_reuseFailAlloc_563_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
return v___x_562_;
}
}
}
}
}
case 5:
{
lean_object* v___x_565_; 
v___x_565_ = l_Lean_Expr_getAppFn(v_e_472_);
if (lean_obj_tag(v___x_565_) == 4)
{
lean_object* v_declName_566_; lean_object* v_us_567_; lean_object* v___x_568_; lean_object* v_dummy_569_; lean_object* v_nargs_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v_args_574_; uint8_t v_isCtor_576_; lean_object* v_ctorVal_577_; lean_object* v___y_578_; lean_object* v___y_579_; lean_object* v___y_580_; lean_object* v___y_581_; lean_object* v___x_633_; lean_object* v_env_634_; lean_object* v___x_635_; 
v_declName_566_ = lean_ctor_get(v___x_565_, 0);
lean_inc_n(v_declName_566_, 2);
v_us_567_ = lean_ctor_get(v___x_565_, 1);
lean_inc(v_us_567_);
lean_dec_ref_known(v___x_565_, 2);
v___x_568_ = l_Lean_instInhabitedExpr;
v_dummy_569_ = lean_obj_once(&l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0, &l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0_once, _init_l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0);
v_nargs_570_ = l_Lean_Expr_getAppNumArgs(v_e_472_);
lean_inc(v_nargs_570_);
v___x_571_ = lean_mk_array(v_nargs_570_, v_dummy_569_);
v___x_572_ = lean_unsigned_to_nat(1u);
v___x_573_ = lean_nat_sub(v_nargs_570_, v___x_572_);
lean_dec(v_nargs_570_);
v_args_574_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_472_, v___x_571_, v___x_573_);
v___x_633_ = lean_st_ref_get(v_a_467_);
v_env_634_ = lean_ctor_get(v___x_633_, 0);
lean_inc_ref(v_env_634_);
lean_dec(v___x_633_);
v___x_635_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_634_, v_declName_566_);
if (lean_obj_tag(v___x_635_) == 1)
{
lean_object* v_val_636_; lean_object* v_ctorName_637_; lean_object* v___x_638_; 
lean_dec(v_declName_566_);
v_val_636_ = lean_ctor_get(v___x_635_, 0);
lean_inc(v_val_636_);
lean_dec_ref_known(v___x_635_, 1);
v_ctorName_637_ = lean_ctor_get(v_val_636_, 0);
lean_inc(v_ctorName_637_);
lean_dec(v_val_636_);
v___x_638_ = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_ctorName_637_, v_a_464_, v_a_465_, v_a_466_, v_a_467_);
if (lean_obj_tag(v___x_638_) == 0)
{
lean_object* v_a_639_; lean_object* v___x_641_; uint8_t v_isShared_642_; uint8_t v_isSharedCheck_649_; 
v_a_639_ = lean_ctor_get(v___x_638_, 0);
v_isSharedCheck_649_ = !lean_is_exclusive(v___x_638_);
if (v_isSharedCheck_649_ == 0)
{
v___x_641_ = v___x_638_;
v_isShared_642_ = v_isSharedCheck_649_;
goto v_resetjp_640_;
}
else
{
lean_inc(v_a_639_);
lean_dec(v___x_638_);
v___x_641_ = lean_box(0);
v_isShared_642_ = v_isSharedCheck_649_;
goto v_resetjp_640_;
}
v_resetjp_640_:
{
if (lean_obj_tag(v_a_639_) == 1)
{
lean_object* v_val_643_; uint8_t v___x_644_; 
lean_del_object(v___x_641_);
v_val_643_ = lean_ctor_get(v_a_639_, 0);
lean_inc(v_val_643_);
lean_dec_ref_known(v_a_639_, 1);
v___x_644_ = 0;
v_isCtor_576_ = v___x_644_;
v_ctorVal_577_ = v_val_643_;
v___y_578_ = v_a_464_;
v___y_579_ = v_a_465_;
v___y_580_ = v_a_466_;
v___y_581_ = v_a_467_;
goto v___jp_575_;
}
else
{
lean_object* v___x_645_; lean_object* v___x_647_; 
lean_dec(v_a_639_);
lean_dec_ref(v_args_574_);
lean_dec(v_us_567_);
lean_dec(v_outer_463_);
v___x_645_ = lean_box(0);
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 0, v___x_645_);
v___x_647_ = v___x_641_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_645_);
v___x_647_ = v_reuseFailAlloc_648_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
return v___x_647_;
}
}
}
}
else
{
lean_object* v_a_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_657_; 
lean_dec_ref(v_args_574_);
lean_dec(v_us_567_);
lean_dec(v_outer_463_);
v_a_650_ = lean_ctor_get(v___x_638_, 0);
v_isSharedCheck_657_ = !lean_is_exclusive(v___x_638_);
if (v_isSharedCheck_657_ == 0)
{
v___x_652_ = v___x_638_;
v_isShared_653_ = v_isSharedCheck_657_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_a_650_);
lean_dec(v___x_638_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_657_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_655_; 
if (v_isShared_653_ == 0)
{
v___x_655_ = v___x_652_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v_a_650_);
v___x_655_ = v_reuseFailAlloc_656_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
return v___x_655_;
}
}
}
}
else
{
lean_object* v___x_658_; 
lean_dec(v___x_635_);
v___x_658_ = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_declName_566_, v_a_464_, v_a_465_, v_a_466_, v_a_467_);
if (lean_obj_tag(v___x_658_) == 0)
{
lean_object* v_a_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_669_; 
v_a_659_ = lean_ctor_get(v___x_658_, 0);
v_isSharedCheck_669_ = !lean_is_exclusive(v___x_658_);
if (v_isSharedCheck_669_ == 0)
{
v___x_661_ = v___x_658_;
v_isShared_662_ = v_isSharedCheck_669_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_a_659_);
lean_dec(v___x_658_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_669_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
if (lean_obj_tag(v_a_659_) == 1)
{
lean_object* v_val_663_; uint8_t v___x_664_; 
lean_del_object(v___x_661_);
v_val_663_ = lean_ctor_get(v_a_659_, 0);
lean_inc(v_val_663_);
lean_dec_ref_known(v_a_659_, 1);
v___x_664_ = 1;
v_isCtor_576_ = v___x_664_;
v_ctorVal_577_ = v_val_663_;
v___y_578_ = v_a_464_;
v___y_579_ = v_a_465_;
v___y_580_ = v_a_466_;
v___y_581_ = v_a_467_;
goto v___jp_575_;
}
else
{
lean_object* v___x_665_; lean_object* v___x_667_; 
lean_dec(v_a_659_);
lean_dec_ref(v_args_574_);
lean_dec(v_us_567_);
lean_dec(v_outer_463_);
v___x_665_ = lean_box(0);
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 0, v___x_665_);
v___x_667_ = v___x_661_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v___x_665_);
v___x_667_ = v_reuseFailAlloc_668_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
return v___x_667_;
}
}
}
}
else
{
lean_object* v_a_670_; lean_object* v___x_672_; uint8_t v_isShared_673_; uint8_t v_isSharedCheck_677_; 
lean_dec_ref(v_args_574_);
lean_dec(v_us_567_);
lean_dec(v_outer_463_);
v_a_670_ = lean_ctor_get(v___x_658_, 0);
v_isSharedCheck_677_ = !lean_is_exclusive(v___x_658_);
if (v_isSharedCheck_677_ == 0)
{
v___x_672_ = v___x_658_;
v_isShared_673_ = v_isSharedCheck_677_;
goto v_resetjp_671_;
}
else
{
lean_inc(v_a_670_);
lean_dec(v___x_658_);
v___x_672_ = lean_box(0);
v_isShared_673_ = v_isSharedCheck_677_;
goto v_resetjp_671_;
}
v_resetjp_671_:
{
lean_object* v___x_675_; 
if (v_isShared_673_ == 0)
{
v___x_675_ = v___x_672_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_a_670_);
v___x_675_ = v_reuseFailAlloc_676_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
return v___x_675_;
}
}
}
}
v___jp_575_:
{
lean_object* v_induct_582_; lean_object* v_numParams_583_; lean_object* v___x_584_; lean_object* v___x_585_; uint8_t v___x_586_; 
v_induct_582_ = lean_ctor_get(v_ctorVal_577_, 1);
lean_inc(v_induct_582_);
v_numParams_583_ = lean_ctor_get(v_ctorVal_577_, 3);
lean_inc(v_numParams_583_);
lean_dec_ref(v_ctorVal_577_);
v___x_584_ = lean_array_get_size(v_args_574_);
v___x_585_ = lean_nat_add(v_numParams_583_, v___x_572_);
lean_dec(v_numParams_583_);
v___x_586_ = lean_nat_dec_eq(v___x_584_, v___x_585_);
lean_dec(v___x_585_);
if (v___x_586_ == 0)
{
lean_object* v___x_587_; lean_object* v___x_588_; 
lean_dec(v_induct_582_);
lean_dec_ref(v_args_574_);
lean_dec(v_us_567_);
lean_dec(v_outer_463_);
v___x_587_ = lean_box(0);
v___x_588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_588_, 0, v___x_587_);
return v___x_588_;
}
else
{
lean_object* v___x_589_; 
v___x_589_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_induct_582_, v___y_581_);
if (lean_obj_tag(v___x_589_) == 0)
{
lean_object* v_a_590_; lean_object* v___x_592_; uint8_t v_isShared_593_; uint8_t v_isSharedCheck_624_; 
v_a_590_ = lean_ctor_get(v___x_589_, 0);
v_isSharedCheck_624_ = !lean_is_exclusive(v___x_589_);
if (v_isSharedCheck_624_ == 0)
{
v___x_592_ = v___x_589_;
v_isShared_593_ = v_isSharedCheck_624_;
goto v_resetjp_591_;
}
else
{
lean_inc(v_a_590_);
lean_dec(v___x_589_);
v___x_592_ = lean_box(0);
v_isShared_593_ = v_isSharedCheck_624_;
goto v_resetjp_591_;
}
v_resetjp_591_:
{
if (lean_obj_tag(v_a_590_) == 1)
{
lean_object* v_val_594_; lean_object* v_numParams_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
lean_del_object(v___x_592_);
v_val_594_ = lean_ctor_get(v_a_590_, 0);
lean_inc(v_val_594_);
lean_dec_ref_known(v_a_590_, 1);
v_numParams_595_ = lean_ctor_get(v_val_594_, 3);
lean_inc_n(v_numParams_595_, 2);
v___x_596_ = lean_unsigned_to_nat(0u);
v___x_597_ = l_Array_extract___redArg(v_args_574_, v___x_596_, v_numParams_595_);
v___x_598_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v_isCtor_576_, v_val_594_, v_us_567_, v___x_597_, v___y_578_, v___y_579_, v___y_580_, v___y_581_);
if (lean_obj_tag(v___x_598_) == 0)
{
lean_object* v_a_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_611_; 
v_a_599_ = lean_ctor_get(v___x_598_, 0);
v_isSharedCheck_611_ = !lean_is_exclusive(v___x_598_);
if (v_isSharedCheck_611_ == 0)
{
v___x_601_ = v___x_598_;
v_isShared_602_ = v_isSharedCheck_611_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_a_599_);
lean_dec(v___x_598_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_611_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
if (lean_obj_tag(v_a_599_) == 1)
{
lean_object* v_val_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
lean_del_object(v___x_601_);
v_val_603_ = lean_ctor_get(v_a_599_, 0);
lean_inc(v_val_603_);
lean_dec_ref_known(v_a_599_, 1);
v___x_604_ = lean_array_get(v___x_568_, v_args_574_, v_numParams_595_);
lean_dec(v_numParams_595_);
lean_dec_ref(v_args_574_);
v___x_605_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_605_, 0, v_val_603_);
lean_ctor_set(v___x_605_, 1, v_outer_463_);
v_e_462_ = v___x_604_;
v_outer_463_ = v___x_605_;
v_a_464_ = v___y_578_;
v_a_465_ = v___y_579_;
v_a_466_ = v___y_580_;
v_a_467_ = v___y_581_;
goto _start;
}
else
{
lean_object* v___x_607_; lean_object* v___x_609_; 
lean_dec(v_a_599_);
lean_dec(v_numParams_595_);
lean_dec_ref(v_args_574_);
lean_dec(v_outer_463_);
v___x_607_ = lean_box(0);
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 0, v___x_607_);
v___x_609_ = v___x_601_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_607_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
}
}
else
{
lean_object* v_a_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_619_; 
lean_dec(v_numParams_595_);
lean_dec_ref(v_args_574_);
lean_dec(v_outer_463_);
v_a_612_ = lean_ctor_get(v___x_598_, 0);
v_isSharedCheck_619_ = !lean_is_exclusive(v___x_598_);
if (v_isSharedCheck_619_ == 0)
{
v___x_614_ = v___x_598_;
v_isShared_615_ = v_isSharedCheck_619_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_a_612_);
lean_dec(v___x_598_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_619_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v___x_617_; 
if (v_isShared_615_ == 0)
{
v___x_617_ = v___x_614_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v_a_612_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
return v___x_617_;
}
}
}
}
else
{
lean_object* v___x_620_; lean_object* v___x_622_; 
lean_dec(v_a_590_);
lean_dec_ref(v_args_574_);
lean_dec(v_us_567_);
lean_dec(v_outer_463_);
v___x_620_ = lean_box(0);
if (v_isShared_593_ == 0)
{
lean_ctor_set(v___x_592_, 0, v___x_620_);
v___x_622_ = v___x_592_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v___x_620_);
v___x_622_ = v_reuseFailAlloc_623_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
return v___x_622_;
}
}
}
}
else
{
lean_object* v_a_625_; lean_object* v___x_627_; uint8_t v_isShared_628_; uint8_t v_isSharedCheck_632_; 
lean_dec_ref(v_args_574_);
lean_dec(v_us_567_);
lean_dec(v_outer_463_);
v_a_625_ = lean_ctor_get(v___x_589_, 0);
v_isSharedCheck_632_ = !lean_is_exclusive(v___x_589_);
if (v_isSharedCheck_632_ == 0)
{
v___x_627_ = v___x_589_;
v_isShared_628_ = v_isSharedCheck_632_;
goto v_resetjp_626_;
}
else
{
lean_inc(v_a_625_);
lean_dec(v___x_589_);
v___x_627_ = lean_box(0);
v_isShared_628_ = v_isSharedCheck_632_;
goto v_resetjp_626_;
}
v_resetjp_626_:
{
lean_object* v___x_630_; 
if (v_isShared_628_ == 0)
{
v___x_630_ = v___x_627_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v_a_625_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
}
}
}
}
}
}
else
{
lean_object* v___x_678_; lean_object* v___x_679_; 
lean_dec_ref(v___x_565_);
lean_dec_ref_known(v_e_472_, 2);
lean_dec(v_outer_463_);
v___x_678_ = lean_box(0);
v___x_679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_679_, 0, v___x_678_);
return v___x_679_;
}
}
default: 
{
lean_dec_ref(v_e_472_);
lean_dec(v_outer_463_);
goto v___jp_469_;
}
}
v___jp_469_:
{
lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_470_ = lean_box(0);
v___x_471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_471_, 0, v___x_470_);
return v___x_471_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___boxed(lean_object* v_e_680_, lean_object* v_outer_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(v_e_680_, v_outer_681_, v_a_682_, v_a_683_, v_a_684_, v_a_685_);
lean_dec(v_a_685_);
lean_dec_ref(v_a_684_);
lean_dec(v_a_683_);
lean_dec_ref(v_a_682_);
return v_res_687_;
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
