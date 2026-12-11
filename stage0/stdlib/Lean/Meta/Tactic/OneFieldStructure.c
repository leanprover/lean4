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
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Expr_consumeMData(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_isClass(lean_object*, lean_object*);
lean_object* l_Lean_getNonRecStructureCtor_x3f(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_inv(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(lean_object* v_structName_61_, lean_object* v_a_62_){
_start:
{
lean_object* v___x_64_; lean_object* v_env_65_; uint8_t v___x_66_; 
v___x_64_ = lean_st_ref_get(v_a_62_);
v_env_65_ = lean_ctor_get(v___x_64_, 0);
lean_inc_ref_n(v_env_65_, 2);
lean_dec(v___x_64_);
v___x_66_ = l_Lean_isClass(v_env_65_, v_structName_61_);
if (v___x_66_ == 0)
{
lean_object* v___x_67_; 
v___x_67_ = l_Lean_getNonRecStructureCtor_x3f(v_env_65_, v_structName_61_);
if (lean_obj_tag(v___x_67_) == 0)
{
lean_object* v___x_68_; 
v___x_68_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_68_, 0, v___x_67_);
return v___x_68_;
}
else
{
lean_object* v_val_69_; lean_object* v_numFields_70_; lean_object* v___x_71_; uint8_t v___x_72_; 
v_val_69_ = lean_ctor_get(v___x_67_, 0);
v_numFields_70_ = lean_ctor_get(v_val_69_, 4);
v___x_71_ = lean_unsigned_to_nat(1u);
v___x_72_ = lean_nat_dec_eq(v_numFields_70_, v___x_71_);
if (v___x_72_ == 0)
{
lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_80_; 
v_isSharedCheck_80_ = !lean_is_exclusive(v___x_67_);
if (v_isSharedCheck_80_ == 0)
{
lean_object* v_unused_81_; 
v_unused_81_ = lean_ctor_get(v___x_67_, 0);
lean_dec(v_unused_81_);
v___x_74_ = v___x_67_;
v_isShared_75_ = v_isSharedCheck_80_;
goto v_resetjp_73_;
}
else
{
lean_dec(v___x_67_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_80_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_76_; lean_object* v___x_78_; 
v___x_76_ = lean_box(0);
if (v_isShared_75_ == 0)
{
lean_ctor_set_tag(v___x_74_, 0);
lean_ctor_set(v___x_74_, 0, v___x_76_);
v___x_78_ = v___x_74_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v___x_76_);
v___x_78_ = v_reuseFailAlloc_79_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
return v___x_78_;
}
}
}
else
{
lean_object* v___x_82_; 
v___x_82_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_82_, 0, v___x_67_);
return v___x_82_;
}
}
}
else
{
lean_object* v___x_83_; lean_object* v___x_84_; 
lean_dec_ref(v_env_65_);
lean_dec(v_structName_61_);
v___x_83_ = lean_box(0);
v___x_84_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
return v___x_84_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg___boxed(lean_object* v_structName_85_, lean_object* v_a_86_, lean_object* v_a_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_structName_85_, v_a_86_);
lean_dec(v_a_86_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f(lean_object* v_structName_89_, lean_object* v_a_90_, lean_object* v_a_91_){
_start:
{
lean_object* v___x_93_; 
v___x_93_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_structName_89_, v_a_91_);
return v___x_93_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___boxed(lean_object* v_structName_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f(v_structName_94_, v_a_95_, v_a_96_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(uint8_t v_isCtor_99_, lean_object* v_ctorVal_100_, lean_object* v_us_101_, lean_object* v_params_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v_toConstantVal_112_; lean_object* v_induct_113_; lean_object* v_numParams_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v_toConstantVal_112_ = lean_ctor_get(v_ctorVal_100_, 0);
v_induct_113_ = lean_ctor_get(v_ctorVal_100_, 1);
v_numParams_114_ = lean_ctor_get(v_ctorVal_100_, 3);
v___x_115_ = lean_array_get_size(v_params_102_);
v___x_116_ = lean_nat_dec_eq(v_numParams_114_, v___x_115_);
if (v___x_116_ == 0)
{
lean_object* v___x_117_; lean_object* v___x_118_; 
lean_dec_ref(v_params_102_);
lean_dec(v_us_101_);
lean_dec_ref(v_ctorVal_100_);
v___x_117_ = lean_box(0);
v___x_118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
return v___x_118_;
}
else
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; 
lean_inc(v_us_101_);
lean_inc(v_induct_113_);
v___x_119_ = l_Lean_Expr_const___override(v_induct_113_, v_us_101_);
v___x_120_ = l_Lean_mkAppN(v___x_119_, v_params_102_);
v___x_121_ = l_Lean_Meta_isProp(v___x_120_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
if (lean_obj_tag(v___x_121_) == 0)
{
lean_object* v_a_122_; uint8_t v___x_123_; 
v_a_122_ = lean_ctor_get(v___x_121_, 0);
lean_inc(v_a_122_);
lean_dec_ref_known(v___x_121_, 1);
v___x_123_ = lean_unbox(v_a_122_);
lean_dec(v_a_122_);
if (v___x_123_ == 0)
{
goto v___jp_108_;
}
else
{
lean_object* v_name_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v_name_124_ = lean_ctor_get(v_toConstantVal_112_, 0);
lean_inc(v_us_101_);
lean_inc(v_name_124_);
v___x_125_ = l_Lean_mkConst(v_name_124_, v_us_101_);
lean_inc(v_a_106_);
lean_inc_ref(v_a_105_);
lean_inc(v_a_104_);
lean_inc_ref(v_a_103_);
v___x_126_ = lean_infer_type(v___x_125_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
if (lean_obj_tag(v___x_126_) == 0)
{
lean_object* v_a_127_; lean_object* v___x_128_; 
v_a_127_ = lean_ctor_get(v___x_126_, 0);
lean_inc(v_a_127_);
lean_dec_ref_known(v___x_126_, 1);
v___x_128_ = l_Lean_Meta_instantiateForall(v_a_127_, v_params_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
if (lean_obj_tag(v___x_128_) == 0)
{
lean_object* v_a_129_; lean_object* v___x_130_; 
v_a_129_ = lean_ctor_get(v___x_128_, 0);
lean_inc(v_a_129_);
lean_dec_ref_known(v___x_128_, 1);
v___x_130_ = l_Lean_Meta_whnfD(v_a_129_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
if (lean_obj_tag(v___x_130_) == 0)
{
lean_object* v_a_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_159_; 
v_a_131_ = lean_ctor_get(v___x_130_, 0);
v_isSharedCheck_159_ = !lean_is_exclusive(v___x_130_);
if (v_isSharedCheck_159_ == 0)
{
v___x_133_ = v___x_130_;
v_isShared_134_ = v_isSharedCheck_159_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_a_131_);
lean_dec(v___x_130_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_159_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
if (lean_obj_tag(v_a_131_) == 7)
{
lean_object* v_binderType_135_; lean_object* v___x_136_; 
lean_del_object(v___x_133_);
v_binderType_135_ = lean_ctor_get(v_a_131_, 1);
lean_inc_ref(v_binderType_135_);
lean_dec_ref_known(v_a_131_, 3);
v___x_136_ = l_Lean_Meta_isProp(v_binderType_135_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
if (lean_obj_tag(v___x_136_) == 0)
{
lean_object* v_a_137_; lean_object* v___x_139_; uint8_t v_isShared_140_; uint8_t v_isSharedCheck_146_; 
v_a_137_ = lean_ctor_get(v___x_136_, 0);
v_isSharedCheck_146_ = !lean_is_exclusive(v___x_136_);
if (v_isSharedCheck_146_ == 0)
{
v___x_139_ = v___x_136_;
v_isShared_140_ = v_isSharedCheck_146_;
goto v_resetjp_138_;
}
else
{
lean_inc(v_a_137_);
lean_dec(v___x_136_);
v___x_139_ = lean_box(0);
v_isShared_140_ = v_isSharedCheck_146_;
goto v_resetjp_138_;
}
v_resetjp_138_:
{
uint8_t v___x_141_; 
v___x_141_ = lean_unbox(v_a_137_);
lean_dec(v_a_137_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; lean_object* v___x_144_; 
lean_dec_ref(v_params_102_);
lean_dec(v_us_101_);
lean_dec_ref(v_ctorVal_100_);
v___x_142_ = lean_box(0);
if (v_isShared_140_ == 0)
{
lean_ctor_set(v___x_139_, 0, v___x_142_);
v___x_144_ = v___x_139_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v___x_142_);
v___x_144_ = v_reuseFailAlloc_145_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
return v___x_144_;
}
}
else
{
lean_del_object(v___x_139_);
goto v___jp_108_;
}
}
}
else
{
lean_object* v_a_147_; lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_154_; 
lean_dec_ref(v_params_102_);
lean_dec(v_us_101_);
lean_dec_ref(v_ctorVal_100_);
v_a_147_ = lean_ctor_get(v___x_136_, 0);
v_isSharedCheck_154_ = !lean_is_exclusive(v___x_136_);
if (v_isSharedCheck_154_ == 0)
{
v___x_149_ = v___x_136_;
v_isShared_150_ = v_isSharedCheck_154_;
goto v_resetjp_148_;
}
else
{
lean_inc(v_a_147_);
lean_dec(v___x_136_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_154_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
lean_object* v___x_152_; 
if (v_isShared_150_ == 0)
{
v___x_152_ = v___x_149_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v_a_147_);
v___x_152_ = v_reuseFailAlloc_153_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
return v___x_152_;
}
}
}
}
else
{
lean_object* v___x_155_; lean_object* v___x_157_; 
lean_dec(v_a_131_);
lean_dec_ref(v_params_102_);
lean_dec(v_us_101_);
lean_dec_ref(v_ctorVal_100_);
v___x_155_ = lean_box(0);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 0, v___x_155_);
v___x_157_ = v___x_133_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_158_; 
v_reuseFailAlloc_158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_158_, 0, v___x_155_);
v___x_157_ = v_reuseFailAlloc_158_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
return v___x_157_;
}
}
}
}
else
{
lean_object* v_a_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_167_; 
lean_dec_ref(v_params_102_);
lean_dec(v_us_101_);
lean_dec_ref(v_ctorVal_100_);
v_a_160_ = lean_ctor_get(v___x_130_, 0);
v_isSharedCheck_167_ = !lean_is_exclusive(v___x_130_);
if (v_isSharedCheck_167_ == 0)
{
v___x_162_ = v___x_130_;
v_isShared_163_ = v_isSharedCheck_167_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_a_160_);
lean_dec(v___x_130_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_167_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v___x_165_; 
if (v_isShared_163_ == 0)
{
v___x_165_ = v___x_162_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_a_160_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
return v___x_165_;
}
}
}
}
else
{
lean_object* v_a_168_; lean_object* v___x_170_; uint8_t v_isShared_171_; uint8_t v_isSharedCheck_175_; 
lean_dec_ref(v_params_102_);
lean_dec(v_us_101_);
lean_dec_ref(v_ctorVal_100_);
v_a_168_ = lean_ctor_get(v___x_128_, 0);
v_isSharedCheck_175_ = !lean_is_exclusive(v___x_128_);
if (v_isSharedCheck_175_ == 0)
{
v___x_170_ = v___x_128_;
v_isShared_171_ = v_isSharedCheck_175_;
goto v_resetjp_169_;
}
else
{
lean_inc(v_a_168_);
lean_dec(v___x_128_);
v___x_170_ = lean_box(0);
v_isShared_171_ = v_isSharedCheck_175_;
goto v_resetjp_169_;
}
v_resetjp_169_:
{
lean_object* v___x_173_; 
if (v_isShared_171_ == 0)
{
v___x_173_ = v___x_170_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v_a_168_);
v___x_173_ = v_reuseFailAlloc_174_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
return v___x_173_;
}
}
}
}
else
{
lean_object* v_a_176_; lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_183_; 
lean_dec_ref(v_params_102_);
lean_dec(v_us_101_);
lean_dec_ref(v_ctorVal_100_);
v_a_176_ = lean_ctor_get(v___x_126_, 0);
v_isSharedCheck_183_ = !lean_is_exclusive(v___x_126_);
if (v_isSharedCheck_183_ == 0)
{
v___x_178_ = v___x_126_;
v_isShared_179_ = v_isSharedCheck_183_;
goto v_resetjp_177_;
}
else
{
lean_inc(v_a_176_);
lean_dec(v___x_126_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_183_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v___x_181_; 
if (v_isShared_179_ == 0)
{
v___x_181_ = v___x_178_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v_a_176_);
v___x_181_ = v_reuseFailAlloc_182_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
return v___x_181_;
}
}
}
}
}
else
{
lean_object* v_a_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_191_; 
lean_dec_ref(v_params_102_);
lean_dec(v_us_101_);
lean_dec_ref(v_ctorVal_100_);
v_a_184_ = lean_ctor_get(v___x_121_, 0);
v_isSharedCheck_191_ = !lean_is_exclusive(v___x_121_);
if (v_isSharedCheck_191_ == 0)
{
v___x_186_ = v___x_121_;
v_isShared_187_ = v_isSharedCheck_191_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_a_184_);
lean_dec(v___x_121_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_191_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___x_189_; 
if (v_isShared_187_ == 0)
{
v___x_189_ = v___x_186_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v_a_184_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
}
}
v___jp_108_:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_109_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_109_, 0, v_ctorVal_100_);
lean_ctor_set(v___x_109_, 1, v_us_101_);
lean_ctor_set(v___x_109_, 2, v_params_102_);
lean_ctor_set_uint8(v___x_109_, sizeof(void*)*3, v_isCtor_99_);
v___x_110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
v___x_111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
return v___x_111_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f___boxed(lean_object* v_isCtor_192_, lean_object* v_ctorVal_193_, lean_object* v_us_194_, lean_object* v_params_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
uint8_t v_isCtor_boxed_201_; lean_object* v_res_202_; 
v_isCtor_boxed_201_ = lean_unbox(v_isCtor_192_);
v_res_202_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v_isCtor_boxed_201_, v_ctorVal_193_, v_us_194_, v_params_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_);
lean_dec(v_a_199_);
lean_dec_ref(v_a_198_);
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
return v_res_202_;
}
}
static lean_object* _init_l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_203_; 
v___x_203_ = l_instMonadEIO___redArg();
return v___x_203_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(lean_object* v_msg_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v_toApplicative_216_; lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_277_; 
v___x_214_ = lean_obj_once(&l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0, &l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0);
v___x_215_ = l_StateRefT_x27_instMonad___redArg(v___x_214_);
v_toApplicative_216_ = lean_ctor_get(v___x_215_, 0);
v_isSharedCheck_277_ = !lean_is_exclusive(v___x_215_);
if (v_isSharedCheck_277_ == 0)
{
lean_object* v_unused_278_; 
v_unused_278_ = lean_ctor_get(v___x_215_, 1);
lean_dec(v_unused_278_);
v___x_218_ = v___x_215_;
v_isShared_219_ = v_isSharedCheck_277_;
goto v_resetjp_217_;
}
else
{
lean_inc(v_toApplicative_216_);
lean_dec(v___x_215_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_277_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v_toFunctor_220_; lean_object* v_toSeq_221_; lean_object* v_toSeqLeft_222_; lean_object* v_toSeqRight_223_; lean_object* v___x_225_; uint8_t v_isShared_226_; uint8_t v_isSharedCheck_275_; 
v_toFunctor_220_ = lean_ctor_get(v_toApplicative_216_, 0);
v_toSeq_221_ = lean_ctor_get(v_toApplicative_216_, 2);
v_toSeqLeft_222_ = lean_ctor_get(v_toApplicative_216_, 3);
v_toSeqRight_223_ = lean_ctor_get(v_toApplicative_216_, 4);
v_isSharedCheck_275_ = !lean_is_exclusive(v_toApplicative_216_);
if (v_isSharedCheck_275_ == 0)
{
lean_object* v_unused_276_; 
v_unused_276_ = lean_ctor_get(v_toApplicative_216_, 1);
lean_dec(v_unused_276_);
v___x_225_ = v_toApplicative_216_;
v_isShared_226_ = v_isSharedCheck_275_;
goto v_resetjp_224_;
}
else
{
lean_inc(v_toSeqRight_223_);
lean_inc(v_toSeqLeft_222_);
lean_inc(v_toSeq_221_);
lean_inc(v_toFunctor_220_);
lean_dec(v_toApplicative_216_);
v___x_225_ = lean_box(0);
v_isShared_226_ = v_isSharedCheck_275_;
goto v_resetjp_224_;
}
v_resetjp_224_:
{
lean_object* v___f_227_; lean_object* v___f_228_; lean_object* v___f_229_; lean_object* v___f_230_; lean_object* v___x_231_; lean_object* v___f_232_; lean_object* v___f_233_; lean_object* v___f_234_; lean_object* v___x_236_; 
v___f_227_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__1));
v___f_228_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_220_);
v___f_229_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_229_, 0, v_toFunctor_220_);
v___f_230_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_230_, 0, v_toFunctor_220_);
v___x_231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_231_, 0, v___f_229_);
lean_ctor_set(v___x_231_, 1, v___f_230_);
v___f_232_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_232_, 0, v_toSeqRight_223_);
v___f_233_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_233_, 0, v_toSeqLeft_222_);
v___f_234_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_234_, 0, v_toSeq_221_);
if (v_isShared_226_ == 0)
{
lean_ctor_set(v___x_225_, 4, v___f_232_);
lean_ctor_set(v___x_225_, 3, v___f_233_);
lean_ctor_set(v___x_225_, 2, v___f_234_);
lean_ctor_set(v___x_225_, 1, v___f_227_);
lean_ctor_set(v___x_225_, 0, v___x_231_);
v___x_236_ = v___x_225_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v___x_231_);
lean_ctor_set(v_reuseFailAlloc_274_, 1, v___f_227_);
lean_ctor_set(v_reuseFailAlloc_274_, 2, v___f_234_);
lean_ctor_set(v_reuseFailAlloc_274_, 3, v___f_233_);
lean_ctor_set(v_reuseFailAlloc_274_, 4, v___f_232_);
v___x_236_ = v_reuseFailAlloc_274_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
lean_object* v___x_238_; 
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 1, v___f_228_);
lean_ctor_set(v___x_218_, 0, v___x_236_);
v___x_238_ = v___x_218_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v___f_228_);
v___x_238_ = v_reuseFailAlloc_273_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
lean_object* v___x_239_; lean_object* v_toApplicative_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_271_; 
v___x_239_ = l_StateRefT_x27_instMonad___redArg(v___x_238_);
v_toApplicative_240_ = lean_ctor_get(v___x_239_, 0);
v_isSharedCheck_271_ = !lean_is_exclusive(v___x_239_);
if (v_isSharedCheck_271_ == 0)
{
lean_object* v_unused_272_; 
v_unused_272_ = lean_ctor_get(v___x_239_, 1);
lean_dec(v_unused_272_);
v___x_242_ = v___x_239_;
v_isShared_243_ = v_isSharedCheck_271_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_toApplicative_240_);
lean_dec(v___x_239_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_271_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v_toFunctor_244_; lean_object* v_toSeq_245_; lean_object* v_toSeqLeft_246_; lean_object* v_toSeqRight_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_269_; 
v_toFunctor_244_ = lean_ctor_get(v_toApplicative_240_, 0);
v_toSeq_245_ = lean_ctor_get(v_toApplicative_240_, 2);
v_toSeqLeft_246_ = lean_ctor_get(v_toApplicative_240_, 3);
v_toSeqRight_247_ = lean_ctor_get(v_toApplicative_240_, 4);
v_isSharedCheck_269_ = !lean_is_exclusive(v_toApplicative_240_);
if (v_isSharedCheck_269_ == 0)
{
lean_object* v_unused_270_; 
v_unused_270_ = lean_ctor_get(v_toApplicative_240_, 1);
lean_dec(v_unused_270_);
v___x_249_ = v_toApplicative_240_;
v_isShared_250_ = v_isSharedCheck_269_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_toSeqRight_247_);
lean_inc(v_toSeqLeft_246_);
lean_inc(v_toSeq_245_);
lean_inc(v_toFunctor_244_);
lean_dec(v_toApplicative_240_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_269_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___f_251_; lean_object* v___f_252_; lean_object* v___f_253_; lean_object* v___f_254_; lean_object* v___x_255_; lean_object* v___f_256_; lean_object* v___f_257_; lean_object* v___f_258_; lean_object* v___x_260_; 
v___f_251_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__3));
v___f_252_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__4));
lean_inc_ref(v_toFunctor_244_);
v___f_253_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_253_, 0, v_toFunctor_244_);
v___f_254_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_254_, 0, v_toFunctor_244_);
v___x_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_255_, 0, v___f_253_);
lean_ctor_set(v___x_255_, 1, v___f_254_);
v___f_256_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_256_, 0, v_toSeqRight_247_);
v___f_257_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_257_, 0, v_toSeqLeft_246_);
v___f_258_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_258_, 0, v_toSeq_245_);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 4, v___f_256_);
lean_ctor_set(v___x_249_, 3, v___f_257_);
lean_ctor_set(v___x_249_, 2, v___f_258_);
lean_ctor_set(v___x_249_, 1, v___f_251_);
lean_ctor_set(v___x_249_, 0, v___x_255_);
v___x_260_ = v___x_249_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v___x_255_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v___f_251_);
lean_ctor_set(v_reuseFailAlloc_268_, 2, v___f_258_);
lean_ctor_set(v_reuseFailAlloc_268_, 3, v___f_257_);
lean_ctor_set(v_reuseFailAlloc_268_, 4, v___f_256_);
v___x_260_ = v_reuseFailAlloc_268_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
lean_object* v___x_262_; 
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 1, v___f_252_);
lean_ctor_set(v___x_242_, 0, v___x_260_);
v___x_262_ = v___x_242_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v___f_252_);
v___x_262_ = v_reuseFailAlloc_267_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_4003__overap_265_; lean_object* v___x_266_; 
v___x_263_ = lean_box(0);
v___x_264_ = l_instInhabitedOfMonad___redArg(v___x_262_, v___x_263_);
v___x_4003__overap_265_ = lean_panic_fn_borrowed(v___x_264_, v_msg_208_);
lean_dec(v___x_264_);
lean_inc(v___y_212_);
lean_inc_ref(v___y_211_);
lean_inc(v___y_210_);
lean_inc_ref(v___y_209_);
v___x_266_ = lean_apply_5(v___x_4003__overap_265_, v___y_209_, v___y_210_, v___y_211_, v___y_212_, lean_box(0));
return v___x_266_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___boxed(lean_object* v_msg_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
lean_object* v_res_285_; 
v_res_285_ = l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(v_msg_279_, v___y_280_, v___y_281_, v___y_282_, v___y_283_);
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
return v_res_285_;
}
}
static lean_object* _init_l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3(void){
_start:
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_289_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__2));
v___x_290_ = lean_unsigned_to_nat(11u);
v___x_291_ = lean_unsigned_to_nat(122u);
v___x_292_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__1));
v___x_293_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__0));
v___x_294_ = l_mkPanicMessageWithDecl(v___x_293_, v___x_292_, v___x_291_, v___x_290_, v___x_289_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(lean_object* v_constName_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
lean_object* v___x_301_; lean_object* v_env_305_; uint8_t v___x_306_; lean_object* v___x_307_; 
v___x_301_ = lean_st_ref_get(v___y_299_);
v_env_305_ = lean_ctor_get(v___x_301_, 0);
lean_inc_ref(v_env_305_);
lean_dec(v___x_301_);
v___x_306_ = 0;
v___x_307_ = l_Lean_Environment_findAsync_x3f(v_env_305_, v_constName_295_, v___x_306_);
if (lean_obj_tag(v___x_307_) == 0)
{
goto v___jp_302_;
}
else
{
lean_object* v_val_308_; lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_327_; 
v_val_308_ = lean_ctor_get(v___x_307_, 0);
v_isSharedCheck_327_ = !lean_is_exclusive(v___x_307_);
if (v_isSharedCheck_327_ == 0)
{
v___x_310_ = v___x_307_;
v_isShared_311_ = v_isSharedCheck_327_;
goto v_resetjp_309_;
}
else
{
lean_inc(v_val_308_);
lean_dec(v___x_307_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_327_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
uint8_t v_kind_312_; 
v_kind_312_ = lean_ctor_get_uint8(v_val_308_, sizeof(void*)*3);
if (v_kind_312_ == 6)
{
lean_object* v___x_313_; 
v___x_313_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_308_);
if (lean_obj_tag(v___x_313_) == 6)
{
lean_object* v_val_314_; lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_324_; 
v_val_314_ = lean_ctor_get(v___x_313_, 0);
v_isSharedCheck_324_ = !lean_is_exclusive(v___x_313_);
if (v_isSharedCheck_324_ == 0)
{
v___x_316_ = v___x_313_;
v_isShared_317_ = v_isSharedCheck_324_;
goto v_resetjp_315_;
}
else
{
lean_inc(v_val_314_);
lean_dec(v___x_313_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_324_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v___x_319_; 
if (v_isShared_311_ == 0)
{
lean_ctor_set(v___x_310_, 0, v_val_314_);
v___x_319_ = v___x_310_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_val_314_);
v___x_319_ = v_reuseFailAlloc_323_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_321_; 
if (v_isShared_317_ == 0)
{
lean_ctor_set_tag(v___x_316_, 0);
lean_ctor_set(v___x_316_, 0, v___x_319_);
v___x_321_ = v___x_316_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_319_);
v___x_321_ = v_reuseFailAlloc_322_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
return v___x_321_;
}
}
}
}
else
{
lean_object* v___x_325_; lean_object* v___x_326_; 
lean_dec_ref(v___x_313_);
lean_del_object(v___x_310_);
v___x_325_ = lean_obj_once(&l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3, &l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3_once, _init_l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3);
v___x_326_ = l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(v___x_325_, v___y_296_, v___y_297_, v___y_298_, v___y_299_);
return v___x_326_;
}
}
else
{
lean_del_object(v___x_310_);
lean_dec(v_val_308_);
goto v___jp_302_;
}
}
}
v___jp_302_:
{
lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_303_ = lean_box(0);
v___x_304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
return v___x_304_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___boxed(lean_object* v_constName_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_constName_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec(v___y_330_);
lean_dec_ref(v___y_329_);
return v_res_334_;
}
}
static lean_object* _init_l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0(void){
_start:
{
lean_object* v___x_335_; lean_object* v_dummy_336_; 
v___x_335_ = lean_box(0);
v_dummy_336_ = l_Lean_Expr_sort___override(v___x_335_);
return v_dummy_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(lean_object* v_e_337_, lean_object* v_outer_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_){
_start:
{
lean_object* v_e_347_; 
v_e_347_ = l_Lean_Expr_consumeMData(v_e_337_);
lean_dec_ref(v_e_337_);
switch(lean_obj_tag(v_e_347_))
{
case 1:
{
lean_object* v_fvarId_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; 
v_fvarId_348_ = lean_ctor_get(v_e_347_, 0);
lean_inc(v_fvarId_348_);
lean_dec_ref_known(v_e_347_, 1);
v___x_349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_349_, 0, v_fvarId_348_);
lean_ctor_set(v___x_349_, 1, v_outer_338_);
v___x_350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
v___x_351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
return v___x_351_;
}
case 5:
{
lean_object* v___x_352_; 
v___x_352_ = l_Lean_Expr_getAppFn(v_e_347_);
if (lean_obj_tag(v___x_352_) == 4)
{
lean_object* v_declName_353_; lean_object* v_us_354_; lean_object* v___x_355_; lean_object* v_dummy_356_; lean_object* v_nargs_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v_args_361_; uint8_t v_isCtor_363_; lean_object* v_ctorVal_364_; lean_object* v___y_365_; lean_object* v___y_366_; lean_object* v___y_367_; lean_object* v___y_368_; lean_object* v___x_420_; lean_object* v_env_421_; lean_object* v___x_422_; 
v_declName_353_ = lean_ctor_get(v___x_352_, 0);
lean_inc_n(v_declName_353_, 2);
v_us_354_ = lean_ctor_get(v___x_352_, 1);
lean_inc(v_us_354_);
lean_dec_ref_known(v___x_352_, 2);
v___x_355_ = l_Lean_instInhabitedExpr;
v_dummy_356_ = lean_obj_once(&l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0, &l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0_once, _init_l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0);
v_nargs_357_ = l_Lean_Expr_getAppNumArgs(v_e_347_);
lean_inc(v_nargs_357_);
v___x_358_ = lean_mk_array(v_nargs_357_, v_dummy_356_);
v___x_359_ = lean_unsigned_to_nat(1u);
v___x_360_ = lean_nat_sub(v_nargs_357_, v___x_359_);
lean_dec(v_nargs_357_);
v_args_361_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_347_, v___x_358_, v___x_360_);
v___x_420_ = lean_st_ref_get(v_a_342_);
v_env_421_ = lean_ctor_get(v___x_420_, 0);
lean_inc_ref(v_env_421_);
lean_dec(v___x_420_);
v___x_422_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_421_, v_declName_353_);
if (lean_obj_tag(v___x_422_) == 0)
{
lean_object* v___x_423_; 
v___x_423_ = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_declName_353_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
if (lean_obj_tag(v___x_423_) == 0)
{
lean_object* v_a_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_434_; 
v_a_424_ = lean_ctor_get(v___x_423_, 0);
v_isSharedCheck_434_ = !lean_is_exclusive(v___x_423_);
if (v_isSharedCheck_434_ == 0)
{
v___x_426_ = v___x_423_;
v_isShared_427_ = v_isSharedCheck_434_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_a_424_);
lean_dec(v___x_423_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_434_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
if (lean_obj_tag(v_a_424_) == 0)
{
lean_object* v___x_428_; lean_object* v___x_430_; 
lean_dec_ref(v_args_361_);
lean_dec(v_us_354_);
lean_dec(v_outer_338_);
v___x_428_ = lean_box(0);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 0, v___x_428_);
v___x_430_ = v___x_426_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v___x_428_);
v___x_430_ = v_reuseFailAlloc_431_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
return v___x_430_;
}
}
else
{
lean_object* v_val_432_; uint8_t v___x_433_; 
lean_del_object(v___x_426_);
v_val_432_ = lean_ctor_get(v_a_424_, 0);
lean_inc(v_val_432_);
lean_dec_ref_known(v_a_424_, 1);
v___x_433_ = 1;
v_isCtor_363_ = v___x_433_;
v_ctorVal_364_ = v_val_432_;
v___y_365_ = v_a_339_;
v___y_366_ = v_a_340_;
v___y_367_ = v_a_341_;
v___y_368_ = v_a_342_;
goto v___jp_362_;
}
}
}
else
{
lean_object* v_a_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_442_; 
lean_dec_ref(v_args_361_);
lean_dec(v_us_354_);
lean_dec(v_outer_338_);
v_a_435_ = lean_ctor_get(v___x_423_, 0);
v_isSharedCheck_442_ = !lean_is_exclusive(v___x_423_);
if (v_isSharedCheck_442_ == 0)
{
v___x_437_ = v___x_423_;
v_isShared_438_ = v_isSharedCheck_442_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_a_435_);
lean_dec(v___x_423_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_442_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v___x_440_; 
if (v_isShared_438_ == 0)
{
v___x_440_ = v___x_437_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v_a_435_);
v___x_440_ = v_reuseFailAlloc_441_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
return v___x_440_;
}
}
}
}
else
{
lean_object* v_val_443_; lean_object* v_ctorName_444_; lean_object* v___x_445_; 
lean_dec(v_declName_353_);
v_val_443_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_val_443_);
lean_dec_ref_known(v___x_422_, 1);
v_ctorName_444_ = lean_ctor_get(v_val_443_, 0);
lean_inc(v_ctorName_444_);
lean_dec(v_val_443_);
v___x_445_ = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_ctorName_444_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
if (lean_obj_tag(v___x_445_) == 0)
{
lean_object* v_a_446_; lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_456_; 
v_a_446_ = lean_ctor_get(v___x_445_, 0);
v_isSharedCheck_456_ = !lean_is_exclusive(v___x_445_);
if (v_isSharedCheck_456_ == 0)
{
v___x_448_ = v___x_445_;
v_isShared_449_ = v_isSharedCheck_456_;
goto v_resetjp_447_;
}
else
{
lean_inc(v_a_446_);
lean_dec(v___x_445_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_456_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
if (lean_obj_tag(v_a_446_) == 0)
{
lean_object* v___x_450_; lean_object* v___x_452_; 
lean_dec_ref(v_args_361_);
lean_dec(v_us_354_);
lean_dec(v_outer_338_);
v___x_450_ = lean_box(0);
if (v_isShared_449_ == 0)
{
lean_ctor_set(v___x_448_, 0, v___x_450_);
v___x_452_ = v___x_448_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v___x_450_);
v___x_452_ = v_reuseFailAlloc_453_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
return v___x_452_;
}
}
else
{
lean_object* v_val_454_; uint8_t v___x_455_; 
lean_del_object(v___x_448_);
v_val_454_ = lean_ctor_get(v_a_446_, 0);
lean_inc(v_val_454_);
lean_dec_ref_known(v_a_446_, 1);
v___x_455_ = 0;
v_isCtor_363_ = v___x_455_;
v_ctorVal_364_ = v_val_454_;
v___y_365_ = v_a_339_;
v___y_366_ = v_a_340_;
v___y_367_ = v_a_341_;
v___y_368_ = v_a_342_;
goto v___jp_362_;
}
}
}
else
{
lean_object* v_a_457_; lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_464_; 
lean_dec_ref(v_args_361_);
lean_dec(v_us_354_);
lean_dec(v_outer_338_);
v_a_457_ = lean_ctor_get(v___x_445_, 0);
v_isSharedCheck_464_ = !lean_is_exclusive(v___x_445_);
if (v_isSharedCheck_464_ == 0)
{
v___x_459_ = v___x_445_;
v_isShared_460_ = v_isSharedCheck_464_;
goto v_resetjp_458_;
}
else
{
lean_inc(v_a_457_);
lean_dec(v___x_445_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_464_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
lean_object* v___x_462_; 
if (v_isShared_460_ == 0)
{
v___x_462_ = v___x_459_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v_a_457_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
}
}
v___jp_362_:
{
lean_object* v_induct_369_; lean_object* v_numParams_370_; lean_object* v___x_371_; lean_object* v___x_372_; uint8_t v___x_373_; 
v_induct_369_ = lean_ctor_get(v_ctorVal_364_, 1);
lean_inc(v_induct_369_);
v_numParams_370_ = lean_ctor_get(v_ctorVal_364_, 3);
lean_inc(v_numParams_370_);
lean_dec_ref(v_ctorVal_364_);
v___x_371_ = lean_array_get_size(v_args_361_);
v___x_372_ = lean_nat_add(v_numParams_370_, v___x_359_);
lean_dec(v_numParams_370_);
v___x_373_ = lean_nat_dec_eq(v___x_371_, v___x_372_);
lean_dec(v___x_372_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; lean_object* v___x_375_; 
lean_dec(v_induct_369_);
lean_dec_ref(v_args_361_);
lean_dec(v_us_354_);
lean_dec(v_outer_338_);
v___x_374_ = lean_box(0);
v___x_375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
return v___x_375_;
}
else
{
lean_object* v___x_376_; 
v___x_376_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_induct_369_, v___y_368_);
if (lean_obj_tag(v___x_376_) == 0)
{
lean_object* v_a_377_; lean_object* v___x_379_; uint8_t v_isShared_380_; uint8_t v_isSharedCheck_411_; 
v_a_377_ = lean_ctor_get(v___x_376_, 0);
v_isSharedCheck_411_ = !lean_is_exclusive(v___x_376_);
if (v_isSharedCheck_411_ == 0)
{
v___x_379_ = v___x_376_;
v_isShared_380_ = v_isSharedCheck_411_;
goto v_resetjp_378_;
}
else
{
lean_inc(v_a_377_);
lean_dec(v___x_376_);
v___x_379_ = lean_box(0);
v_isShared_380_ = v_isSharedCheck_411_;
goto v_resetjp_378_;
}
v_resetjp_378_:
{
if (lean_obj_tag(v_a_377_) == 0)
{
lean_object* v___x_381_; lean_object* v___x_383_; 
lean_dec_ref(v_args_361_);
lean_dec(v_us_354_);
lean_dec(v_outer_338_);
v___x_381_ = lean_box(0);
if (v_isShared_380_ == 0)
{
lean_ctor_set(v___x_379_, 0, v___x_381_);
v___x_383_ = v___x_379_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v___x_381_);
v___x_383_ = v_reuseFailAlloc_384_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
return v___x_383_;
}
}
else
{
lean_object* v_val_385_; lean_object* v_numParams_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
lean_del_object(v___x_379_);
v_val_385_ = lean_ctor_get(v_a_377_, 0);
lean_inc(v_val_385_);
lean_dec_ref_known(v_a_377_, 1);
v_numParams_386_ = lean_ctor_get(v_val_385_, 3);
lean_inc_n(v_numParams_386_, 2);
v___x_387_ = lean_unsigned_to_nat(0u);
v___x_388_ = l_Array_extract___redArg(v_args_361_, v___x_387_, v_numParams_386_);
v___x_389_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v_isCtor_363_, v_val_385_, v_us_354_, v___x_388_, v___y_365_, v___y_366_, v___y_367_, v___y_368_);
if (lean_obj_tag(v___x_389_) == 0)
{
lean_object* v_a_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_402_; 
v_a_390_ = lean_ctor_get(v___x_389_, 0);
v_isSharedCheck_402_ = !lean_is_exclusive(v___x_389_);
if (v_isSharedCheck_402_ == 0)
{
v___x_392_ = v___x_389_;
v_isShared_393_ = v_isSharedCheck_402_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_a_390_);
lean_dec(v___x_389_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_402_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
if (lean_obj_tag(v_a_390_) == 0)
{
lean_object* v___x_394_; lean_object* v___x_396_; 
lean_dec(v_numParams_386_);
lean_dec_ref(v_args_361_);
lean_dec(v_outer_338_);
v___x_394_ = lean_box(0);
if (v_isShared_393_ == 0)
{
lean_ctor_set(v___x_392_, 0, v___x_394_);
v___x_396_ = v___x_392_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v___x_394_);
v___x_396_ = v_reuseFailAlloc_397_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
return v___x_396_;
}
}
else
{
lean_object* v_val_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
lean_del_object(v___x_392_);
v_val_398_ = lean_ctor_get(v_a_390_, 0);
lean_inc(v_val_398_);
lean_dec_ref_known(v_a_390_, 1);
v___x_399_ = lean_array_get(v___x_355_, v_args_361_, v_numParams_386_);
lean_dec(v_numParams_386_);
lean_dec_ref(v_args_361_);
v___x_400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_400_, 0, v_val_398_);
lean_ctor_set(v___x_400_, 1, v_outer_338_);
v_e_337_ = v___x_399_;
v_outer_338_ = v___x_400_;
v_a_339_ = v___y_365_;
v_a_340_ = v___y_366_;
v_a_341_ = v___y_367_;
v_a_342_ = v___y_368_;
goto _start;
}
}
}
else
{
lean_object* v_a_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_410_; 
lean_dec(v_numParams_386_);
lean_dec_ref(v_args_361_);
lean_dec(v_outer_338_);
v_a_403_ = lean_ctor_get(v___x_389_, 0);
v_isSharedCheck_410_ = !lean_is_exclusive(v___x_389_);
if (v_isSharedCheck_410_ == 0)
{
v___x_405_ = v___x_389_;
v_isShared_406_ = v_isSharedCheck_410_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_a_403_);
lean_dec(v___x_389_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_410_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v___x_408_; 
if (v_isShared_406_ == 0)
{
v___x_408_ = v___x_405_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v_a_403_);
v___x_408_ = v_reuseFailAlloc_409_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
return v___x_408_;
}
}
}
}
}
}
else
{
lean_object* v_a_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_419_; 
lean_dec_ref(v_args_361_);
lean_dec(v_us_354_);
lean_dec(v_outer_338_);
v_a_412_ = lean_ctor_get(v___x_376_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v___x_376_);
if (v_isSharedCheck_419_ == 0)
{
v___x_414_ = v___x_376_;
v_isShared_415_ = v_isSharedCheck_419_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_a_412_);
lean_dec(v___x_376_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_419_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v___x_417_; 
if (v_isShared_415_ == 0)
{
v___x_417_ = v___x_414_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v_a_412_);
v___x_417_ = v_reuseFailAlloc_418_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
return v___x_417_;
}
}
}
}
}
}
else
{
lean_object* v___x_465_; lean_object* v___x_466_; 
lean_dec_ref(v___x_352_);
lean_dec_ref_known(v_e_347_, 2);
lean_dec(v_outer_338_);
v___x_465_ = lean_box(0);
v___x_466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_466_, 0, v___x_465_);
return v___x_466_;
}
}
case 11:
{
lean_object* v_typeName_467_; lean_object* v_idx_468_; lean_object* v_struct_469_; lean_object* v___x_470_; uint8_t v___x_471_; 
v_typeName_467_ = lean_ctor_get(v_e_347_, 0);
lean_inc(v_typeName_467_);
v_idx_468_ = lean_ctor_get(v_e_347_, 1);
lean_inc(v_idx_468_);
v_struct_469_ = lean_ctor_get(v_e_347_, 2);
lean_inc_ref(v_struct_469_);
lean_dec_ref_known(v_e_347_, 3);
v___x_470_ = lean_unsigned_to_nat(0u);
v___x_471_ = lean_nat_dec_eq(v_idx_468_, v___x_470_);
lean_dec(v_idx_468_);
if (v___x_471_ == 0)
{
lean_dec_ref(v_struct_469_);
lean_dec(v_typeName_467_);
lean_dec(v_outer_338_);
goto v___jp_344_;
}
else
{
lean_object* v___x_472_; 
lean_inc(v_typeName_467_);
v___x_472_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_typeName_467_, v_a_342_);
if (lean_obj_tag(v___x_472_) == 0)
{
lean_object* v_a_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_546_; 
v_a_473_ = lean_ctor_get(v___x_472_, 0);
v_isSharedCheck_546_ = !lean_is_exclusive(v___x_472_);
if (v_isSharedCheck_546_ == 0)
{
v___x_475_ = v___x_472_;
v_isShared_476_ = v_isSharedCheck_546_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_a_473_);
lean_dec(v___x_472_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_546_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
if (lean_obj_tag(v_a_473_) == 0)
{
lean_object* v___x_477_; lean_object* v___x_479_; 
lean_dec_ref(v_struct_469_);
lean_dec(v_typeName_467_);
lean_dec(v_outer_338_);
v___x_477_ = lean_box(0);
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 0, v___x_477_);
v___x_479_ = v___x_475_;
goto v_reusejp_478_;
}
else
{
lean_object* v_reuseFailAlloc_480_; 
v_reuseFailAlloc_480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_480_, 0, v___x_477_);
v___x_479_ = v_reuseFailAlloc_480_;
goto v_reusejp_478_;
}
v_reusejp_478_:
{
return v___x_479_;
}
}
else
{
lean_object* v_val_481_; lean_object* v___x_482_; 
lean_del_object(v___x_475_);
v_val_481_ = lean_ctor_get(v_a_473_, 0);
lean_inc(v_val_481_);
lean_dec_ref_known(v_a_473_, 1);
lean_inc(v_a_342_);
lean_inc_ref(v_a_341_);
lean_inc(v_a_340_);
lean_inc_ref(v_a_339_);
lean_inc_ref(v_struct_469_);
v___x_482_ = lean_infer_type(v_struct_469_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
if (lean_obj_tag(v___x_482_) == 0)
{
lean_object* v_a_483_; lean_object* v___x_484_; 
v_a_483_ = lean_ctor_get(v___x_482_, 0);
lean_inc(v_a_483_);
lean_dec_ref_known(v___x_482_, 1);
v___x_484_ = l_Lean_Meta_whnfD(v_a_483_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
if (lean_obj_tag(v___x_484_) == 0)
{
lean_object* v_a_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_529_; 
v_a_485_ = lean_ctor_get(v___x_484_, 0);
v_isSharedCheck_529_ = !lean_is_exclusive(v___x_484_);
if (v_isSharedCheck_529_ == 0)
{
v___x_487_ = v___x_484_;
v_isShared_488_ = v_isSharedCheck_529_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_a_485_);
lean_dec(v___x_484_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_529_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___x_489_; 
v___x_489_ = l_Lean_Expr_getAppFn(v_a_485_);
if (lean_obj_tag(v___x_489_) == 4)
{
lean_object* v_declName_490_; lean_object* v_us_491_; uint8_t v___x_492_; 
v_declName_490_ = lean_ctor_get(v___x_489_, 0);
lean_inc(v_declName_490_);
v_us_491_ = lean_ctor_get(v___x_489_, 1);
lean_inc(v_us_491_);
lean_dec_ref_known(v___x_489_, 2);
v___x_492_ = lean_name_eq(v_declName_490_, v_typeName_467_);
lean_dec(v_typeName_467_);
lean_dec(v_declName_490_);
if (v___x_492_ == 0)
{
lean_object* v___x_493_; lean_object* v___x_495_; 
lean_dec(v_us_491_);
lean_dec(v_a_485_);
lean_dec(v_val_481_);
lean_dec_ref(v_struct_469_);
lean_dec(v_outer_338_);
v___x_493_ = lean_box(0);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 0, v___x_493_);
v___x_495_ = v___x_487_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_496_; 
v_reuseFailAlloc_496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_496_, 0, v___x_493_);
v___x_495_ = v_reuseFailAlloc_496_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
return v___x_495_;
}
}
else
{
uint8_t v___x_497_; lean_object* v_dummy_498_; lean_object* v_nargs_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
lean_del_object(v___x_487_);
v___x_497_ = 0;
v_dummy_498_ = lean_obj_once(&l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0, &l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0_once, _init_l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0);
v_nargs_499_ = l_Lean_Expr_getAppNumArgs(v_a_485_);
lean_inc(v_nargs_499_);
v___x_500_ = lean_mk_array(v_nargs_499_, v_dummy_498_);
v___x_501_ = lean_unsigned_to_nat(1u);
v___x_502_ = lean_nat_sub(v_nargs_499_, v___x_501_);
lean_dec(v_nargs_499_);
v___x_503_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_485_, v___x_500_, v___x_502_);
v___x_504_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v___x_497_, v_val_481_, v_us_491_, v___x_503_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
if (lean_obj_tag(v___x_504_) == 0)
{
lean_object* v_a_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_516_; 
v_a_505_ = lean_ctor_get(v___x_504_, 0);
v_isSharedCheck_516_ = !lean_is_exclusive(v___x_504_);
if (v_isSharedCheck_516_ == 0)
{
v___x_507_ = v___x_504_;
v_isShared_508_ = v_isSharedCheck_516_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_a_505_);
lean_dec(v___x_504_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_516_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
if (lean_obj_tag(v_a_505_) == 0)
{
lean_object* v___x_509_; lean_object* v___x_511_; 
lean_dec_ref(v_struct_469_);
lean_dec(v_outer_338_);
v___x_509_ = lean_box(0);
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 0, v___x_509_);
v___x_511_ = v___x_507_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v___x_509_);
v___x_511_ = v_reuseFailAlloc_512_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
return v___x_511_;
}
}
else
{
lean_object* v_val_513_; lean_object* v___x_514_; 
lean_del_object(v___x_507_);
v_val_513_ = lean_ctor_get(v_a_505_, 0);
lean_inc(v_val_513_);
lean_dec_ref_known(v_a_505_, 1);
v___x_514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_514_, 0, v_val_513_);
lean_ctor_set(v___x_514_, 1, v_outer_338_);
v_e_337_ = v_struct_469_;
v_outer_338_ = v___x_514_;
goto _start;
}
}
}
else
{
lean_object* v_a_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_524_; 
lean_dec_ref(v_struct_469_);
lean_dec(v_outer_338_);
v_a_517_ = lean_ctor_get(v___x_504_, 0);
v_isSharedCheck_524_ = !lean_is_exclusive(v___x_504_);
if (v_isSharedCheck_524_ == 0)
{
v___x_519_ = v___x_504_;
v_isShared_520_ = v_isSharedCheck_524_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_a_517_);
lean_dec(v___x_504_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_524_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v___x_522_; 
if (v_isShared_520_ == 0)
{
v___x_522_ = v___x_519_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_523_; 
v_reuseFailAlloc_523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_523_, 0, v_a_517_);
v___x_522_ = v_reuseFailAlloc_523_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
return v___x_522_;
}
}
}
}
}
else
{
lean_object* v___x_525_; lean_object* v___x_527_; 
lean_dec_ref(v___x_489_);
lean_dec(v_a_485_);
lean_dec(v_val_481_);
lean_dec_ref(v_struct_469_);
lean_dec(v_typeName_467_);
lean_dec(v_outer_338_);
v___x_525_ = lean_box(0);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 0, v___x_525_);
v___x_527_ = v___x_487_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_525_);
v___x_527_ = v_reuseFailAlloc_528_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
return v___x_527_;
}
}
}
}
else
{
lean_object* v_a_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_537_; 
lean_dec(v_val_481_);
lean_dec_ref(v_struct_469_);
lean_dec(v_typeName_467_);
lean_dec(v_outer_338_);
v_a_530_ = lean_ctor_get(v___x_484_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_484_);
if (v_isSharedCheck_537_ == 0)
{
v___x_532_ = v___x_484_;
v_isShared_533_ = v_isSharedCheck_537_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_a_530_);
lean_dec(v___x_484_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_537_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_535_; 
if (v_isShared_533_ == 0)
{
v___x_535_ = v___x_532_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_a_530_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
else
{
lean_object* v_a_538_; lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_545_; 
lean_dec(v_val_481_);
lean_dec_ref(v_struct_469_);
lean_dec(v_typeName_467_);
lean_dec(v_outer_338_);
v_a_538_ = lean_ctor_get(v___x_482_, 0);
v_isSharedCheck_545_ = !lean_is_exclusive(v___x_482_);
if (v_isSharedCheck_545_ == 0)
{
v___x_540_ = v___x_482_;
v_isShared_541_ = v_isSharedCheck_545_;
goto v_resetjp_539_;
}
else
{
lean_inc(v_a_538_);
lean_dec(v___x_482_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_545_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
lean_object* v___x_543_; 
if (v_isShared_541_ == 0)
{
v___x_543_ = v___x_540_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v_a_538_);
v___x_543_ = v_reuseFailAlloc_544_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
return v___x_543_;
}
}
}
}
}
}
else
{
lean_object* v_a_547_; lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_554_; 
lean_dec_ref(v_struct_469_);
lean_dec(v_typeName_467_);
lean_dec(v_outer_338_);
v_a_547_ = lean_ctor_get(v___x_472_, 0);
v_isSharedCheck_554_ = !lean_is_exclusive(v___x_472_);
if (v_isSharedCheck_554_ == 0)
{
v___x_549_ = v___x_472_;
v_isShared_550_ = v_isSharedCheck_554_;
goto v_resetjp_548_;
}
else
{
lean_inc(v_a_547_);
lean_dec(v___x_472_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_554_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_552_; 
if (v_isShared_550_ == 0)
{
v___x_552_ = v___x_549_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v_a_547_);
v___x_552_ = v_reuseFailAlloc_553_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
return v___x_552_;
}
}
}
}
}
default: 
{
lean_dec_ref(v_e_347_);
lean_dec(v_outer_338_);
goto v___jp_344_;
}
}
v___jp_344_:
{
lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_345_ = lean_box(0);
v___x_346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_346_, 0, v___x_345_);
return v___x_346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___boxed(lean_object* v_e_555_, lean_object* v_outer_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_){
_start:
{
lean_object* v_res_562_; 
v_res_562_ = l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(v_e_555_, v_outer_556_, v_a_557_, v_a_558_, v_a_559_, v_a_560_);
lean_dec(v_a_560_);
lean_dec_ref(v_a_559_);
lean_dec(v_a_558_);
lean_dec_ref(v_a_557_);
return v_res_562_;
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
