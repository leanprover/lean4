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
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_isClass(lean_object*, lean_object*);
lean_object* l_Lean_getNonRecStructureCtor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_67_) == 1)
{
lean_object* v_val_68_; lean_object* v_numFields_69_; lean_object* v___x_70_; uint8_t v___x_71_; 
v_val_68_ = lean_ctor_get(v___x_67_, 0);
v_numFields_69_ = lean_ctor_get(v_val_68_, 4);
v___x_70_ = lean_unsigned_to_nat(1u);
v___x_71_ = lean_nat_dec_eq(v_numFields_69_, v___x_70_);
if (v___x_71_ == 0)
{
lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_79_; 
v_isSharedCheck_79_ = !lean_is_exclusive(v___x_67_);
if (v_isSharedCheck_79_ == 0)
{
lean_object* v_unused_80_; 
v_unused_80_ = lean_ctor_get(v___x_67_, 0);
lean_dec(v_unused_80_);
v___x_73_ = v___x_67_;
v_isShared_74_ = v_isSharedCheck_79_;
goto v_resetjp_72_;
}
else
{
lean_dec(v___x_67_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_79_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v___x_75_; lean_object* v___x_77_; 
v___x_75_ = lean_box(0);
if (v_isShared_74_ == 0)
{
lean_ctor_set_tag(v___x_73_, 0);
lean_ctor_set(v___x_73_, 0, v___x_75_);
v___x_77_ = v___x_73_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v___x_75_);
v___x_77_ = v_reuseFailAlloc_78_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
return v___x_77_;
}
}
}
else
{
lean_object* v___x_81_; 
v___x_81_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_81_, 0, v___x_67_);
return v___x_81_;
}
}
else
{
lean_object* v___x_82_; lean_object* v___x_83_; 
lean_dec(v___x_67_);
v___x_82_ = lean_box(0);
v___x_83_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_83_, 0, v___x_82_);
return v___x_83_;
}
}
else
{
lean_object* v___x_84_; lean_object* v___x_85_; 
lean_dec_ref(v_env_65_);
lean_dec(v_structName_61_);
v___x_84_ = lean_box(0);
v___x_85_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
return v___x_85_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg___boxed(lean_object* v_structName_86_, lean_object* v_a_87_, lean_object* v_a_88_){
_start:
{
lean_object* v_res_89_; 
v_res_89_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_structName_86_, v_a_87_);
lean_dec(v_a_87_);
return v_res_89_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f(lean_object* v_structName_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_structName_90_, v_a_92_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___boxed(lean_object* v_structName_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
lean_object* v_res_99_; 
v_res_99_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f(v_structName_95_, v_a_96_, v_a_97_);
lean_dec(v_a_97_);
lean_dec_ref(v_a_96_);
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(uint8_t v_isCtor_100_, lean_object* v_ctorVal_101_, lean_object* v_us_102_, lean_object* v_params_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
lean_object* v_toConstantVal_113_; lean_object* v_induct_114_; lean_object* v_numParams_115_; lean_object* v___x_116_; uint8_t v___x_117_; 
v_toConstantVal_113_ = lean_ctor_get(v_ctorVal_101_, 0);
v_induct_114_ = lean_ctor_get(v_ctorVal_101_, 1);
v_numParams_115_ = lean_ctor_get(v_ctorVal_101_, 3);
v___x_116_ = lean_array_get_size(v_params_103_);
v___x_117_ = lean_nat_dec_eq(v_numParams_115_, v___x_116_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; lean_object* v___x_119_; 
lean_dec_ref(v_params_103_);
lean_dec(v_us_102_);
lean_dec_ref(v_ctorVal_101_);
v___x_118_ = lean_box(0);
v___x_119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
return v___x_119_;
}
else
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; 
lean_inc(v_us_102_);
lean_inc(v_induct_114_);
v___x_120_ = l_Lean_Expr_const___override(v_induct_114_, v_us_102_);
v___x_121_ = l_Lean_mkAppN(v___x_120_, v_params_103_);
v___x_122_ = l_Lean_Meta_isProp(v___x_121_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
if (lean_obj_tag(v___x_122_) == 0)
{
lean_object* v_a_123_; uint8_t v___x_124_; 
v_a_123_ = lean_ctor_get(v___x_122_, 0);
lean_inc(v_a_123_);
lean_dec_ref_known(v___x_122_, 1);
v___x_124_ = lean_unbox(v_a_123_);
lean_dec(v_a_123_);
if (v___x_124_ == 0)
{
goto v___jp_109_;
}
else
{
lean_object* v_name_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v_name_125_ = lean_ctor_get(v_toConstantVal_113_, 0);
lean_inc(v_us_102_);
lean_inc(v_name_125_);
v___x_126_ = l_Lean_mkConst(v_name_125_, v_us_102_);
lean_inc(v_a_107_);
lean_inc_ref(v_a_106_);
lean_inc(v_a_105_);
lean_inc_ref(v_a_104_);
v___x_127_ = lean_infer_type(v___x_126_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
if (lean_obj_tag(v___x_127_) == 0)
{
lean_object* v_a_128_; lean_object* v___x_129_; 
v_a_128_ = lean_ctor_get(v___x_127_, 0);
lean_inc(v_a_128_);
lean_dec_ref_known(v___x_127_, 1);
v___x_129_ = l_Lean_Meta_instantiateForall(v_a_128_, v_params_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
if (lean_obj_tag(v___x_129_) == 0)
{
lean_object* v_a_130_; lean_object* v___x_131_; 
v_a_130_ = lean_ctor_get(v___x_129_, 0);
lean_inc(v_a_130_);
lean_dec_ref_known(v___x_129_, 1);
v___x_131_ = l_Lean_Meta_whnfD(v_a_130_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
if (lean_obj_tag(v___x_131_) == 0)
{
lean_object* v_a_132_; lean_object* v___x_134_; uint8_t v_isShared_135_; uint8_t v_isSharedCheck_160_; 
v_a_132_ = lean_ctor_get(v___x_131_, 0);
v_isSharedCheck_160_ = !lean_is_exclusive(v___x_131_);
if (v_isSharedCheck_160_ == 0)
{
v___x_134_ = v___x_131_;
v_isShared_135_ = v_isSharedCheck_160_;
goto v_resetjp_133_;
}
else
{
lean_inc(v_a_132_);
lean_dec(v___x_131_);
v___x_134_ = lean_box(0);
v_isShared_135_ = v_isSharedCheck_160_;
goto v_resetjp_133_;
}
v_resetjp_133_:
{
if (lean_obj_tag(v_a_132_) == 7)
{
lean_object* v_binderType_136_; lean_object* v___x_137_; 
lean_del_object(v___x_134_);
v_binderType_136_ = lean_ctor_get(v_a_132_, 1);
lean_inc_ref(v_binderType_136_);
lean_dec_ref_known(v_a_132_, 3);
v___x_137_ = l_Lean_Meta_isProp(v_binderType_136_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
if (lean_obj_tag(v___x_137_) == 0)
{
lean_object* v_a_138_; lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_147_; 
v_a_138_ = lean_ctor_get(v___x_137_, 0);
v_isSharedCheck_147_ = !lean_is_exclusive(v___x_137_);
if (v_isSharedCheck_147_ == 0)
{
v___x_140_ = v___x_137_;
v_isShared_141_ = v_isSharedCheck_147_;
goto v_resetjp_139_;
}
else
{
lean_inc(v_a_138_);
lean_dec(v___x_137_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_147_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
uint8_t v___x_142_; 
v___x_142_ = lean_unbox(v_a_138_);
lean_dec(v_a_138_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; lean_object* v___x_145_; 
lean_dec_ref(v_params_103_);
lean_dec(v_us_102_);
lean_dec_ref(v_ctorVal_101_);
v___x_143_ = lean_box(0);
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 0, v___x_143_);
v___x_145_ = v___x_140_;
goto v_reusejp_144_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v___x_143_);
v___x_145_ = v_reuseFailAlloc_146_;
goto v_reusejp_144_;
}
v_reusejp_144_:
{
return v___x_145_;
}
}
else
{
lean_del_object(v___x_140_);
goto v___jp_109_;
}
}
}
else
{
lean_object* v_a_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_155_; 
lean_dec_ref(v_params_103_);
lean_dec(v_us_102_);
lean_dec_ref(v_ctorVal_101_);
v_a_148_ = lean_ctor_get(v___x_137_, 0);
v_isSharedCheck_155_ = !lean_is_exclusive(v___x_137_);
if (v_isSharedCheck_155_ == 0)
{
v___x_150_ = v___x_137_;
v_isShared_151_ = v_isSharedCheck_155_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_a_148_);
lean_dec(v___x_137_);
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
else
{
lean_object* v___x_156_; lean_object* v___x_158_; 
lean_dec(v_a_132_);
lean_dec_ref(v_params_103_);
lean_dec(v_us_102_);
lean_dec_ref(v_ctorVal_101_);
v___x_156_ = lean_box(0);
if (v_isShared_135_ == 0)
{
lean_ctor_set(v___x_134_, 0, v___x_156_);
v___x_158_ = v___x_134_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v___x_156_);
v___x_158_ = v_reuseFailAlloc_159_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
return v___x_158_;
}
}
}
}
else
{
lean_object* v_a_161_; lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_168_; 
lean_dec_ref(v_params_103_);
lean_dec(v_us_102_);
lean_dec_ref(v_ctorVal_101_);
v_a_161_ = lean_ctor_get(v___x_131_, 0);
v_isSharedCheck_168_ = !lean_is_exclusive(v___x_131_);
if (v_isSharedCheck_168_ == 0)
{
v___x_163_ = v___x_131_;
v_isShared_164_ = v_isSharedCheck_168_;
goto v_resetjp_162_;
}
else
{
lean_inc(v_a_161_);
lean_dec(v___x_131_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_168_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v___x_166_; 
if (v_isShared_164_ == 0)
{
v___x_166_ = v___x_163_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v_a_161_);
v___x_166_ = v_reuseFailAlloc_167_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
return v___x_166_;
}
}
}
}
else
{
lean_object* v_a_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_176_; 
lean_dec_ref(v_params_103_);
lean_dec(v_us_102_);
lean_dec_ref(v_ctorVal_101_);
v_a_169_ = lean_ctor_get(v___x_129_, 0);
v_isSharedCheck_176_ = !lean_is_exclusive(v___x_129_);
if (v_isSharedCheck_176_ == 0)
{
v___x_171_ = v___x_129_;
v_isShared_172_ = v_isSharedCheck_176_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_a_169_);
lean_dec(v___x_129_);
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
else
{
lean_object* v_a_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_184_; 
lean_dec_ref(v_params_103_);
lean_dec(v_us_102_);
lean_dec_ref(v_ctorVal_101_);
v_a_177_ = lean_ctor_get(v___x_127_, 0);
v_isSharedCheck_184_ = !lean_is_exclusive(v___x_127_);
if (v_isSharedCheck_184_ == 0)
{
v___x_179_ = v___x_127_;
v_isShared_180_ = v_isSharedCheck_184_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_a_177_);
lean_dec(v___x_127_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_184_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_182_; 
if (v_isShared_180_ == 0)
{
v___x_182_ = v___x_179_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v_a_177_);
v___x_182_ = v_reuseFailAlloc_183_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
return v___x_182_;
}
}
}
}
}
else
{
lean_object* v_a_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_192_; 
lean_dec_ref(v_params_103_);
lean_dec(v_us_102_);
lean_dec_ref(v_ctorVal_101_);
v_a_185_ = lean_ctor_get(v___x_122_, 0);
v_isSharedCheck_192_ = !lean_is_exclusive(v___x_122_);
if (v_isSharedCheck_192_ == 0)
{
v___x_187_ = v___x_122_;
v_isShared_188_ = v_isSharedCheck_192_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_a_185_);
lean_dec(v___x_122_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_192_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_190_; 
if (v_isShared_188_ == 0)
{
v___x_190_ = v___x_187_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v_a_185_);
v___x_190_ = v_reuseFailAlloc_191_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
return v___x_190_;
}
}
}
}
v___jp_109_:
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v___x_110_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_110_, 0, v_ctorVal_101_);
lean_ctor_set(v___x_110_, 1, v_us_102_);
lean_ctor_set(v___x_110_, 2, v_params_103_);
lean_ctor_set_uint8(v___x_110_, sizeof(void*)*3, v_isCtor_100_);
v___x_111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
v___x_112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_112_, 0, v___x_111_);
return v___x_112_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f___boxed(lean_object* v_isCtor_193_, lean_object* v_ctorVal_194_, lean_object* v_us_195_, lean_object* v_params_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_){
_start:
{
uint8_t v_isCtor_boxed_202_; lean_object* v_res_203_; 
v_isCtor_boxed_202_ = lean_unbox(v_isCtor_193_);
v_res_203_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v_isCtor_boxed_202_, v_ctorVal_194_, v_us_195_, v_params_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
return v_res_203_;
}
}
static lean_object* _init_l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_204_; 
v___x_204_ = l_instMonadEIO___redArg();
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(lean_object* v_msg_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v_toApplicative_217_; lean_object* v___x_219_; uint8_t v_isShared_220_; uint8_t v_isSharedCheck_278_; 
v___x_215_ = lean_obj_once(&l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0, &l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__0);
v___x_216_ = l_StateRefT_x27_instMonad___redArg(v___x_215_);
v_toApplicative_217_ = lean_ctor_get(v___x_216_, 0);
v_isSharedCheck_278_ = !lean_is_exclusive(v___x_216_);
if (v_isSharedCheck_278_ == 0)
{
lean_object* v_unused_279_; 
v_unused_279_ = lean_ctor_get(v___x_216_, 1);
lean_dec(v_unused_279_);
v___x_219_ = v___x_216_;
v_isShared_220_ = v_isSharedCheck_278_;
goto v_resetjp_218_;
}
else
{
lean_inc(v_toApplicative_217_);
lean_dec(v___x_216_);
v___x_219_ = lean_box(0);
v_isShared_220_ = v_isSharedCheck_278_;
goto v_resetjp_218_;
}
v_resetjp_218_:
{
lean_object* v_toFunctor_221_; lean_object* v_toSeq_222_; lean_object* v_toSeqLeft_223_; lean_object* v_toSeqRight_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_276_; 
v_toFunctor_221_ = lean_ctor_get(v_toApplicative_217_, 0);
v_toSeq_222_ = lean_ctor_get(v_toApplicative_217_, 2);
v_toSeqLeft_223_ = lean_ctor_get(v_toApplicative_217_, 3);
v_toSeqRight_224_ = lean_ctor_get(v_toApplicative_217_, 4);
v_isSharedCheck_276_ = !lean_is_exclusive(v_toApplicative_217_);
if (v_isSharedCheck_276_ == 0)
{
lean_object* v_unused_277_; 
v_unused_277_ = lean_ctor_get(v_toApplicative_217_, 1);
lean_dec(v_unused_277_);
v___x_226_ = v_toApplicative_217_;
v_isShared_227_ = v_isSharedCheck_276_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_toSeqRight_224_);
lean_inc(v_toSeqLeft_223_);
lean_inc(v_toSeq_222_);
lean_inc(v_toFunctor_221_);
lean_dec(v_toApplicative_217_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_276_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v___f_228_; lean_object* v___f_229_; lean_object* v___f_230_; lean_object* v___f_231_; lean_object* v___x_232_; lean_object* v___f_233_; lean_object* v___f_234_; lean_object* v___f_235_; lean_object* v___x_237_; 
v___f_228_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__1));
v___f_229_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_221_);
v___f_230_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_230_, 0, v_toFunctor_221_);
v___f_231_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_231_, 0, v_toFunctor_221_);
v___x_232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_232_, 0, v___f_230_);
lean_ctor_set(v___x_232_, 1, v___f_231_);
v___f_233_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_233_, 0, v_toSeqRight_224_);
v___f_234_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_234_, 0, v_toSeqLeft_223_);
v___f_235_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_235_, 0, v_toSeq_222_);
if (v_isShared_227_ == 0)
{
lean_ctor_set(v___x_226_, 4, v___f_233_);
lean_ctor_set(v___x_226_, 3, v___f_234_);
lean_ctor_set(v___x_226_, 2, v___f_235_);
lean_ctor_set(v___x_226_, 1, v___f_228_);
lean_ctor_set(v___x_226_, 0, v___x_232_);
v___x_237_ = v___x_226_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_275_; 
v_reuseFailAlloc_275_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_275_, 0, v___x_232_);
lean_ctor_set(v_reuseFailAlloc_275_, 1, v___f_228_);
lean_ctor_set(v_reuseFailAlloc_275_, 2, v___f_235_);
lean_ctor_set(v_reuseFailAlloc_275_, 3, v___f_234_);
lean_ctor_set(v_reuseFailAlloc_275_, 4, v___f_233_);
v___x_237_ = v_reuseFailAlloc_275_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
lean_object* v___x_239_; 
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 1, v___f_229_);
lean_ctor_set(v___x_219_, 0, v___x_237_);
v___x_239_ = v___x_219_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v___x_237_);
lean_ctor_set(v_reuseFailAlloc_274_, 1, v___f_229_);
v___x_239_ = v_reuseFailAlloc_274_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
lean_object* v___x_240_; lean_object* v_toApplicative_241_; lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_272_; 
v___x_240_ = l_StateRefT_x27_instMonad___redArg(v___x_239_);
v_toApplicative_241_ = lean_ctor_get(v___x_240_, 0);
v_isSharedCheck_272_ = !lean_is_exclusive(v___x_240_);
if (v_isSharedCheck_272_ == 0)
{
lean_object* v_unused_273_; 
v_unused_273_ = lean_ctor_get(v___x_240_, 1);
lean_dec(v_unused_273_);
v___x_243_ = v___x_240_;
v_isShared_244_ = v_isSharedCheck_272_;
goto v_resetjp_242_;
}
else
{
lean_inc(v_toApplicative_241_);
lean_dec(v___x_240_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_272_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
lean_object* v_toFunctor_245_; lean_object* v_toSeq_246_; lean_object* v_toSeqLeft_247_; lean_object* v_toSeqRight_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_270_; 
v_toFunctor_245_ = lean_ctor_get(v_toApplicative_241_, 0);
v_toSeq_246_ = lean_ctor_get(v_toApplicative_241_, 2);
v_toSeqLeft_247_ = lean_ctor_get(v_toApplicative_241_, 3);
v_toSeqRight_248_ = lean_ctor_get(v_toApplicative_241_, 4);
v_isSharedCheck_270_ = !lean_is_exclusive(v_toApplicative_241_);
if (v_isSharedCheck_270_ == 0)
{
lean_object* v_unused_271_; 
v_unused_271_ = lean_ctor_get(v_toApplicative_241_, 1);
lean_dec(v_unused_271_);
v___x_250_ = v_toApplicative_241_;
v_isShared_251_ = v_isSharedCheck_270_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_toSeqRight_248_);
lean_inc(v_toSeqLeft_247_);
lean_inc(v_toSeq_246_);
lean_inc(v_toFunctor_245_);
lean_dec(v_toApplicative_241_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_270_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v___f_252_; lean_object* v___f_253_; lean_object* v___f_254_; lean_object* v___f_255_; lean_object* v___x_256_; lean_object* v___f_257_; lean_object* v___f_258_; lean_object* v___f_259_; lean_object* v___x_261_; 
v___f_252_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__3));
v___f_253_ = ((lean_object*)(l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___closed__4));
lean_inc_ref(v_toFunctor_245_);
v___f_254_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_254_, 0, v_toFunctor_245_);
v___f_255_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_255_, 0, v_toFunctor_245_);
v___x_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_256_, 0, v___f_254_);
lean_ctor_set(v___x_256_, 1, v___f_255_);
v___f_257_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_257_, 0, v_toSeqRight_248_);
v___f_258_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_258_, 0, v_toSeqLeft_247_);
v___f_259_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_259_, 0, v_toSeq_246_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 4, v___f_257_);
lean_ctor_set(v___x_250_, 3, v___f_258_);
lean_ctor_set(v___x_250_, 2, v___f_259_);
lean_ctor_set(v___x_250_, 1, v___f_252_);
lean_ctor_set(v___x_250_, 0, v___x_256_);
v___x_261_ = v___x_250_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v___x_256_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v___f_252_);
lean_ctor_set(v_reuseFailAlloc_269_, 2, v___f_259_);
lean_ctor_set(v_reuseFailAlloc_269_, 3, v___f_258_);
lean_ctor_set(v_reuseFailAlloc_269_, 4, v___f_257_);
v___x_261_ = v_reuseFailAlloc_269_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
lean_object* v___x_263_; 
if (v_isShared_244_ == 0)
{
lean_ctor_set(v___x_243_, 1, v___f_253_);
lean_ctor_set(v___x_243_, 0, v___x_261_);
v___x_263_ = v___x_243_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v___x_261_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v___f_253_);
v___x_263_ = v_reuseFailAlloc_268_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_3792__overap_266_; lean_object* v___x_267_; 
v___x_264_ = lean_box(0);
v___x_265_ = l_instInhabitedOfMonad___redArg(v___x_263_, v___x_264_);
v___x_3792__overap_266_ = lean_panic_fn_borrowed(v___x_265_, v_msg_209_);
lean_dec(v___x_265_);
lean_inc(v___y_213_);
lean_inc_ref(v___y_212_);
lean_inc(v___y_211_);
lean_inc_ref(v___y_210_);
v___x_267_ = lean_apply_5(v___x_3792__overap_266_, v___y_210_, v___y_211_, v___y_212_, v___y_213_, lean_box(0));
return v___x_267_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0___boxed(lean_object* v_msg_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_){
_start:
{
lean_object* v_res_286_; 
v_res_286_ = l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(v_msg_280_, v___y_281_, v___y_282_, v___y_283_, v___y_284_);
lean_dec(v___y_284_);
lean_dec_ref(v___y_283_);
lean_dec(v___y_282_);
lean_dec_ref(v___y_281_);
return v_res_286_;
}
}
static lean_object* _init_l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_290_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__2));
v___x_291_ = lean_unsigned_to_nat(11u);
v___x_292_ = lean_unsigned_to_nat(122u);
v___x_293_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__1));
v___x_294_ = ((lean_object*)(l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__0));
v___x_295_ = l_mkPanicMessageWithDecl(v___x_294_, v___x_293_, v___x_292_, v___x_291_, v___x_290_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(lean_object* v_constName_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_){
_start:
{
lean_object* v___x_302_; lean_object* v_env_306_; uint8_t v___x_307_; lean_object* v___x_308_; 
v___x_302_ = lean_st_ref_get(v___y_300_);
v_env_306_ = lean_ctor_get(v___x_302_, 0);
lean_inc_ref(v_env_306_);
lean_dec(v___x_302_);
v___x_307_ = 0;
v___x_308_ = l_Lean_Environment_findAsync_x3f(v_env_306_, v_constName_296_, v___x_307_);
if (lean_obj_tag(v___x_308_) == 1)
{
lean_object* v_val_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_328_; 
v_val_309_ = lean_ctor_get(v___x_308_, 0);
v_isSharedCheck_328_ = !lean_is_exclusive(v___x_308_);
if (v_isSharedCheck_328_ == 0)
{
v___x_311_ = v___x_308_;
v_isShared_312_ = v_isSharedCheck_328_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_val_309_);
lean_dec(v___x_308_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_328_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
uint8_t v_kind_313_; 
v_kind_313_ = lean_ctor_get_uint8(v_val_309_, sizeof(void*)*3);
if (v_kind_313_ == 6)
{
lean_object* v___x_314_; 
v___x_314_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_309_);
if (lean_obj_tag(v___x_314_) == 6)
{
lean_object* v_val_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_325_; 
v_val_315_ = lean_ctor_get(v___x_314_, 0);
v_isSharedCheck_325_ = !lean_is_exclusive(v___x_314_);
if (v_isSharedCheck_325_ == 0)
{
v___x_317_ = v___x_314_;
v_isShared_318_ = v_isSharedCheck_325_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_val_315_);
lean_dec(v___x_314_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_325_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_320_; 
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 0, v_val_315_);
v___x_320_ = v___x_311_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v_val_315_);
v___x_320_ = v_reuseFailAlloc_324_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
lean_object* v___x_322_; 
if (v_isShared_318_ == 0)
{
lean_ctor_set_tag(v___x_317_, 0);
lean_ctor_set(v___x_317_, 0, v___x_320_);
v___x_322_ = v___x_317_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v___x_320_);
v___x_322_ = v_reuseFailAlloc_323_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
return v___x_322_;
}
}
}
}
else
{
lean_object* v___x_326_; lean_object* v___x_327_; 
lean_dec_ref(v___x_314_);
lean_del_object(v___x_311_);
v___x_326_ = lean_obj_once(&l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3, &l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3_once, _init_l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___closed__3);
v___x_327_ = l_panic___at___00Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0_spec__0(v___x_326_, v___y_297_, v___y_298_, v___y_299_, v___y_300_);
return v___x_327_;
}
}
else
{
lean_del_object(v___x_311_);
lean_dec(v_val_309_);
goto v___jp_303_;
}
}
}
else
{
lean_dec(v___x_308_);
goto v___jp_303_;
}
v___jp_303_:
{
lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_304_ = lean_box(0);
v___x_305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_305_, 0, v___x_304_);
return v___x_305_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0___boxed(lean_object* v_constName_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_constName_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_);
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
return v_res_335_;
}
}
static lean_object* _init_l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0(void){
_start:
{
lean_object* v___x_336_; lean_object* v_dummy_337_; 
v___x_336_ = lean_box(0);
v_dummy_337_ = l_Lean_Expr_sort___override(v___x_336_);
return v_dummy_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(lean_object* v_e_338_, lean_object* v_outer_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
lean_object* v_e_348_; 
v_e_348_ = l_Lean_Expr_consumeMData(v_e_338_);
lean_dec_ref(v_e_338_);
switch(lean_obj_tag(v_e_348_))
{
case 1:
{
lean_object* v_fvarId_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v_fvarId_349_ = lean_ctor_get(v_e_348_, 0);
lean_inc(v_fvarId_349_);
lean_dec_ref_known(v_e_348_, 1);
v___x_350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_350_, 0, v_fvarId_349_);
lean_ctor_set(v___x_350_, 1, v_outer_339_);
v___x_351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
v___x_352_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
return v___x_352_;
}
case 11:
{
lean_object* v_typeName_353_; lean_object* v_idx_354_; lean_object* v_struct_355_; lean_object* v___x_356_; uint8_t v___x_357_; 
v_typeName_353_ = lean_ctor_get(v_e_348_, 0);
lean_inc(v_typeName_353_);
v_idx_354_ = lean_ctor_get(v_e_348_, 1);
lean_inc(v_idx_354_);
v_struct_355_ = lean_ctor_get(v_e_348_, 2);
lean_inc_ref(v_struct_355_);
lean_dec_ref_known(v_e_348_, 3);
v___x_356_ = lean_unsigned_to_nat(0u);
v___x_357_ = lean_nat_dec_eq(v_idx_354_, v___x_356_);
lean_dec(v_idx_354_);
if (v___x_357_ == 0)
{
lean_dec_ref(v_struct_355_);
lean_dec(v_typeName_353_);
lean_dec(v_outer_339_);
goto v___jp_345_;
}
else
{
lean_object* v___x_358_; 
lean_inc(v_typeName_353_);
v___x_358_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_typeName_353_, v_a_343_);
if (lean_obj_tag(v___x_358_) == 0)
{
lean_object* v_a_359_; lean_object* v___x_361_; uint8_t v_isShared_362_; uint8_t v_isSharedCheck_432_; 
v_a_359_ = lean_ctor_get(v___x_358_, 0);
v_isSharedCheck_432_ = !lean_is_exclusive(v___x_358_);
if (v_isSharedCheck_432_ == 0)
{
v___x_361_ = v___x_358_;
v_isShared_362_ = v_isSharedCheck_432_;
goto v_resetjp_360_;
}
else
{
lean_inc(v_a_359_);
lean_dec(v___x_358_);
v___x_361_ = lean_box(0);
v_isShared_362_ = v_isSharedCheck_432_;
goto v_resetjp_360_;
}
v_resetjp_360_:
{
if (lean_obj_tag(v_a_359_) == 1)
{
lean_object* v_val_363_; lean_object* v___x_364_; 
lean_del_object(v___x_361_);
v_val_363_ = lean_ctor_get(v_a_359_, 0);
lean_inc(v_val_363_);
lean_dec_ref_known(v_a_359_, 1);
lean_inc(v_a_343_);
lean_inc_ref(v_a_342_);
lean_inc(v_a_341_);
lean_inc_ref(v_a_340_);
lean_inc_ref(v_struct_355_);
v___x_364_ = lean_infer_type(v_struct_355_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
if (lean_obj_tag(v___x_364_) == 0)
{
lean_object* v_a_365_; lean_object* v___x_366_; 
v_a_365_ = lean_ctor_get(v___x_364_, 0);
lean_inc(v_a_365_);
lean_dec_ref_known(v___x_364_, 1);
v___x_366_ = l_Lean_Meta_whnfD(v_a_365_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
if (lean_obj_tag(v___x_366_) == 0)
{
lean_object* v_a_367_; lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_411_; 
v_a_367_ = lean_ctor_get(v___x_366_, 0);
v_isSharedCheck_411_ = !lean_is_exclusive(v___x_366_);
if (v_isSharedCheck_411_ == 0)
{
v___x_369_ = v___x_366_;
v_isShared_370_ = v_isSharedCheck_411_;
goto v_resetjp_368_;
}
else
{
lean_inc(v_a_367_);
lean_dec(v___x_366_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_411_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v___x_371_; 
v___x_371_ = l_Lean_Expr_getAppFn(v_a_367_);
if (lean_obj_tag(v___x_371_) == 4)
{
lean_object* v_declName_372_; lean_object* v_us_373_; uint8_t v___x_374_; 
v_declName_372_ = lean_ctor_get(v___x_371_, 0);
lean_inc(v_declName_372_);
v_us_373_ = lean_ctor_get(v___x_371_, 1);
lean_inc(v_us_373_);
lean_dec_ref_known(v___x_371_, 2);
v___x_374_ = lean_name_eq(v_declName_372_, v_typeName_353_);
lean_dec(v_typeName_353_);
lean_dec(v_declName_372_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; lean_object* v___x_377_; 
lean_dec(v_us_373_);
lean_dec(v_a_367_);
lean_dec(v_val_363_);
lean_dec_ref(v_struct_355_);
lean_dec(v_outer_339_);
v___x_375_ = lean_box(0);
if (v_isShared_370_ == 0)
{
lean_ctor_set(v___x_369_, 0, v___x_375_);
v___x_377_ = v___x_369_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v___x_375_);
v___x_377_ = v_reuseFailAlloc_378_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
return v___x_377_;
}
}
else
{
uint8_t v___x_379_; lean_object* v_dummy_380_; lean_object* v_nargs_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; 
lean_del_object(v___x_369_);
v___x_379_ = 0;
v_dummy_380_ = lean_obj_once(&l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0, &l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0_once, _init_l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0);
v_nargs_381_ = l_Lean_Expr_getAppNumArgs(v_a_367_);
lean_inc(v_nargs_381_);
v___x_382_ = lean_mk_array(v_nargs_381_, v_dummy_380_);
v___x_383_ = lean_unsigned_to_nat(1u);
v___x_384_ = lean_nat_sub(v_nargs_381_, v___x_383_);
lean_dec(v_nargs_381_);
v___x_385_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_367_, v___x_382_, v___x_384_);
v___x_386_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v___x_379_, v_val_363_, v_us_373_, v___x_385_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
if (lean_obj_tag(v___x_386_) == 0)
{
lean_object* v_a_387_; lean_object* v___x_389_; uint8_t v_isShared_390_; uint8_t v_isSharedCheck_398_; 
v_a_387_ = lean_ctor_get(v___x_386_, 0);
v_isSharedCheck_398_ = !lean_is_exclusive(v___x_386_);
if (v_isSharedCheck_398_ == 0)
{
v___x_389_ = v___x_386_;
v_isShared_390_ = v_isSharedCheck_398_;
goto v_resetjp_388_;
}
else
{
lean_inc(v_a_387_);
lean_dec(v___x_386_);
v___x_389_ = lean_box(0);
v_isShared_390_ = v_isSharedCheck_398_;
goto v_resetjp_388_;
}
v_resetjp_388_:
{
if (lean_obj_tag(v_a_387_) == 1)
{
lean_object* v_val_391_; lean_object* v___x_392_; 
lean_del_object(v___x_389_);
v_val_391_ = lean_ctor_get(v_a_387_, 0);
lean_inc(v_val_391_);
lean_dec_ref_known(v_a_387_, 1);
v___x_392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_392_, 0, v_val_391_);
lean_ctor_set(v___x_392_, 1, v_outer_339_);
v_e_338_ = v_struct_355_;
v_outer_339_ = v___x_392_;
goto _start;
}
else
{
lean_object* v___x_394_; lean_object* v___x_396_; 
lean_dec(v_a_387_);
lean_dec_ref(v_struct_355_);
lean_dec(v_outer_339_);
v___x_394_ = lean_box(0);
if (v_isShared_390_ == 0)
{
lean_ctor_set(v___x_389_, 0, v___x_394_);
v___x_396_ = v___x_389_;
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
}
}
else
{
lean_object* v_a_399_; lean_object* v___x_401_; uint8_t v_isShared_402_; uint8_t v_isSharedCheck_406_; 
lean_dec_ref(v_struct_355_);
lean_dec(v_outer_339_);
v_a_399_ = lean_ctor_get(v___x_386_, 0);
v_isSharedCheck_406_ = !lean_is_exclusive(v___x_386_);
if (v_isSharedCheck_406_ == 0)
{
v___x_401_ = v___x_386_;
v_isShared_402_ = v_isSharedCheck_406_;
goto v_resetjp_400_;
}
else
{
lean_inc(v_a_399_);
lean_dec(v___x_386_);
v___x_401_ = lean_box(0);
v_isShared_402_ = v_isSharedCheck_406_;
goto v_resetjp_400_;
}
v_resetjp_400_:
{
lean_object* v___x_404_; 
if (v_isShared_402_ == 0)
{
v___x_404_ = v___x_401_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v_a_399_);
v___x_404_ = v_reuseFailAlloc_405_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
return v___x_404_;
}
}
}
}
}
else
{
lean_object* v___x_407_; lean_object* v___x_409_; 
lean_dec_ref(v___x_371_);
lean_dec(v_a_367_);
lean_dec(v_val_363_);
lean_dec_ref(v_struct_355_);
lean_dec(v_typeName_353_);
lean_dec(v_outer_339_);
v___x_407_ = lean_box(0);
if (v_isShared_370_ == 0)
{
lean_ctor_set(v___x_369_, 0, v___x_407_);
v___x_409_ = v___x_369_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v___x_407_);
v___x_409_ = v_reuseFailAlloc_410_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
return v___x_409_;
}
}
}
}
else
{
lean_object* v_a_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_419_; 
lean_dec(v_val_363_);
lean_dec_ref(v_struct_355_);
lean_dec(v_typeName_353_);
lean_dec(v_outer_339_);
v_a_412_ = lean_ctor_get(v___x_366_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v___x_366_);
if (v_isSharedCheck_419_ == 0)
{
v___x_414_ = v___x_366_;
v_isShared_415_ = v_isSharedCheck_419_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_a_412_);
lean_dec(v___x_366_);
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
else
{
lean_object* v_a_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_427_; 
lean_dec(v_val_363_);
lean_dec_ref(v_struct_355_);
lean_dec(v_typeName_353_);
lean_dec(v_outer_339_);
v_a_420_ = lean_ctor_get(v___x_364_, 0);
v_isSharedCheck_427_ = !lean_is_exclusive(v___x_364_);
if (v_isSharedCheck_427_ == 0)
{
v___x_422_ = v___x_364_;
v_isShared_423_ = v_isSharedCheck_427_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_a_420_);
lean_dec(v___x_364_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_427_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v___x_425_; 
if (v_isShared_423_ == 0)
{
v___x_425_ = v___x_422_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v_a_420_);
v___x_425_ = v_reuseFailAlloc_426_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
return v___x_425_;
}
}
}
}
else
{
lean_object* v___x_428_; lean_object* v___x_430_; 
lean_dec(v_a_359_);
lean_dec_ref(v_struct_355_);
lean_dec(v_typeName_353_);
lean_dec(v_outer_339_);
v___x_428_ = lean_box(0);
if (v_isShared_362_ == 0)
{
lean_ctor_set(v___x_361_, 0, v___x_428_);
v___x_430_ = v___x_361_;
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
}
}
else
{
lean_object* v_a_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_440_; 
lean_dec_ref(v_struct_355_);
lean_dec(v_typeName_353_);
lean_dec(v_outer_339_);
v_a_433_ = lean_ctor_get(v___x_358_, 0);
v_isSharedCheck_440_ = !lean_is_exclusive(v___x_358_);
if (v_isSharedCheck_440_ == 0)
{
v___x_435_ = v___x_358_;
v_isShared_436_ = v_isSharedCheck_440_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_a_433_);
lean_dec(v___x_358_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_440_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___x_438_; 
if (v_isShared_436_ == 0)
{
v___x_438_ = v___x_435_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v_a_433_);
v___x_438_ = v_reuseFailAlloc_439_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
return v___x_438_;
}
}
}
}
}
case 5:
{
lean_object* v___x_441_; 
v___x_441_ = l_Lean_Expr_getAppFn(v_e_348_);
if (lean_obj_tag(v___x_441_) == 4)
{
lean_object* v_declName_442_; lean_object* v_us_443_; lean_object* v___x_444_; lean_object* v_dummy_445_; lean_object* v_nargs_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v_args_450_; uint8_t v_isCtor_452_; lean_object* v_ctorVal_453_; lean_object* v___y_454_; lean_object* v___y_455_; lean_object* v___y_456_; lean_object* v___y_457_; lean_object* v___x_509_; lean_object* v_env_510_; lean_object* v___x_511_; 
v_declName_442_ = lean_ctor_get(v___x_441_, 0);
lean_inc_n(v_declName_442_, 2);
v_us_443_ = lean_ctor_get(v___x_441_, 1);
lean_inc(v_us_443_);
lean_dec_ref_known(v___x_441_, 2);
v___x_444_ = l_Lean_instInhabitedExpr;
v_dummy_445_ = lean_obj_once(&l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0, &l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0_once, _init_l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___closed__0);
v_nargs_446_ = l_Lean_Expr_getAppNumArgs(v_e_348_);
lean_inc(v_nargs_446_);
v___x_447_ = lean_mk_array(v_nargs_446_, v_dummy_445_);
v___x_448_ = lean_unsigned_to_nat(1u);
v___x_449_ = lean_nat_sub(v_nargs_446_, v___x_448_);
lean_dec(v_nargs_446_);
v_args_450_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_348_, v___x_447_, v___x_449_);
v___x_509_ = lean_st_ref_get(v_a_343_);
v_env_510_ = lean_ctor_get(v___x_509_, 0);
lean_inc_ref(v_env_510_);
lean_dec(v___x_509_);
v___x_511_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_510_, v_declName_442_);
if (lean_obj_tag(v___x_511_) == 1)
{
lean_object* v_val_512_; lean_object* v_ctorName_513_; lean_object* v___x_514_; 
lean_dec(v_declName_442_);
v_val_512_ = lean_ctor_get(v___x_511_, 0);
lean_inc(v_val_512_);
lean_dec_ref_known(v___x_511_, 1);
v_ctorName_513_ = lean_ctor_get(v_val_512_, 0);
lean_inc(v_ctorName_513_);
lean_dec(v_val_512_);
v___x_514_ = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_ctorName_513_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
if (lean_obj_tag(v___x_514_) == 0)
{
lean_object* v_a_515_; lean_object* v___x_517_; uint8_t v_isShared_518_; uint8_t v_isSharedCheck_525_; 
v_a_515_ = lean_ctor_get(v___x_514_, 0);
v_isSharedCheck_525_ = !lean_is_exclusive(v___x_514_);
if (v_isSharedCheck_525_ == 0)
{
v___x_517_ = v___x_514_;
v_isShared_518_ = v_isSharedCheck_525_;
goto v_resetjp_516_;
}
else
{
lean_inc(v_a_515_);
lean_dec(v___x_514_);
v___x_517_ = lean_box(0);
v_isShared_518_ = v_isSharedCheck_525_;
goto v_resetjp_516_;
}
v_resetjp_516_:
{
if (lean_obj_tag(v_a_515_) == 1)
{
lean_object* v_val_519_; uint8_t v___x_520_; 
lean_del_object(v___x_517_);
v_val_519_ = lean_ctor_get(v_a_515_, 0);
lean_inc(v_val_519_);
lean_dec_ref_known(v_a_515_, 1);
v___x_520_ = 0;
v_isCtor_452_ = v___x_520_;
v_ctorVal_453_ = v_val_519_;
v___y_454_ = v_a_340_;
v___y_455_ = v_a_341_;
v___y_456_ = v_a_342_;
v___y_457_ = v_a_343_;
goto v___jp_451_;
}
else
{
lean_object* v___x_521_; lean_object* v___x_523_; 
lean_dec(v_a_515_);
lean_dec_ref(v_args_450_);
lean_dec(v_us_443_);
lean_dec(v_outer_339_);
v___x_521_ = lean_box(0);
if (v_isShared_518_ == 0)
{
lean_ctor_set(v___x_517_, 0, v___x_521_);
v___x_523_ = v___x_517_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v___x_521_);
v___x_523_ = v_reuseFailAlloc_524_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
return v___x_523_;
}
}
}
}
else
{
lean_object* v_a_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_533_; 
lean_dec_ref(v_args_450_);
lean_dec(v_us_443_);
lean_dec(v_outer_339_);
v_a_526_ = lean_ctor_get(v___x_514_, 0);
v_isSharedCheck_533_ = !lean_is_exclusive(v___x_514_);
if (v_isSharedCheck_533_ == 0)
{
v___x_528_ = v___x_514_;
v_isShared_529_ = v_isSharedCheck_533_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_a_526_);
lean_dec(v___x_514_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_533_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v___x_531_; 
if (v_isShared_529_ == 0)
{
v___x_531_ = v___x_528_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v_a_526_);
v___x_531_ = v_reuseFailAlloc_532_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
return v___x_531_;
}
}
}
}
else
{
lean_object* v___x_534_; 
lean_dec(v___x_511_);
v___x_534_ = l_Lean_isCtor_x3f___at___00Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f_spec__0(v_declName_442_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
if (lean_obj_tag(v___x_534_) == 0)
{
lean_object* v_a_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_545_; 
v_a_535_ = lean_ctor_get(v___x_534_, 0);
v_isSharedCheck_545_ = !lean_is_exclusive(v___x_534_);
if (v_isSharedCheck_545_ == 0)
{
v___x_537_ = v___x_534_;
v_isShared_538_ = v_isSharedCheck_545_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_a_535_);
lean_dec(v___x_534_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_545_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
if (lean_obj_tag(v_a_535_) == 1)
{
lean_object* v_val_539_; uint8_t v___x_540_; 
lean_del_object(v___x_537_);
v_val_539_ = lean_ctor_get(v_a_535_, 0);
lean_inc(v_val_539_);
lean_dec_ref_known(v_a_535_, 1);
v___x_540_ = 1;
v_isCtor_452_ = v___x_540_;
v_ctorVal_453_ = v_val_539_;
v___y_454_ = v_a_340_;
v___y_455_ = v_a_341_;
v___y_456_ = v_a_342_;
v___y_457_ = v_a_343_;
goto v___jp_451_;
}
else
{
lean_object* v___x_541_; lean_object* v___x_543_; 
lean_dec(v_a_535_);
lean_dec_ref(v_args_450_);
lean_dec(v_us_443_);
lean_dec(v_outer_339_);
v___x_541_ = lean_box(0);
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 0, v___x_541_);
v___x_543_ = v___x_537_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v___x_541_);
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
else
{
lean_object* v_a_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_553_; 
lean_dec_ref(v_args_450_);
lean_dec(v_us_443_);
lean_dec(v_outer_339_);
v_a_546_ = lean_ctor_get(v___x_534_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v___x_534_);
if (v_isSharedCheck_553_ == 0)
{
v___x_548_ = v___x_534_;
v_isShared_549_ = v_isSharedCheck_553_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_a_546_);
lean_dec(v___x_534_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_553_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_551_; 
if (v_isShared_549_ == 0)
{
v___x_551_ = v___x_548_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v_a_546_);
v___x_551_ = v_reuseFailAlloc_552_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
return v___x_551_;
}
}
}
}
v___jp_451_:
{
lean_object* v_induct_458_; lean_object* v_numParams_459_; lean_object* v___x_460_; lean_object* v___x_461_; uint8_t v___x_462_; 
v_induct_458_ = lean_ctor_get(v_ctorVal_453_, 1);
lean_inc(v_induct_458_);
v_numParams_459_ = lean_ctor_get(v_ctorVal_453_, 3);
lean_inc(v_numParams_459_);
lean_dec_ref(v_ctorVal_453_);
v___x_460_ = lean_array_get_size(v_args_450_);
v___x_461_ = lean_nat_add(v_numParams_459_, v___x_448_);
lean_dec(v_numParams_459_);
v___x_462_ = lean_nat_dec_eq(v___x_460_, v___x_461_);
lean_dec(v___x_461_);
if (v___x_462_ == 0)
{
lean_object* v___x_463_; lean_object* v___x_464_; 
lean_dec(v_induct_458_);
lean_dec_ref(v_args_450_);
lean_dec(v_us_443_);
lean_dec(v_outer_339_);
v___x_463_ = lean_box(0);
v___x_464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_464_, 0, v___x_463_);
return v___x_464_;
}
else
{
lean_object* v___x_465_; 
v___x_465_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_oneFieldCtor_x3f___redArg(v_induct_458_, v___y_457_);
if (lean_obj_tag(v___x_465_) == 0)
{
lean_object* v_a_466_; lean_object* v___x_468_; uint8_t v_isShared_469_; uint8_t v_isSharedCheck_500_; 
v_a_466_ = lean_ctor_get(v___x_465_, 0);
v_isSharedCheck_500_ = !lean_is_exclusive(v___x_465_);
if (v_isSharedCheck_500_ == 0)
{
v___x_468_ = v___x_465_;
v_isShared_469_ = v_isSharedCheck_500_;
goto v_resetjp_467_;
}
else
{
lean_inc(v_a_466_);
lean_dec(v___x_465_);
v___x_468_ = lean_box(0);
v_isShared_469_ = v_isSharedCheck_500_;
goto v_resetjp_467_;
}
v_resetjp_467_:
{
if (lean_obj_tag(v_a_466_) == 1)
{
lean_object* v_val_470_; lean_object* v_numParams_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
lean_del_object(v___x_468_);
v_val_470_ = lean_ctor_get(v_a_466_, 0);
lean_inc(v_val_470_);
lean_dec_ref_known(v_a_466_, 1);
v_numParams_471_ = lean_ctor_get(v_val_470_, 3);
lean_inc_n(v_numParams_471_, 2);
v___x_472_ = lean_unsigned_to_nat(0u);
v___x_473_ = l_Array_extract___redArg(v_args_450_, v___x_472_, v_numParams_471_);
v___x_474_ = l___private_Lean_Meta_Tactic_OneFieldStructure_0__Lean_Meta_OneFieldStructure_buildBijection_x3f(v_isCtor_452_, v_val_470_, v_us_443_, v___x_473_, v___y_454_, v___y_455_, v___y_456_, v___y_457_);
if (lean_obj_tag(v___x_474_) == 0)
{
lean_object* v_a_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_487_; 
v_a_475_ = lean_ctor_get(v___x_474_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v___x_474_);
if (v_isSharedCheck_487_ == 0)
{
v___x_477_ = v___x_474_;
v_isShared_478_ = v_isSharedCheck_487_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_a_475_);
lean_dec(v___x_474_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_487_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
if (lean_obj_tag(v_a_475_) == 1)
{
lean_object* v_val_479_; lean_object* v___x_480_; lean_object* v___x_481_; 
lean_del_object(v___x_477_);
v_val_479_ = lean_ctor_get(v_a_475_, 0);
lean_inc(v_val_479_);
lean_dec_ref_known(v_a_475_, 1);
v___x_480_ = lean_array_get(v___x_444_, v_args_450_, v_numParams_471_);
lean_dec(v_numParams_471_);
lean_dec_ref(v_args_450_);
v___x_481_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_481_, 0, v_val_479_);
lean_ctor_set(v___x_481_, 1, v_outer_339_);
v_e_338_ = v___x_480_;
v_outer_339_ = v___x_481_;
v_a_340_ = v___y_454_;
v_a_341_ = v___y_455_;
v_a_342_ = v___y_456_;
v_a_343_ = v___y_457_;
goto _start;
}
else
{
lean_object* v___x_483_; lean_object* v___x_485_; 
lean_dec(v_a_475_);
lean_dec(v_numParams_471_);
lean_dec_ref(v_args_450_);
lean_dec(v_outer_339_);
v___x_483_ = lean_box(0);
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 0, v___x_483_);
v___x_485_ = v___x_477_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_483_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
return v___x_485_;
}
}
}
}
else
{
lean_object* v_a_488_; lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_495_; 
lean_dec(v_numParams_471_);
lean_dec_ref(v_args_450_);
lean_dec(v_outer_339_);
v_a_488_ = lean_ctor_get(v___x_474_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v___x_474_);
if (v_isSharedCheck_495_ == 0)
{
v___x_490_ = v___x_474_;
v_isShared_491_ = v_isSharedCheck_495_;
goto v_resetjp_489_;
}
else
{
lean_inc(v_a_488_);
lean_dec(v___x_474_);
v___x_490_ = lean_box(0);
v_isShared_491_ = v_isSharedCheck_495_;
goto v_resetjp_489_;
}
v_resetjp_489_:
{
lean_object* v___x_493_; 
if (v_isShared_491_ == 0)
{
v___x_493_ = v___x_490_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_a_488_);
v___x_493_ = v_reuseFailAlloc_494_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
return v___x_493_;
}
}
}
}
else
{
lean_object* v___x_496_; lean_object* v___x_498_; 
lean_dec(v_a_466_);
lean_dec_ref(v_args_450_);
lean_dec(v_us_443_);
lean_dec(v_outer_339_);
v___x_496_ = lean_box(0);
if (v_isShared_469_ == 0)
{
lean_ctor_set(v___x_468_, 0, v___x_496_);
v___x_498_ = v___x_468_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v___x_496_);
v___x_498_ = v_reuseFailAlloc_499_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
return v___x_498_;
}
}
}
}
else
{
lean_object* v_a_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_508_; 
lean_dec_ref(v_args_450_);
lean_dec(v_us_443_);
lean_dec(v_outer_339_);
v_a_501_ = lean_ctor_get(v___x_465_, 0);
v_isSharedCheck_508_ = !lean_is_exclusive(v___x_465_);
if (v_isSharedCheck_508_ == 0)
{
v___x_503_ = v___x_465_;
v_isShared_504_ = v_isSharedCheck_508_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_a_501_);
lean_dec(v___x_465_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_508_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_506_; 
if (v_isShared_504_ == 0)
{
v___x_506_ = v___x_503_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v_a_501_);
v___x_506_ = v_reuseFailAlloc_507_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
return v___x_506_;
}
}
}
}
}
}
else
{
lean_object* v___x_554_; lean_object* v___x_555_; 
lean_dec_ref(v___x_441_);
lean_dec_ref_known(v_e_348_, 2);
lean_dec(v_outer_339_);
v___x_554_ = lean_box(0);
v___x_555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_555_, 0, v___x_554_);
return v___x_555_;
}
}
default: 
{
lean_dec_ref(v_e_348_);
lean_dec(v_outer_339_);
goto v___jp_345_;
}
}
v___jp_345_:
{
lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_346_ = lean_box(0);
v___x_347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_347_, 0, v___x_346_);
return v___x_347_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f___boxed(lean_object* v_e_556_, lean_object* v_outer_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_){
_start:
{
lean_object* v_res_563_; 
v_res_563_ = l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(v_e_556_, v_outer_557_, v_a_558_, v_a_559_, v_a_560_, v_a_561_);
lean_dec(v_a_561_);
lean_dec_ref(v_a_560_);
lean_dec(v_a_559_);
lean_dec_ref(v_a_558_);
return v_res_563_;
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
