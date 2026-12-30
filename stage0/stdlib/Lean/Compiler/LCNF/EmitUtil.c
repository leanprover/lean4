// Lean compiler output
// Module: Lean.Compiler.LCNF.EmitUtil
// Imports: public import Lean.Compiler.LCNF.CompilerM import Lean.Compiler.LCNF.PhaseExt import Lean.Compiler.InitAttr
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_getLocalImpureDecl_x3f___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkBoxedName(lean_object*);
uint8_t l_Lean_isIOUnitInitFn(lean_object*, lean_object*);
lean_object* lean_get_init_fn_name_for(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instBEqIRPhases_beq(uint8_t, uint8_t);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Compiler.LCNF.EmitUtil"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 78, .m_capacity = 78, .m_length = 77, .m_data = "_private.Lean.Compiler.LCNF.EmitUtil.0.Lean.Compiler.LCNF.collectUsedDecls.go"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "collectUsedDecls: could not find declaration or signature for '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_visitCode(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_visitCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_collectUsedDecls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_collectUsedDecls___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_collectUsedDecls___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_collectUsedDecls___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_collectUsedDecls___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_collectUsedDecls(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_collectUsedDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_usesModuleFrom_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_usesModuleFrom_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_usesModuleFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_usesModuleFrom___boxed(lean_object*, lean_object*);
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_instMonadEIO___redArg();
return v___x_1_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2(lean_object* v_msg_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v_toApplicative_11_; lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_43_; 
v___x_9_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__0);
v___x_10_ = l_StateRefT_x27_instMonad___redArg(v___x_9_);
v_toApplicative_11_ = lean_ctor_get(v___x_10_, 0);
v_isSharedCheck_43_ = !lean_is_exclusive(v___x_10_);
if (v_isSharedCheck_43_ == 0)
{
lean_object* v_unused_44_; 
v_unused_44_ = lean_ctor_get(v___x_10_, 1);
lean_dec(v_unused_44_);
v___x_13_ = v___x_10_;
v_isShared_14_ = v_isSharedCheck_43_;
goto v_resetjp_12_;
}
else
{
lean_inc(v_toApplicative_11_);
lean_dec(v___x_10_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_43_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
lean_object* v_toFunctor_15_; lean_object* v_toSeq_16_; lean_object* v_toSeqLeft_17_; lean_object* v_toSeqRight_18_; lean_object* v___x_20_; uint8_t v_isShared_21_; uint8_t v_isSharedCheck_41_; 
v_toFunctor_15_ = lean_ctor_get(v_toApplicative_11_, 0);
v_toSeq_16_ = lean_ctor_get(v_toApplicative_11_, 2);
v_toSeqLeft_17_ = lean_ctor_get(v_toApplicative_11_, 3);
v_toSeqRight_18_ = lean_ctor_get(v_toApplicative_11_, 4);
v_isSharedCheck_41_ = !lean_is_exclusive(v_toApplicative_11_);
if (v_isSharedCheck_41_ == 0)
{
lean_object* v_unused_42_; 
v_unused_42_ = lean_ctor_get(v_toApplicative_11_, 1);
lean_dec(v_unused_42_);
v___x_20_ = v_toApplicative_11_;
v_isShared_21_ = v_isSharedCheck_41_;
goto v_resetjp_19_;
}
else
{
lean_inc(v_toSeqRight_18_);
lean_inc(v_toSeqLeft_17_);
lean_inc(v_toSeq_16_);
lean_inc(v_toFunctor_15_);
lean_dec(v_toApplicative_11_);
v___x_20_ = lean_box(0);
v_isShared_21_ = v_isSharedCheck_41_;
goto v_resetjp_19_;
}
v_resetjp_19_:
{
lean_object* v___f_22_; lean_object* v___f_23_; lean_object* v___f_24_; lean_object* v___f_25_; lean_object* v___x_26_; lean_object* v___f_27_; lean_object* v___f_28_; lean_object* v___f_29_; lean_object* v___x_31_; 
v___f_22_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__1));
v___f_23_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___closed__2));
lean_inc_ref(v_toFunctor_15_);
v___f_24_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_24_, 0, v_toFunctor_15_);
v___f_25_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_25_, 0, v_toFunctor_15_);
v___x_26_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_26_, 0, v___f_24_);
lean_ctor_set(v___x_26_, 1, v___f_25_);
v___f_27_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_27_, 0, v_toSeqRight_18_);
v___f_28_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_28_, 0, v_toSeqLeft_17_);
v___f_29_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_29_, 0, v_toSeq_16_);
if (v_isShared_21_ == 0)
{
lean_ctor_set(v___x_20_, 4, v___f_27_);
lean_ctor_set(v___x_20_, 3, v___f_28_);
lean_ctor_set(v___x_20_, 2, v___f_29_);
lean_ctor_set(v___x_20_, 1, v___f_22_);
lean_ctor_set(v___x_20_, 0, v___x_26_);
v___x_31_ = v___x_20_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_40_; 
v_reuseFailAlloc_40_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_40_, 0, v___x_26_);
lean_ctor_set(v_reuseFailAlloc_40_, 1, v___f_22_);
lean_ctor_set(v_reuseFailAlloc_40_, 2, v___f_29_);
lean_ctor_set(v_reuseFailAlloc_40_, 3, v___f_28_);
lean_ctor_set(v_reuseFailAlloc_40_, 4, v___f_27_);
v___x_31_ = v_reuseFailAlloc_40_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
lean_object* v___x_33_; 
if (v_isShared_14_ == 0)
{
lean_ctor_set(v___x_13_, 1, v___f_23_);
lean_ctor_set(v___x_13_, 0, v___x_31_);
v___x_33_ = v___x_13_;
goto v_reusejp_32_;
}
else
{
lean_object* v_reuseFailAlloc_39_; 
v_reuseFailAlloc_39_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_39_, 0, v___x_31_);
lean_ctor_set(v_reuseFailAlloc_39_, 1, v___f_23_);
v___x_33_ = v_reuseFailAlloc_39_;
goto v_reusejp_32_;
}
v_reusejp_32_:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_5312__overap_37_; lean_object* v___x_38_; 
v___x_34_ = l_StateRefT_x27_instMonad___redArg(v___x_33_);
v___x_35_ = lean_box(0);
v___x_36_ = l_instInhabitedOfMonad___redArg(v___x_34_, v___x_35_);
v___x_5312__overap_37_ = lean_panic_fn_borrowed(v___x_36_, v_msg_4_);
lean_dec(v___x_36_);
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_5_);
v___x_38_ = lean_apply_4(v___x_5312__overap_37_, v___y_5_, v___y_6_, v___y_7_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_38_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_38_);
lean_dec_ref(v___x_38_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2___boxed(lean_object* v_msg_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_){
_start:
{
lean_object* v_res_50_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2(v_msg_45_, v___y_46_, v___y_47_, v___y_48_);
v_res_50_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_50_, 0, _res.v0);
}
lean_dec(v___y_48_);
lean_dec_ref(v___y_47_);
lean_dec(v___y_46_);
return v_res_50_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1___redArg(lean_object* v_f_51_, lean_object* v_v_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
if (lean_ptr_tag(v_v_52_) == 0)
{
lean_object* v_code_57_; lean_object* v___x_58_; 
v_code_57_ = lean_ctor_get(v_v_52_, 0);
lean_inc_ref(v_code_57_);
lean_dec_ref_known(v_v_52_, 1);
lean_inc(v___y_55_);
lean_inc_ref(v___y_54_);
lean_inc(v___y_53_);
v___x_58_ = lean_apply_5(v_f_51_, v_code_57_, v___y_53_, v___y_54_, v___y_55_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_58_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_58_);
lean_dec_ref(v___x_58_);
return _res;
}
else
{
lean_object* v___x_59_; uint8_t v_tag_60_; 
lean_dec_ref_known(v_v_52_, 1);
lean_dec_ref(v_f_51_);
v___x_59_ = lean_box(0);
v_tag_60_ = 0;
struct lean_results_1 _res = {v___x_59_, v_tag_60_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1___redArg___boxed(lean_object* v_f_61_, lean_object* v_v_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
lean_object* v_res_67_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1___redArg(v_f_61_, v_v_62_, v___y_63_, v___y_64_, v___y_65_);
v_res_67_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_67_, 0, _res.v0);
}
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec(v___y_63_);
return v_res_67_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___lam__0___boxed(lean_object* v___x_68_, lean_object* v_x_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
uint8_t v___x_6074__boxed_74_; lean_object* v_res_75_; 
v___x_6074__boxed_74_ = lean_unbox(v___x_68_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___lam__0(v___x_6074__boxed_74_, v_x_69_, v___y_70_, v___y_71_, v___y_72_);
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
lean_dec(v___y_72_);
lean_dec_ref(v___y_71_);
lean_dec(v___y_70_);
return v_res_75_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3(lean_object* v_as_80_, size_t v_i_81_, size_t v_stop_82_, lean_object* v_b_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_){
_start:
{
lean_object* v_a_89_; lean_object* v___y_95_; lean_object* v___y_98_; uint8_t v___x_103_; 
v___x_103_ = lean_usize_dec_eq(v_i_81_, v_stop_82_);
if (v___x_103_ == 0)
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v_visited_106_; uint8_t v___x_107_; 
v___x_104_ = lean_array_uget_borrowed(v_as_80_, v_i_81_);
v___x_105_ = lean_st_ref_get(v___y_84_);
v_visited_106_ = lean_ctor_get(v___x_105_, 0);
lean_inc(v_visited_106_);
lean_dec(v___x_105_);
v___x_107_ = l_Lean_NameSet_contains(v_visited_106_, v___x_104_);
lean_dec(v_visited_106_);
if (v___x_107_ == 0)
{
lean_object* v___x_108_; lean_object* v_visited_109_; lean_object* v_localDecls_110_; lean_object* v_extSigs_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_185_; 
v___x_108_ = lean_st_ref_take(v___y_84_);
v_visited_109_ = lean_ctor_get(v___x_108_, 0);
v_localDecls_110_ = lean_ctor_get(v___x_108_, 1);
v_extSigs_111_ = lean_ctor_get(v___x_108_, 2);
v_isSharedCheck_185_ = !lean_is_exclusive(v___x_108_);
if (v_isSharedCheck_185_ == 0)
{
v___x_113_ = v___x_108_;
v_isShared_114_ = v_isSharedCheck_185_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_extSigs_111_);
lean_inc(v_localDecls_110_);
lean_inc(v_visited_109_);
lean_dec(v___x_108_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_185_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
lean_object* v___x_115_; lean_object* v___x_117_; 
lean_inc(v___x_104_);
v___x_115_ = l_Lean_NameSet_insert(v_visited_109_, v___x_104_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 0, v___x_115_);
v___x_117_ = v___x_113_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v___x_115_);
lean_ctor_set(v_reuseFailAlloc_184_, 1, v_localDecls_110_);
lean_ctor_set(v_reuseFailAlloc_184_, 2, v_extSigs_111_);
v___x_117_ = v_reuseFailAlloc_184_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
lean_object* v___x_118_; lean_object* v___y_119_; uint8_t v___y_120_; 
v___x_118_ = lean_st_ref_put(v___y_84_, v___x_117_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getLocalImpureDecl_x3f___redArg(v___x_104_, v___y_86_);
v___y_119_ = _res.v0;
v___y_120_ = _res.v1;
}
if (v___y_120_ == 0)
{
if (lean_obj_tag(v___y_119_) == 1)
{
lean_object* v_val_121_; lean_object* v___x_122_; lean_object* v_visited_123_; lean_object* v_localDecls_124_; lean_object* v_extSigs_125_; lean_object* v___x_127_; uint8_t v_isShared_128_; uint8_t v_isSharedCheck_152_; 
v_val_121_ = lean_ctor_get(v___y_119_, 0);
lean_inc(v_val_121_);
lean_dec_ref_known(v___y_119_, 1);
v___x_122_ = lean_st_ref_take(v___y_84_);
v_visited_123_ = lean_ctor_get(v___x_122_, 0);
v_localDecls_124_ = lean_ctor_get(v___x_122_, 1);
v_extSigs_125_ = lean_ctor_get(v___x_122_, 2);
v_isSharedCheck_152_ = !lean_is_exclusive(v___x_122_);
if (v_isSharedCheck_152_ == 0)
{
v___x_127_ = v___x_122_;
v_isShared_128_ = v_isSharedCheck_152_;
goto v_resetjp_126_;
}
else
{
lean_inc(v_extSigs_125_);
lean_inc(v_localDecls_124_);
lean_inc(v_visited_123_);
lean_dec(v___x_122_);
v___x_127_ = lean_box(0);
v_isShared_128_ = v_isSharedCheck_152_;
goto v_resetjp_126_;
}
v_resetjp_126_:
{
lean_object* v___x_129_; lean_object* v___x_131_; 
lean_inc(v_val_121_);
v___x_129_ = lean_array_push(v_localDecls_124_, v_val_121_);
if (v_isShared_128_ == 0)
{
lean_ctor_set(v___x_127_, 1, v___x_129_);
v___x_131_ = v___x_127_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_visited_123_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v___x_129_);
lean_ctor_set(v_reuseFailAlloc_151_, 2, v_extSigs_125_);
v___x_131_ = v_reuseFailAlloc_151_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_object* v___x_132_; lean_object* v_value_133_; uint8_t v___x_134_; lean_object* v___x_135_; lean_object* v___f_136_; lean_object* v___y_137_; uint8_t v___y_138_; 
v___x_132_ = lean_st_ref_put(v___y_84_, v___x_131_);
v_value_133_ = lean_ctor_get(v_val_121_, 1);
lean_inc_ref(v_value_133_);
lean_dec(v_val_121_);
v___x_134_ = 1;
v___x_135_ = lean_box(v___x_134_);
v___f_136_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___lam__0___boxed), 6, 1);
lean_closure_set(v___f_136_, 0, v___x_135_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1___redArg(v___f_136_, v_value_133_, v___y_84_, v___y_85_, v___y_86_);
v___y_137_ = _res.v0;
v___y_138_ = _res.v1;
}
if (v___y_138_ == 0)
{
lean_object* v___x_139_; lean_object* v_val_141_; lean_object* v_env_146_; uint8_t v___x_147_; 
lean_dec(v___y_137_);
v___x_139_ = lean_st_ref_get(v___y_86_);
v_env_146_ = lean_ctor_get(v___x_139_, 0);
lean_inc_ref(v_env_146_);
lean_dec(v___x_139_);
lean_inc(v___x_104_);
v___x_147_ = l_Lean_isIOUnitInitFn(v_env_146_, v___x_104_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; 
v___x_148_ = lean_get_init_fn_name_for(v_env_146_, v___x_104_);
lean_dec_ref(v_env_146_);
if (lean_obj_tag(v___x_148_) == 1)
{
lean_object* v_val_149_; 
v_val_149_ = lean_ctor_get(v___x_148_, 0);
lean_inc(v_val_149_);
lean_dec_ref_known(v___x_148_, 1);
v_val_141_ = v_val_149_;
goto v___jp_140_;
}
else
{
lean_object* v___x_150_; 
lean_dec(v___x_148_);
v___x_150_ = lean_box(0);
v_a_89_ = v___x_150_;
goto v___jp_88_;
}
}
else
{
lean_dec_ref(v_env_146_);
lean_inc(v___x_104_);
v_val_141_ = v___x_104_;
goto v___jp_140_;
}
v___jp_140_:
{
lean_object* v___y_142_; uint8_t v___y_143_; 
lean_inc(v_val_141_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getResultLayout_x3f___redArg(v_val_141_, v___y_86_);
v___y_142_ = _res.v0;
v___y_143_ = _res.v1;
}
if (v___y_143_ == 0)
{
if (!lean_is_scalar(v___y_142_))
{
lean_object* v___x_144_; 
lean_dec_ref_known(v___y_142_, 1);
v___x_144_ = l_Lean_Compiler_LCNF_mkBoxedName(v_val_141_);
v___y_98_ = v___x_144_;
goto v___jp_97_;
}
else
{
v___y_98_ = v_val_141_;
goto v___jp_97_;
}
}
else
{
uint8_t v_tag_145_; 
lean_dec(v_val_141_);
v_tag_145_ = 1;
struct lean_results_1 _res = {v___y_142_, v_tag_145_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_137_, v___y_138_};
return _res;
}
}
}
}
else
{
lean_object* v___y_153_; uint8_t v___y_154_; 
lean_dec(v___y_119_);
lean_inc(v___x_104_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v___x_104_, v___y_86_);
v___y_153_ = _res.v0;
v___y_154_ = _res.v1;
}
if (v___y_154_ == 0)
{
if (lean_obj_tag(v___y_153_) == 1)
{
lean_object* v_val_155_; lean_object* v___x_156_; lean_object* v_visited_157_; lean_object* v_localDecls_158_; lean_object* v_extSigs_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_169_; 
v_val_155_ = lean_ctor_get(v___y_153_, 0);
lean_inc(v_val_155_);
lean_dec_ref_known(v___y_153_, 1);
v___x_156_ = lean_st_ref_take(v___y_84_);
v_visited_157_ = lean_ctor_get(v___x_156_, 0);
v_localDecls_158_ = lean_ctor_get(v___x_156_, 1);
v_extSigs_159_ = lean_ctor_get(v___x_156_, 2);
v_isSharedCheck_169_ = !lean_is_exclusive(v___x_156_);
if (v_isSharedCheck_169_ == 0)
{
v___x_161_ = v___x_156_;
v_isShared_162_ = v_isSharedCheck_169_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_extSigs_159_);
lean_inc(v_localDecls_158_);
lean_inc(v_visited_157_);
lean_dec(v___x_156_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_169_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_166_; 
v___x_163_ = lean_box(0);
v___x_164_ = lean_array_push(v_extSigs_159_, v_val_155_);
if (v_isShared_162_ == 0)
{
lean_ctor_set(v___x_161_, 2, v___x_164_);
v___x_166_ = v___x_161_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v_visited_157_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_localDecls_158_);
lean_ctor_set(v_reuseFailAlloc_168_, 2, v___x_164_);
v___x_166_ = v_reuseFailAlloc_168_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_object* v___x_167_; 
v___x_167_ = lean_st_ref_put(v___y_84_, v___x_166_);
v_a_89_ = v___x_163_;
goto v___jp_88_;
}
}
}
else
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
lean_dec(v___y_153_);
v___x_170_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__0));
v___x_171_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__1));
v___x_172_ = lean_unsigned_to_nat(44u);
v___x_173_ = lean_unsigned_to_nat(8u);
v___x_174_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__2));
v___x_175_ = 1;
lean_inc(v___x_104_);
v___x_176_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_104_, v___x_175_);
v___x_177_ = lean_string_append(v___x_174_, v___x_176_);
lean_dec_ref(v___x_176_);
v___x_178_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___closed__3));
v___x_179_ = lean_string_append(v___x_177_, v___x_178_);
v___x_180_ = l_mkPanicMessageWithDecl(v___x_170_, v___x_171_, v___x_172_, v___x_173_, v___x_179_);
lean_dec_ref(v___x_179_);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__2(v___x_180_, v___y_84_, v___y_85_, v___y_86_);
v___x_181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_181_, 0, _res.v0);
}
v___y_95_ = v___x_181_;
goto v___jp_94_;
}
}
else
{
uint8_t v_tag_182_; 
v_tag_182_ = 1;
struct lean_results_1 _res = {v___y_153_, v_tag_182_};
return _res;
}
}
}
else
{
uint8_t v_tag_183_; 
v_tag_183_ = 1;
struct lean_results_1 _res = {v___y_119_, v_tag_183_};
return _res;
}
}
}
}
else
{
lean_object* v___x_186_; 
v___x_186_ = lean_box(0);
v_a_89_ = v___x_186_;
goto v___jp_88_;
}
}
else
{
uint8_t v_tag_187_; 
v_tag_187_ = 0;
struct lean_results_1 _res = {v_b_83_, v_tag_187_};
return _res;
}
v___jp_88_:
{
size_t v___x_90_; size_t v___x_91_; 
v___x_90_ = ((size_t)1ULL);
v___x_91_ = lean_usize_add(v_i_81_, v___x_90_);
v_i_81_ = v___x_91_;
v_b_83_ = v_a_89_;
goto _start;
}
v___jp_94_:
{
if (lean_ptr_tag(v___y_95_) == 0)
{
lean_object* v_a_96_; 
v_a_96_ = lean_ctor_get(v___y_95_, 0);
lean_inc(v_a_96_);
lean_dec_ref_known(v___y_95_, 1);
v_a_89_ = v_a_96_;
goto v___jp_88_;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_95_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_95_);
lean_dec_ref(v___y_95_);
return _res;
}
}
v___jp_97_:
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_99_ = lean_unsigned_to_nat(1u);
v___x_100_ = lean_mk_empty_array_with_capacity(v___x_99_);
v___x_101_ = lean_array_push(v___x_100_, v___y_98_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go(v___x_101_, v___y_84_, v___y_85_, v___y_86_);
v___x_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_102_, 0, _res.v0);
}
lean_dec_ref(v___x_101_);
v___y_95_ = v___x_102_;
goto v___jp_94_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go(lean_object* v_names_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; uint8_t v___x_196_; 
v___x_193_ = lean_unsigned_to_nat(0u);
v___x_194_ = lean_array_get_size(v_names_188_);
v___x_195_ = lean_box(0);
v___x_196_ = lean_nat_dec_lt(v___x_193_, v___x_194_);
if (v___x_196_ == 0)
{
uint8_t v_tag_197_; 
v_tag_197_ = 0;
struct lean_results_1 _res = {v___x_195_, v_tag_197_};
return _res;
}
else
{
size_t v___x_198_; size_t v___x_199_; 
v___x_198_ = ((size_t)0ULL);
v___x_199_ = lean_usize_of_nat(v___x_194_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3(v_names_188_, v___x_198_, v___x_199_, v___x_195_, v_a_189_, v_a_190_, v_a_191_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_visitCode(lean_object* v_code_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_){
_start:
{
lean_object* v_declName_208_; lean_object* v___y_209_; lean_object* v___y_210_; lean_object* v___y_211_; 
switch(lean_ptr_tag(v_code_202_))
{
case 14:
{
lean_object* v_fn_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___y_221_; uint8_t v___y_222_; 
v_fn_217_ = lean_ctor_get(v_code_202_, 1);
lean_inc(v_fn_217_);
lean_dec_ref_known(v_code_202_, 4);
v___x_218_ = lean_unsigned_to_nat(1u);
v___x_219_ = lean_mk_empty_array_with_capacity(v___x_218_);
v___x_220_ = lean_array_push(v___x_219_, v_fn_217_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go(v___x_220_, v_a_203_, v_a_204_, v_a_205_);
v___y_221_ = _res.v0;
v___y_222_ = _res.v1;
}
lean_dec_ref(v___x_220_);
struct lean_results_1 _res = {v___y_221_, v___y_222_};
return _res;
}
case 0:
{
lean_object* v_decl_223_; lean_object* v_value_224_; 
v_decl_223_ = lean_ctor_get(v_code_202_, 0);
lean_inc_ref(v_decl_223_);
lean_dec_ref_known(v_code_202_, 2);
v_value_224_ = lean_ctor_get(v_decl_223_, 3);
lean_inc(v_value_224_);
lean_dec_ref(v_decl_223_);
switch(lean_obj_tag(v_value_224_))
{
case 3:
{
lean_object* v_declName_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___y_229_; uint8_t v___y_230_; 
v_declName_225_ = lean_ctor_get(v_value_224_, 0);
lean_inc(v_declName_225_);
lean_dec_ref_known(v_value_224_, 3);
v___x_226_ = lean_unsigned_to_nat(1u);
v___x_227_ = lean_mk_empty_array_with_capacity(v___x_226_);
v___x_228_ = lean_array_push(v___x_227_, v_declName_225_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go(v___x_228_, v_a_203_, v_a_204_, v_a_205_);
v___y_229_ = _res.v0;
v___y_230_ = _res.v1;
}
lean_dec_ref(v___x_228_);
struct lean_results_1 _res = {v___y_229_, v___y_230_};
return _res;
}
case 9:
{
lean_object* v_fn_231_; 
v_fn_231_ = lean_ctor_get(v_value_224_, 0);
lean_inc(v_fn_231_);
lean_dec_ref_known(v_value_224_, 2);
v_declName_208_ = v_fn_231_;
v___y_209_ = v_a_203_;
v___y_210_ = v_a_204_;
v___y_211_ = v_a_205_;
goto v___jp_207_;
}
case 10:
{
lean_object* v_fn_232_; 
v_fn_232_ = lean_ctor_get(v_value_224_, 0);
lean_inc(v_fn_232_);
lean_dec_ref_known(v_value_224_, 2);
v_declName_208_ = v_fn_232_;
v___y_209_ = v_a_203_;
v___y_210_ = v_a_204_;
v___y_211_ = v_a_205_;
goto v___jp_207_;
}
default: 
{
lean_object* v___x_233_; uint8_t v_tag_234_; 
lean_dec(v_value_224_);
v___x_233_ = lean_box(0);
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_233_, v_tag_234_};
return _res;
}
}
}
default: 
{
lean_object* v___x_235_; uint8_t v_tag_236_; 
lean_dec_ref(v_code_202_);
v___x_235_ = lean_box(0);
v_tag_236_ = 0;
struct lean_results_1 _res = {v___x_235_, v_tag_236_};
return _res;
}
}
v___jp_207_:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___y_215_; uint8_t v___y_216_; 
v___x_212_ = lean_unsigned_to_nat(1u);
v___x_213_ = lean_mk_empty_array_with_capacity(v___x_212_);
v___x_214_ = lean_array_push(v___x_213_, v_declName_208_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go(v___x_214_, v___y_209_, v___y_210_, v___y_211_);
v___y_215_ = _res.v0;
v___y_216_ = _res.v1;
}
lean_dec_ref(v___x_214_);
struct lean_results_1 _res = {v___y_215_, v___y_216_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0_spec__1(uint8_t v_pu_237_, lean_object* v_as_238_, size_t v_i_239_, size_t v_stop_240_, lean_object* v_b_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_){
_start:
{
lean_object* v___y_247_; uint8_t v___x_253_; 
v___x_253_ = lean_usize_dec_eq(v_i_239_, v_stop_240_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; 
v___x_254_ = lean_array_uget_borrowed(v_as_238_, v_i_239_);
switch(lean_obj_tag(v___x_254_))
{
case 0:
{
lean_object* v_code_255_; lean_object* v___x_256_; 
v_code_255_ = lean_ctor_get(v___x_254_, 2);
lean_inc_ref(v_code_255_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0(v_pu_237_, v_code_255_, v___y_242_, v___y_243_, v___y_244_);
v___x_256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_256_, 0, _res.v0);
}
v___y_247_ = v___x_256_;
goto v___jp_246_;
}
case 1:
{
lean_object* v_code_257_; lean_object* v___x_258_; 
v_code_257_ = lean_ctor_get(v___x_254_, 1);
lean_inc_ref(v_code_257_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0(v_pu_237_, v_code_257_, v___y_242_, v___y_243_, v___y_244_);
v___x_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_258_, 0, _res.v0);
}
v___y_247_ = v___x_258_;
goto v___jp_246_;
}
case 2:
{
lean_object* v_code_259_; lean_object* v___x_260_; 
v_code_259_ = lean_ctor_get(v___x_254_, 0);
lean_inc_ref(v_code_259_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0(v_pu_237_, v_code_259_, v___y_242_, v___y_243_, v___y_244_);
v___x_260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_260_, 0, _res.v0);
}
v___y_247_ = v___x_260_;
goto v___jp_246_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_261_; 
v_tag_261_ = 0;
struct lean_results_1 _res = {v_b_241_, v_tag_261_};
return _res;
}
v___jp_246_:
{
if (lean_ptr_tag(v___y_247_) == 0)
{
lean_object* v_a_248_; size_t v___x_249_; size_t v___x_250_; 
v_a_248_ = lean_ctor_get(v___y_247_, 0);
lean_inc(v_a_248_);
lean_dec_ref_known(v___y_247_, 1);
v___x_249_ = ((size_t)1ULL);
v___x_250_ = lean_usize_add(v_i_239_, v___x_249_);
v_i_239_ = v___x_250_;
v_b_241_ = v_a_248_;
goto _start;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_247_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_247_);
lean_dec_ref(v___y_247_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0(uint8_t v_pu_262_, lean_object* v_c_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v___y_268_; uint8_t v___y_269_; 
lean_inc_ref(v_c_263_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_visitCode(v_c_263_, v___y_264_, v___y_265_, v___y_266_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
lean_dec(v___y_268_);
switch(lean_ptr_tag(v_c_263_))
{
case 0:
{
lean_object* v_k_270_; 
v_k_270_ = lean_ctor_get(v_c_263_, 1);
lean_inc_ref(v_k_270_);
lean_dec_ref_known(v_c_263_, 2);
v_c_263_ = v_k_270_;
goto _start;
}
case 1:
{
lean_object* v_decl_273_; lean_object* v_k_274_; lean_object* v_value_275_; lean_object* v___y_276_; uint8_t v___y_277_; 
v_decl_273_ = lean_ctor_get(v_c_263_, 0);
lean_inc_ref(v_decl_273_);
v_k_274_ = lean_ctor_get(v_c_263_, 1);
lean_inc_ref(v_k_274_);
lean_dec_ref_known(v_c_263_, 2);
v_value_275_ = lean_ctor_get(v_decl_273_, 4);
lean_inc_ref(v_value_275_);
lean_dec_ref(v_decl_273_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0(v_pu_262_, v_value_275_, v___y_264_, v___y_265_, v___y_266_);
v___y_276_ = _res.v0;
v___y_277_ = _res.v1;
}
if (v___y_277_ == 0)
{
lean_dec(v___y_276_);
v_c_263_ = v_k_274_;
goto _start;
}
else
{
lean_dec_ref(v_k_274_);
struct lean_results_1 _res = {v___y_276_, v___y_277_};
return _res;
}
}
case 2:
{
lean_object* v_decl_280_; lean_object* v_k_281_; lean_object* v_value_282_; lean_object* v___y_283_; uint8_t v___y_284_; 
v_decl_280_ = lean_ctor_get(v_c_263_, 0);
lean_inc_ref(v_decl_280_);
v_k_281_ = lean_ctor_get(v_c_263_, 1);
lean_inc_ref(v_k_281_);
lean_dec_ref_known(v_c_263_, 2);
v_value_282_ = lean_ctor_get(v_decl_280_, 4);
lean_inc_ref(v_value_282_);
lean_dec_ref(v_decl_280_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0(v_pu_262_, v_value_282_, v___y_264_, v___y_265_, v___y_266_);
v___y_283_ = _res.v0;
v___y_284_ = _res.v1;
}
if (v___y_284_ == 0)
{
lean_dec(v___y_283_);
v_c_263_ = v_k_281_;
goto _start;
}
else
{
lean_dec_ref(v_k_281_);
struct lean_results_1 _res = {v___y_283_, v___y_284_};
return _res;
}
}
case 4:
{
lean_object* v_cases_287_; lean_object* v_alts_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; uint8_t v___x_292_; 
v_cases_287_ = lean_ctor_get(v_c_263_, 0);
lean_inc_ref(v_cases_287_);
lean_dec_ref_known(v_c_263_, 1);
v_alts_288_ = lean_ctor_get(v_cases_287_, 3);
lean_inc_ref(v_alts_288_);
lean_dec_ref(v_cases_287_);
v___x_289_ = lean_unsigned_to_nat(0u);
v___x_290_ = lean_array_get_size(v_alts_288_);
v___x_291_ = lean_box(0);
v___x_292_ = lean_nat_dec_lt(v___x_289_, v___x_290_);
if (v___x_292_ == 0)
{
uint8_t v_tag_293_; 
lean_dec_ref(v_alts_288_);
v_tag_293_ = 0;
struct lean_results_1 _res = {v___x_291_, v_tag_293_};
return _res;
}
else
{
size_t v___x_294_; size_t v___x_295_; lean_object* v___y_296_; uint8_t v___y_297_; 
v___x_294_ = ((size_t)0ULL);
v___x_295_ = lean_usize_of_nat(v___x_290_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0_spec__1(v_pu_262_, v_alts_288_, v___x_294_, v___x_295_, v___x_291_, v___y_264_, v___y_265_, v___y_266_);
v___y_296_ = _res.v0;
v___y_297_ = _res.v1;
}
lean_dec_ref(v_alts_288_);
struct lean_results_1 _res = {v___y_296_, v___y_297_};
return _res;
}
}
case 7:
{
lean_object* v_k_298_; 
v_k_298_ = lean_ctor_get(v_c_263_, 3);
lean_inc_ref(v_k_298_);
lean_dec_ref_known(v_c_263_, 4);
v_c_263_ = v_k_298_;
goto _start;
}
case 8:
{
lean_object* v_k_301_; 
v_k_301_ = lean_ctor_get(v_c_263_, 3);
lean_inc_ref(v_k_301_);
lean_dec_ref_known(v_c_263_, 4);
v_c_263_ = v_k_301_;
goto _start;
}
case 9:
{
lean_object* v_k_304_; 
v_k_304_ = lean_ctor_get(v_c_263_, 5);
lean_inc_ref(v_k_304_);
lean_dec_ref_known(v_c_263_, 6);
v_c_263_ = v_k_304_;
goto _start;
}
case 10:
{
lean_object* v_k_307_; 
v_k_307_ = lean_ctor_get(v_c_263_, 2);
lean_inc_ref(v_k_307_);
lean_dec_ref_known(v_c_263_, 3);
v_c_263_ = v_k_307_;
goto _start;
}
case 11:
{
lean_object* v_k_310_; 
v_k_310_ = lean_ctor_get(v_c_263_, 2);
lean_inc_ref(v_k_310_);
lean_dec_ref_known(v_c_263_, 3);
v_c_263_ = v_k_310_;
goto _start;
}
case 12:
{
lean_object* v_k_313_; 
v_k_313_ = lean_ctor_get(v_c_263_, 3);
lean_inc_ref(v_k_313_);
lean_dec_ref_known(v_c_263_, 4);
v_c_263_ = v_k_313_;
goto _start;
}
case 13:
{
lean_object* v_k_316_; 
v_k_316_ = lean_ctor_get(v_c_263_, 1);
lean_inc_ref(v_k_316_);
lean_dec_ref_known(v_c_263_, 2);
v_c_263_ = v_k_316_;
goto _start;
}
case 14:
{
lean_object* v_k_319_; 
v_k_319_ = lean_ctor_get(v_c_263_, 3);
lean_inc_ref(v_k_319_);
lean_dec_ref_known(v_c_263_, 4);
v_c_263_ = v_k_319_;
goto _start;
}
default: 
{
lean_object* v___x_322_; uint8_t v_tag_323_; 
lean_dec_ref(v_c_263_);
v___x_322_ = lean_box(0);
v_tag_323_ = 0;
struct lean_results_1 _res = {v___x_322_, v_tag_323_};
return _res;
}
}
}
else
{
lean_dec_ref(v_c_263_);
struct lean_results_1 _res = {v___y_268_, v___y_269_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___lam__0(uint8_t v___x_324_, lean_object* v_x_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_){
_start:
{
return l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0(v___x_324_, v_x_325_, v___y_326_, v___y_327_, v___y_328_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go___boxed(lean_object* v_names_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v_res_337_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go(v_names_332_, v_a_333_, v_a_334_, v_a_335_);
v_res_337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_337_, 0, _res.v0);
}
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec(v_a_333_);
lean_dec_ref(v_names_332_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0_spec__1___boxed(lean_object* v_pu_338_, lean_object* v_as_339_, lean_object* v_i_340_, lean_object* v_stop_341_, lean_object* v_b_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_){
_start:
{
uint8_t v_pu_boxed_347_; size_t v_i_boxed_348_; size_t v_stop_boxed_349_; lean_object* v_res_350_; 
v_pu_boxed_347_ = lean_unbox(v_pu_338_);
v_i_boxed_348_ = lean_unbox_usize(v_i_340_);
lean_dec(v_i_340_);
v_stop_boxed_349_ = lean_unbox_usize(v_stop_341_);
lean_dec(v_stop_341_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0_spec__1(v_pu_boxed_347_, v_as_339_, v_i_boxed_348_, v_stop_boxed_349_, v_b_342_, v___y_343_, v___y_344_, v___y_345_);
v_res_350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_350_, 0, _res.v0);
}
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
lean_dec(v___y_343_);
lean_dec_ref(v_as_339_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_visitCode___boxed(lean_object* v_code_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
lean_object* v_res_356_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_visitCode(v_code_351_, v_a_352_, v_a_353_, v_a_354_);
v_res_356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_356_, 0, _res.v0);
}
lean_dec(v_a_354_);
lean_dec_ref(v_a_353_);
lean_dec(v_a_352_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0___boxed(lean_object* v_pu_357_, lean_object* v_c_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
uint8_t v_pu_boxed_363_; lean_object* v_res_364_; 
v_pu_boxed_363_ = lean_unbox(v_pu_357_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Code_forM_go___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__0(v_pu_boxed_363_, v_c_358_, v___y_359_, v___y_360_, v___y_361_);
v_res_364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_364_, 0, _res.v0);
}
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
lean_dec(v___y_359_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3___boxed(lean_object* v_as_365_, lean_object* v_i_366_, lean_object* v_stop_367_, lean_object* v_b_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_){
_start:
{
size_t v_i_boxed_373_; size_t v_stop_boxed_374_; lean_object* v_res_375_; 
v_i_boxed_373_ = lean_unbox_usize(v_i_366_);
lean_dec(v_i_366_);
v_stop_boxed_374_ = lean_unbox_usize(v_stop_367_);
lean_dec(v_stop_367_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__3(v_as_365_, v_i_boxed_373_, v_stop_boxed_374_, v_b_368_, v___y_369_, v___y_370_, v___y_371_);
v_res_375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_375_, 0, _res.v0);
}
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
lean_dec(v___y_369_);
lean_dec_ref(v_as_365_);
return v_res_375_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1(uint8_t v_pu_376_, lean_object* v_f_377_, lean_object* v_v_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1___redArg(v_f_377_, v_v_378_, v___y_379_, v___y_380_, v___y_381_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1___boxed(lean_object* v_pu_385_, lean_object* v_f_386_, lean_object* v_v_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_){
_start:
{
uint8_t v_pu_boxed_392_; lean_object* v_res_393_; 
v_pu_boxed_392_ = lean_unbox(v_pu_385_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go_spec__1(v_pu_boxed_392_, v_f_386_, v_v_387_, v___y_388_, v___y_389_, v___y_390_);
v_res_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_393_, 0, _res.v0);
}
lean_dec(v___y_390_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_388_);
return v_res_393_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_collectUsedDecls___closed__1(void){
_start:
{
lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_396_ = ((lean_object*)(l_Lean_Compiler_LCNF_collectUsedDecls___closed__0));
v___x_397_ = l_Lean_NameSet_empty;
v___x_398_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
lean_ctor_set(v___x_398_, 1, v___x_396_);
lean_ctor_set(v___x_398_, 2, v___x_396_);
return v___x_398_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_collectUsedDecls(lean_object* v_decls_399_, lean_object* v_a_400_, lean_object* v_a_401_){
_start:
{
lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___y_405_; uint8_t v___y_406_; 
v___x_403_ = lean_obj_once(&l_Lean_Compiler_LCNF_collectUsedDecls___closed__1, &l_Lean_Compiler_LCNF_collectUsedDecls___closed__1_once, _init_l_Lean_Compiler_LCNF_collectUsedDecls___closed__1);
v___x_404_ = lean_st_mk_ref(v___x_403_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_EmitUtil_0__Lean_Compiler_LCNF_collectUsedDecls_go(v_decls_399_, v___x_404_, v_a_400_, v_a_401_);
v___y_405_ = _res.v0;
v___y_406_ = _res.v1;
}
if (v___y_406_ == 0)
{
lean_object* v___x_407_; lean_object* v_localDecls_408_; lean_object* v_extSigs_409_; lean_object* v___x_410_; uint8_t v_tag_411_; 
lean_dec(v___y_405_);
v___x_407_ = lean_st_ref_get(v___x_404_);
lean_dec(v___x_404_);
v_localDecls_408_ = lean_ctor_get(v___x_407_, 1);
lean_inc_ref(v_localDecls_408_);
v_extSigs_409_ = lean_ctor_get(v___x_407_, 2);
lean_inc_ref(v_extSigs_409_);
lean_dec(v___x_407_);
v___x_410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_410_, 0, v_localDecls_408_);
lean_ctor_set(v___x_410_, 1, v_extSigs_409_);
v_tag_411_ = 0;
struct lean_results_1 _res = {v___x_410_, v_tag_411_};
return _res;
}
else
{
uint8_t v_tag_412_; 
lean_dec(v___x_404_);
v_tag_412_ = 1;
struct lean_results_1 _res = {v___y_405_, v_tag_412_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_collectUsedDecls___boxed(lean_object* v_decls_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_){
_start:
{
lean_object* v_res_417_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_collectUsedDecls(v_decls_413_, v_a_414_, v_a_415_);
v_res_417_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_417_, 0, _res.v0);
}
lean_dec(v_a_415_);
lean_dec_ref(v_a_414_);
lean_dec_ref(v_decls_413_);
return v_res_417_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_usesModuleFrom_spec__0(lean_object* v_modulePrefix_418_, lean_object* v_as_419_, size_t v_i_420_, size_t v_stop_421_){
_start:
{
uint8_t v___x_426_; 
v___x_426_ = lean_usize_dec_eq(v_i_420_, v_stop_421_);
if (v___x_426_ == 0)
{
lean_object* v___x_427_; lean_object* v_toImport_428_; uint8_t v_irPhases_429_; uint8_t v___x_430_; uint8_t v___x_431_; 
v___x_427_ = lean_array_uget_borrowed(v_as_419_, v_i_420_);
v_toImport_428_ = lean_ctor_get(v___x_427_, 0);
v_irPhases_429_ = lean_ctor_get_uint8(v___x_427_, sizeof(void*)*1);
v___x_430_ = 1;
v___x_431_ = l_Lean_instBEqIRPhases_beq(v_irPhases_429_, v___x_430_);
if (v___x_431_ == 0)
{
lean_object* v_module_432_; uint8_t v___x_433_; 
v_module_432_ = lean_ctor_get(v_toImport_428_, 0);
v___x_433_ = l_Lean_Name_isPrefixOf(v_modulePrefix_418_, v_module_432_);
if (v___x_433_ == 0)
{
goto v___jp_422_;
}
else
{
return v___x_433_;
}
}
else
{
goto v___jp_422_;
}
}
else
{
uint8_t v___x_434_; 
v___x_434_ = 0;
return v___x_434_;
}
v___jp_422_:
{
size_t v___x_423_; size_t v___x_424_; 
v___x_423_ = ((size_t)1ULL);
v___x_424_ = lean_usize_add(v_i_420_, v___x_423_);
v_i_420_ = v___x_424_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_usesModuleFrom_spec__0___boxed(lean_object* v_modulePrefix_435_, lean_object* v_as_436_, lean_object* v_i_437_, lean_object* v_stop_438_){
_start:
{
size_t v_i_boxed_439_; size_t v_stop_boxed_440_; uint8_t v_res_441_; lean_object* v_r_442_; 
v_i_boxed_439_ = lean_unbox_usize(v_i_437_);
lean_dec(v_i_437_);
v_stop_boxed_440_ = lean_unbox_usize(v_stop_438_);
lean_dec(v_stop_438_);
v_res_441_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_usesModuleFrom_spec__0(v_modulePrefix_435_, v_as_436_, v_i_boxed_439_, v_stop_boxed_440_);
lean_dec_ref(v_as_436_);
lean_dec(v_modulePrefix_435_);
v_r_442_ = lean_box(v_res_441_);
return v_r_442_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_usesModuleFrom(lean_object* v_env_443_, lean_object* v_modulePrefix_444_){
_start:
{
lean_object* v___x_445_; lean_object* v_modules_446_; lean_object* v___x_447_; lean_object* v___x_448_; uint8_t v___x_449_; 
v___x_445_ = l_Lean_Environment_header(v_env_443_);
v_modules_446_ = lean_ctor_get(v___x_445_, 3);
lean_inc_ref(v_modules_446_);
lean_dec_ref(v___x_445_);
v___x_447_ = lean_unsigned_to_nat(0u);
v___x_448_ = lean_array_get_size(v_modules_446_);
v___x_449_ = lean_nat_dec_lt(v___x_447_, v___x_448_);
if (v___x_449_ == 0)
{
lean_dec_ref(v_modules_446_);
return v___x_449_;
}
else
{
if (v___x_449_ == 0)
{
lean_dec_ref(v_modules_446_);
return v___x_449_;
}
else
{
size_t v___x_450_; size_t v___x_451_; uint8_t v___x_452_; 
v___x_450_ = ((size_t)0ULL);
v___x_451_ = lean_usize_of_nat(v___x_448_);
v___x_452_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_usesModuleFrom_spec__0(v_modulePrefix_444_, v_modules_446_, v___x_450_, v___x_451_);
lean_dec_ref(v_modules_446_);
return v___x_452_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_usesModuleFrom___boxed(lean_object* v_env_453_, lean_object* v_modulePrefix_454_){
_start:
{
uint8_t v_res_455_; lean_object* v_r_456_; 
v_res_455_ = l_Lean_Compiler_LCNF_usesModuleFrom(v_env_453_, v_modulePrefix_454_);
lean_dec(v_modulePrefix_454_);
lean_dec_ref(v_env_453_);
v_r_456_ = lean_box(v_res_455_);
return v_r_456_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_InitAttr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_EmitUtil(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_EmitUtil(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_InitAttr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_EmitUtil(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_EmitUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_EmitUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_EmitUtil(builtin);
}
#ifdef __cplusplus
}
#endif
