// Lean compiler output
// Module: Lean.Meta.Tactic.Simp.InstanceGuard
// Imports: public import Lean.Meta.SynthInstance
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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isInstanceTypeDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_trySynthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t);
uint8_t l_Lean_BinderInfo_isExplicit(uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isClass_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_toleratesMistypedInstanceType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "the instance argument"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__1;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "\nof"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__3;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "\nwould then not have the expected type"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__4_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__5;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "\nat `.instances` transparency, and no usable replacement instance was found"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__7;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__8 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__8_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_checkInstanceArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_checkInstanceArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_couldBeInstanceParam___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(lean_object* v_k_1_, uint8_t v_allowLevelAssignments_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_2_, v_k_1_, v___y_3_, v___y_4_, v___y_5_, v___y_6_);
if (lean_obj_tag(v___x_8_) == 0)
{
lean_object* v_a_9_; lean_object* v___x_11_; uint8_t v_isShared_12_; uint8_t v_isSharedCheck_16_; 
v_a_9_ = lean_ctor_get(v___x_8_, 0);
v_isSharedCheck_16_ = !lean_is_exclusive(v___x_8_);
if (v_isSharedCheck_16_ == 0)
{
v___x_11_ = v___x_8_;
v_isShared_12_ = v_isSharedCheck_16_;
goto v_resetjp_10_;
}
else
{
lean_inc(v_a_9_);
lean_dec(v___x_8_);
v___x_11_ = lean_box(0);
v_isShared_12_ = v_isSharedCheck_16_;
goto v_resetjp_10_;
}
v_resetjp_10_:
{
lean_object* v___x_14_; 
if (v_isShared_12_ == 0)
{
v___x_14_ = v___x_11_;
goto v_reusejp_13_;
}
else
{
lean_object* v_reuseFailAlloc_15_; 
v_reuseFailAlloc_15_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_15_, 0, v_a_9_);
v___x_14_ = v_reuseFailAlloc_15_;
goto v_reusejp_13_;
}
v_reusejp_13_:
{
return v___x_14_;
}
}
}
else
{
lean_object* v_a_17_; lean_object* v___x_19_; uint8_t v_isShared_20_; uint8_t v_isSharedCheck_24_; 
v_a_17_ = lean_ctor_get(v___x_8_, 0);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_8_);
if (v_isSharedCheck_24_ == 0)
{
v___x_19_ = v___x_8_;
v_isShared_20_ = v_isSharedCheck_24_;
goto v_resetjp_18_;
}
else
{
lean_inc(v_a_17_);
lean_dec(v___x_8_);
v___x_19_ = lean_box(0);
v_isShared_20_ = v_isSharedCheck_24_;
goto v_resetjp_18_;
}
v_resetjp_18_:
{
lean_object* v___x_22_; 
if (v_isShared_20_ == 0)
{
v___x_22_ = v___x_19_;
goto v_reusejp_21_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_a_17_);
v___x_22_ = v_reuseFailAlloc_23_;
goto v_reusejp_21_;
}
v_reusejp_21_:
{
return v___x_22_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg___boxed(lean_object* v_k_25_, lean_object* v_allowLevelAssignments_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_32_; lean_object* v_res_33_; 
v_allowLevelAssignments_boxed_32_ = lean_unbox(v_allowLevelAssignments_26_);
v_res_33_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(v_k_25_, v_allowLevelAssignments_boxed_32_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
lean_dec(v___y_28_);
lean_dec_ref(v___y_27_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0(lean_object* v_00_u03b1_34_, lean_object* v_k_35_, uint8_t v_allowLevelAssignments_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(v_k_35_, v_allowLevelAssignments_36_, v___y_37_, v___y_38_, v___y_39_, v___y_40_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___boxed(lean_object* v_00_u03b1_43_, lean_object* v_k_44_, lean_object* v_allowLevelAssignments_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_51_; lean_object* v_res_52_; 
v_allowLevelAssignments_boxed_51_ = lean_unbox(v_allowLevelAssignments_45_);
v_res_52_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0(v_00_u03b1_43_, v_k_44_, v_allowLevelAssignments_boxed_51_, v___y_46_, v___y_47_, v___y_48_, v___y_49_);
lean_dec(v___y_49_);
lean_dec_ref(v___y_48_);
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0(lean_object* v_expected_53_, lean_object* v_a_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = l_Lean_Meta_isInstanceTypeDefEq(v_expected_53_, v_a_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_);
if (lean_obj_tag(v___x_60_) == 0)
{
return v___x_60_;
}
else
{
lean_object* v_a_61_; uint8_t v___x_62_; 
v_a_61_ = lean_ctor_get(v___x_60_, 0);
v___x_62_ = l_Lean_Exception_isInterrupt(v_a_61_);
if (v___x_62_ == 0)
{
uint8_t v___x_63_; 
lean_inc(v_a_61_);
v___x_63_ = l_Lean_Exception_isRuntime(v_a_61_);
if (v___x_63_ == 0)
{
lean_object* v___x_65_; uint8_t v_isShared_66_; uint8_t v_isSharedCheck_71_; 
v_isSharedCheck_71_ = !lean_is_exclusive(v___x_60_);
if (v_isSharedCheck_71_ == 0)
{
lean_object* v_unused_72_; 
v_unused_72_ = lean_ctor_get(v___x_60_, 0);
lean_dec(v_unused_72_);
v___x_65_ = v___x_60_;
v_isShared_66_ = v_isSharedCheck_71_;
goto v_resetjp_64_;
}
else
{
lean_dec(v___x_60_);
v___x_65_ = lean_box(0);
v_isShared_66_ = v_isSharedCheck_71_;
goto v_resetjp_64_;
}
v_resetjp_64_:
{
lean_object* v___x_67_; lean_object* v___x_69_; 
v___x_67_ = lean_box(v___x_63_);
if (v_isShared_66_ == 0)
{
lean_ctor_set_tag(v___x_65_, 0);
lean_ctor_set(v___x_65_, 0, v___x_67_);
v___x_69_ = v___x_65_;
goto v_reusejp_68_;
}
else
{
lean_object* v_reuseFailAlloc_70_; 
v_reuseFailAlloc_70_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_70_, 0, v___x_67_);
v___x_69_ = v_reuseFailAlloc_70_;
goto v_reusejp_68_;
}
v_reusejp_68_:
{
return v___x_69_;
}
}
}
else
{
return v___x_60_;
}
}
else
{
return v___x_60_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0___boxed(lean_object* v_expected_73_, lean_object* v_a_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_res_80_; 
v_res_80_ = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0(v_expected_73_, v_a_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_);
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
lean_dec(v___y_76_);
lean_dec_ref(v___y_75_);
return v_res_80_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1(lean_object* v_expected_81_, lean_object* v___x_82_, lean_object* v_inst_83_, uint8_t v___x_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
lean_object* v___y_91_; lean_object* v___x_108_; 
v___x_108_ = l_Lean_Meta_trySynthInstance(v_expected_81_, v___x_82_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
if (lean_obj_tag(v___x_108_) == 0)
{
lean_object* v_a_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_151_; 
v_a_109_ = lean_ctor_get(v___x_108_, 0);
v_isSharedCheck_151_ = !lean_is_exclusive(v___x_108_);
if (v_isSharedCheck_151_ == 0)
{
v___x_111_ = v___x_108_;
v_isShared_112_ = v_isSharedCheck_151_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_a_109_);
lean_dec(v___x_108_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_151_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
if (lean_obj_tag(v_a_109_) == 1)
{
lean_object* v_a_113_; uint8_t v___y_115_; uint16_t v_optionFlags_140_; uint16_t v___x_141_; uint16_t v___x_142_; uint16_t v___x_143_; uint8_t v___x_144_; 
lean_del_object(v___x_111_);
v_a_113_ = lean_ctor_get(v_a_109_, 0);
lean_inc(v_a_113_);
lean_dec_ref_known(v_a_109_, 1);
v_optionFlags_140_ = lean_ctor_get_uint16(v___y_87_, sizeof(void*)*3);
v___x_141_ = 1;
v___x_142_ = lean_uint16_land(v_optionFlags_140_, v___x_141_);
v___x_143_ = 0;
v___x_144_ = lean_uint16_dec_eq(v___x_142_, v___x_143_);
if (v___x_144_ == 0)
{
uint8_t v___x_145_; 
v___x_145_ = 5;
v___y_115_ = v___x_145_;
goto v___jp_114_;
}
else
{
uint8_t v___x_146_; 
v___x_146_ = 1;
v___y_115_ = v___x_146_;
goto v___jp_114_;
}
v___jp_114_:
{
lean_object* v___x_116_; uint8_t v_transparency_117_; uint8_t v___x_118_; 
v___x_116_ = l_Lean_Meta_Context_config(v___y_85_);
v_transparency_117_ = lean_ctor_get_uint8(v___x_116_, 9);
lean_dec_ref(v___x_116_);
v___x_118_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_117_, v___y_115_);
if (v___x_118_ == 0)
{
lean_object* v_keyedConfig_119_; uint8_t v_trackZetaDelta_120_; lean_object* v_zetaDeltaSet_121_; lean_object* v_lctx_122_; lean_object* v_localInstances_123_; lean_object* v_defEqCtx_x3f_124_; lean_object* v_synthPendingDepth_125_; lean_object* v_customCanUnfoldPredicate_x3f_126_; uint8_t v_univApprox_127_; uint8_t v_inTypeClassResolution_128_; uint8_t v_cacheInferType_129_; lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_138_; 
v_keyedConfig_119_ = lean_ctor_get(v___y_85_, 0);
v_trackZetaDelta_120_ = lean_ctor_get_uint8(v___y_85_, sizeof(void*)*7);
v_zetaDeltaSet_121_ = lean_ctor_get(v___y_85_, 1);
v_lctx_122_ = lean_ctor_get(v___y_85_, 2);
v_localInstances_123_ = lean_ctor_get(v___y_85_, 3);
v_defEqCtx_x3f_124_ = lean_ctor_get(v___y_85_, 4);
v_synthPendingDepth_125_ = lean_ctor_get(v___y_85_, 5);
v_customCanUnfoldPredicate_x3f_126_ = lean_ctor_get(v___y_85_, 6);
v_univApprox_127_ = lean_ctor_get_uint8(v___y_85_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_128_ = lean_ctor_get_uint8(v___y_85_, sizeof(void*)*7 + 2);
v_cacheInferType_129_ = lean_ctor_get_uint8(v___y_85_, sizeof(void*)*7 + 3);
v_isSharedCheck_138_ = !lean_is_exclusive(v___y_85_);
if (v_isSharedCheck_138_ == 0)
{
v___x_131_ = v___y_85_;
v_isShared_132_ = v_isSharedCheck_138_;
goto v_resetjp_130_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_126_);
lean_inc(v_synthPendingDepth_125_);
lean_inc(v_defEqCtx_x3f_124_);
lean_inc(v_localInstances_123_);
lean_inc(v_lctx_122_);
lean_inc(v_zetaDeltaSet_121_);
lean_inc(v_keyedConfig_119_);
lean_dec(v___y_85_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_138_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v___x_133_; lean_object* v___x_135_; 
v___x_133_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___y_115_, v_keyedConfig_119_);
if (v_isShared_132_ == 0)
{
lean_ctor_set(v___x_131_, 0, v___x_133_);
v___x_135_ = v___x_131_;
goto v_reusejp_134_;
}
else
{
lean_object* v_reuseFailAlloc_137_; 
v_reuseFailAlloc_137_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_137_, 0, v___x_133_);
lean_ctor_set(v_reuseFailAlloc_137_, 1, v_zetaDeltaSet_121_);
lean_ctor_set(v_reuseFailAlloc_137_, 2, v_lctx_122_);
lean_ctor_set(v_reuseFailAlloc_137_, 3, v_localInstances_123_);
lean_ctor_set(v_reuseFailAlloc_137_, 4, v_defEqCtx_x3f_124_);
lean_ctor_set(v_reuseFailAlloc_137_, 5, v_synthPendingDepth_125_);
lean_ctor_set(v_reuseFailAlloc_137_, 6, v_customCanUnfoldPredicate_x3f_126_);
lean_ctor_set_uint8(v_reuseFailAlloc_137_, sizeof(void*)*7, v_trackZetaDelta_120_);
lean_ctor_set_uint8(v_reuseFailAlloc_137_, sizeof(void*)*7 + 1, v_univApprox_127_);
lean_ctor_set_uint8(v_reuseFailAlloc_137_, sizeof(void*)*7 + 2, v_inTypeClassResolution_128_);
lean_ctor_set_uint8(v_reuseFailAlloc_137_, sizeof(void*)*7 + 3, v_cacheInferType_129_);
v___x_135_ = v_reuseFailAlloc_137_;
goto v_reusejp_134_;
}
v_reusejp_134_:
{
lean_object* v___x_136_; 
v___x_136_ = l_Lean_Meta_isExprDefEqGuarded(v_inst_83_, v_a_113_, v___x_135_, v___y_86_, v___y_87_, v___y_88_);
lean_dec_ref(v___x_135_);
v___y_91_ = v___x_136_;
goto v___jp_90_;
}
}
}
else
{
lean_object* v___x_139_; 
v___x_139_ = l_Lean_Meta_isExprDefEqGuarded(v_inst_83_, v_a_113_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
lean_dec_ref(v___y_85_);
v___y_91_ = v___x_139_;
goto v___jp_90_;
}
}
}
else
{
lean_object* v___x_147_; lean_object* v___x_149_; 
lean_dec(v_a_109_);
lean_dec_ref(v___y_85_);
lean_dec_ref(v_inst_83_);
v___x_147_ = lean_box(v___x_84_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 0, v___x_147_);
v___x_149_ = v___x_111_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_150_; 
v_reuseFailAlloc_150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_150_, 0, v___x_147_);
v___x_149_ = v_reuseFailAlloc_150_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
return v___x_149_;
}
}
}
}
else
{
lean_object* v_a_152_; lean_object* v___x_154_; uint8_t v_isShared_155_; uint8_t v_isSharedCheck_168_; 
lean_dec_ref(v___y_85_);
lean_dec_ref(v_inst_83_);
v_a_152_ = lean_ctor_get(v___x_108_, 0);
v_isSharedCheck_168_ = !lean_is_exclusive(v___x_108_);
if (v_isSharedCheck_168_ == 0)
{
v___x_154_ = v___x_108_;
v_isShared_155_ = v_isSharedCheck_168_;
goto v_resetjp_153_;
}
else
{
lean_inc(v_a_152_);
lean_dec(v___x_108_);
v___x_154_ = lean_box(0);
v_isShared_155_ = v_isSharedCheck_168_;
goto v_resetjp_153_;
}
v_resetjp_153_:
{
uint8_t v___x_156_; 
v___x_156_ = l_Lean_Exception_isInterrupt(v_a_152_);
if (v___x_156_ == 0)
{
uint8_t v___x_157_; 
lean_inc(v_a_152_);
v___x_157_ = l_Lean_Exception_isRuntime(v_a_152_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; lean_object* v___x_160_; 
lean_dec(v_a_152_);
v___x_158_ = lean_box(v___x_84_);
if (v_isShared_155_ == 0)
{
lean_ctor_set_tag(v___x_154_, 0);
lean_ctor_set(v___x_154_, 0, v___x_158_);
v___x_160_ = v___x_154_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_158_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
else
{
lean_object* v___x_163_; 
if (v_isShared_155_ == 0)
{
v___x_163_ = v___x_154_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v_a_152_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
}
else
{
lean_object* v___x_166_; 
if (v_isShared_155_ == 0)
{
v___x_166_ = v___x_154_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v_a_152_);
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
v___jp_90_:
{
if (lean_obj_tag(v___y_91_) == 0)
{
lean_object* v_a_92_; lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_99_; 
v_a_92_ = lean_ctor_get(v___y_91_, 0);
v_isSharedCheck_99_ = !lean_is_exclusive(v___y_91_);
if (v_isSharedCheck_99_ == 0)
{
v___x_94_ = v___y_91_;
v_isShared_95_ = v_isSharedCheck_99_;
goto v_resetjp_93_;
}
else
{
lean_inc(v_a_92_);
lean_dec(v___y_91_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_99_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
lean_object* v___x_97_; 
if (v_isShared_95_ == 0)
{
v___x_97_ = v___x_94_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v_a_92_);
v___x_97_ = v_reuseFailAlloc_98_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return v___x_97_;
}
}
}
else
{
lean_object* v_a_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_107_; 
v_a_100_ = lean_ctor_get(v___y_91_, 0);
v_isSharedCheck_107_ = !lean_is_exclusive(v___y_91_);
if (v_isSharedCheck_107_ == 0)
{
v___x_102_ = v___y_91_;
v_isShared_103_ = v_isSharedCheck_107_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_a_100_);
lean_dec(v___y_91_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_107_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v___x_105_; 
if (v_isShared_103_ == 0)
{
v___x_105_ = v___x_102_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v_a_100_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
return v___x_105_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1___boxed(lean_object* v_expected_169_, lean_object* v___x_170_, lean_object* v_inst_171_, lean_object* v___x_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_){
_start:
{
uint8_t v___x_3125__boxed_178_; lean_object* v_res_179_; 
v___x_3125__boxed_178_ = lean_unbox(v___x_172_);
v_res_179_ = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1(v_expected_169_, v___x_170_, v_inst_171_, v___x_3125__boxed_178_, v___y_173_, v___y_174_, v___y_175_, v___y_176_);
lean_dec(v___y_176_);
lean_dec_ref(v___y_175_);
lean_dec(v___y_174_);
return v_res_179_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance(lean_object* v_expected_180_, lean_object* v_inst_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_){
_start:
{
lean_object* v___x_187_; 
lean_inc_ref(v_inst_181_);
v___x_187_ = lean_infer_type(v_inst_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_);
if (lean_obj_tag(v___x_187_) == 0)
{
lean_object* v_a_188_; lean_object* v___f_189_; uint8_t v___x_190_; lean_object* v___x_191_; 
v_a_188_ = lean_ctor_get(v___x_187_, 0);
lean_inc(v_a_188_);
lean_dec_ref_known(v___x_187_, 1);
lean_inc_ref(v_expected_180_);
v___f_189_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0___boxed), 7, 2);
lean_closure_set(v___f_189_, 0, v_expected_180_);
lean_closure_set(v___f_189_, 1, v_a_188_);
v___x_190_ = 0;
v___x_191_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(v___f_189_, v___x_190_, v_a_182_, v_a_183_, v_a_184_, v_a_185_);
if (lean_obj_tag(v___x_191_) == 0)
{
lean_object* v_a_192_; uint8_t v___x_193_; 
v_a_192_ = lean_ctor_get(v___x_191_, 0);
v___x_193_ = lean_unbox(v_a_192_);
if (v___x_193_ == 0)
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___f_196_; lean_object* v___x_197_; 
lean_dec_ref_known(v___x_191_, 1);
v___x_194_ = lean_box(0);
v___x_195_ = lean_box(v___x_190_);
v___f_196_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1___boxed), 9, 4);
lean_closure_set(v___f_196_, 0, v_expected_180_);
lean_closure_set(v___f_196_, 1, v___x_194_);
lean_closure_set(v___f_196_, 2, v_inst_181_);
lean_closure_set(v___f_196_, 3, v___x_195_);
v___x_197_ = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(v___f_196_, v___x_190_, v_a_182_, v_a_183_, v_a_184_, v_a_185_);
return v___x_197_;
}
else
{
lean_dec_ref(v_inst_181_);
lean_dec_ref(v_expected_180_);
return v___x_191_;
}
}
else
{
lean_dec_ref(v_inst_181_);
lean_dec_ref(v_expected_180_);
return v___x_191_;
}
}
else
{
lean_object* v_a_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_205_; 
lean_dec_ref(v_inst_181_);
lean_dec_ref(v_expected_180_);
v_a_198_ = lean_ctor_get(v___x_187_, 0);
v_isSharedCheck_205_ = !lean_is_exclusive(v___x_187_);
if (v_isSharedCheck_205_ == 0)
{
v___x_200_ = v___x_187_;
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_a_198_);
lean_dec(v___x_187_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_203_; 
if (v_isShared_201_ == 0)
{
v___x_203_ = v___x_200_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v_a_198_);
v___x_203_ = v_reuseFailAlloc_204_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
return v___x_203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___boxed(lean_object* v_expected_206_, lean_object* v_inst_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
v_res_213_ = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance(v_expected_206_, v_inst_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_);
lean_dec(v_a_211_);
lean_dec_ref(v_a_210_);
lean_dec(v_a_209_);
lean_dec_ref(v_a_208_);
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f(lean_object* v_c_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_){
_start:
{
lean_object* v_type_220_; 
v_type_220_ = lean_ctor_get(v_c_214_, 0);
lean_inc_ref(v_type_220_);
if (lean_obj_tag(v_type_220_) == 7)
{
lean_object* v_args_221_; lean_object* v_start_222_; lean_object* v_pos_223_; lean_object* v___x_225_; uint8_t v_isShared_226_; uint8_t v_isSharedCheck_241_; 
v_args_221_ = lean_ctor_get(v_c_214_, 1);
v_start_222_ = lean_ctor_get(v_c_214_, 2);
v_pos_223_ = lean_ctor_get(v_c_214_, 3);
v_isSharedCheck_241_ = !lean_is_exclusive(v_c_214_);
if (v_isSharedCheck_241_ == 0)
{
lean_object* v_unused_242_; 
v_unused_242_ = lean_ctor_get(v_c_214_, 0);
lean_dec(v_unused_242_);
v___x_225_ = v_c_214_;
v_isShared_226_ = v_isSharedCheck_241_;
goto v_resetjp_224_;
}
else
{
lean_inc(v_pos_223_);
lean_inc(v_start_222_);
lean_inc(v_args_221_);
lean_dec(v_c_214_);
v___x_225_ = lean_box(0);
v_isShared_226_ = v_isSharedCheck_241_;
goto v_resetjp_224_;
}
v_resetjp_224_:
{
lean_object* v_binderType_227_; lean_object* v_body_228_; uint8_t v_binderInfo_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_234_; 
v_binderType_227_ = lean_ctor_get(v_type_220_, 1);
lean_inc_ref(v_binderType_227_);
v_body_228_ = lean_ctor_get(v_type_220_, 2);
lean_inc_ref(v_body_228_);
v_binderInfo_229_ = lean_ctor_get_uint8(v_type_220_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_220_, 3);
v___x_230_ = lean_expr_instantiate_rev_range(v_binderType_227_, v_start_222_, v_pos_223_, v_args_221_);
lean_dec_ref(v_binderType_227_);
v___x_231_ = lean_unsigned_to_nat(1u);
v___x_232_ = lean_nat_add(v_pos_223_, v___x_231_);
lean_dec(v_pos_223_);
if (v_isShared_226_ == 0)
{
lean_ctor_set(v___x_225_, 3, v___x_232_);
lean_ctor_set(v___x_225_, 0, v_body_228_);
v___x_234_ = v___x_225_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v_body_228_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v_args_221_);
lean_ctor_set(v_reuseFailAlloc_240_, 2, v_start_222_);
lean_ctor_set(v_reuseFailAlloc_240_, 3, v___x_232_);
v___x_234_ = v_reuseFailAlloc_240_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_235_ = lean_box(v_binderInfo_229_);
v___x_236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_236_, 0, v___x_235_);
lean_ctor_set(v___x_236_, 1, v___x_234_);
v___x_237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_230_);
lean_ctor_set(v___x_237_, 1, v___x_236_);
v___x_238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
v___x_239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
return v___x_239_;
}
}
}
else
{
lean_object* v_args_243_; lean_object* v_start_244_; lean_object* v_pos_245_; lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_283_; 
v_args_243_ = lean_ctor_get(v_c_214_, 1);
v_start_244_ = lean_ctor_get(v_c_214_, 2);
v_pos_245_ = lean_ctor_get(v_c_214_, 3);
v_isSharedCheck_283_ = !lean_is_exclusive(v_c_214_);
if (v_isSharedCheck_283_ == 0)
{
lean_object* v_unused_284_; 
v_unused_284_ = lean_ctor_get(v_c_214_, 0);
lean_dec(v_unused_284_);
v___x_247_ = v_c_214_;
v_isShared_248_ = v_isSharedCheck_283_;
goto v_resetjp_246_;
}
else
{
lean_inc(v_pos_245_);
lean_inc(v_start_244_);
lean_inc(v_args_243_);
lean_dec(v_c_214_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_283_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = lean_expr_instantiate_rev_range(v_type_220_, v_start_244_, v_pos_245_, v_args_243_);
lean_dec(v_start_244_);
lean_dec_ref(v_type_220_);
v___x_250_ = l_Lean_Meta_whnfD(v___x_249_, v_a_215_, v_a_216_, v_a_217_, v_a_218_);
if (lean_obj_tag(v___x_250_) == 0)
{
lean_object* v_a_251_; lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_274_; 
v_a_251_ = lean_ctor_get(v___x_250_, 0);
v_isSharedCheck_274_ = !lean_is_exclusive(v___x_250_);
if (v_isSharedCheck_274_ == 0)
{
v___x_253_ = v___x_250_;
v_isShared_254_ = v_isSharedCheck_274_;
goto v_resetjp_252_;
}
else
{
lean_inc(v_a_251_);
lean_dec(v___x_250_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_274_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
if (lean_obj_tag(v_a_251_) == 7)
{
lean_object* v_binderType_255_; lean_object* v_body_256_; uint8_t v_binderInfo_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_261_; 
v_binderType_255_ = lean_ctor_get(v_a_251_, 1);
lean_inc_ref(v_binderType_255_);
v_body_256_ = lean_ctor_get(v_a_251_, 2);
lean_inc_ref(v_body_256_);
v_binderInfo_257_ = lean_ctor_get_uint8(v_a_251_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_a_251_, 3);
v___x_258_ = lean_unsigned_to_nat(1u);
v___x_259_ = lean_nat_add(v_pos_245_, v___x_258_);
if (v_isShared_248_ == 0)
{
lean_ctor_set(v___x_247_, 3, v___x_259_);
lean_ctor_set(v___x_247_, 2, v_pos_245_);
lean_ctor_set(v___x_247_, 0, v_body_256_);
v___x_261_ = v___x_247_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v_body_256_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v_args_243_);
lean_ctor_set(v_reuseFailAlloc_269_, 2, v_pos_245_);
lean_ctor_set(v_reuseFailAlloc_269_, 3, v___x_259_);
v___x_261_ = v_reuseFailAlloc_269_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_267_; 
v___x_262_ = lean_box(v_binderInfo_257_);
v___x_263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_263_, 0, v___x_262_);
lean_ctor_set(v___x_263_, 1, v___x_261_);
v___x_264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_264_, 0, v_binderType_255_);
lean_ctor_set(v___x_264_, 1, v___x_263_);
v___x_265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_265_, 0, v___x_264_);
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 0, v___x_265_);
v___x_267_ = v___x_253_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v___x_265_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
return v___x_267_;
}
}
}
else
{
lean_object* v___x_270_; lean_object* v___x_272_; 
lean_dec(v_a_251_);
lean_del_object(v___x_247_);
lean_dec(v_pos_245_);
lean_dec_ref(v_args_243_);
v___x_270_ = lean_box(0);
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 0, v___x_270_);
v___x_272_ = v___x_253_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v___x_270_);
v___x_272_ = v_reuseFailAlloc_273_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
return v___x_272_;
}
}
}
}
else
{
lean_object* v_a_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_282_; 
lean_del_object(v___x_247_);
lean_dec(v_pos_245_);
lean_dec_ref(v_args_243_);
v_a_275_ = lean_ctor_get(v___x_250_, 0);
v_isSharedCheck_282_ = !lean_is_exclusive(v___x_250_);
if (v_isSharedCheck_282_ == 0)
{
v___x_277_ = v___x_250_;
v_isShared_278_ = v_isSharedCheck_282_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_a_275_);
lean_dec(v___x_250_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_282_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_280_; 
if (v_isShared_278_ == 0)
{
v___x_280_ = v___x_277_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v_a_275_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
return v___x_280_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f___boxed(lean_object* v_c_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_){
_start:
{
lean_object* v_res_291_; 
v_res_291_ = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f(v_c_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
return v_res_291_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_293_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__0));
v___x_294_ = l_Lean_stringToMessageData(v___x_293_);
return v___x_294_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__2));
v___x_297_ = l_Lean_stringToMessageData(v___x_296_);
return v___x_297_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_299_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__4));
v___x_300_ = l_Lean_stringToMessageData(v___x_299_);
return v___x_300_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_302_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__6));
v___x_303_ = l_Lean_stringToMessageData(v___x_302_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg(lean_object* v_upperBound_306_, lean_object* v_args_307_, lean_object* v_args_x27_308_, lean_object* v_f_x27_309_, lean_object* v_a_310_, lean_object* v_b_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_){
_start:
{
lean_object* v_a_318_; uint8_t v___x_322_; 
v___x_322_ = lean_nat_dec_lt(v_a_310_, v_upperBound_306_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; 
lean_dec(v_a_310_);
lean_dec_ref(v_f_x27_309_);
v___x_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_323_, 0, v_b_311_);
return v___x_323_;
}
else
{
lean_object* v_snd_324_; lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_533_; 
v_snd_324_ = lean_ctor_get(v_b_311_, 1);
v_isSharedCheck_533_ = !lean_is_exclusive(v_b_311_);
if (v_isSharedCheck_533_ == 0)
{
lean_object* v_unused_534_; 
v_unused_534_ = lean_ctor_get(v_b_311_, 0);
lean_dec(v_unused_534_);
v___x_326_ = v_b_311_;
v_isShared_327_ = v_isSharedCheck_533_;
goto v_resetjp_325_;
}
else
{
lean_inc(v_snd_324_);
lean_dec(v_b_311_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_533_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v_fst_328_; lean_object* v_snd_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_532_; 
v_fst_328_ = lean_ctor_get(v_snd_324_, 0);
v_snd_329_ = lean_ctor_get(v_snd_324_, 1);
v_isSharedCheck_532_ = !lean_is_exclusive(v_snd_324_);
if (v_isSharedCheck_532_ == 0)
{
v___x_331_ = v_snd_324_;
v_isShared_332_ = v_isSharedCheck_532_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_snd_329_);
lean_inc(v_fst_328_);
lean_dec(v_snd_324_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_532_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_333_ = lean_box(0);
v___x_334_ = l_Lean_instInhabitedExpr;
lean_inc(v_fst_328_);
v___x_335_ = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f(v_fst_328_, v___y_312_, v___y_313_, v___y_314_, v___y_315_);
if (lean_obj_tag(v___x_335_) == 0)
{
lean_object* v_a_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_523_; 
v_a_336_ = lean_ctor_get(v___x_335_, 0);
v_isSharedCheck_523_ = !lean_is_exclusive(v___x_335_);
if (v_isSharedCheck_523_ == 0)
{
v___x_338_ = v___x_335_;
v_isShared_339_ = v_isSharedCheck_523_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_a_336_);
lean_dec(v___x_335_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_523_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
if (lean_obj_tag(v_a_336_) == 1)
{
lean_object* v_val_340_; lean_object* v_snd_341_; lean_object* v_fst_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_512_; 
lean_del_object(v___x_338_);
lean_del_object(v___x_331_);
lean_del_object(v___x_326_);
v_val_340_ = lean_ctor_get(v_a_336_, 0);
lean_inc(v_val_340_);
lean_dec_ref_known(v_a_336_, 1);
v_snd_341_ = lean_ctor_get(v_val_340_, 1);
v_fst_342_ = lean_ctor_get(v_val_340_, 0);
v_isSharedCheck_512_ = !lean_is_exclusive(v_val_340_);
if (v_isSharedCheck_512_ == 0)
{
v___x_344_ = v_val_340_;
v_isShared_345_ = v_isSharedCheck_512_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_snd_341_);
lean_inc(v_fst_342_);
lean_dec(v_val_340_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_512_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v_snd_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_510_; 
v_snd_346_ = lean_ctor_get(v_snd_341_, 1);
v_isSharedCheck_510_ = !lean_is_exclusive(v_snd_341_);
if (v_isSharedCheck_510_ == 0)
{
lean_object* v_unused_511_; 
v_unused_511_ = lean_ctor_get(v_snd_341_, 0);
lean_dec(v_unused_511_);
v___x_348_ = v_snd_341_;
v_isShared_349_ = v_isSharedCheck_510_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_snd_346_);
lean_dec(v_snd_341_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_510_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_350_; 
lean_inc(v_snd_329_);
v___x_350_ = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f(v_snd_329_, v___y_312_, v___y_313_, v___y_314_, v___y_315_);
if (lean_obj_tag(v___x_350_) == 0)
{
lean_object* v_a_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_501_; 
v_a_351_ = lean_ctor_get(v___x_350_, 0);
v_isSharedCheck_501_ = !lean_is_exclusive(v___x_350_);
if (v_isSharedCheck_501_ == 0)
{
v___x_353_ = v___x_350_;
v_isShared_354_ = v_isSharedCheck_501_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_a_351_);
lean_dec(v___x_350_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_501_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
if (lean_obj_tag(v_a_351_) == 1)
{
lean_object* v_val_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_490_; 
lean_del_object(v___x_353_);
lean_dec(v_snd_329_);
lean_dec(v_fst_328_);
v_val_355_ = lean_ctor_get(v_a_351_, 0);
v_isSharedCheck_490_ = !lean_is_exclusive(v_a_351_);
if (v_isSharedCheck_490_ == 0)
{
v___x_357_ = v_a_351_;
v_isShared_358_ = v_isSharedCheck_490_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_val_355_);
lean_dec(v_a_351_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_490_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v_snd_359_; lean_object* v_fst_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_489_; 
v_snd_359_ = lean_ctor_get(v_val_355_, 1);
v_fst_360_ = lean_ctor_get(v_val_355_, 0);
v_isSharedCheck_489_ = !lean_is_exclusive(v_val_355_);
if (v_isSharedCheck_489_ == 0)
{
v___x_362_ = v_val_355_;
v_isShared_363_ = v_isSharedCheck_489_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_snd_359_);
lean_inc(v_fst_360_);
lean_dec(v_val_355_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_489_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
lean_object* v_fst_364_; lean_object* v_snd_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_488_; 
v_fst_364_ = lean_ctor_get(v_snd_359_, 0);
v_snd_365_ = lean_ctor_get(v_snd_359_, 1);
v_isSharedCheck_488_ = !lean_is_exclusive(v_snd_359_);
if (v_isSharedCheck_488_ == 0)
{
v___x_367_ = v_snd_359_;
v_isShared_368_ = v_isSharedCheck_488_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_snd_365_);
lean_inc(v_fst_364_);
lean_dec(v_snd_359_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_488_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
uint8_t v___x_376_; uint8_t v___x_377_; 
v___x_376_ = lean_unbox(v_fst_364_);
lean_dec(v_fst_364_);
v___x_377_ = l_Lean_BinderInfo_isExplicit(v___x_376_);
if (v___x_377_ == 0)
{
lean_object* v___x_378_; lean_object* v___x_379_; uint8_t v___x_486_; 
v___x_378_ = lean_array_get_borrowed(v___x_334_, v_args_307_, v_a_310_);
v___x_379_ = lean_array_get_borrowed(v___x_334_, v_args_x27_308_, v_a_310_);
v___x_486_ = lean_expr_eqv(v_fst_342_, v_fst_360_);
if (v___x_486_ == 0)
{
lean_del_object(v___x_367_);
lean_del_object(v___x_362_);
goto v___jp_380_;
}
else
{
uint8_t v___x_487_; 
v___x_487_ = lean_expr_eqv(v___x_378_, v___x_379_);
if (v___x_487_ == 0)
{
lean_del_object(v___x_367_);
lean_del_object(v___x_362_);
goto v___jp_380_;
}
else
{
lean_dec(v_fst_360_);
lean_del_object(v___x_357_);
lean_del_object(v___x_348_);
lean_del_object(v___x_344_);
lean_dec(v_fst_342_);
goto v___jp_369_;
}
}
v___jp_380_:
{
lean_object* v___x_381_; 
lean_inc(v_fst_360_);
v___x_381_ = l_Lean_Meta_isClass_x3f(v_fst_360_, v___y_312_, v___y_313_, v___y_314_, v___y_315_);
if (lean_obj_tag(v___x_381_) == 0)
{
lean_object* v_a_382_; 
v_a_382_ = lean_ctor_get(v___x_381_, 0);
lean_inc(v_a_382_);
lean_dec_ref_known(v___x_381_, 1);
if (lean_obj_tag(v_a_382_) == 1)
{
lean_object* v_val_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_471_; 
v_val_383_ = lean_ctor_get(v_a_382_, 0);
v_isSharedCheck_471_ = !lean_is_exclusive(v_a_382_);
if (v_isSharedCheck_471_ == 0)
{
v___x_385_ = v_a_382_;
v_isShared_386_ = v_isSharedCheck_471_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_val_383_);
lean_dec(v_a_382_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_471_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_387_; 
lean_inc(v_fst_360_);
v___x_387_ = l_Lean_Meta_toleratesMistypedInstanceType(v_val_383_, v_fst_360_, v___y_312_, v___y_313_, v___y_314_, v___y_315_);
lean_dec(v_val_383_);
if (lean_obj_tag(v___x_387_) == 0)
{
lean_object* v_a_388_; uint8_t v___x_389_; 
v_a_388_ = lean_ctor_get(v___x_387_, 0);
lean_inc(v_a_388_);
lean_dec_ref_known(v___x_387_, 1);
v___x_389_ = lean_unbox(v_a_388_);
lean_dec(v_a_388_);
if (v___x_389_ == 0)
{
lean_object* v___x_390_; 
lean_inc(v___x_379_);
lean_inc(v_fst_360_);
v___x_390_ = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance(v_fst_360_, v___x_379_, v___y_312_, v___y_313_, v___y_314_, v___y_315_);
if (lean_obj_tag(v___x_390_) == 0)
{
lean_object* v_a_391_; uint8_t v___x_392_; 
v_a_391_ = lean_ctor_get(v___x_390_, 0);
lean_inc(v_a_391_);
lean_dec_ref_known(v___x_390_, 1);
v___x_392_ = lean_unbox(v_a_391_);
lean_dec(v_a_391_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; 
lean_inc(v___x_378_);
v___x_393_ = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance(v_fst_342_, v___x_378_, v___y_312_, v___y_313_, v___y_314_, v___y_315_);
if (lean_obj_tag(v___x_393_) == 0)
{
lean_object* v_a_394_; lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_434_; 
v_a_394_ = lean_ctor_get(v___x_393_, 0);
v_isSharedCheck_434_ = !lean_is_exclusive(v___x_393_);
if (v_isSharedCheck_434_ == 0)
{
v___x_396_ = v___x_393_;
v_isShared_397_ = v_isSharedCheck_434_;
goto v_resetjp_395_;
}
else
{
lean_inc(v_a_394_);
lean_dec(v___x_393_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_434_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
uint8_t v___x_398_; 
v___x_398_ = lean_unbox(v_a_394_);
lean_dec(v_a_394_);
if (v___x_398_ == 0)
{
lean_object* v___x_400_; 
lean_del_object(v___x_396_);
lean_del_object(v___x_385_);
lean_dec(v_fst_360_);
lean_del_object(v___x_357_);
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 1, v_snd_365_);
lean_ctor_set(v___x_348_, 0, v_snd_346_);
v___x_400_ = v___x_348_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v_snd_346_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v_snd_365_);
v___x_400_ = v_reuseFailAlloc_404_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
lean_object* v___x_402_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 1, v___x_400_);
lean_ctor_set(v___x_344_, 0, v___x_333_);
v___x_402_ = v___x_344_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_403_, 1, v___x_400_);
v___x_402_ = v_reuseFailAlloc_403_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
v_a_318_ = v___x_402_;
goto v___jp_317_;
}
}
}
else
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_420_; 
lean_dec(v_a_310_);
v___x_405_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__1);
lean_inc(v___x_379_);
v___x_406_ = l_Lean_indentExpr(v___x_379_);
v___x_407_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_405_);
lean_ctor_set(v___x_407_, 1, v___x_406_);
v___x_408_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__3);
v___x_409_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_409_, 0, v___x_407_);
lean_ctor_set(v___x_409_, 1, v___x_408_);
v___x_410_ = l_Lean_mkAppN(v_f_x27_309_, v_args_x27_308_);
v___x_411_ = l_Lean_indentExpr(v___x_410_);
v___x_412_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_412_, 0, v___x_409_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
v___x_413_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__5);
v___x_414_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_414_, 0, v___x_412_);
lean_ctor_set(v___x_414_, 1, v___x_413_);
v___x_415_ = l_Lean_indentExpr(v_fst_360_);
v___x_416_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_414_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
v___x_417_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__7);
v___x_418_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_418_, 0, v___x_416_);
lean_ctor_set(v___x_418_, 1, v___x_417_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 0, v___x_418_);
v___x_420_ = v___x_385_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v___x_418_);
v___x_420_ = v_reuseFailAlloc_433_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
lean_object* v___x_422_; 
if (v_isShared_358_ == 0)
{
lean_ctor_set(v___x_357_, 0, v___x_420_);
v___x_422_ = v___x_357_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v___x_420_);
v___x_422_ = v_reuseFailAlloc_432_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
lean_object* v___x_424_; 
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 1, v_snd_365_);
lean_ctor_set(v___x_348_, 0, v_snd_346_);
v___x_424_ = v___x_348_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v_snd_346_);
lean_ctor_set(v_reuseFailAlloc_431_, 1, v_snd_365_);
v___x_424_ = v_reuseFailAlloc_431_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
lean_object* v___x_426_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 1, v___x_424_);
lean_ctor_set(v___x_344_, 0, v___x_422_);
v___x_426_ = v___x_344_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v___x_422_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v___x_424_);
v___x_426_ = v_reuseFailAlloc_430_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
lean_object* v___x_428_; 
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 0, v___x_426_);
v___x_428_ = v___x_396_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_426_);
v___x_428_ = v_reuseFailAlloc_429_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
return v___x_428_;
}
}
}
}
}
}
}
}
else
{
lean_object* v_a_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_442_; 
lean_del_object(v___x_385_);
lean_dec(v_snd_365_);
lean_dec(v_fst_360_);
lean_del_object(v___x_357_);
lean_del_object(v___x_348_);
lean_dec(v_snd_346_);
lean_del_object(v___x_344_);
lean_dec(v_a_310_);
lean_dec_ref(v_f_x27_309_);
v_a_435_ = lean_ctor_get(v___x_393_, 0);
v_isSharedCheck_442_ = !lean_is_exclusive(v___x_393_);
if (v_isSharedCheck_442_ == 0)
{
v___x_437_ = v___x_393_;
v_isShared_438_ = v_isSharedCheck_442_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_a_435_);
lean_dec(v___x_393_);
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
lean_object* v___x_444_; 
lean_del_object(v___x_385_);
lean_dec(v_fst_360_);
lean_del_object(v___x_357_);
lean_dec(v_fst_342_);
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 1, v_snd_365_);
lean_ctor_set(v___x_348_, 0, v_snd_346_);
v___x_444_ = v___x_348_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v_snd_346_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_snd_365_);
v___x_444_ = v_reuseFailAlloc_448_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
lean_object* v___x_446_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 1, v___x_444_);
lean_ctor_set(v___x_344_, 0, v___x_333_);
v___x_446_ = v___x_344_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v___x_444_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
v_a_318_ = v___x_446_;
goto v___jp_317_;
}
}
}
}
else
{
lean_object* v_a_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_456_; 
lean_del_object(v___x_385_);
lean_dec(v_snd_365_);
lean_dec(v_fst_360_);
lean_del_object(v___x_357_);
lean_del_object(v___x_348_);
lean_dec(v_snd_346_);
lean_del_object(v___x_344_);
lean_dec(v_fst_342_);
lean_dec(v_a_310_);
lean_dec_ref(v_f_x27_309_);
v_a_449_ = lean_ctor_get(v___x_390_, 0);
v_isSharedCheck_456_ = !lean_is_exclusive(v___x_390_);
if (v_isSharedCheck_456_ == 0)
{
v___x_451_ = v___x_390_;
v_isShared_452_ = v_isSharedCheck_456_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_a_449_);
lean_dec(v___x_390_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_456_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v___x_454_; 
if (v_isShared_452_ == 0)
{
v___x_454_ = v___x_451_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v_a_449_);
v___x_454_ = v_reuseFailAlloc_455_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
return v___x_454_;
}
}
}
}
else
{
lean_object* v___x_458_; 
lean_del_object(v___x_385_);
lean_dec(v_fst_360_);
lean_del_object(v___x_357_);
lean_dec(v_fst_342_);
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 1, v_snd_365_);
lean_ctor_set(v___x_348_, 0, v_snd_346_);
v___x_458_ = v___x_348_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_snd_346_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v_snd_365_);
v___x_458_ = v_reuseFailAlloc_462_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
lean_object* v___x_460_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 1, v___x_458_);
lean_ctor_set(v___x_344_, 0, v___x_333_);
v___x_460_ = v___x_344_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_461_, 1, v___x_458_);
v___x_460_ = v_reuseFailAlloc_461_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
v_a_318_ = v___x_460_;
goto v___jp_317_;
}
}
}
}
else
{
lean_object* v_a_463_; lean_object* v___x_465_; uint8_t v_isShared_466_; uint8_t v_isSharedCheck_470_; 
lean_del_object(v___x_385_);
lean_dec(v_snd_365_);
lean_dec(v_fst_360_);
lean_del_object(v___x_357_);
lean_del_object(v___x_348_);
lean_dec(v_snd_346_);
lean_del_object(v___x_344_);
lean_dec(v_fst_342_);
lean_dec(v_a_310_);
lean_dec_ref(v_f_x27_309_);
v_a_463_ = lean_ctor_get(v___x_387_, 0);
v_isSharedCheck_470_ = !lean_is_exclusive(v___x_387_);
if (v_isSharedCheck_470_ == 0)
{
v___x_465_ = v___x_387_;
v_isShared_466_ = v_isSharedCheck_470_;
goto v_resetjp_464_;
}
else
{
lean_inc(v_a_463_);
lean_dec(v___x_387_);
v___x_465_ = lean_box(0);
v_isShared_466_ = v_isSharedCheck_470_;
goto v_resetjp_464_;
}
v_resetjp_464_:
{
lean_object* v___x_468_; 
if (v_isShared_466_ == 0)
{
v___x_468_ = v___x_465_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v_a_463_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
}
}
}
}
}
else
{
lean_object* v___x_473_; 
lean_dec(v_a_382_);
lean_dec(v_fst_360_);
lean_del_object(v___x_357_);
lean_dec(v_fst_342_);
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 1, v_snd_365_);
lean_ctor_set(v___x_348_, 0, v_snd_346_);
v___x_473_ = v___x_348_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v_snd_346_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v_snd_365_);
v___x_473_ = v_reuseFailAlloc_477_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
lean_object* v___x_475_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 1, v___x_473_);
lean_ctor_set(v___x_344_, 0, v___x_333_);
v___x_475_ = v___x_344_;
goto v_reusejp_474_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_476_, 1, v___x_473_);
v___x_475_ = v_reuseFailAlloc_476_;
goto v_reusejp_474_;
}
v_reusejp_474_:
{
v_a_318_ = v___x_475_;
goto v___jp_317_;
}
}
}
}
else
{
lean_object* v_a_478_; lean_object* v___x_480_; uint8_t v_isShared_481_; uint8_t v_isSharedCheck_485_; 
lean_dec(v_snd_365_);
lean_dec(v_fst_360_);
lean_del_object(v___x_357_);
lean_del_object(v___x_348_);
lean_dec(v_snd_346_);
lean_del_object(v___x_344_);
lean_dec(v_fst_342_);
lean_dec(v_a_310_);
lean_dec_ref(v_f_x27_309_);
v_a_478_ = lean_ctor_get(v___x_381_, 0);
v_isSharedCheck_485_ = !lean_is_exclusive(v___x_381_);
if (v_isSharedCheck_485_ == 0)
{
v___x_480_ = v___x_381_;
v_isShared_481_ = v_isSharedCheck_485_;
goto v_resetjp_479_;
}
else
{
lean_inc(v_a_478_);
lean_dec(v___x_381_);
v___x_480_ = lean_box(0);
v_isShared_481_ = v_isSharedCheck_485_;
goto v_resetjp_479_;
}
v_resetjp_479_:
{
lean_object* v___x_483_; 
if (v_isShared_481_ == 0)
{
v___x_483_ = v___x_480_;
goto v_reusejp_482_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v_a_478_);
v___x_483_ = v_reuseFailAlloc_484_;
goto v_reusejp_482_;
}
v_reusejp_482_:
{
return v___x_483_;
}
}
}
}
}
else
{
lean_dec(v_fst_360_);
lean_del_object(v___x_357_);
lean_del_object(v___x_348_);
lean_del_object(v___x_344_);
lean_dec(v_fst_342_);
goto v___jp_369_;
}
v___jp_369_:
{
lean_object* v___x_371_; 
if (v_isShared_368_ == 0)
{
lean_ctor_set(v___x_367_, 0, v_snd_346_);
v___x_371_ = v___x_367_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v_snd_346_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v_snd_365_);
v___x_371_ = v_reuseFailAlloc_375_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
lean_object* v___x_373_; 
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 1, v___x_371_);
lean_ctor_set(v___x_362_, 0, v___x_333_);
v___x_373_ = v___x_362_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v___x_371_);
v___x_373_ = v_reuseFailAlloc_374_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
v_a_318_ = v___x_373_;
goto v___jp_317_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_491_; lean_object* v___x_493_; 
lean_dec(v_a_351_);
lean_dec(v_snd_346_);
lean_dec(v_fst_342_);
lean_dec(v_a_310_);
lean_dec_ref(v_f_x27_309_);
v___x_491_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__8));
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 1, v_snd_329_);
lean_ctor_set(v___x_348_, 0, v_fst_328_);
v___x_493_ = v___x_348_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v_fst_328_);
lean_ctor_set(v_reuseFailAlloc_500_, 1, v_snd_329_);
v___x_493_ = v_reuseFailAlloc_500_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
lean_object* v___x_495_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 1, v___x_493_);
lean_ctor_set(v___x_344_, 0, v___x_491_);
v___x_495_ = v___x_344_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v___x_491_);
lean_ctor_set(v_reuseFailAlloc_499_, 1, v___x_493_);
v___x_495_ = v_reuseFailAlloc_499_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
lean_object* v___x_497_; 
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 0, v___x_495_);
v___x_497_ = v___x_353_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v___x_495_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
return v___x_497_;
}
}
}
}
}
}
else
{
lean_object* v_a_502_; lean_object* v___x_504_; uint8_t v_isShared_505_; uint8_t v_isSharedCheck_509_; 
lean_del_object(v___x_348_);
lean_dec(v_snd_346_);
lean_del_object(v___x_344_);
lean_dec(v_fst_342_);
lean_dec(v_snd_329_);
lean_dec(v_fst_328_);
lean_dec(v_a_310_);
lean_dec_ref(v_f_x27_309_);
v_a_502_ = lean_ctor_get(v___x_350_, 0);
v_isSharedCheck_509_ = !lean_is_exclusive(v___x_350_);
if (v_isSharedCheck_509_ == 0)
{
v___x_504_ = v___x_350_;
v_isShared_505_ = v_isSharedCheck_509_;
goto v_resetjp_503_;
}
else
{
lean_inc(v_a_502_);
lean_dec(v___x_350_);
v___x_504_ = lean_box(0);
v_isShared_505_ = v_isSharedCheck_509_;
goto v_resetjp_503_;
}
v_resetjp_503_:
{
lean_object* v___x_507_; 
if (v_isShared_505_ == 0)
{
v___x_507_ = v___x_504_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v_a_502_);
v___x_507_ = v_reuseFailAlloc_508_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
return v___x_507_;
}
}
}
}
}
}
else
{
lean_object* v___x_513_; lean_object* v___x_515_; 
lean_dec(v_a_336_);
lean_dec(v_a_310_);
lean_dec_ref(v_f_x27_309_);
v___x_513_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__8));
if (v_isShared_332_ == 0)
{
v___x_515_ = v___x_331_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_fst_328_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v_snd_329_);
v___x_515_ = v_reuseFailAlloc_522_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
lean_object* v___x_517_; 
if (v_isShared_327_ == 0)
{
lean_ctor_set(v___x_326_, 1, v___x_515_);
lean_ctor_set(v___x_326_, 0, v___x_513_);
v___x_517_ = v___x_326_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_513_);
lean_ctor_set(v_reuseFailAlloc_521_, 1, v___x_515_);
v___x_517_ = v_reuseFailAlloc_521_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
lean_object* v___x_519_; 
if (v_isShared_339_ == 0)
{
lean_ctor_set(v___x_338_, 0, v___x_517_);
v___x_519_ = v___x_338_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v___x_517_);
v___x_519_ = v_reuseFailAlloc_520_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
return v___x_519_;
}
}
}
}
}
}
else
{
lean_object* v_a_524_; lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_531_; 
lean_del_object(v___x_331_);
lean_dec(v_snd_329_);
lean_dec(v_fst_328_);
lean_del_object(v___x_326_);
lean_dec(v_a_310_);
lean_dec_ref(v_f_x27_309_);
v_a_524_ = lean_ctor_get(v___x_335_, 0);
v_isSharedCheck_531_ = !lean_is_exclusive(v___x_335_);
if (v_isSharedCheck_531_ == 0)
{
v___x_526_ = v___x_335_;
v_isShared_527_ = v_isSharedCheck_531_;
goto v_resetjp_525_;
}
else
{
lean_inc(v_a_524_);
lean_dec(v___x_335_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_531_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
lean_object* v___x_529_; 
if (v_isShared_527_ == 0)
{
v___x_529_ = v___x_526_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_a_524_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
}
}
}
v___jp_317_:
{
lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_319_ = lean_unsigned_to_nat(1u);
v___x_320_ = lean_nat_add(v_a_310_, v___x_319_);
lean_dec(v_a_310_);
v_a_310_ = v___x_320_;
v_b_311_ = v_a_318_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___boxed(lean_object* v_upperBound_535_, lean_object* v_args_536_, lean_object* v_args_x27_537_, lean_object* v_f_x27_538_, lean_object* v_a_539_, lean_object* v_b_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg(v_upperBound_535_, v_args_536_, v_args_x27_537_, v_f_x27_538_, v_a_539_, v_b_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_);
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
lean_dec(v___y_542_);
lean_dec_ref(v___y_541_);
lean_dec_ref(v_args_x27_537_);
lean_dec_ref(v_args_536_);
lean_dec(v_upperBound_535_);
return v_res_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_checkInstanceArgs(lean_object* v_f_547_, lean_object* v_args_548_, lean_object* v_f_x27_549_, lean_object* v_args_x27_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_){
_start:
{
lean_object* v___x_556_; 
lean_inc_ref(v_f_547_);
v___x_556_ = lean_infer_type(v_f_547_, v_a_551_, v_a_552_, v_a_553_, v_a_554_);
if (lean_obj_tag(v___x_556_) == 0)
{
lean_object* v_a_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v_____do__lift_561_; lean_object* v___y_562_; lean_object* v___y_563_; lean_object* v___y_564_; lean_object* v___y_565_; uint8_t v___x_593_; 
v_a_557_ = lean_ctor_get(v___x_556_, 0);
lean_inc_n(v_a_557_, 2);
lean_dec_ref_known(v___x_556_, 1);
v___x_558_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_args_548_);
v___x_559_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_559_, 0, v_a_557_);
lean_ctor_set(v___x_559_, 1, v_args_548_);
lean_ctor_set(v___x_559_, 2, v___x_558_);
lean_ctor_set(v___x_559_, 3, v___x_558_);
v___x_593_ = lean_expr_eqv(v_f_547_, v_f_x27_549_);
lean_dec_ref(v_f_547_);
if (v___x_593_ == 0)
{
lean_object* v___x_594_; 
lean_dec(v_a_557_);
lean_inc_ref(v_f_x27_549_);
v___x_594_ = lean_infer_type(v_f_x27_549_, v_a_551_, v_a_552_, v_a_553_, v_a_554_);
if (lean_obj_tag(v___x_594_) == 0)
{
lean_object* v_a_595_; 
v_a_595_ = lean_ctor_get(v___x_594_, 0);
lean_inc(v_a_595_);
lean_dec_ref_known(v___x_594_, 1);
v_____do__lift_561_ = v_a_595_;
v___y_562_ = v_a_551_;
v___y_563_ = v_a_552_;
v___y_564_ = v_a_553_;
v___y_565_ = v_a_554_;
goto v___jp_560_;
}
else
{
lean_object* v_a_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_603_; 
lean_dec_ref_known(v___x_559_, 4);
lean_dec_ref(v_args_x27_550_);
lean_dec_ref(v_f_x27_549_);
lean_dec_ref(v_args_548_);
v_a_596_ = lean_ctor_get(v___x_594_, 0);
v_isSharedCheck_603_ = !lean_is_exclusive(v___x_594_);
if (v_isSharedCheck_603_ == 0)
{
v___x_598_ = v___x_594_;
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_a_596_);
lean_dec(v___x_594_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_601_; 
if (v_isShared_599_ == 0)
{
v___x_601_ = v___x_598_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_a_596_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
return v___x_601_;
}
}
}
}
else
{
v_____do__lift_561_ = v_a_557_;
v___y_562_ = v_a_551_;
v___y_563_ = v_a_552_;
v___y_564_ = v_a_553_;
v___y_565_ = v_a_554_;
goto v___jp_560_;
}
v___jp_560_:
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
lean_inc_ref(v_args_x27_550_);
v___x_566_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_566_, 0, v_____do__lift_561_);
lean_ctor_set(v___x_566_, 1, v_args_x27_550_);
lean_ctor_set(v___x_566_, 2, v___x_558_);
lean_ctor_set(v___x_566_, 3, v___x_558_);
v___x_567_ = lean_array_get_size(v_args_548_);
v___x_568_ = lean_box(0);
v___x_569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_569_, 0, v___x_559_);
lean_ctor_set(v___x_569_, 1, v___x_566_);
v___x_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_570_, 0, v___x_568_);
lean_ctor_set(v___x_570_, 1, v___x_569_);
v___x_571_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg(v___x_567_, v_args_548_, v_args_x27_550_, v_f_x27_549_, v___x_558_, v___x_570_, v___y_562_, v___y_563_, v___y_564_, v___y_565_);
lean_dec_ref(v_args_x27_550_);
lean_dec_ref(v_args_548_);
if (lean_obj_tag(v___x_571_) == 0)
{
lean_object* v_a_572_; lean_object* v___x_574_; uint8_t v_isShared_575_; uint8_t v_isSharedCheck_584_; 
v_a_572_ = lean_ctor_get(v___x_571_, 0);
v_isSharedCheck_584_ = !lean_is_exclusive(v___x_571_);
if (v_isSharedCheck_584_ == 0)
{
v___x_574_ = v___x_571_;
v_isShared_575_ = v_isSharedCheck_584_;
goto v_resetjp_573_;
}
else
{
lean_inc(v_a_572_);
lean_dec(v___x_571_);
v___x_574_ = lean_box(0);
v_isShared_575_ = v_isSharedCheck_584_;
goto v_resetjp_573_;
}
v_resetjp_573_:
{
lean_object* v_fst_576_; 
v_fst_576_ = lean_ctor_get(v_a_572_, 0);
lean_inc(v_fst_576_);
lean_dec(v_a_572_);
if (lean_obj_tag(v_fst_576_) == 0)
{
lean_object* v___x_578_; 
if (v_isShared_575_ == 0)
{
lean_ctor_set(v___x_574_, 0, v___x_568_);
v___x_578_ = v___x_574_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v___x_568_);
v___x_578_ = v_reuseFailAlloc_579_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
return v___x_578_;
}
}
else
{
lean_object* v_val_580_; lean_object* v___x_582_; 
v_val_580_ = lean_ctor_get(v_fst_576_, 0);
lean_inc(v_val_580_);
lean_dec_ref_known(v_fst_576_, 1);
if (v_isShared_575_ == 0)
{
lean_ctor_set(v___x_574_, 0, v_val_580_);
v___x_582_ = v___x_574_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_val_580_);
v___x_582_ = v_reuseFailAlloc_583_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
return v___x_582_;
}
}
}
}
else
{
lean_object* v_a_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_592_; 
v_a_585_ = lean_ctor_get(v___x_571_, 0);
v_isSharedCheck_592_ = !lean_is_exclusive(v___x_571_);
if (v_isSharedCheck_592_ == 0)
{
v___x_587_ = v___x_571_;
v_isShared_588_ = v_isSharedCheck_592_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_a_585_);
lean_dec(v___x_571_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_592_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
lean_object* v___x_590_; 
if (v_isShared_588_ == 0)
{
v___x_590_ = v___x_587_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v_a_585_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
return v___x_590_;
}
}
}
}
}
else
{
lean_object* v_a_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_611_; 
lean_dec_ref(v_args_x27_550_);
lean_dec_ref(v_f_x27_549_);
lean_dec_ref(v_args_548_);
lean_dec_ref(v_f_547_);
v_a_604_ = lean_ctor_get(v___x_556_, 0);
v_isSharedCheck_611_ = !lean_is_exclusive(v___x_556_);
if (v_isSharedCheck_611_ == 0)
{
v___x_606_ = v___x_556_;
v_isShared_607_ = v_isSharedCheck_611_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_a_604_);
lean_dec(v___x_556_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_611_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v___x_609_; 
if (v_isShared_607_ == 0)
{
v___x_609_ = v___x_606_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v_a_604_);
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
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_checkInstanceArgs___boxed(lean_object* v_f_612_, lean_object* v_args_613_, lean_object* v_f_x27_614_, lean_object* v_args_x27_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l_Lean_Meta_Simp_Guarded_checkInstanceArgs(v_f_612_, v_args_613_, v_f_x27_614_, v_args_x27_615_, v_a_616_, v_a_617_, v_a_618_, v_a_619_);
lean_dec(v_a_619_);
lean_dec_ref(v_a_618_);
lean_dec(v_a_617_);
lean_dec_ref(v_a_616_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0(lean_object* v_upperBound_622_, lean_object* v_args_623_, lean_object* v_args_x27_624_, lean_object* v_f_x27_625_, lean_object* v_inst_626_, lean_object* v_R_627_, lean_object* v_a_628_, lean_object* v_b_629_, lean_object* v_c_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_){
_start:
{
lean_object* v___x_636_; 
v___x_636_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg(v_upperBound_622_, v_args_623_, v_args_x27_624_, v_f_x27_625_, v_a_628_, v_b_629_, v___y_631_, v___y_632_, v___y_633_, v___y_634_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___boxed(lean_object* v_upperBound_637_, lean_object* v_args_638_, lean_object* v_args_x27_639_, lean_object* v_f_x27_640_, lean_object* v_inst_641_, lean_object* v_R_642_, lean_object* v_a_643_, lean_object* v_b_644_, lean_object* v_c_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
lean_object* v_res_651_; 
v_res_651_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0(v_upperBound_637_, v_args_638_, v_args_x27_639_, v_f_x27_640_, v_inst_641_, v_R_642_, v_a_643_, v_b_644_, v_c_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
lean_dec(v___y_649_);
lean_dec_ref(v___y_648_);
lean_dec(v___y_647_);
lean_dec_ref(v___y_646_);
lean_dec_ref(v_args_x27_639_);
lean_dec_ref(v_args_638_);
lean_dec(v_upperBound_637_);
return v_res_651_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(lean_object* v_info_652_){
_start:
{
uint8_t v_isInstance_653_; 
v_isInstance_653_ = lean_ctor_get_uint8(v_info_652_, sizeof(void*)*1 + 4);
if (v_isInstance_653_ == 0)
{
uint8_t v_binderInfo_654_; lean_object* v_backDeps_655_; uint8_t v___x_656_; 
v_binderInfo_654_ = lean_ctor_get_uint8(v_info_652_, sizeof(void*)*1);
v_backDeps_655_ = lean_ctor_get(v_info_652_, 0);
v___x_656_ = l_Lean_BinderInfo_isInstImplicit(v_binderInfo_654_);
if (v___x_656_ == 0)
{
uint8_t v___x_657_; 
v___x_657_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_654_);
if (v___x_657_ == 0)
{
lean_object* v___x_658_; lean_object* v___x_659_; uint8_t v___x_660_; 
v___x_658_ = lean_array_get_size(v_backDeps_655_);
v___x_659_ = lean_unsigned_to_nat(0u);
v___x_660_ = lean_nat_dec_eq(v___x_658_, v___x_659_);
if (v___x_660_ == 0)
{
uint8_t v___x_661_; 
v___x_661_ = 1;
return v___x_661_;
}
else
{
return v___x_656_;
}
}
else
{
return v___x_656_;
}
}
else
{
return v___x_656_;
}
}
else
{
return v_isInstance_653_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_couldBeInstanceParam___boxed(lean_object* v_info_662_){
_start:
{
uint8_t v_res_663_; lean_object* v_r_664_; 
v_res_663_ = l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(v_info_662_);
lean_dec_ref(v_info_662_);
v_r_664_ = lean_box(v_res_663_);
return v_r_664_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0_spec__0(lean_object* v_a_665_, lean_object* v_as_666_, size_t v_i_667_, size_t v_stop_668_){
_start:
{
uint8_t v___x_669_; 
v___x_669_ = lean_usize_dec_eq(v_i_667_, v_stop_668_);
if (v___x_669_ == 0)
{
lean_object* v___x_670_; uint8_t v___x_671_; 
v___x_670_ = lean_array_uget_borrowed(v_as_666_, v_i_667_);
v___x_671_ = lean_nat_dec_eq(v_a_665_, v___x_670_);
if (v___x_671_ == 0)
{
size_t v___x_672_; size_t v___x_673_; 
v___x_672_ = ((size_t)1ULL);
v___x_673_ = lean_usize_add(v_i_667_, v___x_672_);
v_i_667_ = v___x_673_;
goto _start;
}
else
{
return v___x_671_;
}
}
else
{
uint8_t v___x_675_; 
v___x_675_ = 0;
return v___x_675_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0_spec__0___boxed(lean_object* v_a_676_, lean_object* v_as_677_, lean_object* v_i_678_, lean_object* v_stop_679_){
_start:
{
size_t v_i_boxed_680_; size_t v_stop_boxed_681_; uint8_t v_res_682_; lean_object* v_r_683_; 
v_i_boxed_680_ = lean_unbox_usize(v_i_678_);
lean_dec(v_i_678_);
v_stop_boxed_681_ = lean_unbox_usize(v_stop_679_);
lean_dec(v_stop_679_);
v_res_682_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0_spec__0(v_a_676_, v_as_677_, v_i_boxed_680_, v_stop_boxed_681_);
lean_dec_ref(v_as_677_);
lean_dec(v_a_676_);
v_r_683_ = lean_box(v_res_682_);
return v_r_683_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0(lean_object* v_as_684_, lean_object* v_a_685_){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; uint8_t v___x_688_; 
v___x_686_ = lean_unsigned_to_nat(0u);
v___x_687_ = lean_array_get_size(v_as_684_);
v___x_688_ = lean_nat_dec_lt(v___x_686_, v___x_687_);
if (v___x_688_ == 0)
{
return v___x_688_;
}
else
{
size_t v___x_689_; size_t v___x_690_; uint8_t v___x_691_; 
v___x_689_ = ((size_t)0ULL);
v___x_690_ = lean_usize_of_nat(v___x_687_);
v___x_691_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0_spec__0(v_a_685_, v_as_684_, v___x_689_, v___x_690_);
return v___x_691_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0___boxed(lean_object* v_as_692_, lean_object* v_a_693_){
_start:
{
uint8_t v_res_694_; lean_object* v_r_695_; 
v_res_694_ = l_Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0(v_as_692_, v_a_693_);
lean_dec(v_a_693_);
lean_dec_ref(v_as_692_);
v_r_695_ = lean_box(v_res_694_);
return v_r_695_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__1(lean_object* v_i_696_, lean_object* v_as_697_, size_t v_i_698_, size_t v_stop_699_){
_start:
{
uint8_t v___x_704_; 
v___x_704_ = lean_usize_dec_eq(v_i_698_, v_stop_699_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; uint8_t v___x_706_; 
v___x_705_ = lean_array_uget_borrowed(v_as_697_, v_i_698_);
v___x_706_ = l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(v___x_705_);
if (v___x_706_ == 0)
{
goto v___jp_700_;
}
else
{
lean_object* v_backDeps_707_; uint8_t v___x_708_; 
v_backDeps_707_ = lean_ctor_get(v___x_705_, 0);
v___x_708_ = l_Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0(v_backDeps_707_, v_i_696_);
if (v___x_708_ == 0)
{
goto v___jp_700_;
}
else
{
return v___x_708_;
}
}
}
else
{
uint8_t v___x_709_; 
v___x_709_ = 0;
return v___x_709_;
}
v___jp_700_:
{
size_t v___x_701_; size_t v___x_702_; 
v___x_701_ = ((size_t)1ULL);
v___x_702_ = lean_usize_add(v_i_698_, v___x_701_);
v_i_698_ = v___x_702_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__1___boxed(lean_object* v_i_710_, lean_object* v_as_711_, lean_object* v_i_712_, lean_object* v_stop_713_){
_start:
{
size_t v_i_boxed_714_; size_t v_stop_boxed_715_; uint8_t v_res_716_; lean_object* v_r_717_; 
v_i_boxed_714_ = lean_unbox_usize(v_i_712_);
lean_dec(v_i_712_);
v_stop_boxed_715_ = lean_unbox_usize(v_stop_713_);
lean_dec(v_stop_713_);
v_res_716_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__1(v_i_710_, v_as_711_, v_i_boxed_714_, v_stop_boxed_715_);
lean_dec_ref(v_as_711_);
lean_dec(v_i_710_);
v_r_717_ = lean_box(v_res_716_);
return v_r_717_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps(lean_object* v_infos_718_, lean_object* v_numArgs_719_, lean_object* v_i_720_){
_start:
{
lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_721_ = lean_array_get_size(v_infos_718_);
v___x_722_ = lean_nat_dec_lt(v___x_721_, v_numArgs_719_);
if (v___x_722_ == 0)
{
lean_object* v___x_723_; lean_object* v___x_724_; uint8_t v___x_725_; 
v___x_723_ = lean_unsigned_to_nat(1u);
v___x_724_ = lean_nat_add(v_i_720_, v___x_723_);
v___x_725_ = lean_nat_dec_lt(v___x_724_, v___x_721_);
if (v___x_725_ == 0)
{
lean_dec(v___x_724_);
return v___x_725_;
}
else
{
if (v___x_725_ == 0)
{
lean_dec(v___x_724_);
return v___x_725_;
}
else
{
size_t v___x_726_; size_t v___x_727_; uint8_t v___x_728_; 
v___x_726_ = lean_usize_of_nat(v___x_724_);
lean_dec(v___x_724_);
v___x_727_ = lean_usize_of_nat(v___x_721_);
v___x_728_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__1(v_i_720_, v_infos_718_, v___x_726_, v___x_727_);
return v___x_728_;
}
}
}
else
{
return v___x_722_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps___boxed(lean_object* v_infos_729_, lean_object* v_numArgs_730_, lean_object* v_i_731_){
_start:
{
uint8_t v_res_732_; lean_object* v_r_733_; 
v_res_732_ = l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps(v_infos_729_, v_numArgs_730_, v_i_731_);
lean_dec(v_i_731_);
lean_dec(v_numArgs_730_);
lean_dec_ref(v_infos_729_);
v_r_733_ = lean_box(v_res_732_);
return v_r_733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0(lean_object* v_rebuild_734_, lean_object* v_val_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_){
_start:
{
lean_object* v___x_742_; 
lean_inc(v___y_740_);
lean_inc_ref(v___y_739_);
lean_inc(v___y_738_);
lean_inc_ref(v___y_737_);
v___x_742_ = lean_apply_6(v_rebuild_734_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, v___y_740_, lean_box(0));
if (lean_obj_tag(v___x_742_) == 0)
{
lean_object* v_a_743_; lean_object* v___x_744_; 
v_a_743_ = lean_ctor_get(v___x_742_, 0);
lean_inc(v_a_743_);
lean_dec_ref_known(v___x_742_, 1);
v___x_744_ = lean_apply_6(v_val_735_, v_a_743_, v___y_737_, v___y_738_, v___y_739_, v___y_740_, lean_box(0));
return v___x_744_;
}
else
{
lean_object* v_a_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_752_; 
lean_dec(v___y_740_);
lean_dec_ref(v___y_739_);
lean_dec(v___y_738_);
lean_dec_ref(v___y_737_);
lean_dec_ref(v_val_735_);
v_a_745_ = lean_ctor_get(v___x_742_, 0);
v_isSharedCheck_752_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_752_ == 0)
{
v___x_747_ = v___x_742_;
v_isShared_748_ = v_isSharedCheck_752_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_a_745_);
lean_dec(v___x_742_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_752_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___x_750_; 
if (v_isShared_748_ == 0)
{
v___x_750_ = v___x_747_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v_a_745_);
v___x_750_ = v_reuseFailAlloc_751_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
return v___x_750_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0___boxed(lean_object* v_rebuild_753_, lean_object* v_val_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
lean_object* v_res_761_; 
v_res_761_ = l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0(v_rebuild_753_, v_val_754_, v___y_755_, v___y_756_, v___y_757_, v___y_758_, v___y_759_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard(lean_object* v_outer_x3f_762_, lean_object* v_rebuild_763_){
_start:
{
if (lean_obj_tag(v_outer_x3f_762_) == 0)
{
lean_dec_ref(v_rebuild_763_);
return v_outer_x3f_762_;
}
else
{
lean_object* v_val_764_; lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_772_; 
v_val_764_ = lean_ctor_get(v_outer_x3f_762_, 0);
v_isSharedCheck_772_ = !lean_is_exclusive(v_outer_x3f_762_);
if (v_isSharedCheck_772_ == 0)
{
v___x_766_ = v_outer_x3f_762_;
v_isShared_767_ = v_isSharedCheck_772_;
goto v_resetjp_765_;
}
else
{
lean_inc(v_val_764_);
lean_dec(v_outer_x3f_762_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_772_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
lean_object* v___f_768_; lean_object* v___x_770_; 
v___f_768_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0___boxed), 8, 2);
lean_closure_set(v___f_768_, 0, v_rebuild_763_);
lean_closure_set(v___f_768_, 1, v_val_764_);
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 0, v___f_768_);
v___x_770_ = v___x_766_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v___f_768_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg(lean_object* v_lctx_773_, lean_object* v_localInsts_774_, lean_object* v_x_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_){
_start:
{
lean_object* v___x_781_; 
v___x_781_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_773_, v_localInsts_774_, v_x_775_, v___y_776_, v___y_777_, v___y_778_, v___y_779_);
if (lean_obj_tag(v___x_781_) == 0)
{
lean_object* v_a_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_789_; 
v_a_782_ = lean_ctor_get(v___x_781_, 0);
v_isSharedCheck_789_ = !lean_is_exclusive(v___x_781_);
if (v_isSharedCheck_789_ == 0)
{
v___x_784_ = v___x_781_;
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_a_782_);
lean_dec(v___x_781_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v___x_787_; 
if (v_isShared_785_ == 0)
{
v___x_787_ = v___x_784_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_a_782_);
v___x_787_ = v_reuseFailAlloc_788_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
return v___x_787_;
}
}
}
else
{
lean_object* v_a_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_797_; 
v_a_790_ = lean_ctor_get(v___x_781_, 0);
v_isSharedCheck_797_ = !lean_is_exclusive(v___x_781_);
if (v_isSharedCheck_797_ == 0)
{
v___x_792_ = v___x_781_;
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_a_790_);
lean_dec(v___x_781_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v___x_795_; 
if (v_isShared_793_ == 0)
{
v___x_795_ = v___x_792_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_a_790_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
return v___x_795_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg___boxed(lean_object* v_lctx_798_, lean_object* v_localInsts_799_, lean_object* v_x_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_){
_start:
{
lean_object* v_res_806_; 
v_res_806_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg(v_lctx_798_, v_localInsts_799_, v_x_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_);
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
return v_res_806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0(lean_object* v_00_u03b1_807_, lean_object* v_lctx_808_, lean_object* v_localInsts_809_, lean_object* v_x_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg(v_lctx_808_, v_localInsts_809_, v_x_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___boxed(lean_object* v_00_u03b1_817_, lean_object* v_lctx_818_, lean_object* v_localInsts_819_, lean_object* v_x_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_){
_start:
{
lean_object* v_res_826_; 
v_res_826_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0(v_00_u03b1_817_, v_lctx_818_, v_localInsts_819_, v_x_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_);
lean_dec(v___y_824_);
lean_dec_ref(v___y_823_);
lean_dec(v___y_822_);
lean_dec_ref(v___y_821_);
return v_res_826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0(lean_object* v_i_x3f_827_, lean_object* v_args_828_, lean_object* v_f_829_, lean_object* v_x_830_){
_start:
{
if (lean_obj_tag(v_i_x3f_827_) == 0)
{
lean_object* v___x_831_; 
lean_dec_ref(v_f_829_);
v___x_831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_831_, 0, v_x_830_);
lean_ctor_set(v___x_831_, 1, v_args_828_);
return v___x_831_;
}
else
{
lean_object* v_val_832_; lean_object* v___x_833_; lean_object* v___x_834_; 
v_val_832_ = lean_ctor_get(v_i_x3f_827_, 0);
v___x_833_ = lean_array_set(v_args_828_, v_val_832_, v_x_830_);
v___x_834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_834_, 0, v_f_829_);
lean_ctor_set(v___x_834_, 1, v___x_833_);
return v___x_834_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0___boxed(lean_object* v_i_x3f_835_, lean_object* v_args_836_, lean_object* v_f_837_, lean_object* v_x_838_){
_start:
{
lean_object* v_res_839_; 
v_res_839_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0(v_i_x3f_835_, v_args_836_, v_f_837_, v_x_838_);
lean_dec(v_i_x3f_835_);
return v_res_839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1(lean_object* v_plug_840_, lean_object* v_x_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
lean_object* v___x_847_; lean_object* v_fst_848_; lean_object* v_snd_849_; lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_847_ = lean_apply_1(v_plug_840_, v_x_841_);
v_fst_848_ = lean_ctor_get(v___x_847_, 0);
lean_inc(v_fst_848_);
v_snd_849_ = lean_ctor_get(v___x_847_, 1);
lean_inc(v_snd_849_);
lean_dec_ref(v___x_847_);
v___x_850_ = l_Lean_mkAppN(v_fst_848_, v_snd_849_);
lean_dec(v_snd_849_);
v___x_851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1___boxed(lean_object* v_plug_852_, lean_object* v_x_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
lean_object* v_res_859_; 
v_res_859_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1(v_plug_852_, v_x_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
return v_res_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2(lean_object* v_plug_860_, lean_object* v_f_861_, lean_object* v_args_862_, lean_object* v_lctx_863_, lean_object* v_localInstances_864_, lean_object* v_outer_x3f_865_, lean_object* v_x_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
lean_object* v___x_872_; lean_object* v_fst_873_; lean_object* v_snd_874_; lean_object* v___x_875_; lean_object* v___x_876_; 
v___x_872_ = lean_apply_1(v_plug_860_, v_x_866_);
v_fst_873_ = lean_ctor_get(v___x_872_, 0);
lean_inc_n(v_fst_873_, 2);
v_snd_874_ = lean_ctor_get(v___x_872_, 1);
lean_inc_n(v_snd_874_, 2);
lean_dec_ref(v___x_872_);
v___x_875_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Guarded_checkInstanceArgs___boxed), 9, 4);
lean_closure_set(v___x_875_, 0, v_f_861_);
lean_closure_set(v___x_875_, 1, v_args_862_);
lean_closure_set(v___x_875_, 2, v_fst_873_);
lean_closure_set(v___x_875_, 3, v_snd_874_);
v___x_876_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg(v_lctx_863_, v_localInstances_864_, v___x_875_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
if (lean_obj_tag(v___x_876_) == 0)
{
lean_object* v_a_877_; 
v_a_877_ = lean_ctor_get(v___x_876_, 0);
if (lean_obj_tag(v_a_877_) == 1)
{
lean_dec(v_snd_874_);
lean_dec(v_fst_873_);
lean_dec(v_outer_x3f_865_);
return v___x_876_;
}
else
{
lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_888_; 
v_isSharedCheck_888_ = !lean_is_exclusive(v___x_876_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; 
v_unused_889_ = lean_ctor_get(v___x_876_, 0);
lean_dec(v_unused_889_);
v___x_879_ = v___x_876_;
v_isShared_880_ = v_isSharedCheck_888_;
goto v_resetjp_878_;
}
else
{
lean_dec(v___x_876_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_888_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
if (lean_obj_tag(v_outer_x3f_865_) == 0)
{
lean_object* v___x_881_; lean_object* v___x_883_; 
lean_dec(v_snd_874_);
lean_dec(v_fst_873_);
v___x_881_ = lean_box(0);
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 0, v___x_881_);
v___x_883_ = v___x_879_;
goto v_reusejp_882_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v___x_881_);
v___x_883_ = v_reuseFailAlloc_884_;
goto v_reusejp_882_;
}
v_reusejp_882_:
{
return v___x_883_;
}
}
else
{
lean_object* v_val_885_; lean_object* v___x_886_; lean_object* v___x_887_; 
lean_del_object(v___x_879_);
v_val_885_ = lean_ctor_get(v_outer_x3f_865_, 0);
lean_inc(v_val_885_);
lean_dec_ref_known(v_outer_x3f_865_, 1);
v___x_886_ = l_Lean_mkAppN(v_fst_873_, v_snd_874_);
lean_dec(v_snd_874_);
lean_inc(v___y_870_);
lean_inc_ref(v___y_869_);
lean_inc(v___y_868_);
lean_inc_ref(v___y_867_);
v___x_887_ = lean_apply_6(v_val_885_, v___x_886_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, lean_box(0));
return v___x_887_;
}
}
}
}
else
{
lean_dec(v_snd_874_);
lean_dec(v_fst_873_);
lean_dec(v_outer_x3f_865_);
return v___x_876_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2___boxed(lean_object* v_plug_890_, lean_object* v_f_891_, lean_object* v_args_892_, lean_object* v_lctx_893_, lean_object* v_localInstances_894_, lean_object* v_outer_x3f_895_, lean_object* v_x_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_){
_start:
{
lean_object* v_res_902_; 
v_res_902_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2(v_plug_890_, v_f_891_, v_args_892_, v_lctx_893_, v_localInstances_894_, v_outer_x3f_895_, v_x_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_);
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec(v___y_898_);
lean_dec_ref(v___y_897_);
return v_res_902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg(lean_object* v_outer_x3f_903_, lean_object* v_f_904_, lean_object* v_args_905_, lean_object* v_i_x3f_906_, uint8_t v_check_907_, lean_object* v_a_908_){
_start:
{
lean_object* v_plug_910_; 
lean_inc_ref(v_f_904_);
lean_inc_ref(v_args_905_);
v_plug_910_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v_plug_910_, 0, v_i_x3f_906_);
lean_closure_set(v_plug_910_, 1, v_args_905_);
lean_closure_set(v_plug_910_, 2, v_f_904_);
if (v_check_907_ == 0)
{
lean_object* v___f_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
lean_dec_ref(v_args_905_);
lean_dec_ref(v_f_904_);
v___f_911_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1___boxed), 7, 1);
lean_closure_set(v___f_911_, 0, v_plug_910_);
v___x_912_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_outer_x3f_903_, v___f_911_);
v___x_913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_913_, 0, v___x_912_);
return v___x_913_;
}
else
{
lean_object* v_lctx_914_; lean_object* v_localInstances_915_; lean_object* v___f_916_; lean_object* v___x_917_; lean_object* v___x_918_; 
v_lctx_914_ = lean_ctor_get(v_a_908_, 2);
v_localInstances_915_ = lean_ctor_get(v_a_908_, 3);
lean_inc_ref(v_localInstances_915_);
lean_inc_ref(v_lctx_914_);
v___f_916_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2___boxed), 12, 6);
lean_closure_set(v___f_916_, 0, v_plug_910_);
lean_closure_set(v___f_916_, 1, v_f_904_);
lean_closure_set(v___f_916_, 2, v_args_905_);
lean_closure_set(v___f_916_, 3, v_lctx_914_);
lean_closure_set(v___f_916_, 4, v_localInstances_915_);
lean_closure_set(v___f_916_, 5, v_outer_x3f_903_);
v___x_917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_917_, 0, v___f_916_);
v___x_918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_918_, 0, v___x_917_);
return v___x_918_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___boxed(lean_object* v_outer_x3f_919_, lean_object* v_f_920_, lean_object* v_args_921_, lean_object* v_i_x3f_922_, lean_object* v_check_923_, lean_object* v_a_924_, lean_object* v_a_925_){
_start:
{
uint8_t v_check_boxed_926_; lean_object* v_res_927_; 
v_check_boxed_926_ = lean_unbox(v_check_923_);
v_res_927_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_outer_x3f_919_, v_f_920_, v_args_921_, v_i_x3f_922_, v_check_boxed_926_, v_a_924_);
lean_dec_ref(v_a_924_);
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard(lean_object* v_outer_x3f_928_, lean_object* v_f_929_, lean_object* v_args_930_, lean_object* v_i_x3f_931_, uint8_t v_check_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_){
_start:
{
lean_object* v___x_938_; 
v___x_938_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_outer_x3f_928_, v_f_929_, v_args_930_, v_i_x3f_931_, v_check_932_, v_a_933_);
return v___x_938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___boxed(lean_object* v_outer_x3f_939_, lean_object* v_f_940_, lean_object* v_args_941_, lean_object* v_i_x3f_942_, lean_object* v_check_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_){
_start:
{
uint8_t v_check_boxed_949_; lean_object* v_res_950_; 
v_check_boxed_949_ = lean_unbox(v_check_943_);
v_res_950_ = l_Lean_Meta_Simp_Guarded_appGuard(v_outer_x3f_939_, v_f_940_, v_args_941_, v_i_x3f_942_, v_check_boxed_949_, v_a_944_, v_a_945_, v_a_946_, v_a_947_);
lean_dec(v_a_947_);
lean_dec_ref(v_a_946_);
lean_dec(v_a_945_);
lean_dec_ref(v_a_944_);
return v_res_950_;
}
}
lean_object* runtime_initialize_Lean_Meta_SynthInstance(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_InstanceGuard(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Simp_InstanceGuard(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_SynthInstance(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Simp_InstanceGuard(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_InstanceGuard(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Simp_InstanceGuard(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Simp_InstanceGuard(builtin);
}
#ifdef __cplusplus
}
#endif
