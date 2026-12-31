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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isInstanceTypeDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_trySynthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isClass_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_toleratesMistypedInstanceType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_checkInstanceArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_checkInstanceArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_appGuard___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_appGuard(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(lean_object* v_k_1_, uint8_t v_allowLevelAssignments_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___y_8_; uint8_t v___y_9_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_2_, v_k_1_, v___y_3_, v___y_4_, v___y_5_, v___y_6_);
v___y_8_ = _res.v0;
v___y_9_ = _res.v1;
}
if (v___y_9_ == 0)
{
uint8_t v_tag_10_; 
v_tag_10_ = 0;
struct lean_results_1 _res = {v___y_8_, v_tag_10_};
return _res;
}
else
{
uint8_t v_tag_11_; 
v_tag_11_ = 1;
struct lean_results_1 _res = {v___y_8_, v_tag_11_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg___boxed(lean_object* v_k_12_, lean_object* v_allowLevelAssignments_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_19_; lean_object* v_res_20_; 
v_allowLevelAssignments_boxed_19_ = lean_unbox(v_allowLevelAssignments_13_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(v_k_12_, v_allowLevelAssignments_boxed_19_, v___y_14_, v___y_15_, v___y_16_, v___y_17_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0(lean_object* v_00_u03b1_21_, lean_object* v_k_22_, uint8_t v_allowLevelAssignments_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(v_k_22_, v_allowLevelAssignments_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___boxed(lean_object* v_00_u03b1_31_, lean_object* v_k_32_, lean_object* v_allowLevelAssignments_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_39_; lean_object* v_res_40_; 
v_allowLevelAssignments_boxed_39_ = lean_unbox(v_allowLevelAssignments_33_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0(v_00_u03b1_31_, v_k_32_, v_allowLevelAssignments_boxed_39_, v___y_34_, v___y_35_, v___y_36_, v___y_37_);
v_res_40_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_40_, 0, _res.v0);
}
lean_dec(v___y_37_);
lean_dec_ref(v___y_36_);
lean_dec(v___y_35_);
lean_dec_ref(v___y_34_);
return v_res_40_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0(lean_object* v_expected_41_, lean_object* v_a_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
lean_object* v___y_48_; uint8_t v___y_49_; 
{
struct lean_results_1 _res = l_Lean_Meta_isInstanceTypeDefEq(v_expected_41_, v_a_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_);
v___y_48_ = _res.v0;
v___y_49_ = _res.v1;
}
if (v___y_49_ == 0)
{
struct lean_results_1 _res = {v___y_48_, v___y_49_};
return _res;
}
else
{
uint8_t v___x_50_; 
v___x_50_ = l_Lean_Exception_isInterrupt(v___y_48_);
if (v___x_50_ == 0)
{
uint8_t v___x_51_; 
lean_inc(v___y_48_);
v___x_51_ = l_Lean_Exception_isRuntime(v___y_48_);
if (v___x_51_ == 0)
{
uint8_t v_tag_52_; lean_object* v___x_53_; 
lean_dec(v___y_48_);
v_tag_52_ = 0;
v___x_53_ = lean_box(v___x_51_);
struct lean_results_1 _res = {v___x_53_, v_tag_52_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_48_, v___y_49_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_48_, v___y_49_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0___boxed(lean_object* v_expected_54_, lean_object* v_a_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_){
_start:
{
lean_object* v_res_61_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0(v_expected_54_, v_a_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v_res_61_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_61_, 0, _res.v0);
}
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
return v_res_61_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1(lean_object* v_expected_62_, lean_object* v___x_63_, lean_object* v_inst_64_, uint8_t v___x_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v___y_72_; lean_object* v___y_77_; uint8_t v___y_78_; 
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v_expected_62_, v___x_63_, v___y_66_, v___y_67_, v___y_68_, v___y_69_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
if (v___y_78_ == 0)
{
if (lean_obj_tag(v___y_77_) == 1)
{
lean_object* v_a_79_; uint8_t v___y_81_; uint16_t v_optionFlags_106_; uint16_t v___x_107_; uint16_t v___x_108_; uint16_t v___x_109_; uint8_t v___x_110_; 
v_a_79_ = lean_ctor_get(v___y_77_, 0);
lean_inc(v_a_79_);
lean_dec_ref_known(v___y_77_, 1);
v_optionFlags_106_ = lean_ctor_get_uint16(v___y_68_, sizeof(void*)*3);
v___x_107_ = 1;
v___x_108_ = lean_uint16_land(v_optionFlags_106_, v___x_107_);
v___x_109_ = 0;
v___x_110_ = lean_uint16_dec_eq(v___x_108_, v___x_109_);
if (v___x_110_ == 0)
{
uint8_t v___x_111_; 
v___x_111_ = 5;
v___y_81_ = v___x_111_;
goto v___jp_80_;
}
else
{
uint8_t v___x_112_; 
v___x_112_ = 1;
v___y_81_ = v___x_112_;
goto v___jp_80_;
}
v___jp_80_:
{
lean_object* v___x_82_; uint8_t v_transparency_83_; uint8_t v___x_84_; 
v___x_82_ = l_Lean_Meta_Context_config(v___y_66_);
v_transparency_83_ = lean_ctor_get_uint8(v___x_82_, 9);
lean_dec_ref(v___x_82_);
v___x_84_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_83_, v___y_81_);
if (v___x_84_ == 0)
{
lean_object* v_keyedConfig_85_; uint8_t v_trackZetaDelta_86_; lean_object* v_zetaDeltaSet_87_; lean_object* v_lctx_88_; lean_object* v_localInstances_89_; lean_object* v_defEqCtx_x3f_90_; lean_object* v_synthPendingDepth_91_; lean_object* v_customCanUnfoldPredicate_x3f_92_; uint8_t v_univApprox_93_; uint8_t v_inTypeClassResolution_94_; uint8_t v_cacheInferType_95_; lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_104_; 
v_keyedConfig_85_ = lean_ctor_get(v___y_66_, 0);
v_trackZetaDelta_86_ = lean_ctor_get_uint8(v___y_66_, sizeof(void*)*7);
v_zetaDeltaSet_87_ = lean_ctor_get(v___y_66_, 1);
v_lctx_88_ = lean_ctor_get(v___y_66_, 2);
v_localInstances_89_ = lean_ctor_get(v___y_66_, 3);
v_defEqCtx_x3f_90_ = lean_ctor_get(v___y_66_, 4);
v_synthPendingDepth_91_ = lean_ctor_get(v___y_66_, 5);
v_customCanUnfoldPredicate_x3f_92_ = lean_ctor_get(v___y_66_, 6);
v_univApprox_93_ = lean_ctor_get_uint8(v___y_66_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_94_ = lean_ctor_get_uint8(v___y_66_, sizeof(void*)*7 + 2);
v_cacheInferType_95_ = lean_ctor_get_uint8(v___y_66_, sizeof(void*)*7 + 3);
v_isSharedCheck_104_ = !lean_is_exclusive(v___y_66_);
if (v_isSharedCheck_104_ == 0)
{
v___x_97_ = v___y_66_;
v_isShared_98_ = v_isSharedCheck_104_;
goto v_resetjp_96_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_92_);
lean_inc(v_synthPendingDepth_91_);
lean_inc(v_defEqCtx_x3f_90_);
lean_inc(v_localInstances_89_);
lean_inc(v_lctx_88_);
lean_inc(v_zetaDeltaSet_87_);
lean_inc(v_keyedConfig_85_);
lean_dec(v___y_66_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_104_;
goto v_resetjp_96_;
}
v_resetjp_96_:
{
lean_object* v___x_99_; lean_object* v___x_101_; 
v___x_99_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___y_81_, v_keyedConfig_85_);
if (v_isShared_98_ == 0)
{
lean_ctor_set(v___x_97_, 0, v___x_99_);
v___x_101_ = v___x_97_;
goto v_reusejp_100_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v___x_99_);
lean_ctor_set(v_reuseFailAlloc_103_, 1, v_zetaDeltaSet_87_);
lean_ctor_set(v_reuseFailAlloc_103_, 2, v_lctx_88_);
lean_ctor_set(v_reuseFailAlloc_103_, 3, v_localInstances_89_);
lean_ctor_set(v_reuseFailAlloc_103_, 4, v_defEqCtx_x3f_90_);
lean_ctor_set(v_reuseFailAlloc_103_, 5, v_synthPendingDepth_91_);
lean_ctor_set(v_reuseFailAlloc_103_, 6, v_customCanUnfoldPredicate_x3f_92_);
lean_ctor_set_uint8(v_reuseFailAlloc_103_, sizeof(void*)*7, v_trackZetaDelta_86_);
lean_ctor_set_uint8(v_reuseFailAlloc_103_, sizeof(void*)*7 + 1, v_univApprox_93_);
lean_ctor_set_uint8(v_reuseFailAlloc_103_, sizeof(void*)*7 + 2, v_inTypeClassResolution_94_);
lean_ctor_set_uint8(v_reuseFailAlloc_103_, sizeof(void*)*7 + 3, v_cacheInferType_95_);
v___x_101_ = v_reuseFailAlloc_103_;
goto v_reusejp_100_;
}
v_reusejp_100_:
{
lean_object* v___x_102_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_inst_64_, v_a_79_, v___x_101_, v___y_67_, v___y_68_, v___y_69_);
v___x_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_102_, 0, _res.v0);
}
lean_dec_ref(v___x_101_);
v___y_72_ = v___x_102_;
goto v___jp_71_;
}
}
}
else
{
lean_object* v___x_105_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_inst_64_, v_a_79_, v___y_66_, v___y_67_, v___y_68_, v___y_69_);
v___x_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_105_, 0, _res.v0);
}
lean_dec_ref(v___y_66_);
v___y_72_ = v___x_105_;
goto v___jp_71_;
}
}
}
else
{
uint8_t v_tag_113_; lean_object* v___x_114_; 
lean_dec(v___y_77_);
lean_dec_ref(v___y_66_);
lean_dec_ref(v_inst_64_);
v_tag_113_ = 0;
v___x_114_ = lean_box(v___x_65_);
struct lean_results_1 _res = {v___x_114_, v_tag_113_};
return _res;
}
}
else
{
uint8_t v___x_115_; 
lean_dec_ref(v___y_66_);
lean_dec_ref(v_inst_64_);
v___x_115_ = l_Lean_Exception_isInterrupt(v___y_77_);
if (v___x_115_ == 0)
{
uint8_t v___x_116_; 
lean_inc(v___y_77_);
v___x_116_ = l_Lean_Exception_isRuntime(v___y_77_);
if (v___x_116_ == 0)
{
uint8_t v_tag_117_; lean_object* v___x_118_; 
lean_dec(v___y_77_);
v_tag_117_ = 0;
v___x_118_ = lean_box(v___x_65_);
struct lean_results_1 _res = {v___x_118_, v_tag_117_};
return _res;
}
else
{
uint8_t v_tag_119_; 
v_tag_119_ = 1;
struct lean_results_1 _res = {v___y_77_, v_tag_119_};
return _res;
}
}
else
{
uint8_t v_tag_120_; 
v_tag_120_ = 1;
struct lean_results_1 _res = {v___y_77_, v_tag_120_};
return _res;
}
}
v___jp_71_:
{
if (lean_ptr_tag(v___y_72_) == 0)
{
lean_object* v_a_73_; uint8_t v_tag_74_; 
v_a_73_ = lean_ctor_get(v___y_72_, 0);
lean_inc(v_a_73_);
lean_dec_ref_known(v___y_72_, 1);
v_tag_74_ = 0;
struct lean_results_1 _res = {v_a_73_, v_tag_74_};
return _res;
}
else
{
lean_object* v_a_75_; uint8_t v_tag_76_; 
v_a_75_ = lean_ctor_get(v___y_72_, 0);
lean_inc(v_a_75_);
lean_dec_ref_known(v___y_72_, 1);
v_tag_76_ = 1;
struct lean_results_1 _res = {v_a_75_, v_tag_76_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1___boxed(lean_object* v_expected_121_, lean_object* v___x_122_, lean_object* v_inst_123_, lean_object* v___x_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
uint8_t v___x_2353__boxed_130_; lean_object* v_res_131_; 
v___x_2353__boxed_130_ = lean_unbox(v___x_124_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1(v_expected_121_, v___x_122_, v_inst_123_, v___x_2353__boxed_130_, v___y_125_, v___y_126_, v___y_127_, v___y_128_);
v_res_131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_131_, 0, _res.v0);
}
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
lean_dec(v___y_126_);
return v_res_131_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance(lean_object* v_expected_132_, lean_object* v_inst_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v___x_139_; 
lean_inc_ref(v_inst_133_);
v___x_139_ = lean_infer_type(v_inst_133_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
if (lean_ptr_tag(v___x_139_) == 0)
{
lean_object* v_a_140_; lean_object* v___f_141_; uint8_t v___x_142_; lean_object* v___y_143_; uint8_t v___y_144_; 
v_a_140_ = lean_ctor_get(v___x_139_, 0);
lean_inc(v_a_140_);
lean_dec_ref_known(v___x_139_, 1);
lean_inc_ref(v_expected_132_);
v___f_141_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__0___boxed), 7, 2);
lean_closure_set(v___f_141_, 0, v_expected_132_);
lean_closure_set(v___f_141_, 1, v_a_140_);
v___x_142_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(v___f_141_, v___x_142_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
v___y_143_ = _res.v0;
v___y_144_ = _res.v1;
}
if (v___y_144_ == 0)
{
uint8_t v___x_145_; 
v___x_145_ = lean_unbox(v___y_143_);
if (v___x_145_ == 0)
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___f_148_; 
lean_dec(v___y_143_);
v___x_146_ = lean_box(0);
v___x_147_ = lean_box(v___x_142_);
v___f_148_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___lam__1___boxed), 9, 4);
lean_closure_set(v___f_148_, 0, v_expected_132_);
lean_closure_set(v___f_148_, 1, v___x_146_);
lean_closure_set(v___f_148_, 2, v_inst_133_);
lean_closure_set(v___f_148_, 3, v___x_147_);
return l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance_spec__0___redArg(v___f_148_, v___x_142_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
}
else
{
lean_dec_ref(v_inst_133_);
lean_dec_ref(v_expected_132_);
struct lean_results_1 _res = {v___y_143_, v___y_144_};
return _res;
}
}
else
{
lean_dec_ref(v_inst_133_);
lean_dec_ref(v_expected_132_);
struct lean_results_1 _res = {v___y_143_, v___y_144_};
return _res;
}
}
else
{
lean_object* v_a_151_; uint8_t v_tag_152_; 
lean_dec_ref(v_inst_133_);
lean_dec_ref(v_expected_132_);
v_a_151_ = lean_ctor_get(v___x_139_, 0);
lean_inc(v_a_151_);
lean_dec_ref_known(v___x_139_, 1);
v_tag_152_ = 1;
struct lean_results_1 _res = {v_a_151_, v_tag_152_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance___boxed(lean_object* v_expected_153_, lean_object* v_inst_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
lean_object* v_res_160_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance(v_expected_153_, v_inst_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v_res_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_160_, 0, _res.v0);
}
lean_dec(v_a_158_);
lean_dec_ref(v_a_157_);
lean_dec(v_a_156_);
lean_dec_ref(v_a_155_);
return v_res_160_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f(lean_object* v_c_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_){
_start:
{
lean_object* v_type_167_; 
v_type_167_ = lean_ctor_get(v_c_161_, 0);
lean_inc_ref(v_type_167_);
if (lean_ptr_tag(v_type_167_) == 7)
{
lean_object* v_args_168_; lean_object* v_start_169_; lean_object* v_pos_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_188_; 
v_args_168_ = lean_ctor_get(v_c_161_, 1);
v_start_169_ = lean_ctor_get(v_c_161_, 2);
v_pos_170_ = lean_ctor_get(v_c_161_, 3);
v_isSharedCheck_188_ = !lean_is_exclusive(v_c_161_);
if (v_isSharedCheck_188_ == 0)
{
lean_object* v_unused_189_; 
v_unused_189_ = lean_ctor_get(v_c_161_, 0);
lean_dec(v_unused_189_);
v___x_172_ = v_c_161_;
v_isShared_173_ = v_isSharedCheck_188_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_pos_170_);
lean_inc(v_start_169_);
lean_inc(v_args_168_);
lean_dec(v_c_161_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_188_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v_binderType_174_; lean_object* v_body_175_; uint8_t v_binderInfo_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_181_; 
v_binderType_174_ = lean_ctor_get(v_type_167_, 1);
lean_inc_ref(v_binderType_174_);
v_body_175_ = lean_ctor_get(v_type_167_, 2);
lean_inc_ref(v_body_175_);
v_binderInfo_176_ = lean_ctor_get_uint8(v_type_167_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_167_, 3);
v___x_177_ = lean_expr_instantiate_rev_range(v_binderType_174_, v_start_169_, v_pos_170_, v_args_168_);
lean_dec_ref(v_binderType_174_);
v___x_178_ = lean_unsigned_to_nat(1u);
v___x_179_ = lean_nat_add(v_pos_170_, v___x_178_);
lean_dec(v_pos_170_);
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 3, v___x_179_);
lean_ctor_set(v___x_172_, 0, v_body_175_);
v___x_181_ = v___x_172_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v_body_175_);
lean_ctor_set(v_reuseFailAlloc_187_, 1, v_args_168_);
lean_ctor_set(v_reuseFailAlloc_187_, 2, v_start_169_);
lean_ctor_set(v_reuseFailAlloc_187_, 3, v___x_179_);
v___x_181_ = v_reuseFailAlloc_187_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; uint8_t v_tag_186_; 
v___x_182_ = lean_box(v_binderInfo_176_);
v___x_183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_183_, 0, v___x_182_);
lean_ctor_set(v___x_183_, 1, v___x_181_);
v___x_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_184_, 0, v___x_177_);
lean_ctor_set(v___x_184_, 1, v___x_183_);
v___x_185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_185_, 0, v___x_184_);
v_tag_186_ = 0;
struct lean_results_1 _res = {v___x_185_, v_tag_186_};
return _res;
}
}
}
else
{
lean_object* v_args_190_; lean_object* v_start_191_; lean_object* v_pos_192_; lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_215_; 
v_args_190_ = lean_ctor_get(v_c_161_, 1);
v_start_191_ = lean_ctor_get(v_c_161_, 2);
v_pos_192_ = lean_ctor_get(v_c_161_, 3);
v_isSharedCheck_215_ = !lean_is_exclusive(v_c_161_);
if (v_isSharedCheck_215_ == 0)
{
lean_object* v_unused_216_; 
v_unused_216_ = lean_ctor_get(v_c_161_, 0);
lean_dec(v_unused_216_);
v___x_194_ = v_c_161_;
v_isShared_195_ = v_isSharedCheck_215_;
goto v_resetjp_193_;
}
else
{
lean_inc(v_pos_192_);
lean_inc(v_start_191_);
lean_inc(v_args_190_);
lean_dec(v_c_161_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_215_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
lean_object* v___x_196_; lean_object* v___y_197_; uint8_t v___y_198_; 
v___x_196_ = lean_expr_instantiate_rev_range(v_type_167_, v_start_191_, v_pos_192_, v_args_190_);
lean_dec(v_start_191_);
lean_dec_ref(v_type_167_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_196_, v_a_162_, v_a_163_, v_a_164_, v_a_165_);
v___y_197_ = _res.v0;
v___y_198_ = _res.v1;
}
if (v___y_198_ == 0)
{
if (lean_obj_tag(v___y_197_) == 7)
{
lean_object* v_binderType_199_; lean_object* v_body_200_; uint8_t v_binderInfo_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_205_; 
v_binderType_199_ = lean_ctor_get(v___y_197_, 1);
lean_inc_ref(v_binderType_199_);
v_body_200_ = lean_ctor_get(v___y_197_, 2);
lean_inc_ref(v_body_200_);
v_binderInfo_201_ = lean_ctor_get_uint8(v___y_197_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___y_197_, 3);
v___x_202_ = lean_unsigned_to_nat(1u);
v___x_203_ = lean_nat_add(v_pos_192_, v___x_202_);
if (v_isShared_195_ == 0)
{
lean_ctor_set(v___x_194_, 3, v___x_203_);
lean_ctor_set(v___x_194_, 2, v_pos_192_);
lean_ctor_set(v___x_194_, 0, v_body_200_);
v___x_205_ = v___x_194_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v_body_200_);
lean_ctor_set(v_reuseFailAlloc_211_, 1, v_args_190_);
lean_ctor_set(v_reuseFailAlloc_211_, 2, v_pos_192_);
lean_ctor_set(v_reuseFailAlloc_211_, 3, v___x_203_);
v___x_205_ = v_reuseFailAlloc_211_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; uint8_t v_tag_210_; 
v___x_206_ = lean_box(v_binderInfo_201_);
v___x_207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_207_, 0, v___x_206_);
lean_ctor_set(v___x_207_, 1, v___x_205_);
v___x_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_208_, 0, v_binderType_199_);
lean_ctor_set(v___x_208_, 1, v___x_207_);
v___x_209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_209_, 0, v___x_208_);
v_tag_210_ = 0;
struct lean_results_1 _res = {v___x_209_, v_tag_210_};
return _res;
}
}
else
{
lean_object* v___x_212_; uint8_t v_tag_213_; 
lean_dec(v___y_197_);
lean_del_object(v___x_194_);
lean_dec(v_pos_192_);
lean_dec_ref(v_args_190_);
v___x_212_ = lean_box(0);
v_tag_213_ = 0;
struct lean_results_1 _res = {v___x_212_, v_tag_213_};
return _res;
}
}
else
{
uint8_t v_tag_214_; 
lean_del_object(v___x_194_);
lean_dec(v_pos_192_);
lean_dec_ref(v_args_190_);
v_tag_214_ = 1;
struct lean_results_1 _res = {v___y_197_, v_tag_214_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f___boxed(lean_object* v_c_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_res_223_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f(v_c_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
return v_res_223_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_225_; lean_object* v___x_226_; 
v___x_225_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__0));
v___x_226_ = l_Lean_stringToMessageData(v___x_225_);
return v___x_226_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__2));
v___x_229_ = l_Lean_stringToMessageData(v___x_228_);
return v___x_229_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_231_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__4));
v___x_232_ = l_Lean_stringToMessageData(v___x_231_);
return v___x_232_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_234_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__6));
v___x_235_ = l_Lean_stringToMessageData(v___x_234_);
return v___x_235_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg(lean_object* v_upperBound_238_, lean_object* v_args_239_, lean_object* v_args_x27_240_, lean_object* v_f_x27_241_, lean_object* v_a_242_, lean_object* v_b_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_){
_start:
{
lean_object* v_a_250_; uint8_t v___x_255_; 
v___x_255_ = lean_nat_dec_lt(v_a_242_, v_upperBound_238_);
if (v___x_255_ == 0)
{
uint8_t v_tag_256_; 
lean_dec(v_a_242_);
lean_dec_ref(v_f_x27_241_);
v_tag_256_ = 0;
struct lean_results_1 _res = {v_b_243_, v_tag_256_};
return _res;
}
else
{
lean_object* v_snd_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_406_; 
v_snd_257_ = lean_ctor_get(v_b_243_, 1);
v_isSharedCheck_406_ = !lean_is_exclusive(v_b_243_);
if (v_isSharedCheck_406_ == 0)
{
lean_object* v_unused_407_; 
v_unused_407_ = lean_ctor_get(v_b_243_, 0);
lean_dec(v_unused_407_);
v___x_259_ = v_b_243_;
v_isShared_260_ = v_isSharedCheck_406_;
goto v_resetjp_258_;
}
else
{
lean_inc(v_snd_257_);
lean_dec(v_b_243_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_406_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v_fst_261_; lean_object* v_snd_262_; lean_object* v___x_264_; uint8_t v_isShared_265_; uint8_t v_isSharedCheck_405_; 
v_fst_261_ = lean_ctor_get(v_snd_257_, 0);
v_snd_262_ = lean_ctor_get(v_snd_257_, 1);
v_isSharedCheck_405_ = !lean_is_exclusive(v_snd_257_);
if (v_isSharedCheck_405_ == 0)
{
v___x_264_ = v_snd_257_;
v_isShared_265_ = v_isSharedCheck_405_;
goto v_resetjp_263_;
}
else
{
lean_inc(v_snd_262_);
lean_inc(v_fst_261_);
lean_dec(v_snd_257_);
v___x_264_ = lean_box(0);
v_isShared_265_ = v_isSharedCheck_405_;
goto v_resetjp_263_;
}
v_resetjp_263_:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___y_268_; uint8_t v___y_269_; 
v___x_266_ = lean_box(0);
v___x_267_ = l_Lean_instInhabitedExpr;
lean_inc(v_fst_261_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f(v_fst_261_, v___y_244_, v___y_245_, v___y_246_, v___y_247_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
if (lean_obj_tag(v___y_268_) == 1)
{
lean_object* v_val_270_; lean_object* v_snd_271_; lean_object* v_fst_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_395_; 
lean_del_object(v___x_264_);
lean_del_object(v___x_259_);
v_val_270_ = lean_ctor_get(v___y_268_, 0);
lean_inc(v_val_270_);
lean_dec_ref_known(v___y_268_, 1);
v_snd_271_ = lean_ctor_get(v_val_270_, 1);
v_fst_272_ = lean_ctor_get(v_val_270_, 0);
v_isSharedCheck_395_ = !lean_is_exclusive(v_val_270_);
if (v_isSharedCheck_395_ == 0)
{
v___x_274_ = v_val_270_;
v_isShared_275_ = v_isSharedCheck_395_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_snd_271_);
lean_inc(v_fst_272_);
lean_dec(v_val_270_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_395_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v_snd_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_393_; 
v_snd_276_ = lean_ctor_get(v_snd_271_, 1);
v_isSharedCheck_393_ = !lean_is_exclusive(v_snd_271_);
if (v_isSharedCheck_393_ == 0)
{
lean_object* v_unused_394_; 
v_unused_394_ = lean_ctor_get(v_snd_271_, 0);
lean_dec(v_unused_394_);
v___x_278_ = v_snd_271_;
v_isShared_279_ = v_isSharedCheck_393_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_snd_276_);
lean_dec(v_snd_271_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_393_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
lean_object* v___y_280_; uint8_t v___y_281_; 
lean_inc(v_snd_262_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_TypeCursor_next_x3f(v_snd_262_, v___y_244_, v___y_245_, v___y_246_, v___y_247_);
v___y_280_ = _res.v0;
v___y_281_ = _res.v1;
}
if (v___y_281_ == 0)
{
if (lean_obj_tag(v___y_280_) == 1)
{
lean_object* v_val_282_; lean_object* v___x_284_; uint8_t v_isShared_285_; uint8_t v_isSharedCheck_383_; 
lean_dec(v_snd_262_);
lean_dec(v_fst_261_);
v_val_282_ = lean_ctor_get(v___y_280_, 0);
v_isSharedCheck_383_ = !lean_is_exclusive(v___y_280_);
if (v_isSharedCheck_383_ == 0)
{
v___x_284_ = v___y_280_;
v_isShared_285_ = v_isSharedCheck_383_;
goto v_resetjp_283_;
}
else
{
lean_inc(v_val_282_);
lean_dec(v___y_280_);
v___x_284_ = lean_box(0);
v_isShared_285_ = v_isSharedCheck_383_;
goto v_resetjp_283_;
}
v_resetjp_283_:
{
lean_object* v_snd_286_; lean_object* v_fst_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_382_; 
v_snd_286_ = lean_ctor_get(v_val_282_, 1);
v_fst_287_ = lean_ctor_get(v_val_282_, 0);
v_isSharedCheck_382_ = !lean_is_exclusive(v_val_282_);
if (v_isSharedCheck_382_ == 0)
{
v___x_289_ = v_val_282_;
v_isShared_290_ = v_isSharedCheck_382_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_snd_286_);
lean_inc(v_fst_287_);
lean_dec(v_val_282_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_382_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v_fst_291_; lean_object* v_snd_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_381_; 
v_fst_291_ = lean_ctor_get(v_snd_286_, 0);
v_snd_292_ = lean_ctor_get(v_snd_286_, 1);
v_isSharedCheck_381_ = !lean_is_exclusive(v_snd_286_);
if (v_isSharedCheck_381_ == 0)
{
v___x_294_ = v_snd_286_;
v_isShared_295_ = v_isSharedCheck_381_;
goto v_resetjp_293_;
}
else
{
lean_inc(v_snd_292_);
lean_inc(v_fst_291_);
lean_dec(v_snd_286_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_381_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
uint8_t v___x_303_; uint8_t v___x_304_; 
v___x_303_ = lean_unbox(v_fst_291_);
lean_dec(v_fst_291_);
v___x_304_ = l_Lean_BinderInfo_isExplicit(v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; lean_object* v___x_306_; uint8_t v___x_379_; 
v___x_305_ = lean_array_get_borrowed(v___x_267_, v_args_239_, v_a_242_);
v___x_306_ = lean_array_get_borrowed(v___x_267_, v_args_x27_240_, v_a_242_);
v___x_379_ = lean_expr_eqv(v_fst_272_, v_fst_287_);
if (v___x_379_ == 0)
{
lean_del_object(v___x_294_);
lean_del_object(v___x_289_);
goto v___jp_307_;
}
else
{
uint8_t v___x_380_; 
v___x_380_ = lean_expr_eqv(v___x_305_, v___x_306_);
if (v___x_380_ == 0)
{
lean_del_object(v___x_294_);
lean_del_object(v___x_289_);
goto v___jp_307_;
}
else
{
lean_dec(v_fst_287_);
lean_del_object(v___x_284_);
lean_del_object(v___x_278_);
lean_del_object(v___x_274_);
lean_dec(v_fst_272_);
goto v___jp_296_;
}
}
v___jp_307_:
{
lean_object* v___y_308_; uint8_t v___y_309_; 
lean_inc(v_fst_287_);
{
struct lean_results_1 _res = l_Lean_Meta_isClass_x3f(v_fst_287_, v___y_244_, v___y_245_, v___y_246_, v___y_247_);
v___y_308_ = _res.v0;
v___y_309_ = _res.v1;
}
if (v___y_309_ == 0)
{
if (lean_obj_tag(v___y_308_) == 1)
{
lean_object* v_val_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_371_; 
v_val_310_ = lean_ctor_get(v___y_308_, 0);
v_isSharedCheck_371_ = !lean_is_exclusive(v___y_308_);
if (v_isSharedCheck_371_ == 0)
{
v___x_312_ = v___y_308_;
v_isShared_313_ = v_isSharedCheck_371_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_val_310_);
lean_dec(v___y_308_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_371_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
lean_object* v___y_314_; uint8_t v___y_315_; 
lean_inc(v_fst_287_);
{
struct lean_results_1 _res = l_Lean_Meta_toleratesMistypedInstanceType(v_val_310_, v_fst_287_, v___y_244_, v___y_245_, v___y_246_, v___y_247_);
v___y_314_ = _res.v0;
v___y_315_ = _res.v1;
}
lean_dec(v_val_310_);
if (v___y_315_ == 0)
{
uint8_t v___x_316_; 
v___x_316_ = lean_unbox(v___y_314_);
lean_dec(v___y_314_);
if (v___x_316_ == 0)
{
lean_object* v___y_317_; uint8_t v___y_318_; 
lean_inc(v___x_306_);
lean_inc(v_fst_287_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance(v_fst_287_, v___x_306_, v___y_244_, v___y_245_, v___y_246_, v___y_247_);
v___y_317_ = _res.v0;
v___y_318_ = _res.v1;
}
if (v___y_318_ == 0)
{
uint8_t v___x_319_; 
v___x_319_ = lean_unbox(v___y_317_);
lean_dec(v___y_317_);
if (v___x_319_ == 0)
{
lean_object* v___y_320_; uint8_t v___y_321_; 
lean_inc(v___x_305_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_InstanceGuard_0__Lean_Meta_Simp_Guarded_isUsableInstance(v_fst_272_, v___x_305_, v___y_244_, v___y_245_, v___y_246_, v___y_247_);
v___y_320_ = _res.v0;
v___y_321_ = _res.v1;
}
if (v___y_321_ == 0)
{
uint8_t v___x_322_; 
v___x_322_ = lean_unbox(v___y_320_);
lean_dec(v___y_320_);
if (v___x_322_ == 0)
{
lean_object* v___x_324_; 
lean_del_object(v___x_312_);
lean_dec(v_fst_287_);
lean_del_object(v___x_284_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v_snd_292_);
lean_ctor_set(v___x_278_, 0, v_snd_276_);
v___x_324_ = v___x_278_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v_snd_276_);
lean_ctor_set(v_reuseFailAlloc_328_, 1, v_snd_292_);
v___x_324_ = v_reuseFailAlloc_328_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
lean_object* v___x_326_; 
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 1, v___x_324_);
lean_ctor_set(v___x_274_, 0, v___x_266_);
v___x_326_ = v___x_274_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_327_, 1, v___x_324_);
v___x_326_ = v_reuseFailAlloc_327_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
v_a_250_ = v___x_326_;
goto v___jp_249_;
}
}
}
else
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_344_; 
lean_dec(v_a_242_);
v___x_329_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__1);
lean_inc(v___x_306_);
v___x_330_ = l_Lean_indentExpr(v___x_306_);
v___x_331_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_331_, 0, v___x_329_);
lean_ctor_set(v___x_331_, 1, v___x_330_);
v___x_332_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__3);
v___x_333_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_333_, 0, v___x_331_);
lean_ctor_set(v___x_333_, 1, v___x_332_);
v___x_334_ = l_Lean_mkAppN(v_f_x27_241_, v_args_x27_240_);
v___x_335_ = l_Lean_indentExpr(v___x_334_);
v___x_336_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_336_, 0, v___x_333_);
lean_ctor_set(v___x_336_, 1, v___x_335_);
v___x_337_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__5);
v___x_338_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_338_, 0, v___x_336_);
lean_ctor_set(v___x_338_, 1, v___x_337_);
v___x_339_ = l_Lean_indentExpr(v_fst_287_);
v___x_340_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_340_, 0, v___x_338_);
lean_ctor_set(v___x_340_, 1, v___x_339_);
v___x_341_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__7);
v___x_342_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_342_, 0, v___x_340_);
lean_ctor_set(v___x_342_, 1, v___x_341_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 0, v___x_342_);
v___x_344_ = v___x_312_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v___x_342_);
v___x_344_ = v_reuseFailAlloc_355_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
lean_object* v___x_346_; 
if (v_isShared_285_ == 0)
{
lean_ctor_set(v___x_284_, 0, v___x_344_);
v___x_346_ = v___x_284_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v___x_344_);
v___x_346_ = v_reuseFailAlloc_354_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
lean_object* v___x_348_; 
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v_snd_292_);
lean_ctor_set(v___x_278_, 0, v_snd_276_);
v___x_348_ = v___x_278_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v_snd_276_);
lean_ctor_set(v_reuseFailAlloc_353_, 1, v_snd_292_);
v___x_348_ = v_reuseFailAlloc_353_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
lean_object* v___x_350_; 
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 1, v___x_348_);
lean_ctor_set(v___x_274_, 0, v___x_346_);
v___x_350_ = v___x_274_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v___x_346_);
lean_ctor_set(v_reuseFailAlloc_352_, 1, v___x_348_);
v___x_350_ = v_reuseFailAlloc_352_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
uint8_t v_tag_351_; 
v_tag_351_ = 0;
struct lean_results_1 _res = {v___x_350_, v_tag_351_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_356_; 
lean_del_object(v___x_312_);
lean_dec(v_snd_292_);
lean_dec(v_fst_287_);
lean_del_object(v___x_284_);
lean_del_object(v___x_278_);
lean_dec(v_snd_276_);
lean_del_object(v___x_274_);
lean_dec(v_a_242_);
lean_dec_ref(v_f_x27_241_);
v_tag_356_ = 1;
struct lean_results_1 _res = {v___y_320_, v_tag_356_};
return _res;
}
}
else
{
lean_object* v___x_358_; 
lean_del_object(v___x_312_);
lean_dec(v_fst_287_);
lean_del_object(v___x_284_);
lean_dec(v_fst_272_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v_snd_292_);
lean_ctor_set(v___x_278_, 0, v_snd_276_);
v___x_358_ = v___x_278_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v_snd_276_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v_snd_292_);
v___x_358_ = v_reuseFailAlloc_362_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
lean_object* v___x_360_; 
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 1, v___x_358_);
lean_ctor_set(v___x_274_, 0, v___x_266_);
v___x_360_ = v___x_274_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_361_, 1, v___x_358_);
v___x_360_ = v_reuseFailAlloc_361_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
v_a_250_ = v___x_360_;
goto v___jp_249_;
}
}
}
}
else
{
uint8_t v_tag_363_; 
lean_del_object(v___x_312_);
lean_dec(v_snd_292_);
lean_dec(v_fst_287_);
lean_del_object(v___x_284_);
lean_del_object(v___x_278_);
lean_dec(v_snd_276_);
lean_del_object(v___x_274_);
lean_dec(v_fst_272_);
lean_dec(v_a_242_);
lean_dec_ref(v_f_x27_241_);
v_tag_363_ = 1;
struct lean_results_1 _res = {v___y_317_, v_tag_363_};
return _res;
}
}
else
{
lean_object* v___x_365_; 
lean_del_object(v___x_312_);
lean_dec(v_fst_287_);
lean_del_object(v___x_284_);
lean_dec(v_fst_272_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v_snd_292_);
lean_ctor_set(v___x_278_, 0, v_snd_276_);
v___x_365_ = v___x_278_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v_snd_276_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v_snd_292_);
v___x_365_ = v_reuseFailAlloc_369_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
lean_object* v___x_367_; 
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 1, v___x_365_);
lean_ctor_set(v___x_274_, 0, v___x_266_);
v___x_367_ = v___x_274_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v___x_365_);
v___x_367_ = v_reuseFailAlloc_368_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
v_a_250_ = v___x_367_;
goto v___jp_249_;
}
}
}
}
else
{
uint8_t v_tag_370_; 
lean_del_object(v___x_312_);
lean_dec(v_snd_292_);
lean_dec(v_fst_287_);
lean_del_object(v___x_284_);
lean_del_object(v___x_278_);
lean_dec(v_snd_276_);
lean_del_object(v___x_274_);
lean_dec(v_fst_272_);
lean_dec(v_a_242_);
lean_dec_ref(v_f_x27_241_);
v_tag_370_ = 1;
struct lean_results_1 _res = {v___y_314_, v_tag_370_};
return _res;
}
}
}
else
{
lean_object* v___x_373_; 
lean_dec(v___y_308_);
lean_dec(v_fst_287_);
lean_del_object(v___x_284_);
lean_dec(v_fst_272_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v_snd_292_);
lean_ctor_set(v___x_278_, 0, v_snd_276_);
v___x_373_ = v___x_278_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_377_; 
v_reuseFailAlloc_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_377_, 0, v_snd_276_);
lean_ctor_set(v_reuseFailAlloc_377_, 1, v_snd_292_);
v___x_373_ = v_reuseFailAlloc_377_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
lean_object* v___x_375_; 
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 1, v___x_373_);
lean_ctor_set(v___x_274_, 0, v___x_266_);
v___x_375_ = v___x_274_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_376_; 
v_reuseFailAlloc_376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_376_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_376_, 1, v___x_373_);
v___x_375_ = v_reuseFailAlloc_376_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
v_a_250_ = v___x_375_;
goto v___jp_249_;
}
}
}
}
else
{
uint8_t v_tag_378_; 
lean_dec(v_snd_292_);
lean_dec(v_fst_287_);
lean_del_object(v___x_284_);
lean_del_object(v___x_278_);
lean_dec(v_snd_276_);
lean_del_object(v___x_274_);
lean_dec(v_fst_272_);
lean_dec(v_a_242_);
lean_dec_ref(v_f_x27_241_);
v_tag_378_ = 1;
struct lean_results_1 _res = {v___y_308_, v_tag_378_};
return _res;
}
}
}
else
{
lean_dec(v_fst_287_);
lean_del_object(v___x_284_);
lean_del_object(v___x_278_);
lean_del_object(v___x_274_);
lean_dec(v_fst_272_);
goto v___jp_296_;
}
v___jp_296_:
{
lean_object* v___x_298_; 
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 0, v_snd_276_);
v___x_298_ = v___x_294_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v_snd_276_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_snd_292_);
v___x_298_ = v_reuseFailAlloc_302_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
lean_object* v___x_300_; 
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 1, v___x_298_);
lean_ctor_set(v___x_289_, 0, v___x_266_);
v___x_300_ = v___x_289_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v___x_298_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
v_a_250_ = v___x_300_;
goto v___jp_249_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_384_; lean_object* v___x_386_; 
lean_dec(v___y_280_);
lean_dec(v_snd_276_);
lean_dec(v_fst_272_);
lean_dec(v_a_242_);
lean_dec_ref(v_f_x27_241_);
v___x_384_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__8));
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v_snd_262_);
lean_ctor_set(v___x_278_, 0, v_fst_261_);
v___x_386_ = v___x_278_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v_fst_261_);
lean_ctor_set(v_reuseFailAlloc_391_, 1, v_snd_262_);
v___x_386_ = v_reuseFailAlloc_391_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
lean_object* v___x_388_; 
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 1, v___x_386_);
lean_ctor_set(v___x_274_, 0, v___x_384_);
v___x_388_ = v___x_274_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v___x_384_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v___x_386_);
v___x_388_ = v_reuseFailAlloc_390_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
uint8_t v_tag_389_; 
v_tag_389_ = 0;
struct lean_results_1 _res = {v___x_388_, v_tag_389_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_392_; 
lean_del_object(v___x_278_);
lean_dec(v_snd_276_);
lean_del_object(v___x_274_);
lean_dec(v_fst_272_);
lean_dec(v_snd_262_);
lean_dec(v_fst_261_);
lean_dec(v_a_242_);
lean_dec_ref(v_f_x27_241_);
v_tag_392_ = 1;
struct lean_results_1 _res = {v___y_280_, v_tag_392_};
return _res;
}
}
}
}
else
{
lean_object* v___x_396_; lean_object* v___x_398_; 
lean_dec(v___y_268_);
lean_dec(v_a_242_);
lean_dec_ref(v_f_x27_241_);
v___x_396_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___closed__8));
if (v_isShared_265_ == 0)
{
v___x_398_ = v___x_264_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_fst_261_);
lean_ctor_set(v_reuseFailAlloc_403_, 1, v_snd_262_);
v___x_398_ = v_reuseFailAlloc_403_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
lean_object* v___x_400_; 
if (v_isShared_260_ == 0)
{
lean_ctor_set(v___x_259_, 1, v___x_398_);
lean_ctor_set(v___x_259_, 0, v___x_396_);
v___x_400_ = v___x_259_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v___x_396_);
lean_ctor_set(v_reuseFailAlloc_402_, 1, v___x_398_);
v___x_400_ = v_reuseFailAlloc_402_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
uint8_t v_tag_401_; 
v_tag_401_ = 0;
struct lean_results_1 _res = {v___x_400_, v_tag_401_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_404_; 
lean_del_object(v___x_264_);
lean_dec(v_snd_262_);
lean_dec(v_fst_261_);
lean_del_object(v___x_259_);
lean_dec(v_a_242_);
lean_dec_ref(v_f_x27_241_);
v_tag_404_ = 1;
struct lean_results_1 _res = {v___y_268_, v_tag_404_};
return _res;
}
}
}
}
v___jp_249_:
{
lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_251_ = lean_unsigned_to_nat(1u);
v___x_252_ = lean_nat_add(v_a_242_, v___x_251_);
lean_dec(v_a_242_);
v_a_242_ = v___x_252_;
v_b_243_ = v_a_250_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg___boxed(lean_object* v_upperBound_408_, lean_object* v_args_409_, lean_object* v_args_x27_410_, lean_object* v_f_x27_411_, lean_object* v_a_412_, lean_object* v_b_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v_res_419_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg(v_upperBound_408_, v_args_409_, v_args_x27_410_, v_f_x27_411_, v_a_412_, v_b_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
v_res_419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_419_, 0, _res.v0);
}
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
lean_dec_ref(v_args_x27_410_);
lean_dec_ref(v_args_409_);
lean_dec(v_upperBound_408_);
return v_res_419_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_checkInstanceArgs(lean_object* v_f_420_, lean_object* v_args_421_, lean_object* v_f_x27_422_, lean_object* v_args_x27_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
lean_object* v___x_429_; 
lean_inc_ref(v_f_420_);
v___x_429_ = lean_infer_type(v_f_420_, v_a_424_, v_a_425_, v_a_426_, v_a_427_);
if (lean_ptr_tag(v___x_429_) == 0)
{
lean_object* v_a_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v_____do__lift_434_; lean_object* v___y_435_; lean_object* v___y_436_; lean_object* v___y_437_; lean_object* v___y_438_; uint8_t v___x_451_; 
v_a_430_ = lean_ctor_get(v___x_429_, 0);
lean_inc_n(v_a_430_, 2);
lean_dec_ref_known(v___x_429_, 1);
v___x_431_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_args_421_);
v___x_432_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_432_, 0, v_a_430_);
lean_ctor_set(v___x_432_, 1, v_args_421_);
lean_ctor_set(v___x_432_, 2, v___x_431_);
lean_ctor_set(v___x_432_, 3, v___x_431_);
v___x_451_ = lean_expr_eqv(v_f_420_, v_f_x27_422_);
lean_dec_ref(v_f_420_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; 
lean_dec(v_a_430_);
lean_inc_ref(v_f_x27_422_);
v___x_452_ = lean_infer_type(v_f_x27_422_, v_a_424_, v_a_425_, v_a_426_, v_a_427_);
if (lean_ptr_tag(v___x_452_) == 0)
{
lean_object* v_a_453_; 
v_a_453_ = lean_ctor_get(v___x_452_, 0);
lean_inc(v_a_453_);
lean_dec_ref_known(v___x_452_, 1);
v_____do__lift_434_ = v_a_453_;
v___y_435_ = v_a_424_;
v___y_436_ = v_a_425_;
v___y_437_ = v_a_426_;
v___y_438_ = v_a_427_;
goto v___jp_433_;
}
else
{
lean_object* v_a_454_; uint8_t v_tag_455_; 
lean_dec_ref_known(v___x_432_, 4);
lean_dec_ref(v_args_x27_423_);
lean_dec_ref(v_f_x27_422_);
lean_dec_ref(v_args_421_);
v_a_454_ = lean_ctor_get(v___x_452_, 0);
lean_inc(v_a_454_);
lean_dec_ref_known(v___x_452_, 1);
v_tag_455_ = 1;
struct lean_results_1 _res = {v_a_454_, v_tag_455_};
return _res;
}
}
else
{
v_____do__lift_434_ = v_a_430_;
v___y_435_ = v_a_424_;
v___y_436_ = v_a_425_;
v___y_437_ = v_a_426_;
v___y_438_ = v_a_427_;
goto v___jp_433_;
}
v___jp_433_:
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___y_444_; uint8_t v___y_445_; 
lean_inc_ref(v_args_x27_423_);
v___x_439_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_439_, 0, v_____do__lift_434_);
lean_ctor_set(v___x_439_, 1, v_args_x27_423_);
lean_ctor_set(v___x_439_, 2, v___x_431_);
lean_ctor_set(v___x_439_, 3, v___x_431_);
v___x_440_ = lean_array_get_size(v_args_421_);
v___x_441_ = lean_box(0);
v___x_442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_442_, 0, v___x_432_);
lean_ctor_set(v___x_442_, 1, v___x_439_);
v___x_443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_443_, 0, v___x_441_);
lean_ctor_set(v___x_443_, 1, v___x_442_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg(v___x_440_, v_args_421_, v_args_x27_423_, v_f_x27_422_, v___x_431_, v___x_443_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
v___y_444_ = _res.v0;
v___y_445_ = _res.v1;
}
lean_dec_ref(v_args_x27_423_);
lean_dec_ref(v_args_421_);
if (v___y_445_ == 0)
{
lean_object* v_fst_446_; 
v_fst_446_ = lean_ctor_get(v___y_444_, 0);
lean_inc(v_fst_446_);
lean_dec(v___y_444_);
if (!lean_is_scalar(v_fst_446_))
{
lean_object* v_val_448_; uint8_t v_tag_449_; 
v_val_448_ = lean_ctor_get(v_fst_446_, 0);
lean_inc(v_val_448_);
lean_dec_ref_known(v_fst_446_, 1);
v_tag_449_ = 0;
struct lean_results_1 _res = {v_val_448_, v_tag_449_};
return _res;
}
else
{
uint8_t v_tag_447_; 
v_tag_447_ = 0;
struct lean_results_1 _res = {v___x_441_, v_tag_447_};
return _res;
}
}
else
{
uint8_t v_tag_450_; 
v_tag_450_ = 1;
struct lean_results_1 _res = {v___y_444_, v_tag_450_};
return _res;
}
}
}
else
{
lean_object* v_a_456_; uint8_t v_tag_457_; 
lean_dec_ref(v_args_x27_423_);
lean_dec_ref(v_f_x27_422_);
lean_dec_ref(v_args_421_);
lean_dec_ref(v_f_420_);
v_a_456_ = lean_ctor_get(v___x_429_, 0);
lean_inc(v_a_456_);
lean_dec_ref_known(v___x_429_, 1);
v_tag_457_ = 1;
struct lean_results_1 _res = {v_a_456_, v_tag_457_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_checkInstanceArgs___boxed(lean_object* v_f_458_, lean_object* v_args_459_, lean_object* v_f_x27_460_, lean_object* v_args_x27_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_){
_start:
{
lean_object* v_res_467_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_checkInstanceArgs(v_f_458_, v_args_459_, v_f_x27_460_, v_args_x27_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_);
v_res_467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_467_, 0, _res.v0);
}
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
lean_dec(v_a_463_);
lean_dec_ref(v_a_462_);
return v_res_467_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0(lean_object* v_upperBound_468_, lean_object* v_args_469_, lean_object* v_args_x27_470_, lean_object* v_f_x27_471_, lean_object* v_inst_472_, lean_object* v_R_473_, lean_object* v_a_474_, lean_object* v_b_475_, lean_object* v_c_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___redArg(v_upperBound_468_, v_args_469_, v_args_x27_470_, v_f_x27_471_, v_a_474_, v_b_475_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0___boxed(lean_object* v_upperBound_484_, lean_object* v_args_485_, lean_object* v_args_x27_486_, lean_object* v_f_x27_487_, lean_object* v_inst_488_, lean_object* v_R_489_, lean_object* v_a_490_, lean_object* v_b_491_, lean_object* v_c_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_){
_start:
{
lean_object* v_res_498_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Simp_Guarded_checkInstanceArgs_spec__0(v_upperBound_484_, v_args_485_, v_args_x27_486_, v_f_x27_487_, v_inst_488_, v_R_489_, v_a_490_, v_b_491_, v_c_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_);
v_res_498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_498_, 0, _res.v0);
}
lean_dec(v___y_496_);
lean_dec_ref(v___y_495_);
lean_dec(v___y_494_);
lean_dec_ref(v___y_493_);
lean_dec_ref(v_args_x27_486_);
lean_dec_ref(v_args_485_);
lean_dec(v_upperBound_484_);
return v_res_498_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(lean_object* v_info_499_){
_start:
{
uint8_t v_isInstance_500_; 
v_isInstance_500_ = lean_ctor_get_uint8(v_info_499_, sizeof(void*)*1 + 4);
if (v_isInstance_500_ == 0)
{
uint8_t v_binderInfo_501_; lean_object* v_backDeps_502_; uint8_t v___x_503_; 
v_binderInfo_501_ = lean_ctor_get_uint8(v_info_499_, sizeof(void*)*1);
v_backDeps_502_ = lean_ctor_get(v_info_499_, 0);
v___x_503_ = l_Lean_BinderInfo_isInstImplicit(v_binderInfo_501_);
if (v___x_503_ == 0)
{
uint8_t v___x_504_; 
v___x_504_ = l_Lean_BinderInfo_isExplicit(v_binderInfo_501_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; lean_object* v___x_506_; uint8_t v___x_507_; 
v___x_505_ = lean_array_get_size(v_backDeps_502_);
v___x_506_ = lean_unsigned_to_nat(0u);
v___x_507_ = lean_nat_dec_eq(v___x_505_, v___x_506_);
if (v___x_507_ == 0)
{
uint8_t v___x_508_; 
v___x_508_ = 1;
return v___x_508_;
}
else
{
return v___x_503_;
}
}
else
{
return v___x_503_;
}
}
else
{
return v___x_503_;
}
}
else
{
return v_isInstance_500_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_couldBeInstanceParam___boxed(lean_object* v_info_509_){
_start:
{
uint8_t v_res_510_; lean_object* v_r_511_; 
v_res_510_ = l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(v_info_509_);
lean_dec_ref(v_info_509_);
v_r_511_ = lean_box(v_res_510_);
return v_r_511_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0_spec__0(lean_object* v_a_512_, lean_object* v_as_513_, size_t v_i_514_, size_t v_stop_515_){
_start:
{
uint8_t v___x_516_; 
v___x_516_ = lean_usize_dec_eq(v_i_514_, v_stop_515_);
if (v___x_516_ == 0)
{
lean_object* v___x_517_; uint8_t v___x_518_; 
v___x_517_ = lean_array_uget_borrowed(v_as_513_, v_i_514_);
v___x_518_ = lean_nat_dec_eq(v_a_512_, v___x_517_);
if (v___x_518_ == 0)
{
size_t v___x_519_; size_t v___x_520_; 
v___x_519_ = ((size_t)1ULL);
v___x_520_ = lean_usize_add(v_i_514_, v___x_519_);
v_i_514_ = v___x_520_;
goto _start;
}
else
{
return v___x_518_;
}
}
else
{
uint8_t v___x_522_; 
v___x_522_ = 0;
return v___x_522_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0_spec__0___boxed(lean_object* v_a_523_, lean_object* v_as_524_, lean_object* v_i_525_, lean_object* v_stop_526_){
_start:
{
size_t v_i_boxed_527_; size_t v_stop_boxed_528_; uint8_t v_res_529_; lean_object* v_r_530_; 
v_i_boxed_527_ = lean_unbox_usize(v_i_525_);
lean_dec(v_i_525_);
v_stop_boxed_528_ = lean_unbox_usize(v_stop_526_);
lean_dec(v_stop_526_);
v_res_529_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0_spec__0(v_a_523_, v_as_524_, v_i_boxed_527_, v_stop_boxed_528_);
lean_dec_ref(v_as_524_);
lean_dec(v_a_523_);
v_r_530_ = lean_box(v_res_529_);
return v_r_530_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0(lean_object* v_as_531_, lean_object* v_a_532_){
_start:
{
lean_object* v___x_533_; lean_object* v___x_534_; uint8_t v___x_535_; 
v___x_533_ = lean_unsigned_to_nat(0u);
v___x_534_ = lean_array_get_size(v_as_531_);
v___x_535_ = lean_nat_dec_lt(v___x_533_, v___x_534_);
if (v___x_535_ == 0)
{
return v___x_535_;
}
else
{
size_t v___x_536_; size_t v___x_537_; uint8_t v___x_538_; 
v___x_536_ = ((size_t)0ULL);
v___x_537_ = lean_usize_of_nat(v___x_534_);
v___x_538_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0_spec__0(v_a_532_, v_as_531_, v___x_536_, v___x_537_);
return v___x_538_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0___boxed(lean_object* v_as_539_, lean_object* v_a_540_){
_start:
{
uint8_t v_res_541_; lean_object* v_r_542_; 
v_res_541_ = l_Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0(v_as_539_, v_a_540_);
lean_dec(v_a_540_);
lean_dec_ref(v_as_539_);
v_r_542_ = lean_box(v_res_541_);
return v_r_542_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__1(lean_object* v_i_543_, lean_object* v_as_544_, size_t v_i_545_, size_t v_stop_546_){
_start:
{
uint8_t v___x_551_; 
v___x_551_ = lean_usize_dec_eq(v_i_545_, v_stop_546_);
if (v___x_551_ == 0)
{
lean_object* v___x_552_; uint8_t v___x_553_; 
v___x_552_ = lean_array_uget_borrowed(v_as_544_, v_i_545_);
v___x_553_ = l_Lean_Meta_Simp_Guarded_couldBeInstanceParam(v___x_552_);
if (v___x_553_ == 0)
{
goto v___jp_547_;
}
else
{
lean_object* v_backDeps_554_; uint8_t v___x_555_; 
v_backDeps_554_ = lean_ctor_get(v___x_552_, 0);
v___x_555_ = l_Array_contains___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__0(v_backDeps_554_, v_i_543_);
if (v___x_555_ == 0)
{
goto v___jp_547_;
}
else
{
return v___x_555_;
}
}
}
else
{
uint8_t v___x_556_; 
v___x_556_ = 0;
return v___x_556_;
}
v___jp_547_:
{
size_t v___x_548_; size_t v___x_549_; 
v___x_548_ = ((size_t)1ULL);
v___x_549_ = lean_usize_add(v_i_545_, v___x_548_);
v_i_545_ = v___x_549_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__1___boxed(lean_object* v_i_557_, lean_object* v_as_558_, lean_object* v_i_559_, lean_object* v_stop_560_){
_start:
{
size_t v_i_boxed_561_; size_t v_stop_boxed_562_; uint8_t v_res_563_; lean_object* v_r_564_; 
v_i_boxed_561_ = lean_unbox_usize(v_i_559_);
lean_dec(v_i_559_);
v_stop_boxed_562_ = lean_unbox_usize(v_stop_560_);
lean_dec(v_stop_560_);
v_res_563_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__1(v_i_557_, v_as_558_, v_i_boxed_561_, v_stop_boxed_562_);
lean_dec_ref(v_as_558_);
lean_dec(v_i_557_);
v_r_564_ = lean_box(v_res_563_);
return v_r_564_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps(lean_object* v_infos_565_, lean_object* v_numArgs_566_, lean_object* v_i_567_){
_start:
{
lean_object* v___x_568_; uint8_t v___x_569_; 
v___x_568_ = lean_array_get_size(v_infos_565_);
v___x_569_ = lean_nat_dec_lt(v___x_568_, v_numArgs_566_);
if (v___x_569_ == 0)
{
lean_object* v___x_570_; lean_object* v___x_571_; uint8_t v___x_572_; 
v___x_570_ = lean_unsigned_to_nat(1u);
v___x_571_ = lean_nat_add(v_i_567_, v___x_570_);
v___x_572_ = lean_nat_dec_lt(v___x_571_, v___x_568_);
if (v___x_572_ == 0)
{
lean_dec(v___x_571_);
return v___x_572_;
}
else
{
if (v___x_572_ == 0)
{
lean_dec(v___x_571_);
return v___x_572_;
}
else
{
size_t v___x_573_; size_t v___x_574_; uint8_t v___x_575_; 
v___x_573_ = lean_usize_of_nat(v___x_571_);
lean_dec(v___x_571_);
v___x_574_ = lean_usize_of_nat(v___x_568_);
v___x_575_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Simp_Guarded_couldHaveInstanceDeps_spec__1(v_i_567_, v_infos_565_, v___x_573_, v___x_574_);
return v___x_575_;
}
}
}
else
{
return v___x_569_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps___boxed(lean_object* v_infos_576_, lean_object* v_numArgs_577_, lean_object* v_i_578_){
_start:
{
uint8_t v_res_579_; lean_object* v_r_580_; 
v_res_579_ = l_Lean_Meta_Simp_Guarded_couldHaveInstanceDeps(v_infos_576_, v_numArgs_577_, v_i_578_);
lean_dec(v_i_578_);
lean_dec(v_numArgs_577_);
lean_dec_ref(v_infos_576_);
v_r_580_ = lean_box(v_res_579_);
return v_r_580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0(lean_object* v_rebuild_581_, lean_object* v_val_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v___x_589_; 
lean_inc(v___y_587_);
lean_inc_ref(v___y_586_);
lean_inc(v___y_585_);
lean_inc_ref(v___y_584_);
v___x_589_ = lean_apply_6(v_rebuild_581_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, lean_box(0));
if (lean_ptr_tag(v___x_589_) == 0)
{
lean_object* v_a_590_; lean_object* v___x_591_; 
v_a_590_ = lean_ctor_get(v___x_589_, 0);
lean_inc(v_a_590_);
lean_dec_ref_known(v___x_589_, 1);
v___x_591_ = lean_apply_6(v_val_582_, v_a_590_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_591_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_591_);
lean_dec_ref(v___x_591_);
return _res;
}
else
{
lean_object* v_a_592_; uint8_t v_tag_593_; 
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec_ref(v_val_582_);
v_a_592_ = lean_ctor_get(v___x_589_, 0);
lean_inc(v_a_592_);
lean_dec_ref_known(v___x_589_, 1);
v_tag_593_ = 1;
struct lean_results_1 _res = {v_a_592_, v_tag_593_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0___boxed(lean_object* v_rebuild_594_, lean_object* v_val_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_){
_start:
{
lean_object* v_res_602_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0(v_rebuild_594_, v_val_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_);
v_res_602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_602_, 0, _res.v0);
}
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_subtermGuard(lean_object* v_outer_x3f_603_, lean_object* v_rebuild_604_){
_start:
{
if (!lean_is_scalar(v_outer_x3f_603_))
{
lean_object* v_val_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_613_; 
v_val_605_ = lean_ctor_get(v_outer_x3f_603_, 0);
v_isSharedCheck_613_ = !lean_is_exclusive(v_outer_x3f_603_);
if (v_isSharedCheck_613_ == 0)
{
v___x_607_ = v_outer_x3f_603_;
v_isShared_608_ = v_isSharedCheck_613_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_val_605_);
lean_dec(v_outer_x3f_603_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_613_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___f_609_; lean_object* v___x_611_; 
v___f_609_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Guarded_subtermGuard___lam__0___boxed), 8, 2);
lean_closure_set(v___f_609_, 0, v_rebuild_604_);
lean_closure_set(v___f_609_, 1, v_val_605_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 0, v___f_609_);
v___x_611_ = v___x_607_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v___f_609_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
}
else
{
lean_dec_ref(v_rebuild_604_);
return v_outer_x3f_603_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg(lean_object* v_lctx_614_, lean_object* v_localInsts_615_, lean_object* v_x_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
lean_object* v___y_622_; uint8_t v___y_623_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_614_, v_localInsts_615_, v_x_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
v___y_622_ = _res.v0;
v___y_623_ = _res.v1;
}
if (v___y_623_ == 0)
{
uint8_t v_tag_624_; 
v_tag_624_ = 0;
struct lean_results_1 _res = {v___y_622_, v_tag_624_};
return _res;
}
else
{
uint8_t v_tag_625_; 
v_tag_625_ = 1;
struct lean_results_1 _res = {v___y_622_, v_tag_625_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg___boxed(lean_object* v_lctx_626_, lean_object* v_localInsts_627_, lean_object* v_x_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_){
_start:
{
lean_object* v_res_634_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg(v_lctx_626_, v_localInsts_627_, v_x_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v_res_634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_634_, 0, _res.v0);
}
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
return v_res_634_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0(lean_object* v_00_u03b1_635_, lean_object* v_lctx_636_, lean_object* v_localInsts_637_, lean_object* v_x_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_){
_start:
{
return l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg(v_lctx_636_, v_localInsts_637_, v_x_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___boxed(lean_object* v_00_u03b1_646_, lean_object* v_lctx_647_, lean_object* v_localInsts_648_, lean_object* v_x_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
lean_object* v_res_655_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0(v_00_u03b1_646_, v_lctx_647_, v_localInsts_648_, v_x_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_);
v_res_655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_655_, 0, _res.v0);
}
lean_dec(v___y_653_);
lean_dec_ref(v___y_652_);
lean_dec(v___y_651_);
lean_dec_ref(v___y_650_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0(lean_object* v_i_x3f_656_, lean_object* v_args_657_, lean_object* v_f_658_, lean_object* v_x_659_){
_start:
{
if (!lean_is_scalar(v_i_x3f_656_))
{
lean_object* v_val_661_; lean_object* v___x_662_; lean_object* v___x_663_; 
v_val_661_ = lean_ctor_get(v_i_x3f_656_, 0);
v___x_662_ = lean_array_set(v_args_657_, v_val_661_, v_x_659_);
v___x_663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_663_, 0, v_f_658_);
lean_ctor_set(v___x_663_, 1, v___x_662_);
return v___x_663_;
}
else
{
lean_object* v___x_660_; 
lean_dec_ref(v_f_658_);
v___x_660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_660_, 0, v_x_659_);
lean_ctor_set(v___x_660_, 1, v_args_657_);
return v___x_660_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0___boxed(lean_object* v_i_x3f_664_, lean_object* v_args_665_, lean_object* v_f_666_, lean_object* v_x_667_){
_start:
{
lean_object* v_res_668_; 
v_res_668_ = l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0(v_i_x3f_664_, v_args_665_, v_f_666_, v_x_667_);
lean_dec(v_i_x3f_664_);
return v_res_668_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1(lean_object* v_plug_669_, lean_object* v_x_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_){
_start:
{
lean_object* v___x_676_; lean_object* v_fst_677_; lean_object* v_snd_678_; lean_object* v___x_679_; uint8_t v_tag_680_; 
v___x_676_ = lean_apply_1(v_plug_669_, v_x_670_);
v_fst_677_ = lean_ctor_get(v___x_676_, 0);
lean_inc(v_fst_677_);
v_snd_678_ = lean_ctor_get(v___x_676_, 1);
lean_inc(v_snd_678_);
lean_dec_ref(v___x_676_);
v___x_679_ = l_Lean_mkAppN(v_fst_677_, v_snd_678_);
lean_dec(v_snd_678_);
v_tag_680_ = 0;
struct lean_results_1 _res = {v___x_679_, v_tag_680_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1___boxed(lean_object* v_plug_681_, lean_object* v_x_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_){
_start:
{
lean_object* v_res_688_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1(v_plug_681_, v_x_682_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
v_res_688_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_688_, 0, _res.v0);
}
lean_dec(v___y_686_);
lean_dec_ref(v___y_685_);
lean_dec(v___y_684_);
lean_dec_ref(v___y_683_);
return v_res_688_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2(lean_object* v_plug_689_, lean_object* v_f_690_, lean_object* v_args_691_, lean_object* v_lctx_692_, lean_object* v_localInstances_693_, lean_object* v_outer_x3f_694_, lean_object* v_x_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_){
_start:
{
lean_object* v___x_701_; lean_object* v_fst_702_; lean_object* v_snd_703_; lean_object* v___x_704_; lean_object* v___y_705_; uint8_t v___y_706_; 
v___x_701_ = lean_apply_1(v_plug_689_, v_x_695_);
v_fst_702_ = lean_ctor_get(v___x_701_, 0);
lean_inc_n(v_fst_702_, 2);
v_snd_703_ = lean_ctor_get(v___x_701_, 1);
lean_inc_n(v_snd_703_, 2);
lean_dec_ref(v___x_701_);
v___x_704_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Guarded_checkInstanceArgs___boxed), 9, 4);
lean_closure_set(v___x_704_, 0, v_f_690_);
lean_closure_set(v___x_704_, 1, v_args_691_);
lean_closure_set(v___x_704_, 2, v_fst_702_);
lean_closure_set(v___x_704_, 3, v_snd_703_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_Simp_Guarded_appGuard_spec__0___redArg(v_lctx_692_, v_localInstances_693_, v___x_704_, v___y_696_, v___y_697_, v___y_698_, v___y_699_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
if (lean_obj_tag(v___y_705_) == 1)
{
lean_dec(v_snd_703_);
lean_dec(v_fst_702_);
lean_dec(v_outer_x3f_694_);
struct lean_results_1 _res = {v___y_705_, v___y_706_};
return _res;
}
else
{
lean_dec(v___y_705_);
if (!lean_is_scalar(v_outer_x3f_694_))
{
lean_object* v_val_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v_val_709_ = lean_ctor_get(v_outer_x3f_694_, 0);
lean_inc(v_val_709_);
lean_dec_ref_known(v_outer_x3f_694_, 1);
v___x_710_ = l_Lean_mkAppN(v_fst_702_, v_snd_703_);
lean_dec(v_snd_703_);
lean_inc(v___y_699_);
lean_inc_ref(v___y_698_);
lean_inc(v___y_697_);
lean_inc_ref(v___y_696_);
v___x_711_ = lean_apply_6(v_val_709_, v___x_710_, v___y_696_, v___y_697_, v___y_698_, v___y_699_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_711_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_711_);
lean_dec_ref(v___x_711_);
return _res;
}
else
{
lean_object* v___x_707_; uint8_t v_tag_708_; 
lean_dec(v_snd_703_);
lean_dec(v_fst_702_);
v___x_707_ = lean_box(0);
v_tag_708_ = 0;
struct lean_results_1 _res = {v___x_707_, v_tag_708_};
return _res;
}
}
}
else
{
lean_dec(v_snd_703_);
lean_dec(v_fst_702_);
lean_dec(v_outer_x3f_694_);
struct lean_results_1 _res = {v___y_705_, v___y_706_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2___boxed(lean_object* v_plug_712_, lean_object* v_f_713_, lean_object* v_args_714_, lean_object* v_lctx_715_, lean_object* v_localInstances_716_, lean_object* v_outer_x3f_717_, lean_object* v_x_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
lean_object* v_res_724_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2(v_plug_712_, v_f_713_, v_args_714_, v_lctx_715_, v_localInstances_716_, v_outer_x3f_717_, v_x_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_);
v_res_724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_724_, 0, _res.v0);
}
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
lean_dec(v___y_720_);
lean_dec_ref(v___y_719_);
return v_res_724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_appGuard___redArg(lean_object* v_outer_x3f_725_, lean_object* v_f_726_, lean_object* v_args_727_, lean_object* v_i_x3f_728_, uint8_t v_check_729_, lean_object* v_a_730_){
_start:
{
lean_object* v_plug_732_; 
lean_inc_ref(v_f_726_);
lean_inc_ref(v_args_727_);
v_plug_732_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v_plug_732_, 0, v_i_x3f_728_);
lean_closure_set(v_plug_732_, 1, v_args_727_);
lean_closure_set(v_plug_732_, 2, v_f_726_);
if (v_check_729_ == 0)
{
lean_object* v___f_733_; lean_object* v___x_734_; uint8_t v_tag_735_; 
lean_dec_ref(v_args_727_);
lean_dec_ref(v_f_726_);
v___f_733_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__1___boxed), 7, 1);
lean_closure_set(v___f_733_, 0, v_plug_732_);
v___x_734_ = l_Lean_Meta_Simp_Guarded_subtermGuard(v_outer_x3f_725_, v___f_733_);
v_tag_735_ = 0;
struct lean_results_1 _res = {v___x_734_, v_tag_735_};
return _res;
}
else
{
lean_object* v_lctx_736_; lean_object* v_localInstances_737_; lean_object* v___f_738_; lean_object* v___x_739_; uint8_t v_tag_740_; 
v_lctx_736_ = lean_ctor_get(v_a_730_, 2);
v_localInstances_737_ = lean_ctor_get(v_a_730_, 3);
lean_inc_ref(v_localInstances_737_);
lean_inc_ref(v_lctx_736_);
v___f_738_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_Guarded_appGuard___redArg___lam__2___boxed), 12, 6);
lean_closure_set(v___f_738_, 0, v_plug_732_);
lean_closure_set(v___f_738_, 1, v_f_726_);
lean_closure_set(v___f_738_, 2, v_args_727_);
lean_closure_set(v___f_738_, 3, v_lctx_736_);
lean_closure_set(v___f_738_, 4, v_localInstances_737_);
lean_closure_set(v___f_738_, 5, v_outer_x3f_725_);
v___x_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_739_, 0, v___f_738_);
v_tag_740_ = 0;
struct lean_results_1 _res = {v___x_739_, v_tag_740_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___redArg___boxed(lean_object* v_outer_x3f_741_, lean_object* v_f_742_, lean_object* v_args_743_, lean_object* v_i_x3f_744_, lean_object* v_check_745_, lean_object* v_a_746_, lean_object* v_a_747_){
_start:
{
uint8_t v_check_boxed_748_; lean_object* v_res_749_; 
v_check_boxed_748_ = lean_unbox(v_check_745_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_outer_x3f_741_, v_f_742_, v_args_743_, v_i_x3f_744_, v_check_boxed_748_, v_a_746_);
v_res_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_749_, 0, _res.v0);
}
lean_dec_ref(v_a_746_);
return v_res_749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Guarded_appGuard(lean_object* v_outer_x3f_750_, lean_object* v_f_751_, lean_object* v_args_752_, lean_object* v_i_x3f_753_, uint8_t v_check_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_){
_start:
{
return l_Lean_Meta_Simp_Guarded_appGuard___redArg(v_outer_x3f_750_, v_f_751_, v_args_752_, v_i_x3f_753_, v_check_754_, v_a_755_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Guarded_appGuard___boxed(lean_object* v_outer_x3f_762_, lean_object* v_f_763_, lean_object* v_args_764_, lean_object* v_i_x3f_765_, lean_object* v_check_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_){
_start:
{
uint8_t v_check_boxed_772_; lean_object* v_res_773_; 
v_check_boxed_772_ = lean_unbox(v_check_766_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Guarded_appGuard(v_outer_x3f_762_, v_f_763_, v_args_764_, v_i_x3f_765_, v_check_boxed_772_, v_a_767_, v_a_768_, v_a_769_, v_a_770_);
v_res_773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_773_, 0, _res.v0);
}
lean_dec(v_a_770_);
lean_dec_ref(v_a_769_);
lean_dec(v_a_768_);
lean_dec_ref(v_a_767_);
return v_res_773_;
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
