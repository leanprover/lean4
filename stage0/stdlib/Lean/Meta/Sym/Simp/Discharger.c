// Lean compiler output
// Module: Lean.Meta.Sym.Simp.Discharger
// Imports: public import Lean.Meta.Sym.Simp.SimpM import Lean.Meta.AppBuilder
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
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
uint8_t l_Lean_Expr_isTrue(lean_object*);
lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_getConfig___redArg(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_sym_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_failed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_failed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_solved_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_solved_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Discharger_0__Lean_Meta_Sym_Simp_resultToDischargeResult(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_dischargeSimpSelf___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_dischargeSimpSelf___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Simp_dischargeSimpSelf___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Sym_Simp_dischargeSimpSelf___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_dischargeSimpSelf___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_dischargeSimpSelf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_dischargeSimpSelf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_dischargeNone___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_dischargeNone___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_dischargeNone(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_dischargeNone___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Simp_dischargeAssumption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Sym_Simp_dischargeAssumption___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_dischargeAssumption___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Simp_dischargeAssumption___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Sym_Simp_dischargeAssumption___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Simp_dischargeAssumption___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_dischargeAssumption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_dischargeAssumption___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Meta_Sym_Simp_DischargeResult_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_ptr_tag(v_t_5_) == 0)
{
uint8_t v_contextDependent_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v_contextDependent_7_ = lean_ctor_get_uint8(v_t_5_, 0);
lean_dec_ref_known(v_t_5_, 0);
v___x_8_ = lean_box(v_contextDependent_7_);
v___x_9_ = lean_apply_1(v_k_6_, v___x_8_);
return v___x_9_;
}
else
{
lean_object* v_proof_10_; uint8_t v_contextDependent_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v_proof_10_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_proof_10_);
v_contextDependent_11_ = lean_ctor_get_uint8(v_t_5_, sizeof(void*)*1);
lean_dec_ref_known(v_t_5_, 1);
v___x_12_ = lean_box(v_contextDependent_11_);
v___x_13_ = lean_apply_2(v_k_6_, v_proof_10_, v___x_12_);
return v___x_13_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim(lean_object* v_motive_14_, lean_object* v_ctorIdx_15_, lean_object* v_t_16_, lean_object* v_h_17_, lean_object* v_k_18_){
_start:
{
lean_object* v___x_19_; 
v___x_19_ = l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim___redArg(v_t_16_, v_k_18_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim___boxed(lean_object* v_motive_20_, lean_object* v_ctorIdx_21_, lean_object* v_t_22_, lean_object* v_h_23_, lean_object* v_k_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim(v_motive_20_, v_ctorIdx_21_, v_t_22_, v_h_23_, v_k_24_);
lean_dec(v_ctorIdx_21_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_failed_elim___redArg(lean_object* v_t_26_, lean_object* v_failed_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim___redArg(v_t_26_, v_failed_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_failed_elim(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_failed_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim___redArg(v_t_30_, v_failed_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_solved_elim___redArg(lean_object* v_t_34_, lean_object* v_solved_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim___redArg(v_t_34_, v_solved_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_DischargeResult_solved_elim(lean_object* v_motive_37_, lean_object* v_t_38_, lean_object* v_h_39_, lean_object* v_solved_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_Meta_Sym_Simp_DischargeResult_ctorElim___redArg(v_t_38_, v_solved_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Discharger_0__Lean_Meta_Sym_Simp_resultToDischargeResult(lean_object* v_e_42_, lean_object* v_result_43_){
_start:
{
if (lean_ptr_tag(v_result_43_) == 0)
{
uint8_t v_contextDependent_44_; lean_object* v___x_45_; 
lean_dec_ref(v_e_42_);
v_contextDependent_44_ = lean_ctor_get_uint8(v_result_43_, 1);
lean_dec_ref_known(v_result_43_, 0);
v___x_45_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_45_, 0, v_contextDependent_44_);
return v___x_45_;
}
else
{
lean_object* v_e_x27_46_; lean_object* v_proof_47_; uint8_t v_contextDependent_48_; uint8_t v___x_49_; 
v_e_x27_46_ = lean_ctor_get(v_result_43_, 0);
lean_inc_ref(v_e_x27_46_);
v_proof_47_ = lean_ctor_get(v_result_43_, 1);
lean_inc_ref(v_proof_47_);
v_contextDependent_48_ = lean_ctor_get_uint8(v_result_43_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_result_43_, 2);
v___x_49_ = l_Lean_Expr_isTrue(v_e_x27_46_);
lean_dec_ref(v_e_x27_46_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; 
lean_dec_ref(v_proof_47_);
lean_dec_ref(v_e_42_);
v___x_50_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_50_, 0, v_contextDependent_48_);
return v___x_50_;
}
else
{
lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_51_ = l_Lean_Meta_mkOfEqTrueCore(v_e_42_, v_proof_47_);
v___x_52_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_52_, 0, v___x_51_);
lean_ctor_set_uint8(v___x_52_, sizeof(void*)*1, v_contextDependent_48_);
return v___x_52_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc(lean_object* v_p_53_, lean_object* v_e_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v___x_65_; 
lean_inc(v_a_63_);
lean_inc_ref(v_a_62_);
lean_inc(v_a_61_);
lean_inc_ref(v_a_60_);
lean_inc(v_a_59_);
lean_inc_ref(v_a_58_);
lean_inc(v_a_57_);
lean_inc_ref(v_a_56_);
lean_inc(v_a_55_);
lean_inc_ref(v_e_54_);
v___x_65_ = lean_apply_11(v_p_53_, v_e_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, lean_box(0));
if (lean_ptr_tag(v___x_65_) == 0)
{
lean_object* v_a_66_; lean_object* v___x_67_; uint8_t v_tag_68_; 
v_a_66_ = lean_ctor_get(v___x_65_, 0);
lean_inc(v_a_66_);
lean_dec_ref_known(v___x_65_, 1);
v___x_67_ = l___private_Lean_Meta_Sym_Simp_Discharger_0__Lean_Meta_Sym_Simp_resultToDischargeResult(v_e_54_, v_a_66_);
v_tag_68_ = 0;
struct lean_results_1 _res = {v___x_67_, v_tag_68_};
return _res;
}
else
{
lean_object* v_a_69_; uint8_t v_tag_70_; 
lean_dec_ref(v_e_54_);
v_a_69_ = lean_ctor_get(v___x_65_, 0);
lean_inc(v_a_69_);
lean_dec_ref_known(v___x_65_, 1);
v_tag_70_ = 1;
struct lean_results_1 _res = {v_a_69_, v_tag_70_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc___boxed(lean_object* v_p_71_, lean_object* v_e_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_){
_start:
{
lean_object* v_res_83_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc(v_p_71_, v_e_72_, v_a_73_, v_a_74_, v_a_75_, v_a_76_, v_a_77_, v_a_78_, v_a_79_, v_a_80_, v_a_81_);
v_res_83_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_83_, 0, _res.v0);
}
lean_dec(v_a_81_);
lean_dec_ref(v_a_80_);
lean_dec(v_a_79_);
lean_dec_ref(v_a_78_);
lean_dec(v_a_77_);
lean_dec_ref(v_a_76_);
lean_dec(v_a_75_);
lean_dec_ref(v_a_74_);
lean_dec(v_a_73_);
return v_res_83_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_dischargeSimpSelf___lam__0(lean_object* v_a_84_, lean_object* v_persistentCache_85_, lean_object* v_transientCache_86_, lean_object* v_funext_87_, lean_object* v_a_x3f_88_){
_start:
{
lean_object* v___x_90_; lean_object* v_numSteps_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_101_; 
v___x_90_ = lean_st_ref_take(v_a_84_);
v_numSteps_91_ = lean_ctor_get(v___x_90_, 0);
v_isSharedCheck_101_ = !lean_is_exclusive(v___x_90_);
if (v_isSharedCheck_101_ == 0)
{
lean_object* v_unused_102_; lean_object* v_unused_103_; lean_object* v_unused_104_; 
v_unused_102_ = lean_ctor_get(v___x_90_, 3);
lean_dec(v_unused_102_);
v_unused_103_ = lean_ctor_get(v___x_90_, 2);
lean_dec(v_unused_103_);
v_unused_104_ = lean_ctor_get(v___x_90_, 1);
lean_dec(v_unused_104_);
v___x_93_ = v___x_90_;
v_isShared_94_ = v_isSharedCheck_101_;
goto v_resetjp_92_;
}
else
{
lean_inc(v_numSteps_91_);
lean_dec(v___x_90_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_101_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
lean_object* v___x_95_; lean_object* v___x_97_; 
v___x_95_ = lean_box(0);
if (v_isShared_94_ == 0)
{
lean_ctor_set(v___x_93_, 3, v_funext_87_);
lean_ctor_set(v___x_93_, 2, v_transientCache_86_);
lean_ctor_set(v___x_93_, 1, v_persistentCache_85_);
v___x_97_ = v___x_93_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v_numSteps_91_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v_persistentCache_85_);
lean_ctor_set(v_reuseFailAlloc_100_, 2, v_transientCache_86_);
lean_ctor_set(v_reuseFailAlloc_100_, 3, v_funext_87_);
v___x_97_ = v_reuseFailAlloc_100_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
lean_object* v___x_98_; uint8_t v_tag_99_; 
v___x_98_ = lean_st_ref_put(v_a_84_, v___x_97_);
v_tag_99_ = 0;
struct lean_results_1 _res = {v___x_95_, v_tag_99_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_dischargeSimpSelf___lam__0___boxed(lean_object* v_a_105_, lean_object* v_persistentCache_106_, lean_object* v_transientCache_107_, lean_object* v_funext_108_, lean_object* v_a_x3f_109_, lean_object* v___y_110_){
_start:
{
lean_object* v_res_111_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_dischargeSimpSelf___lam__0(v_a_105_, v_persistentCache_106_, v_transientCache_107_, v_funext_108_, v_a_x3f_109_);
v_res_111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_111_, 0, _res.v0);
}
lean_dec(v_a_x3f_109_);
lean_dec(v_a_105_);
return v_res_111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_dischargeSimpSelf(lean_object* v_e_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
lean_object* v___y_125_; uint8_t v___y_126_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_getConfig___redArg(v_a_116_);
v___y_125_ = _res.v0;
v___y_126_ = _res.v1;
}
if (v___y_126_ == 0)
{
lean_object* v_maxDischargeDepth_127_; lean_object* v_config_128_; lean_object* v_initialLCtxSize_129_; lean_object* v_dischargeDepth_130_; uint8_t v___x_131_; 
v_maxDischargeDepth_127_ = lean_ctor_get(v___y_125_, 1);
lean_inc(v_maxDischargeDepth_127_);
lean_dec(v___y_125_);
v_config_128_ = lean_ctor_get(v_a_116_, 0);
v_initialLCtxSize_129_ = lean_ctor_get(v_a_116_, 1);
v_dischargeDepth_130_ = lean_ctor_get(v_a_116_, 2);
v___x_131_ = lean_nat_dec_lt(v_maxDischargeDepth_127_, v_dischargeDepth_130_);
lean_dec(v_maxDischargeDepth_127_);
if (v___x_131_ == 0)
{
lean_object* v___x_132_; lean_object* v_persistentCache_133_; lean_object* v___x_134_; lean_object* v_transientCache_135_; lean_object* v___x_136_; lean_object* v_funext_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_132_ = lean_st_ref_get(v_a_117_);
v_persistentCache_133_ = lean_ctor_get(v___x_132_, 1);
lean_inc_ref(v_persistentCache_133_);
lean_dec(v___x_132_);
v___x_134_ = lean_st_ref_get(v_a_117_);
v_transientCache_135_ = lean_ctor_get(v___x_134_, 2);
lean_inc_ref(v_transientCache_135_);
lean_dec(v___x_134_);
v___x_136_ = lean_st_ref_get(v_a_117_);
v_funext_137_ = lean_ctor_get(v___x_136_, 3);
lean_inc_ref(v_funext_137_);
lean_dec(v___x_136_);
v___x_138_ = lean_unsigned_to_nat(1u);
v___x_139_ = lean_nat_add(v_dischargeDepth_130_, v___x_138_);
lean_inc(v_initialLCtxSize_129_);
lean_inc_ref(v_config_128_);
v___x_140_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_140_, 0, v_config_128_);
lean_ctor_set(v___x_140_, 1, v_initialLCtxSize_129_);
lean_ctor_set(v___x_140_, 2, v___x_139_);
lean_inc_ref(v_e_114_);
v___x_141_ = lean_sym_simp(v_e_114_, v_a_115_, v___x_140_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_);
lean_dec_ref_known(v___x_140_, 3);
if (lean_ptr_tag(v___x_141_) == 0)
{
lean_object* v_a_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_153_; 
v_a_142_ = lean_ctor_get(v___x_141_, 0);
v_isSharedCheck_153_ = !lean_is_exclusive(v___x_141_);
if (v_isSharedCheck_153_ == 0)
{
v___x_144_ = v___x_141_;
v_isShared_145_ = v_isSharedCheck_153_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_a_142_);
lean_dec(v___x_141_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_153_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v___x_146_; lean_object* v___x_148_; 
v___x_146_ = l___private_Lean_Meta_Sym_Simp_Discharger_0__Lean_Meta_Sym_Simp_resultToDischargeResult(v_e_114_, v_a_142_);
lean_inc_ref(v___x_146_);
if (v_isShared_145_ == 0)
{
lean_ctor_set_tag(v___x_144_, 1);
lean_ctor_set(v___x_144_, 0, v___x_146_);
v___x_148_ = v___x_144_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v___x_146_);
v___x_148_ = v_reuseFailAlloc_152_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
lean_object* v___y_149_; uint8_t v___y_150_; uint8_t v_tag_151_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_dischargeSimpSelf___lam__0(v_a_117_, v_persistentCache_133_, v_transientCache_135_, v_funext_137_, v___x_148_);
v___y_149_ = _res.v0;
v___y_150_ = _res.v1;
}
lean_dec_ref(v___x_148_);
lean_dec(v___y_149_);
v_tag_151_ = 0;
struct lean_results_1 _res = {v___x_146_, v_tag_151_};
return _res;
}
}
}
else
{
lean_object* v_a_154_; lean_object* v___x_155_; lean_object* v___y_156_; uint8_t v___y_157_; uint8_t v_tag_158_; 
lean_dec_ref(v_e_114_);
v_a_154_ = lean_ctor_get(v___x_141_, 0);
lean_inc(v_a_154_);
lean_dec_ref_known(v___x_141_, 1);
v___x_155_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_dischargeSimpSelf___lam__0(v_a_117_, v_persistentCache_133_, v_transientCache_135_, v_funext_137_, v___x_155_);
v___y_156_ = _res.v0;
v___y_157_ = _res.v1;
}
lean_dec(v___y_156_);
v_tag_158_ = 1;
struct lean_results_1 _res = {v_a_154_, v_tag_158_};
return _res;
}
}
else
{
lean_object* v___x_159_; uint8_t v_tag_160_; 
lean_dec_ref(v_e_114_);
v___x_159_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_dischargeSimpSelf___closed__0));
v_tag_160_ = 0;
struct lean_results_1 _res = {v___x_159_, v_tag_160_};
return _res;
}
}
else
{
uint8_t v_tag_161_; 
lean_dec_ref(v_e_114_);
v_tag_161_ = 1;
struct lean_results_1 _res = {v___y_125_, v_tag_161_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_dischargeSimpSelf___boxed(lean_object* v_e_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
lean_object* v_res_173_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_dischargeSimpSelf(v_e_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_);
v_res_173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_173_, 0, _res.v0);
}
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
lean_dec(v_a_169_);
lean_dec_ref(v_a_168_);
lean_dec(v_a_167_);
lean_dec_ref(v_a_166_);
lean_dec(v_a_165_);
lean_dec_ref(v_a_164_);
lean_dec(v_a_163_);
return v_res_173_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_dischargeNone___redArg(){
_start:
{
lean_object* v___x_175_; uint8_t v_tag_176_; 
v___x_175_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_dischargeSimpSelf___closed__0));
v_tag_176_ = 0;
struct lean_results_1 _res = {v___x_175_, v_tag_176_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_dischargeNone___redArg___boxed(lean_object* v_a_177_){
_start:
{
lean_object* v_res_178_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_dischargeNone___redArg();
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
return v_res_178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_dischargeNone(lean_object* v_x_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_){
_start:
{
return l_Lean_Meta_Sym_Simp_dischargeNone___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_dischargeNone___boxed(lean_object* v_x_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_){
_start:
{
lean_object* v_res_203_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_dischargeNone(v_x_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v_res_203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_203_, 0, _res.v0);
}
lean_dec(v_a_201_);
lean_dec_ref(v_a_200_);
lean_dec(v_a_199_);
lean_dec_ref(v_a_198_);
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
lean_dec(v_a_193_);
lean_dec_ref(v_x_192_);
return v_res_203_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg(lean_object* v_e_207_, lean_object* v_as_208_, size_t v_sz_209_, size_t v_i_210_, lean_object* v_b_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_){
_start:
{
uint8_t v___x_217_; 
v___x_217_ = lean_usize_dec_lt(v_i_210_, v_sz_209_);
if (v___x_217_ == 0)
{
uint8_t v_tag_218_; 
lean_dec_ref(v_e_207_);
v_tag_218_ = 0;
struct lean_results_1 _res = {v_b_211_, v_tag_218_};
return _res;
}
else
{
lean_object* v_snd_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_256_; 
v_snd_219_ = lean_ctor_get(v_b_211_, 1);
v_isSharedCheck_256_ = !lean_is_exclusive(v_b_211_);
if (v_isSharedCheck_256_ == 0)
{
lean_object* v_unused_257_; 
v_unused_257_ = lean_ctor_get(v_b_211_, 0);
lean_dec(v_unused_257_);
v___x_221_ = v_b_211_;
v_isShared_222_ = v_isSharedCheck_256_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_snd_219_);
lean_dec(v_b_211_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_256_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_223_; lean_object* v_a_225_; lean_object* v_a_233_; 
v___x_223_ = lean_box(0);
v_a_233_ = lean_array_uget(v_as_208_, v_i_210_);
if (!lean_is_scalar(v_a_233_))
{
lean_object* v_val_234_; lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_255_; 
v_val_234_ = lean_ctor_get(v_a_233_, 0);
v_isSharedCheck_255_ = !lean_is_exclusive(v_a_233_);
if (v_isSharedCheck_255_ == 0)
{
v___x_236_ = v_a_233_;
v_isShared_237_ = v_isSharedCheck_255_;
goto v_resetjp_235_;
}
else
{
lean_inc(v_val_234_);
lean_dec(v_a_233_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_255_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v___x_238_; lean_object* v___x_239_; uint8_t v___x_240_; 
v___x_238_ = lean_box(0);
v___x_239_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg___closed__0));
v___x_240_ = l_Lean_LocalDecl_isAuxDecl(v_val_234_);
if (v___x_240_ == 0)
{
lean_object* v___x_241_; lean_object* v___y_242_; uint8_t v___y_243_; 
v___x_241_ = l_Lean_LocalDecl_type(v_val_234_);
lean_inc_ref(v_e_207_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_241_, v_e_207_, v___y_212_, v___y_213_, v___y_214_, v___y_215_);
v___y_242_ = _res.v0;
v___y_243_ = _res.v1;
}
if (v___y_243_ == 0)
{
uint8_t v___x_244_; 
v___x_244_ = lean_unbox(v___y_242_);
lean_dec(v___y_242_);
if (v___x_244_ == 0)
{
lean_del_object(v___x_236_);
lean_dec(v_val_234_);
lean_dec(v_snd_219_);
v_a_225_ = v___x_239_;
goto v___jp_224_;
}
else
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_248_; 
lean_del_object(v___x_221_);
lean_dec_ref(v_e_207_);
v___x_245_ = l_Lean_LocalDecl_toExpr(v_val_234_);
v___x_246_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_246_, 0, v___x_245_);
lean_ctor_set_uint8(v___x_246_, sizeof(void*)*1, v___x_217_);
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 0, v___x_246_);
v___x_248_ = v___x_236_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v___x_246_);
v___x_248_ = v_reuseFailAlloc_253_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v_tag_252_; 
v___x_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_249_, 0, v___x_248_);
lean_ctor_set(v___x_249_, 1, v___x_238_);
v___x_250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_250_, 0, v___x_249_);
v___x_251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_251_, 0, v___x_250_);
lean_ctor_set(v___x_251_, 1, v_snd_219_);
v_tag_252_ = 0;
struct lean_results_1 _res = {v___x_251_, v_tag_252_};
return _res;
}
}
}
else
{
uint8_t v_tag_254_; 
lean_del_object(v___x_236_);
lean_dec(v_val_234_);
lean_del_object(v___x_221_);
lean_dec(v_snd_219_);
lean_dec_ref(v_e_207_);
v_tag_254_ = 1;
struct lean_results_1 _res = {v___y_242_, v_tag_254_};
return _res;
}
}
else
{
lean_del_object(v___x_236_);
lean_dec(v_val_234_);
lean_dec(v_snd_219_);
v_a_225_ = v___x_239_;
goto v___jp_224_;
}
}
}
else
{
v_a_225_ = v_snd_219_;
goto v___jp_224_;
}
v___jp_224_:
{
lean_object* v___x_227_; 
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 1, v_a_225_);
lean_ctor_set(v___x_221_, 0, v___x_223_);
v___x_227_ = v___x_221_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_223_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_a_225_);
v___x_227_ = v_reuseFailAlloc_232_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
size_t v___x_228_; size_t v___x_229_; 
v___x_228_ = ((size_t)1ULL);
v___x_229_ = lean_usize_add(v_i_210_, v___x_228_);
v_i_210_ = v___x_229_;
v_b_211_ = v___x_227_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_e_258_, lean_object* v_as_259_, lean_object* v_sz_260_, lean_object* v_i_261_, lean_object* v_b_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_){
_start:
{
size_t v_sz_boxed_268_; size_t v_i_boxed_269_; lean_object* v_res_270_; 
v_sz_boxed_268_ = lean_unbox_usize(v_sz_260_);
lean_dec(v_sz_260_);
v_i_boxed_269_ = lean_unbox_usize(v_i_261_);
lean_dec(v_i_261_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg(v_e_258_, v_as_259_, v_sz_boxed_268_, v_i_boxed_269_, v_b_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v_res_270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_270_, 0, _res.v0);
}
lean_dec(v___y_266_);
lean_dec_ref(v___y_265_);
lean_dec(v___y_264_);
lean_dec_ref(v___y_263_);
lean_dec_ref(v_as_259_);
return v_res_270_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1(lean_object* v_e_271_, lean_object* v_as_272_, size_t v_sz_273_, size_t v_i_274_, lean_object* v_b_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
uint8_t v___x_286_; 
v___x_286_ = lean_usize_dec_lt(v_i_274_, v_sz_273_);
if (v___x_286_ == 0)
{
uint8_t v_tag_287_; 
lean_dec_ref(v_e_271_);
v_tag_287_ = 0;
struct lean_results_1 _res = {v_b_275_, v_tag_287_};
return _res;
}
else
{
lean_object* v_snd_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_325_; 
v_snd_288_ = lean_ctor_get(v_b_275_, 1);
v_isSharedCheck_325_ = !lean_is_exclusive(v_b_275_);
if (v_isSharedCheck_325_ == 0)
{
lean_object* v_unused_326_; 
v_unused_326_ = lean_ctor_get(v_b_275_, 0);
lean_dec(v_unused_326_);
v___x_290_ = v_b_275_;
v_isShared_291_ = v_isSharedCheck_325_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_snd_288_);
lean_dec(v_b_275_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_325_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
lean_object* v___x_292_; lean_object* v_a_294_; lean_object* v_a_302_; 
v___x_292_ = lean_box(0);
v_a_302_ = lean_array_uget(v_as_272_, v_i_274_);
if (!lean_is_scalar(v_a_302_))
{
lean_object* v_val_303_; lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_324_; 
v_val_303_ = lean_ctor_get(v_a_302_, 0);
v_isSharedCheck_324_ = !lean_is_exclusive(v_a_302_);
if (v_isSharedCheck_324_ == 0)
{
v___x_305_ = v_a_302_;
v_isShared_306_ = v_isSharedCheck_324_;
goto v_resetjp_304_;
}
else
{
lean_inc(v_val_303_);
lean_dec(v_a_302_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_324_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
lean_object* v___x_307_; lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_307_ = lean_box(0);
v___x_308_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg___closed__0));
v___x_309_ = l_Lean_LocalDecl_isAuxDecl(v_val_303_);
if (v___x_309_ == 0)
{
lean_object* v___x_310_; lean_object* v___y_311_; uint8_t v___y_312_; 
v___x_310_ = l_Lean_LocalDecl_type(v_val_303_);
lean_inc_ref(v_e_271_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_310_, v_e_271_, v___y_281_, v___y_282_, v___y_283_, v___y_284_);
v___y_311_ = _res.v0;
v___y_312_ = _res.v1;
}
if (v___y_312_ == 0)
{
uint8_t v___x_313_; 
v___x_313_ = lean_unbox(v___y_311_);
lean_dec(v___y_311_);
if (v___x_313_ == 0)
{
lean_del_object(v___x_305_);
lean_dec(v_val_303_);
lean_dec(v_snd_288_);
v_a_294_ = v___x_308_;
goto v___jp_293_;
}
else
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_317_; 
lean_del_object(v___x_290_);
lean_dec_ref(v_e_271_);
v___x_314_ = l_Lean_LocalDecl_toExpr(v_val_303_);
v___x_315_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_315_, 0, v___x_314_);
lean_ctor_set_uint8(v___x_315_, sizeof(void*)*1, v___x_286_);
if (v_isShared_306_ == 0)
{
lean_ctor_set(v___x_305_, 0, v___x_315_);
v___x_317_ = v___x_305_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_315_);
v___x_317_ = v_reuseFailAlloc_322_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; uint8_t v_tag_321_; 
v___x_318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
lean_ctor_set(v___x_318_, 1, v___x_307_);
v___x_319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_319_, 0, v___x_318_);
v___x_320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
lean_ctor_set(v___x_320_, 1, v_snd_288_);
v_tag_321_ = 0;
struct lean_results_1 _res = {v___x_320_, v_tag_321_};
return _res;
}
}
}
else
{
uint8_t v_tag_323_; 
lean_del_object(v___x_305_);
lean_dec(v_val_303_);
lean_del_object(v___x_290_);
lean_dec(v_snd_288_);
lean_dec_ref(v_e_271_);
v_tag_323_ = 1;
struct lean_results_1 _res = {v___y_311_, v_tag_323_};
return _res;
}
}
else
{
lean_del_object(v___x_305_);
lean_dec(v_val_303_);
lean_dec(v_snd_288_);
v_a_294_ = v___x_308_;
goto v___jp_293_;
}
}
}
else
{
v_a_294_ = v_snd_288_;
goto v___jp_293_;
}
v___jp_293_:
{
lean_object* v___x_296_; 
if (v_isShared_291_ == 0)
{
lean_ctor_set(v___x_290_, 1, v_a_294_);
lean_ctor_set(v___x_290_, 0, v___x_292_);
v___x_296_ = v___x_290_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___x_292_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_a_294_);
v___x_296_ = v_reuseFailAlloc_301_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
size_t v___x_297_; size_t v___x_298_; 
v___x_297_ = ((size_t)1ULL);
v___x_298_ = lean_usize_add(v_i_274_, v___x_297_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg(v_e_271_, v_as_272_, v_sz_273_, v___x_298_, v___x_296_, v___y_281_, v___y_282_, v___y_283_, v___y_284_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1___boxed(lean_object* v_e_327_, lean_object* v_as_328_, lean_object* v_sz_329_, lean_object* v_i_330_, lean_object* v_b_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_){
_start:
{
size_t v_sz_boxed_342_; size_t v_i_boxed_343_; lean_object* v_res_344_; 
v_sz_boxed_342_ = lean_unbox_usize(v_sz_329_);
lean_dec(v_sz_329_);
v_i_boxed_343_ = lean_unbox_usize(v_i_330_);
lean_dec(v_i_330_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1(v_e_327_, v_as_328_, v_sz_boxed_342_, v_i_boxed_343_, v_b_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_);
v_res_344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_344_, 0, _res.v0);
}
lean_dec(v___y_340_);
lean_dec_ref(v___y_339_);
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v_as_328_);
return v_res_344_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_e_348_, lean_object* v_as_349_, size_t v_sz_350_, size_t v_i_351_, lean_object* v_b_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_){
_start:
{
uint8_t v___x_358_; 
v___x_358_ = lean_usize_dec_lt(v_i_351_, v_sz_350_);
if (v___x_358_ == 0)
{
uint8_t v_tag_359_; 
lean_dec_ref(v_e_348_);
v_tag_359_ = 0;
struct lean_results_1 _res = {v_b_352_, v_tag_359_};
return _res;
}
else
{
lean_object* v_snd_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_398_; 
v_snd_360_ = lean_ctor_get(v_b_352_, 1);
v_isSharedCheck_398_ = !lean_is_exclusive(v_b_352_);
if (v_isSharedCheck_398_ == 0)
{
lean_object* v_unused_399_; 
v_unused_399_ = lean_ctor_get(v_b_352_, 0);
lean_dec(v_unused_399_);
v___x_362_ = v_b_352_;
v_isShared_363_ = v_isSharedCheck_398_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_snd_360_);
lean_dec(v_b_352_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_398_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
lean_object* v___x_364_; lean_object* v_a_366_; lean_object* v_a_374_; 
v___x_364_ = lean_box(0);
v_a_374_ = lean_array_uget(v_as_349_, v_i_351_);
if (!lean_is_scalar(v_a_374_))
{
lean_object* v_val_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_397_; 
v_val_375_ = lean_ctor_get(v_a_374_, 0);
v_isSharedCheck_397_ = !lean_is_exclusive(v_a_374_);
if (v_isSharedCheck_397_ == 0)
{
v___x_377_ = v_a_374_;
v_isShared_378_ = v_isSharedCheck_397_;
goto v_resetjp_376_;
}
else
{
lean_inc(v_val_375_);
lean_dec(v_a_374_);
v___x_377_ = lean_box(0);
v_isShared_378_ = v_isSharedCheck_397_;
goto v_resetjp_376_;
}
v_resetjp_376_:
{
lean_object* v___x_379_; lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_379_ = lean_box(0);
v___x_380_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg___closed__0));
v___x_381_ = l_Lean_LocalDecl_isAuxDecl(v_val_375_);
if (v___x_381_ == 0)
{
lean_object* v___x_382_; lean_object* v___y_383_; uint8_t v___y_384_; 
v___x_382_ = l_Lean_LocalDecl_type(v_val_375_);
lean_inc_ref(v_e_348_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_382_, v_e_348_, v___y_353_, v___y_354_, v___y_355_, v___y_356_);
v___y_383_ = _res.v0;
v___y_384_ = _res.v1;
}
if (v___y_384_ == 0)
{
uint8_t v___x_385_; 
v___x_385_ = lean_unbox(v___y_383_);
lean_dec(v___y_383_);
if (v___x_385_ == 0)
{
lean_del_object(v___x_377_);
lean_dec(v_val_375_);
lean_dec(v_snd_360_);
v_a_366_ = v___x_380_;
goto v___jp_365_;
}
else
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_389_; 
lean_del_object(v___x_362_);
lean_dec_ref(v_e_348_);
v___x_386_ = l_Lean_LocalDecl_toExpr(v_val_375_);
v___x_387_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_387_, 0, v___x_386_);
lean_ctor_set_uint8(v___x_387_, sizeof(void*)*1, v___x_358_);
if (v_isShared_378_ == 0)
{
lean_ctor_set(v___x_377_, 0, v___x_387_);
v___x_389_ = v___x_377_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v___x_387_);
v___x_389_ = v_reuseFailAlloc_395_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; uint8_t v_tag_394_; 
v___x_390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_390_, 0, v___x_389_);
lean_ctor_set(v___x_390_, 1, v___x_379_);
v___x_391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_391_, 0, v___x_390_);
v___x_392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_392_, 0, v___x_391_);
v___x_393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_393_, 0, v___x_392_);
lean_ctor_set(v___x_393_, 1, v_snd_360_);
v_tag_394_ = 0;
struct lean_results_1 _res = {v___x_393_, v_tag_394_};
return _res;
}
}
}
else
{
uint8_t v_tag_396_; 
lean_del_object(v___x_377_);
lean_dec(v_val_375_);
lean_del_object(v___x_362_);
lean_dec(v_snd_360_);
lean_dec_ref(v_e_348_);
v_tag_396_ = 1;
struct lean_results_1 _res = {v___y_383_, v_tag_396_};
return _res;
}
}
else
{
lean_del_object(v___x_377_);
lean_dec(v_val_375_);
lean_dec(v_snd_360_);
v_a_366_ = v___x_380_;
goto v___jp_365_;
}
}
}
else
{
v_a_366_ = v_snd_360_;
goto v___jp_365_;
}
v___jp_365_:
{
lean_object* v___x_368_; 
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 1, v_a_366_);
lean_ctor_set(v___x_362_, 0, v___x_364_);
v___x_368_ = v___x_362_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v___x_364_);
lean_ctor_set(v_reuseFailAlloc_373_, 1, v_a_366_);
v___x_368_ = v_reuseFailAlloc_373_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
size_t v___x_369_; size_t v___x_370_; 
v___x_369_ = ((size_t)1ULL);
v___x_370_ = lean_usize_add(v_i_351_, v___x_369_);
v_i_351_ = v___x_370_;
v_b_352_ = v___x_368_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object* v_e_400_, lean_object* v_as_401_, lean_object* v_sz_402_, lean_object* v_i_403_, lean_object* v_b_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_){
_start:
{
size_t v_sz_boxed_410_; size_t v_i_boxed_411_; lean_object* v_res_412_; 
v_sz_boxed_410_ = lean_unbox_usize(v_sz_402_);
lean_dec(v_sz_402_);
v_i_boxed_411_ = lean_unbox_usize(v_i_403_);
lean_dec(v_i_403_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg(v_e_400_, v_as_401_, v_sz_boxed_410_, v_i_boxed_411_, v_b_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_);
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec_ref(v_as_401_);
return v_res_412_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2(lean_object* v_e_413_, lean_object* v_as_414_, size_t v_sz_415_, size_t v_i_416_, lean_object* v_b_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_){
_start:
{
uint8_t v___x_428_; 
v___x_428_ = lean_usize_dec_lt(v_i_416_, v_sz_415_);
if (v___x_428_ == 0)
{
uint8_t v_tag_429_; 
lean_dec_ref(v_e_413_);
v_tag_429_ = 0;
struct lean_results_1 _res = {v_b_417_, v_tag_429_};
return _res;
}
else
{
lean_object* v_snd_430_; lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_468_; 
v_snd_430_ = lean_ctor_get(v_b_417_, 1);
v_isSharedCheck_468_ = !lean_is_exclusive(v_b_417_);
if (v_isSharedCheck_468_ == 0)
{
lean_object* v_unused_469_; 
v_unused_469_ = lean_ctor_get(v_b_417_, 0);
lean_dec(v_unused_469_);
v___x_432_ = v_b_417_;
v_isShared_433_ = v_isSharedCheck_468_;
goto v_resetjp_431_;
}
else
{
lean_inc(v_snd_430_);
lean_dec(v_b_417_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_468_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
lean_object* v___x_434_; lean_object* v_a_436_; lean_object* v_a_444_; 
v___x_434_ = lean_box(0);
v_a_444_ = lean_array_uget(v_as_414_, v_i_416_);
if (!lean_is_scalar(v_a_444_))
{
lean_object* v_val_445_; lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_467_; 
v_val_445_ = lean_ctor_get(v_a_444_, 0);
v_isSharedCheck_467_ = !lean_is_exclusive(v_a_444_);
if (v_isSharedCheck_467_ == 0)
{
v___x_447_ = v_a_444_;
v_isShared_448_ = v_isSharedCheck_467_;
goto v_resetjp_446_;
}
else
{
lean_inc(v_val_445_);
lean_dec(v_a_444_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_467_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v___x_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_449_ = lean_box(0);
v___x_450_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg___closed__0));
v___x_451_ = l_Lean_LocalDecl_isAuxDecl(v_val_445_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; lean_object* v___y_453_; uint8_t v___y_454_; 
v___x_452_ = l_Lean_LocalDecl_type(v_val_445_);
lean_inc_ref(v_e_413_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_452_, v_e_413_, v___y_423_, v___y_424_, v___y_425_, v___y_426_);
v___y_453_ = _res.v0;
v___y_454_ = _res.v1;
}
if (v___y_454_ == 0)
{
uint8_t v___x_455_; 
v___x_455_ = lean_unbox(v___y_453_);
lean_dec(v___y_453_);
if (v___x_455_ == 0)
{
lean_del_object(v___x_447_);
lean_dec(v_val_445_);
lean_dec(v_snd_430_);
v_a_436_ = v___x_450_;
goto v___jp_435_;
}
else
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_459_; 
lean_del_object(v___x_432_);
lean_dec_ref(v_e_413_);
v___x_456_ = l_Lean_LocalDecl_toExpr(v_val_445_);
v___x_457_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_457_, 0, v___x_456_);
lean_ctor_set_uint8(v___x_457_, sizeof(void*)*1, v___x_428_);
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 0, v___x_457_);
v___x_459_ = v___x_447_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v___x_457_);
v___x_459_ = v_reuseFailAlloc_465_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; uint8_t v_tag_464_; 
v___x_460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
lean_ctor_set(v___x_460_, 1, v___x_449_);
v___x_461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_461_, 0, v___x_460_);
v___x_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_462_, 0, v___x_461_);
v___x_463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_463_, 0, v___x_462_);
lean_ctor_set(v___x_463_, 1, v_snd_430_);
v_tag_464_ = 0;
struct lean_results_1 _res = {v___x_463_, v_tag_464_};
return _res;
}
}
}
else
{
uint8_t v_tag_466_; 
lean_del_object(v___x_447_);
lean_dec(v_val_445_);
lean_del_object(v___x_432_);
lean_dec(v_snd_430_);
lean_dec_ref(v_e_413_);
v_tag_466_ = 1;
struct lean_results_1 _res = {v___y_453_, v_tag_466_};
return _res;
}
}
else
{
lean_del_object(v___x_447_);
lean_dec(v_val_445_);
lean_dec(v_snd_430_);
v_a_436_ = v___x_450_;
goto v___jp_435_;
}
}
}
else
{
v_a_436_ = v_snd_430_;
goto v___jp_435_;
}
v___jp_435_:
{
lean_object* v___x_438_; 
if (v_isShared_433_ == 0)
{
lean_ctor_set(v___x_432_, 1, v_a_436_);
lean_ctor_set(v___x_432_, 0, v___x_434_);
v___x_438_ = v___x_432_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v___x_434_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v_a_436_);
v___x_438_ = v_reuseFailAlloc_443_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
size_t v___x_439_; size_t v___x_440_; 
v___x_439_ = ((size_t)1ULL);
v___x_440_ = lean_usize_add(v_i_416_, v___x_439_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg(v_e_413_, v_as_414_, v_sz_415_, v___x_440_, v___x_438_, v___y_423_, v___y_424_, v___y_425_, v___y_426_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2___boxed(lean_object* v_e_470_, lean_object* v_as_471_, lean_object* v_sz_472_, lean_object* v_i_473_, lean_object* v_b_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
size_t v_sz_boxed_485_; size_t v_i_boxed_486_; lean_object* v_res_487_; 
v_sz_boxed_485_ = lean_unbox_usize(v_sz_472_);
lean_dec(v_sz_472_);
v_i_boxed_486_ = lean_unbox_usize(v_i_473_);
lean_dec(v_i_473_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2(v_e_470_, v_as_471_, v_sz_boxed_485_, v_i_boxed_486_, v_b_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
v_res_487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_487_, 0, _res.v0);
}
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
lean_dec(v___y_475_);
lean_dec_ref(v_as_471_);
return v_res_487_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0(lean_object* v_init_488_, lean_object* v_e_489_, lean_object* v_n_490_, lean_object* v_b_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
if (lean_ptr_tag(v_n_490_) == 0)
{
lean_object* v_cs_502_; lean_object* v___x_503_; lean_object* v___x_504_; size_t v_sz_505_; size_t v___x_506_; lean_object* v___y_507_; uint8_t v___y_508_; 
v_cs_502_ = lean_ctor_get(v_n_490_, 0);
v___x_503_ = lean_box(0);
v___x_504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_504_, 0, v___x_503_);
lean_ctor_set(v___x_504_, 1, v_b_491_);
v_sz_505_ = lean_array_size(v_cs_502_);
v___x_506_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__1(v_init_488_, v_e_489_, v_cs_502_, v_sz_505_, v___x_506_, v___x_504_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_);
v___y_507_ = _res.v0;
v___y_508_ = _res.v1;
}
if (v___y_508_ == 0)
{
lean_object* v_fst_509_; 
v_fst_509_ = lean_ctor_get(v___y_507_, 0);
if (!lean_is_scalar(v_fst_509_))
{
lean_object* v_val_513_; uint8_t v_tag_514_; 
lean_inc_ref(v_fst_509_);
lean_dec(v___y_507_);
v_val_513_ = lean_ctor_get(v_fst_509_, 0);
lean_inc(v_val_513_);
lean_dec_ref_known(v_fst_509_, 1);
v_tag_514_ = 0;
struct lean_results_1 _res = {v_val_513_, v_tag_514_};
return _res;
}
else
{
lean_object* v_snd_510_; lean_object* v___x_511_; uint8_t v_tag_512_; 
v_snd_510_ = lean_ctor_get(v___y_507_, 1);
lean_inc(v_snd_510_);
lean_dec(v___y_507_);
v___x_511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_511_, 0, v_snd_510_);
v_tag_512_ = 0;
struct lean_results_1 _res = {v___x_511_, v_tag_512_};
return _res;
}
}
else
{
uint8_t v_tag_515_; 
v_tag_515_ = 1;
struct lean_results_1 _res = {v___y_507_, v_tag_515_};
return _res;
}
}
else
{
lean_object* v_vs_516_; lean_object* v___x_517_; lean_object* v___x_518_; size_t v_sz_519_; size_t v___x_520_; lean_object* v___y_521_; uint8_t v___y_522_; 
v_vs_516_ = lean_ctor_get(v_n_490_, 0);
v___x_517_ = lean_box(0);
v___x_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_518_, 0, v___x_517_);
lean_ctor_set(v___x_518_, 1, v_b_491_);
v_sz_519_ = lean_array_size(v_vs_516_);
v___x_520_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2(v_e_489_, v_vs_516_, v_sz_519_, v___x_520_, v___x_518_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_);
v___y_521_ = _res.v0;
v___y_522_ = _res.v1;
}
if (v___y_522_ == 0)
{
lean_object* v_fst_523_; 
v_fst_523_ = lean_ctor_get(v___y_521_, 0);
if (!lean_is_scalar(v_fst_523_))
{
lean_object* v_val_527_; uint8_t v_tag_528_; 
lean_inc_ref(v_fst_523_);
lean_dec(v___y_521_);
v_val_527_ = lean_ctor_get(v_fst_523_, 0);
lean_inc(v_val_527_);
lean_dec_ref_known(v_fst_523_, 1);
v_tag_528_ = 0;
struct lean_results_1 _res = {v_val_527_, v_tag_528_};
return _res;
}
else
{
lean_object* v_snd_524_; lean_object* v___x_525_; uint8_t v_tag_526_; 
v_snd_524_ = lean_ctor_get(v___y_521_, 1);
lean_inc(v_snd_524_);
lean_dec(v___y_521_);
v___x_525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_525_, 0, v_snd_524_);
v_tag_526_ = 0;
struct lean_results_1 _res = {v___x_525_, v_tag_526_};
return _res;
}
}
else
{
uint8_t v_tag_529_; 
v_tag_529_ = 1;
struct lean_results_1 _res = {v___y_521_, v_tag_529_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__1(lean_object* v_init_530_, lean_object* v_e_531_, lean_object* v_as_532_, size_t v_sz_533_, size_t v_i_534_, lean_object* v_b_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
uint8_t v___x_546_; 
v___x_546_ = lean_usize_dec_lt(v_i_534_, v_sz_533_);
if (v___x_546_ == 0)
{
uint8_t v_tag_547_; 
lean_dec_ref(v_e_531_);
v_tag_547_ = 0;
struct lean_results_1 _res = {v_b_535_, v_tag_547_};
return _res;
}
else
{
lean_object* v_snd_548_; lean_object* v___x_550_; uint8_t v_isShared_551_; uint8_t v_isSharedCheck_570_; 
v_snd_548_ = lean_ctor_get(v_b_535_, 1);
v_isSharedCheck_570_ = !lean_is_exclusive(v_b_535_);
if (v_isSharedCheck_570_ == 0)
{
lean_object* v_unused_571_; 
v_unused_571_ = lean_ctor_get(v_b_535_, 0);
lean_dec(v_unused_571_);
v___x_550_ = v_b_535_;
v_isShared_551_ = v_isSharedCheck_570_;
goto v_resetjp_549_;
}
else
{
lean_inc(v_snd_548_);
lean_dec(v_b_535_);
v___x_550_ = lean_box(0);
v_isShared_551_ = v_isSharedCheck_570_;
goto v_resetjp_549_;
}
v_resetjp_549_:
{
lean_object* v___x_552_; lean_object* v_a_553_; lean_object* v___y_554_; uint8_t v___y_555_; 
v___x_552_ = lean_box(0);
v_a_553_ = lean_array_uget_borrowed(v_as_532_, v_i_534_);
lean_inc(v_snd_548_);
lean_inc_ref(v_e_531_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0(v_init_530_, v_e_531_, v_a_553_, v_snd_548_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_);
v___y_554_ = _res.v0;
v___y_555_ = _res.v1;
}
if (v___y_555_ == 0)
{
if (lean_obj_tag(v___y_554_) == 0)
{
lean_object* v___x_556_; lean_object* v___x_558_; 
lean_dec_ref(v_e_531_);
v___x_556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_556_, 0, v___y_554_);
if (v_isShared_551_ == 0)
{
lean_ctor_set(v___x_550_, 0, v___x_556_);
v___x_558_ = v___x_550_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_560_, 1, v_snd_548_);
v___x_558_ = v_reuseFailAlloc_560_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
uint8_t v_tag_559_; 
v_tag_559_ = 0;
struct lean_results_1 _res = {v___x_558_, v_tag_559_};
return _res;
}
}
else
{
lean_object* v_a_561_; lean_object* v___x_563_; 
lean_dec(v_snd_548_);
v_a_561_ = lean_ctor_get(v___y_554_, 0);
lean_inc(v_a_561_);
lean_dec_ref_known(v___y_554_, 1);
if (v_isShared_551_ == 0)
{
lean_ctor_set(v___x_550_, 1, v_a_561_);
lean_ctor_set(v___x_550_, 0, v___x_552_);
v___x_563_ = v___x_550_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v___x_552_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v_a_561_);
v___x_563_ = v_reuseFailAlloc_568_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
size_t v___x_564_; size_t v___x_565_; 
v___x_564_ = ((size_t)1ULL);
v___x_565_ = lean_usize_add(v_i_534_, v___x_564_);
v_i_534_ = v___x_565_;
v_b_535_ = v___x_563_;
goto _start;
}
}
}
else
{
uint8_t v_tag_569_; 
lean_del_object(v___x_550_);
lean_dec(v_snd_548_);
lean_dec_ref(v_e_531_);
v_tag_569_ = 1;
struct lean_results_1 _res = {v___y_554_, v_tag_569_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__1___boxed(lean_object* v_init_572_, lean_object* v_e_573_, lean_object* v_as_574_, lean_object* v_sz_575_, lean_object* v_i_576_, lean_object* v_b_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
size_t v_sz_boxed_588_; size_t v_i_boxed_589_; lean_object* v_res_590_; 
v_sz_boxed_588_ = lean_unbox_usize(v_sz_575_);
lean_dec(v_sz_575_);
v_i_boxed_589_ = lean_unbox_usize(v_i_576_);
lean_dec(v_i_576_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__1(v_init_572_, v_e_573_, v_as_574_, v_sz_boxed_588_, v_i_boxed_589_, v_b_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_);
v_res_590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_590_, 0, _res.v0);
}
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec(v___y_582_);
lean_dec_ref(v___y_581_);
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
lean_dec(v___y_578_);
lean_dec_ref(v_as_574_);
lean_dec_ref(v_init_572_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0___boxed(lean_object* v_init_591_, lean_object* v_e_592_, lean_object* v_n_593_, lean_object* v_b_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
lean_object* v_res_605_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0(v_init_591_, v_e_592_, v_n_593_, v_b_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_);
v_res_605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_605_, 0, _res.v0);
}
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
lean_dec(v___y_595_);
lean_dec_ref(v_n_593_);
lean_dec_ref(v_init_591_);
return v_res_605_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0(lean_object* v_e_606_, lean_object* v_t_607_, lean_object* v_init_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
lean_object* v_root_619_; lean_object* v_tail_620_; lean_object* v___y_621_; uint8_t v___y_622_; 
v_root_619_ = lean_ctor_get(v_t_607_, 0);
v_tail_620_ = lean_ctor_get(v_t_607_, 1);
lean_inc_ref(v_e_606_);
lean_inc_ref(v_init_608_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0(v_init_608_, v_e_606_, v_root_619_, v_init_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
lean_dec_ref(v_init_608_);
if (v___y_622_ == 0)
{
if (lean_obj_tag(v___y_621_) == 0)
{
lean_object* v_a_623_; uint8_t v_tag_624_; 
lean_dec_ref(v_e_606_);
v_a_623_ = lean_ctor_get(v___y_621_, 0);
lean_inc(v_a_623_);
lean_dec_ref_known(v___y_621_, 1);
v_tag_624_ = 0;
struct lean_results_1 _res = {v_a_623_, v_tag_624_};
return _res;
}
else
{
lean_object* v_a_625_; lean_object* v___x_626_; lean_object* v___x_627_; size_t v_sz_628_; size_t v___x_629_; lean_object* v___y_630_; uint8_t v___y_631_; 
v_a_625_ = lean_ctor_get(v___y_621_, 0);
lean_inc(v_a_625_);
lean_dec_ref_known(v___y_621_, 1);
v___x_626_ = lean_box(0);
v___x_627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_627_, 0, v___x_626_);
lean_ctor_set(v___x_627_, 1, v_a_625_);
v_sz_628_ = lean_array_size(v_tail_620_);
v___x_629_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1(v_e_606_, v_tail_620_, v_sz_628_, v___x_629_, v___x_627_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___y_630_ = _res.v0;
v___y_631_ = _res.v1;
}
if (v___y_631_ == 0)
{
lean_object* v_fst_632_; 
v_fst_632_ = lean_ctor_get(v___y_630_, 0);
if (!lean_is_scalar(v_fst_632_))
{
lean_object* v_val_635_; uint8_t v_tag_636_; 
lean_inc_ref(v_fst_632_);
lean_dec(v___y_630_);
v_val_635_ = lean_ctor_get(v_fst_632_, 0);
lean_inc(v_val_635_);
lean_dec_ref_known(v_fst_632_, 1);
v_tag_636_ = 0;
struct lean_results_1 _res = {v_val_635_, v_tag_636_};
return _res;
}
else
{
lean_object* v_snd_633_; uint8_t v_tag_634_; 
v_snd_633_ = lean_ctor_get(v___y_630_, 1);
lean_inc(v_snd_633_);
lean_dec(v___y_630_);
v_tag_634_ = 0;
struct lean_results_1 _res = {v_snd_633_, v_tag_634_};
return _res;
}
}
else
{
uint8_t v_tag_637_; 
v_tag_637_ = 1;
struct lean_results_1 _res = {v___y_630_, v_tag_637_};
return _res;
}
}
}
else
{
uint8_t v_tag_638_; 
lean_dec_ref(v_e_606_);
v_tag_638_ = 1;
struct lean_results_1 _res = {v___y_621_, v_tag_638_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0___boxed(lean_object* v_e_639_, lean_object* v_t_640_, lean_object* v_init_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_res_652_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0(v_e_639_, v_t_640_, v_init_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
v_res_652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_652_, 0, _res.v0);
}
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec(v___y_642_);
lean_dec_ref(v_t_640_);
return v_res_652_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_dischargeAssumption(lean_object* v_e_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_){
_start:
{
lean_object* v_lctx_669_; lean_object* v_decls_670_; lean_object* v___x_671_; lean_object* v___y_672_; uint8_t v___y_673_; 
v_lctx_669_ = lean_ctor_get(v_a_664_, 2);
v_decls_670_ = lean_ctor_get(v_lctx_669_, 1);
v___x_671_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_dischargeAssumption___closed__0));
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0(v_e_658_, v_decls_670_, v___x_671_, v_a_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_);
v___y_672_ = _res.v0;
v___y_673_ = _res.v1;
}
if (v___y_673_ == 0)
{
lean_object* v_fst_674_; 
v_fst_674_ = lean_ctor_get(v___y_672_, 0);
lean_inc(v_fst_674_);
lean_dec(v___y_672_);
if (!lean_is_scalar(v_fst_674_))
{
lean_object* v_val_677_; uint8_t v_tag_678_; 
v_val_677_ = lean_ctor_get(v_fst_674_, 0);
lean_inc(v_val_677_);
lean_dec_ref_known(v_fst_674_, 1);
v_tag_678_ = 0;
struct lean_results_1 _res = {v_val_677_, v_tag_678_};
return _res;
}
else
{
lean_object* v___x_675_; uint8_t v_tag_676_; 
v___x_675_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_dischargeAssumption___closed__1));
v_tag_676_ = 0;
struct lean_results_1 _res = {v___x_675_, v_tag_676_};
return _res;
}
}
else
{
uint8_t v_tag_679_; 
v_tag_679_ = 1;
struct lean_results_1 _res = {v___y_672_, v_tag_679_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_dischargeAssumption___boxed(lean_object* v_e_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_){
_start:
{
lean_object* v_res_691_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_dischargeAssumption(v_e_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_);
v_res_691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_691_, 0, _res.v0);
}
lean_dec(v_a_689_);
lean_dec_ref(v_a_688_);
lean_dec(v_a_687_);
lean_dec_ref(v_a_686_);
lean_dec(v_a_685_);
lean_dec_ref(v_a_684_);
lean_dec(v_a_683_);
lean_dec_ref(v_a_682_);
lean_dec(v_a_681_);
return v_res_691_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4(lean_object* v_e_692_, lean_object* v_as_693_, size_t v_sz_694_, size_t v_i_695_, lean_object* v_b_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___redArg(v_e_692_, v_as_693_, v_sz_694_, v_i_695_, v_b_696_, v___y_702_, v___y_703_, v___y_704_, v___y_705_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4___boxed(lean_object* v_e_709_, lean_object* v_as_710_, lean_object* v_sz_711_, lean_object* v_i_712_, lean_object* v_b_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
size_t v_sz_boxed_724_; size_t v_i_boxed_725_; lean_object* v_res_726_; 
v_sz_boxed_724_ = lean_unbox_usize(v_sz_711_);
lean_dec(v_sz_711_);
v_i_boxed_725_ = lean_unbox_usize(v_i_712_);
lean_dec(v_i_712_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__1_spec__4(v_e_709_, v_as_710_, v_sz_boxed_724_, v_i_boxed_725_, v_b_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_);
v_res_726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_726_, 0, _res.v0);
}
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
lean_dec(v___y_720_);
lean_dec_ref(v___y_719_);
lean_dec(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
lean_dec_ref(v_as_710_);
return v_res_726_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3(lean_object* v_e_727_, lean_object* v_as_728_, size_t v_sz_729_, size_t v_i_730_, lean_object* v_b_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___redArg(v_e_727_, v_as_728_, v_sz_729_, v_i_730_, v_b_731_, v___y_737_, v___y_738_, v___y_739_, v___y_740_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_e_744_, lean_object* v_as_745_, lean_object* v_sz_746_, lean_object* v_i_747_, lean_object* v_b_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_){
_start:
{
size_t v_sz_boxed_759_; size_t v_i_boxed_760_; lean_object* v_res_761_; 
v_sz_boxed_759_ = lean_unbox_usize(v_sz_746_);
lean_dec(v_sz_746_);
v_i_boxed_760_ = lean_unbox_usize(v_i_747_);
lean_dec(v_i_747_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Sym_Simp_dischargeAssumption_spec__0_spec__0_spec__2_spec__3(v_e_744_, v_as_745_, v_sz_boxed_759_, v_i_boxed_760_, v_b_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_, v___y_757_);
v_res_761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_761_, 0, _res.v0);
}
lean_dec(v___y_757_);
lean_dec_ref(v___y_756_);
lean_dec(v___y_755_);
lean_dec_ref(v___y_754_);
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec_ref(v_as_745_);
return v_res_761_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_Discharger(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_Discharger(builtin);
}
#ifdef __cplusplus
}
#endif
