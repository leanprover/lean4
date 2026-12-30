// Lean compiler output
// Module: Lean.Meta.Sym.Arith.Types
// Imports: public import Init.Grind.Ring.CommSemiringAdapter public import Lean.Meta.Sym.SymM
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_registerSymExtension___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_SymExtension_getState___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedSemiring;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_instInhabitedRing_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_instInhabitedRing_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedRing_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedRing;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedCommRing;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_commRing_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_commRing_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_nonCommRing_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_nonCommRing_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_commSemiring_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_commSemiring_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_nonCommSemiring_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_nonCommSemiring_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_none_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_none_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Arith_instInhabitedClassifyResult_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Sym_Arith_instInhabitedClassifyResult_default___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_instInhabitedClassifyResult_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_Arith_instInhabitedClassifyResult_default = (const lean_object*)&l_Lean_Meta_Sym_Arith_instInhabitedClassifyResult_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_Arith_instInhabitedClassifyResult = (const lean_object*)&l_Lean_Meta_Sym_Arith_instInhabitedClassifyResult_default___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_instInhabitedOrder_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_instInhabitedOrder_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedOrder_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedOrder;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_instInhabitedModule_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_instInhabitedModule_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedModule_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedModule;
static const lean_array_object l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__1;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__2;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedState_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_instInhabitedState;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_arithExt;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getArithState___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getArithState___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getArithState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getArithState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_modifyArithState___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_modifyArithState___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_modifyArithState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_modifyArithState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getExpThreshold___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getExpThreshold___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getExpThreshold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getExpThreshold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_setExpThreshold___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_setExpThreshold___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_setExpThreshold___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_setExpThreshold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_setExpThreshold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_withExpThreshold___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_withExpThreshold___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_withExpThreshold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_withExpThreshold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__3(void){
_start:
{
uint8_t v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_7_ = 0;
v___x_8_ = lean_box(0);
v___x_9_ = lean_box(0);
v___x_10_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2, &l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2);
v___x_11_ = lean_unsigned_to_nat(0u);
v___x_12_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_12_, 0, v___x_11_);
lean_ctor_set(v___x_12_, 1, v___x_10_);
lean_ctor_set(v___x_12_, 2, v___x_9_);
lean_ctor_set(v___x_12_, 3, v___x_10_);
lean_ctor_set(v___x_12_, 4, v___x_8_);
lean_ctor_set(v___x_12_, 5, v___x_8_);
lean_ctor_set(v___x_12_, 6, v___x_8_);
lean_ctor_set(v___x_12_, 7, v___x_8_);
lean_ctor_set(v___x_12_, 8, v___x_8_);
lean_ctor_set(v___x_12_, 9, v___x_8_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*10, v___x_7_);
return v___x_12_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default(void){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__3, &l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__3_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__3);
return v___x_13_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring(void){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default;
return v___x_14_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedRing_default___closed__0(void){
_start:
{
uint8_t v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_15_ = 0;
v___x_16_ = lean_box(0);
v___x_17_ = lean_box(0);
v___x_18_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2, &l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2);
v___x_19_ = lean_unsigned_to_nat(0u);
v___x_20_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v___x_20_, 0, v___x_19_);
lean_ctor_set(v___x_20_, 1, v___x_18_);
lean_ctor_set(v___x_20_, 2, v___x_17_);
lean_ctor_set(v___x_20_, 3, v___x_18_);
lean_ctor_set(v___x_20_, 4, v___x_18_);
lean_ctor_set(v___x_20_, 5, v___x_16_);
lean_ctor_set(v___x_20_, 6, v___x_16_);
lean_ctor_set(v___x_20_, 7, v___x_16_);
lean_ctor_set(v___x_20_, 8, v___x_16_);
lean_ctor_set(v___x_20_, 9, v___x_16_);
lean_ctor_set(v___x_20_, 10, v___x_16_);
lean_ctor_set(v___x_20_, 11, v___x_16_);
lean_ctor_set(v___x_20_, 12, v___x_16_);
lean_ctor_set(v___x_20_, 13, v___x_16_);
lean_ctor_set(v___x_20_, 14, v___x_16_);
lean_ctor_set(v___x_20_, 15, v___x_16_);
lean_ctor_set_uint8(v___x_20_, sizeof(void*)*16, v___x_15_);
return v___x_20_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedRing_default(void){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedRing_default___closed__0, &l_Lean_Meta_Sym_Arith_instInhabitedRing_default___closed__0_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedRing_default___closed__0);
return v___x_21_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedRing(void){
_start:
{
lean_object* v___x_22_; 
v___x_22_ = l_Lean_Meta_Sym_Arith_instInhabitedRing_default;
return v___x_22_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default___closed__0(void){
_start:
{
lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; 
v___x_23_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2, &l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2);
v___x_24_ = lean_box(0);
v___x_25_ = l_Lean_Meta_Sym_Arith_instInhabitedRing_default;
v___x_26_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_26_, 0, v___x_25_);
lean_ctor_set(v___x_26_, 1, v___x_24_);
lean_ctor_set(v___x_26_, 2, v___x_24_);
lean_ctor_set(v___x_26_, 3, v___x_24_);
lean_ctor_set(v___x_26_, 4, v___x_24_);
lean_ctor_set(v___x_26_, 5, v___x_23_);
lean_ctor_set(v___x_26_, 6, v___x_23_);
lean_ctor_set(v___x_26_, 7, v___x_24_);
lean_ctor_set(v___x_26_, 8, v___x_24_);
lean_ctor_set(v___x_26_, 9, v___x_24_);
return v___x_26_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default(void){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default___closed__0, &l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default___closed__0_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default___closed__0);
return v___x_27_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedCommRing(void){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default;
return v___x_28_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default___closed__0(void){
_start:
{
lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_29_ = lean_box(0);
v___x_30_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2, &l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2);
v___x_31_ = lean_unsigned_to_nat(0u);
v___x_32_ = l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default;
v___x_33_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v___x_31_);
lean_ctor_set(v___x_33_, 2, v___x_30_);
lean_ctor_set(v___x_33_, 3, v___x_29_);
lean_ctor_set(v___x_33_, 4, v___x_29_);
return v___x_33_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default(void){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default___closed__0, &l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default___closed__0_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default___closed__0);
return v___x_34_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring(void){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default;
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_ctorIdx___impl(lean_object* v_x_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = lean_obj_tag_nat(v_x_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_ctorIdx___impl___boxed(lean_object* v_x_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorIdx___impl(v_x_38_);
lean_dec(v_x_38_);
return v_res_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(lean_object* v_t_40_, lean_object* v_k_41_){
_start:
{
if (lean_obj_tag(v_t_40_) == 4)
{
return v_k_41_;
}
else
{
lean_object* v_id_42_; lean_object* v___x_43_; 
v_id_42_ = lean_ctor_get(v_t_40_, 0);
lean_inc(v_id_42_);
lean_dec(v_t_40_);
v___x_43_ = lean_apply_1(v_k_41_, v_id_42_);
return v___x_43_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim(lean_object* v_motive_44_, lean_object* v_ctorIdx_45_, lean_object* v_t_46_, lean_object* v_h_47_, lean_object* v_k_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(v_t_46_, v_k_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___boxed(lean_object* v_motive_50_, lean_object* v_ctorIdx_51_, lean_object* v_t_52_, lean_object* v_h_53_, lean_object* v_k_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim(v_motive_50_, v_ctorIdx_51_, v_t_52_, v_h_53_, v_k_54_);
lean_dec(v_ctorIdx_51_);
return v_res_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_commRing_elim___redArg(lean_object* v_t_56_, lean_object* v_commRing_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(v_t_56_, v_commRing_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_commRing_elim(lean_object* v_motive_59_, lean_object* v_t_60_, lean_object* v_h_61_, lean_object* v_commRing_62_){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(v_t_60_, v_commRing_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_nonCommRing_elim___redArg(lean_object* v_t_64_, lean_object* v_nonCommRing_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(v_t_64_, v_nonCommRing_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_nonCommRing_elim(lean_object* v_motive_67_, lean_object* v_t_68_, lean_object* v_h_69_, lean_object* v_nonCommRing_70_){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(v_t_68_, v_nonCommRing_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_commSemiring_elim___redArg(lean_object* v_t_72_, lean_object* v_commSemiring_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(v_t_72_, v_commSemiring_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_commSemiring_elim(lean_object* v_motive_75_, lean_object* v_t_76_, lean_object* v_h_77_, lean_object* v_commSemiring_78_){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(v_t_76_, v_commSemiring_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_nonCommSemiring_elim___redArg(lean_object* v_t_80_, lean_object* v_nonCommSemiring_81_){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(v_t_80_, v_nonCommSemiring_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_nonCommSemiring_elim(lean_object* v_motive_83_, lean_object* v_t_84_, lean_object* v_h_85_, lean_object* v_nonCommSemiring_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(v_t_84_, v_nonCommSemiring_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_none_elim___redArg(lean_object* v_t_88_, lean_object* v_none_89_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(v_t_88_, v_none_89_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_ClassifyResult_none_elim(lean_object* v_motive_91_, lean_object* v_t_92_, lean_object* v_h_93_, lean_object* v_none_94_){
_start:
{
lean_object* v___x_95_; 
v___x_95_ = l_Lean_Meta_Sym_Arith_ClassifyResult_ctorElim___redArg(v_t_92_, v_none_94_);
return v___x_95_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedOrder_default___closed__0(void){
_start:
{
uint8_t v___x_100_; uint8_t v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_100_ = 1;
v___x_101_ = 0;
v___x_102_ = lean_box(0);
v___x_103_ = lean_box(0);
v___x_104_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2, &l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2);
v___x_105_ = lean_unsigned_to_nat(0u);
v___x_106_ = lean_alloc_ctor(0, 15, 2);
lean_ctor_set(v___x_106_, 0, v___x_105_);
lean_ctor_set(v___x_106_, 1, v___x_104_);
lean_ctor_set(v___x_106_, 2, v___x_103_);
lean_ctor_set(v___x_106_, 3, v___x_104_);
lean_ctor_set(v___x_106_, 4, v___x_104_);
lean_ctor_set(v___x_106_, 5, v___x_102_);
lean_ctor_set(v___x_106_, 6, v___x_102_);
lean_ctor_set(v___x_106_, 7, v___x_102_);
lean_ctor_set(v___x_106_, 8, v___x_102_);
lean_ctor_set(v___x_106_, 9, v___x_102_);
lean_ctor_set(v___x_106_, 10, v___x_102_);
lean_ctor_set(v___x_106_, 11, v___x_102_);
lean_ctor_set(v___x_106_, 12, v___x_102_);
lean_ctor_set(v___x_106_, 13, v___x_104_);
lean_ctor_set(v___x_106_, 14, v___x_102_);
lean_ctor_set_uint8(v___x_106_, sizeof(void*)*15, v___x_101_);
lean_ctor_set_uint8(v___x_106_, sizeof(void*)*15 + 1, v___x_100_);
return v___x_106_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedOrder_default(void){
_start:
{
lean_object* v___x_107_; 
v___x_107_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedOrder_default___closed__0, &l_Lean_Meta_Sym_Arith_instInhabitedOrder_default___closed__0_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedOrder_default___closed__0);
return v___x_107_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedOrder(void){
_start:
{
lean_object* v___x_108_; 
v___x_108_ = l_Lean_Meta_Sym_Arith_instInhabitedOrder_default;
return v___x_108_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedModule_default___closed__0(void){
_start:
{
lean_object* v___x_109_; uint8_t v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_109_ = lean_box(0);
v___x_110_ = 0;
v___x_111_ = lean_box(0);
v___x_112_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2, &l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default___closed__2);
v___x_113_ = lean_unsigned_to_nat(0u);
v___x_114_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v___x_114_, 0, v___x_113_);
lean_ctor_set(v___x_114_, 1, v___x_112_);
lean_ctor_set(v___x_114_, 2, v___x_111_);
lean_ctor_set(v___x_114_, 3, v___x_112_);
lean_ctor_set(v___x_114_, 4, v___x_112_);
lean_ctor_set(v___x_114_, 5, v___x_112_);
lean_ctor_set(v___x_114_, 6, v___x_112_);
lean_ctor_set(v___x_114_, 7, v___x_112_);
lean_ctor_set(v___x_114_, 8, v___x_109_);
lean_ctor_set(v___x_114_, 9, v___x_109_);
lean_ctor_set(v___x_114_, 10, v___x_109_);
lean_ctor_set_uint8(v___x_114_, sizeof(void*)*11, v___x_110_);
return v___x_114_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedModule_default(void){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedModule_default___closed__0, &l_Lean_Meta_Sym_Arith_instInhabitedModule_default___closed__0_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedModule_default___closed__0);
return v___x_115_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedModule(void){
_start:
{
lean_object* v___x_116_; 
v___x_116_ = l_Lean_Meta_Sym_Arith_instInhabitedModule_default;
return v___x_116_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__1(void){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_119_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__2(void){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_120_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__1, &l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__1_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__1);
v___x_121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
return v___x_121_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__3(void){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_122_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__2, &l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__2_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__2);
v___x_123_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__0));
v___x_124_ = lean_unsigned_to_nat(1048576u);
v___x_125_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v___x_123_);
lean_ctor_set(v___x_125_, 2, v___x_123_);
lean_ctor_set(v___x_125_, 3, v___x_123_);
lean_ctor_set(v___x_125_, 4, v___x_123_);
lean_ctor_set(v___x_125_, 5, v___x_122_);
lean_ctor_set(v___x_125_, 6, v___x_123_);
lean_ctor_set(v___x_125_, 7, v___x_122_);
lean_ctor_set(v___x_125_, 8, v___x_123_);
lean_ctor_set(v___x_125_, 9, v___x_122_);
return v___x_125_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedState_default(void){
_start:
{
lean_object* v___x_126_; 
v___x_126_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__3, &l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__3_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__3);
return v___x_126_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_instInhabitedState(void){
_start:
{
lean_object* v___x_127_; 
v___x_127_ = l_Lean_Meta_Sym_Arith_instInhabitedState_default;
return v___x_127_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2_(lean_object* v___x_128_){
_start:
{
uint8_t v_tag_130_; 
v_tag_130_ = 0;
struct lean_results_1 _res = {v___x_128_, v_tag_130_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2____boxed(lean_object* v___x_131_, lean_object* v___y_132_){
_start:
{
lean_object* v_res_133_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2_(v___x_131_);
v_res_133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_133_, 0, _res.v0);
}
return v_res_133_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_134_; lean_object* v___f_135_; 
v___x_134_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__3, &l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__3_once, _init_l_Lean_Meta_Sym_Arith_instInhabitedState_default___closed__3);
v___f_135_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_135_, 0, v___x_134_);
return v___f_135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_137_; 
v___f_137_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2_, &l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2_);
return l_Lean_Meta_Sym_registerSymExtension___redArg(v___f_137_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2____boxed(lean_object* v_a_140_){
_start:
{
lean_object* v_res_141_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2_();
v_res_141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_141_, 0, _res.v0);
}
return v_res_141_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getArithState___redArg(lean_object* v_a_142_, lean_object* v_a_143_){
_start:
{
lean_object* v___x_145_; 
v___x_145_ = l_Lean_Meta_Sym_Arith_arithExt;
return l_Lean_Meta_Sym_SymExtension_getState___redArg(v___x_145_, v_a_142_, v_a_143_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getArithState___redArg___boxed(lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v_res_151_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_148_, v_a_149_);
v_res_151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_151_, 0, _res.v0);
}
lean_dec_ref(v_a_149_);
lean_dec(v_a_148_);
return v_res_151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getArithState(lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_){
_start:
{
return l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_153_, v_a_156_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getArithState___boxed(lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState(v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_);
v_res_168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_168_, 0, _res.v0);
}
lean_dec(v_a_166_);
lean_dec_ref(v_a_165_);
lean_dec(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec_ref(v_a_161_);
return v_res_168_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_modifyArithState___redArg(lean_object* v_f_169_, lean_object* v_a_170_){
_start:
{
lean_object* v___x_172_; 
v___x_172_ = l_Lean_Meta_Sym_Arith_arithExt;
return l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_172_, v_f_169_, v_a_170_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_modifyArithState___redArg___boxed(lean_object* v_f_175_, lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
lean_object* v_res_178_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_modifyArithState___redArg(v_f_175_, v_a_176_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec(v_a_176_);
return v_res_178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_modifyArithState(lean_object* v_f_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = l_Lean_Meta_Sym_Arith_arithExt;
return l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_187_, v_f_179_, v_a_181_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_modifyArithState___boxed(lean_object* v_f_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_modifyArithState(v_f_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_);
v_res_198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_198_, 0, _res.v0);
}
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
lean_dec(v_a_194_);
lean_dec_ref(v_a_193_);
lean_dec(v_a_192_);
lean_dec_ref(v_a_191_);
return v_res_198_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getExpThreshold___redArg(lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
lean_object* v___y_202_; uint8_t v___y_203_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_199_, v_a_200_);
v___y_202_ = _res.v0;
v___y_203_ = _res.v1;
}
if (v___y_203_ == 0)
{
lean_object* v_exp_204_; uint8_t v_tag_205_; 
v_exp_204_ = lean_ctor_get(v___y_202_, 0);
lean_inc(v_exp_204_);
lean_dec(v___y_202_);
v_tag_205_ = 0;
struct lean_results_1 _res = {v_exp_204_, v_tag_205_};
return _res;
}
else
{
uint8_t v_tag_206_; 
v_tag_206_ = 1;
struct lean_results_1 _res = {v___y_202_, v_tag_206_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getExpThreshold___redArg___boxed(lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v_res_210_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getExpThreshold___redArg(v_a_207_, v_a_208_);
v_res_210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_210_, 0, _res.v0);
}
lean_dec_ref(v_a_208_);
lean_dec(v_a_207_);
return v_res_210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_getExpThreshold(lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
return l_Lean_Meta_Sym_Arith_getExpThreshold___redArg(v_a_212_, v_a_215_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getExpThreshold___boxed(lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_){
_start:
{
lean_object* v_res_227_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getExpThreshold(v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_);
v_res_227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_227_, 0, _res.v0);
}
lean_dec(v_a_225_);
lean_dec_ref(v_a_224_);
lean_dec(v_a_223_);
lean_dec_ref(v_a_222_);
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_setExpThreshold___redArg___lam__0(lean_object* v_exp_228_, lean_object* v_s_229_){
_start:
{
lean_object* v_rings_230_; lean_object* v_semirings_231_; lean_object* v_ncRings_232_; lean_object* v_ncSemirings_233_; lean_object* v_typeClassify_234_; lean_object* v_orders_235_; lean_object* v_typeOrderClassify_236_; lean_object* v_modules_237_; lean_object* v_typeModuleClassify_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_245_; 
v_rings_230_ = lean_ctor_get(v_s_229_, 1);
v_semirings_231_ = lean_ctor_get(v_s_229_, 2);
v_ncRings_232_ = lean_ctor_get(v_s_229_, 3);
v_ncSemirings_233_ = lean_ctor_get(v_s_229_, 4);
v_typeClassify_234_ = lean_ctor_get(v_s_229_, 5);
v_orders_235_ = lean_ctor_get(v_s_229_, 6);
v_typeOrderClassify_236_ = lean_ctor_get(v_s_229_, 7);
v_modules_237_ = lean_ctor_get(v_s_229_, 8);
v_typeModuleClassify_238_ = lean_ctor_get(v_s_229_, 9);
v_isSharedCheck_245_ = !lean_is_exclusive(v_s_229_);
if (v_isSharedCheck_245_ == 0)
{
lean_object* v_unused_246_; 
v_unused_246_ = lean_ctor_get(v_s_229_, 0);
lean_dec(v_unused_246_);
v___x_240_ = v_s_229_;
v_isShared_241_ = v_isSharedCheck_245_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_typeModuleClassify_238_);
lean_inc(v_modules_237_);
lean_inc(v_typeOrderClassify_236_);
lean_inc(v_orders_235_);
lean_inc(v_typeClassify_234_);
lean_inc(v_ncSemirings_233_);
lean_inc(v_ncRings_232_);
lean_inc(v_semirings_231_);
lean_inc(v_rings_230_);
lean_dec(v_s_229_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_245_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_243_; 
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 0, v_exp_228_);
v___x_243_ = v___x_240_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v_exp_228_);
lean_ctor_set(v_reuseFailAlloc_244_, 1, v_rings_230_);
lean_ctor_set(v_reuseFailAlloc_244_, 2, v_semirings_231_);
lean_ctor_set(v_reuseFailAlloc_244_, 3, v_ncRings_232_);
lean_ctor_set(v_reuseFailAlloc_244_, 4, v_ncSemirings_233_);
lean_ctor_set(v_reuseFailAlloc_244_, 5, v_typeClassify_234_);
lean_ctor_set(v_reuseFailAlloc_244_, 6, v_orders_235_);
lean_ctor_set(v_reuseFailAlloc_244_, 7, v_typeOrderClassify_236_);
lean_ctor_set(v_reuseFailAlloc_244_, 8, v_modules_237_);
lean_ctor_set(v_reuseFailAlloc_244_, 9, v_typeModuleClassify_238_);
v___x_243_ = v_reuseFailAlloc_244_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
return v___x_243_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_setExpThreshold___redArg(lean_object* v_exp_247_, lean_object* v_a_248_){
_start:
{
lean_object* v___f_250_; lean_object* v___x_251_; 
v___f_250_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_setExpThreshold___redArg___lam__0), 2, 1);
lean_closure_set(v___f_250_, 0, v_exp_247_);
v___x_251_ = l_Lean_Meta_Sym_Arith_arithExt;
return l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_251_, v___f_250_, v_a_248_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_setExpThreshold___redArg___boxed(lean_object* v_exp_254_, lean_object* v_a_255_, lean_object* v_a_256_){
_start:
{
lean_object* v_res_257_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_setExpThreshold___redArg(v_exp_254_, v_a_255_);
v_res_257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_257_, 0, _res.v0);
}
lean_dec(v_a_255_);
return v_res_257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_setExpThreshold(lean_object* v_exp_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_){
_start:
{
return l_Lean_Meta_Sym_Arith_setExpThreshold___redArg(v_exp_258_, v_a_260_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_setExpThreshold___boxed(lean_object* v_exp_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_){
_start:
{
lean_object* v_res_276_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_setExpThreshold(v_exp_268_, v_a_269_, v_a_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_);
v_res_276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_276_, 0, _res.v0);
}
lean_dec(v_a_274_);
lean_dec_ref(v_a_273_);
lean_dec(v_a_272_);
lean_dec_ref(v_a_271_);
lean_dec(v_a_270_);
lean_dec_ref(v_a_269_);
return v_res_276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_withExpThreshold___redArg(lean_object* v_exp_277_, lean_object* v_k_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_){
_start:
{
lean_object* v___y_286_; uint8_t v___y_287_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_280_, v_a_283_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
if (v___y_287_ == 0)
{
lean_object* v_exp_288_; lean_object* v___y_289_; uint8_t v___y_290_; 
v_exp_288_ = lean_ctor_get(v___y_286_, 0);
lean_inc(v_exp_288_);
lean_dec(v___y_286_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_setExpThreshold___redArg(v_exp_277_, v_a_280_);
v___y_289_ = _res.v0;
v___y_290_ = _res.v1;
}
if (v___y_290_ == 0)
{
lean_object* v_r_291_; 
lean_dec(v___y_289_);
lean_inc(v_a_284_);
lean_inc_ref(v_a_283_);
lean_inc(v_a_282_);
lean_inc_ref(v_a_281_);
lean_inc(v_a_280_);
lean_inc_ref(v_a_279_);
v_r_291_ = lean_apply_7(v_k_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, lean_box(0));
if (lean_ptr_tag(v_r_291_) == 0)
{
lean_object* v_a_292_; lean_object* v___y_293_; uint8_t v___y_294_; 
v_a_292_ = lean_ctor_get(v_r_291_, 0);
lean_inc(v_a_292_);
lean_dec_ref_known(v_r_291_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_setExpThreshold___redArg(v_exp_288_, v_a_280_);
v___y_293_ = _res.v0;
v___y_294_ = _res.v1;
}
if (v___y_294_ == 0)
{
uint8_t v_tag_295_; 
lean_dec(v___y_293_);
v_tag_295_ = 0;
struct lean_results_1 _res = {v_a_292_, v_tag_295_};
return _res;
}
else
{
uint8_t v_tag_296_; 
lean_dec(v_a_292_);
v_tag_296_ = 1;
struct lean_results_1 _res = {v___y_293_, v_tag_296_};
return _res;
}
}
else
{
lean_object* v_a_297_; lean_object* v___y_298_; uint8_t v___y_299_; 
v_a_297_ = lean_ctor_get(v_r_291_, 0);
lean_inc(v_a_297_);
lean_dec_ref_known(v_r_291_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_setExpThreshold___redArg(v_exp_288_, v_a_280_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
if (v___y_299_ == 0)
{
uint8_t v_tag_300_; 
lean_dec(v___y_298_);
v_tag_300_ = 1;
struct lean_results_1 _res = {v_a_297_, v_tag_300_};
return _res;
}
else
{
uint8_t v_tag_301_; 
lean_dec(v_a_297_);
v_tag_301_ = 1;
struct lean_results_1 _res = {v___y_298_, v_tag_301_};
return _res;
}
}
}
else
{
uint8_t v_tag_302_; 
lean_dec(v_exp_288_);
lean_dec_ref(v_k_278_);
v_tag_302_ = 1;
struct lean_results_1 _res = {v___y_289_, v_tag_302_};
return _res;
}
}
else
{
uint8_t v_tag_303_; 
lean_dec_ref(v_k_278_);
lean_dec(v_exp_277_);
v_tag_303_ = 1;
struct lean_results_1 _res = {v___y_286_, v_tag_303_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_withExpThreshold___redArg___boxed(lean_object* v_exp_304_, lean_object* v_k_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_){
_start:
{
lean_object* v_res_313_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_withExpThreshold___redArg(v_exp_304_, v_k_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
v_res_313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_313_, 0, _res.v0);
}
lean_dec(v_a_311_);
lean_dec_ref(v_a_310_);
lean_dec(v_a_309_);
lean_dec_ref(v_a_308_);
lean_dec(v_a_307_);
lean_dec_ref(v_a_306_);
return v_res_313_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_withExpThreshold(lean_object* v_00_u03b1_314_, lean_object* v_exp_315_, lean_object* v_k_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
return l_Lean_Meta_Sym_Arith_withExpThreshold___redArg(v_exp_315_, v_k_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_withExpThreshold___boxed(lean_object* v_00_u03b1_326_, lean_object* v_exp_327_, lean_object* v_k_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_){
_start:
{
lean_object* v_res_336_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_withExpThreshold(v_00_u03b1_326_, v_exp_327_, v_k_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_);
v_res_336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_336_, 0, _res.v0);
}
lean_dec(v_a_334_);
lean_dec_ref(v_a_333_);
lean_dec(v_a_332_);
lean_dec_ref(v_a_331_);
lean_dec(v_a_330_);
lean_dec_ref(v_a_329_);
return v_res_336_;
}
}
lean_object* runtime_initialize_Init_Grind_Ring_CommSemiringAdapter(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Ring_CommSemiringAdapter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default = _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default);
l_Lean_Meta_Sym_Arith_instInhabitedSemiring = _init_l_Lean_Meta_Sym_Arith_instInhabitedSemiring();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedSemiring);
l_Lean_Meta_Sym_Arith_instInhabitedRing_default = _init_l_Lean_Meta_Sym_Arith_instInhabitedRing_default();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedRing_default);
l_Lean_Meta_Sym_Arith_instInhabitedRing = _init_l_Lean_Meta_Sym_Arith_instInhabitedRing();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedRing);
l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default = _init_l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default);
l_Lean_Meta_Sym_Arith_instInhabitedCommRing = _init_l_Lean_Meta_Sym_Arith_instInhabitedCommRing();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedCommRing);
l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default = _init_l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default);
l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring = _init_l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring);
l_Lean_Meta_Sym_Arith_instInhabitedOrder_default = _init_l_Lean_Meta_Sym_Arith_instInhabitedOrder_default();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedOrder_default);
l_Lean_Meta_Sym_Arith_instInhabitedOrder = _init_l_Lean_Meta_Sym_Arith_instInhabitedOrder();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedOrder);
l_Lean_Meta_Sym_Arith_instInhabitedModule_default = _init_l_Lean_Meta_Sym_Arith_instInhabitedModule_default();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedModule_default);
l_Lean_Meta_Sym_Arith_instInhabitedModule = _init_l_Lean_Meta_Sym_Arith_instInhabitedModule();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedModule);
l_Lean_Meta_Sym_Arith_instInhabitedState_default = _init_l_Lean_Meta_Sym_Arith_instInhabitedState_default();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedState_default);
l_Lean_Meta_Sym_Arith_instInhabitedState = _init_l_Lean_Meta_Sym_Arith_instInhabitedState();
lean_mark_persistent(l_Lean_Meta_Sym_Arith_instInhabitedState);
res = l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Sym_Arith_arithExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Sym_Arith_arithExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Ring_CommSemiringAdapter(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Ring_CommSemiringAdapter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Arith_Types(builtin);
}
#ifdef __cplusplus
}
#endif
