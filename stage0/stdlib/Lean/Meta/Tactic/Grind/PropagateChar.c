// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.PropagateChar
// Imports: import Init.Grind.Propagator import Lean.Meta.LitValues public import Lean.Meta.Tactic.Grind.PropagatorAttr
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_getRootENode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getCharValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Lean_mkNatLit(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
extern lean_object* l_Lean_Nat_mkType;
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isCharLit(lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t l_Char_ofNat(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Meta_mkNumeral(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateCharToNatUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Char"};
static const lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_propagateCharToNatUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNat"};
static const lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharToNatUp___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 67, 155, 167, 151, 71, 146, 196)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharToNatUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__1_value),LEAN_SCALAR_PTR_LITERAL(200, 248, 141, 246, 182, 101, 131, 69)}};
static const lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateCharToNatUp___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__3;
static const lean_string_object l_Lean_Meta_Grind_propagateCharToNatUp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_propagateCharToNatUp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharToNatUp___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__4_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharToNatUp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__5_value),LEAN_SCALAR_PTR_LITERAL(157, 40, 198, 234, 16, 168, 79, 243)}};
static const lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateCharToNatUp___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__7;
static lean_once_cell_t l_Lean_Meta_Grind_propagateCharToNatUp___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__8;
static lean_once_cell_t l_Lean_Meta_Grind_propagateCharToNatUp___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__9;
static const lean_string_object l_Lean_Meta_Grind_propagateCharToNatUp___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharToNatUp___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__4_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharToNatUp___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__10_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__11_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateCharToNatUp___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateCharToNatUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharToNatUp___regBuiltin_Lean_Meta_Grind_propagateCharToNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_2780309645____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharToNatUp___regBuiltin_Lean_Meta_Grind_propagateCharToNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_2780309645____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateCharValUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "val"};
static const lean_object* l_Lean_Meta_Grind_propagateCharValUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharValUp___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharValUp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 67, 155, 167, 151, 71, 146, 196)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharValUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateCharValUp___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateCharValUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 121, 142, 57, 80, 29, 36, 131)}};
static const lean_object* l_Lean_Meta_Grind_propagateCharValUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharValUp___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_propagateCharValUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l_Lean_Meta_Grind_propagateCharValUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharValUp___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharValUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateCharValUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l_Lean_Meta_Grind_propagateCharValUp___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharValUp___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateCharValUp___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateCharValUp___closed__4;
static lean_once_cell_t l_Lean_Meta_Grind_propagateCharValUp___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateCharValUp___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateCharValUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCharValUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharValUp___regBuiltin_Lean_Meta_Grind_propagateCharValUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_3780693866____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharValUp___regBuiltin_Lean_Meta_Grind_propagateCharValUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_3780693866____hygCtx___hyg_9____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateCharOfNatUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_Grind_propagateCharOfNatUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharOfNatUp___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharOfNatUp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 67, 155, 167, 151, 71, 146, 196)}};
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharOfNatUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_propagateCharOfNatUp___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_propagateCharOfNatUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 51, 10, 169, 25, 67, 44, 251)}};
static const lean_object* l_Lean_Meta_Grind_propagateCharOfNatUp___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharOfNatUp___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateCharOfNatUp___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateCharOfNatUp___closed__2;
static const lean_ctor_object l_Lean_Meta_Grind_propagateCharOfNatUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_propagateCharToNatUp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 67, 155, 167, 151, 71, 146, 196)}};
static const lean_object* l_Lean_Meta_Grind_propagateCharOfNatUp___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_propagateCharOfNatUp___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateCharOfNatUp___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateCharOfNatUp___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateCharOfNatUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCharOfNatUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharOfNatUp___regBuiltin_Lean_Meta_Grind_propagateCharOfNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_1207922169____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharOfNatUp___regBuiltin_Lean_Meta_Grind_propagateCharOfNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_1207922169____hygCtx___hyg_9____boxed(lean_object*);
static lean_object* _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__3(void){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_6_ = lean_box(0);
v___x_7_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharToNatUp___closed__2));
v___x_8_ = l_Lean_mkConst(v___x_7_, v___x_6_);
return v___x_8_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__7(void){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_14_ = lean_unsigned_to_nat(1u);
v___x_15_ = l_Lean_Level_ofNat(v___x_14_);
return v___x_15_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__8(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_16_ = lean_box(0);
v___x_17_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharToNatUp___closed__7, &l_Lean_Meta_Grind_propagateCharToNatUp___closed__7_once, _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__7);
v___x_18_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_18_, 0, v___x_17_);
lean_ctor_set(v___x_18_, 1, v___x_16_);
return v___x_18_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__9(void){
_start:
{
lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_19_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharToNatUp___closed__8, &l_Lean_Meta_Grind_propagateCharToNatUp___closed__8_once, _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__8);
v___x_20_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharToNatUp___closed__6));
v___x_21_ = l_Lean_mkConst(v___x_20_, v___x_19_);
return v___x_21_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__12(void){
_start:
{
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_26_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharToNatUp___closed__8, &l_Lean_Meta_Grind_propagateCharToNatUp___closed__8_once, _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__8);
v___x_27_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharToNatUp___closed__11));
v___x_28_ = l_Lean_mkConst(v___x_27_, v___x_26_);
return v___x_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateCharToNatUp(lean_object* v_e_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
lean_object* v___x_44_; uint8_t v___x_45_; 
v___x_44_ = l_Lean_Expr_cleanupAnnotations(v_e_29_);
v___x_45_ = l_Lean_Expr_isApp(v___x_44_);
if (v___x_45_ == 0)
{
lean_dec_ref(v___x_44_);
lean_dec_ref(v_e_29_);
goto v___jp_41_;
}
else
{
lean_object* v___x_46_; lean_object* v___x_47_; uint8_t v___x_48_; 
v___x_46_ = l_Lean_Expr_appFnCleanup___redArg(v___x_44_);
v___x_47_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharToNatUp___closed__2));
v___x_48_ = l_Lean_Expr_isConstOf(v___x_46_, v___x_47_);
lean_dec_ref(v___x_46_);
if (v___x_48_ == 0)
{
lean_dec_ref(v___x_44_);
lean_dec_ref(v_e_29_);
goto v___jp_41_;
}
else
{
lean_object* v_arg_49_; lean_object* v___y_50_; uint8_t v___y_51_; 
v_arg_49_ = lean_ctor_get(v___x_44_, 1);
lean_inc_ref_n(v_arg_49_, 2);
lean_dec_ref(v___x_44_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v_arg_49_, v_a_30_, v_a_36_, v_a_37_, v_a_38_, v_a_39_);
v___y_50_ = _res.v0;
v___y_51_ = _res.v1;
}
if (v___y_51_ == 0)
{
lean_object* v_self_52_; lean_object* v___y_53_; uint8_t v___y_54_; 
v_self_52_ = lean_ctor_get(v___y_50_, 0);
lean_inc_ref_n(v_self_52_, 2);
lean_dec(v___y_50_);
{
struct lean_results_1 _res = l_Lean_Meta_getCharValue_x3f(v_self_52_, v_a_36_, v_a_37_, v_a_38_, v_a_39_);
v___y_53_ = _res.v0;
v___y_54_ = _res.v1;
}
if (v___y_54_ == 0)
{
if (lean_obj_tag(v___y_53_) == 1)
{
lean_object* v_val_55_; lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_89_; 
v_val_55_ = lean_ctor_get(v___y_53_, 0);
v_isSharedCheck_89_ = !lean_is_exclusive(v___y_53_);
if (v_isSharedCheck_89_ == 0)
{
v___x_57_ = v___y_53_;
v_isShared_58_ = v_isSharedCheck_89_;
goto v_resetjp_56_;
}
else
{
lean_inc(v_val_55_);
lean_dec(v___y_53_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_89_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
uint32_t v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___y_62_; uint8_t v___y_63_; 
v___x_59_ = lean_unbox_uint32(v_val_55_);
lean_dec(v_val_55_);
v___x_60_ = lean_uint32_to_nat(v___x_59_);
v___x_61_ = l_Lean_mkNatLit(v___x_60_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_61_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_);
v___y_62_ = _res.v0;
v___y_63_ = _res.v1;
}
if (v___y_63_ == 0)
{
lean_object* v___x_64_; 
lean_inc_ref(v_self_52_);
v___x_64_ = lean_grind_mk_eq_proof(v_arg_49_, v_self_52_, v_a_30_, v_a_31_, v_a_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_);
if (lean_ptr_tag(v___x_64_) == 0)
{
lean_object* v_a_65_; lean_object* v___x_66_; lean_object* v___y_67_; uint8_t v___y_68_; 
v_a_65_ = lean_ctor_get(v___x_64_, 0);
lean_inc(v_a_65_);
lean_dec_ref_known(v___x_64_, 1);
v___x_66_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharToNatUp___closed__3, &l_Lean_Meta_Grind_propagateCharToNatUp___closed__3_once, _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrArg(v___x_66_, v_a_65_, v_a_36_, v_a_37_, v_a_38_, v_a_39_);
v___y_67_ = _res.v0;
v___y_68_ = _res.v1;
}
if (v___y_68_ == 0)
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___y_75_; uint8_t v___y_76_; 
v___x_69_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharToNatUp___closed__9, &l_Lean_Meta_Grind_propagateCharToNatUp___closed__9_once, _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__9);
v___x_70_ = l_Lean_Nat_mkType;
v___x_71_ = l_Lean_Expr_app___override(v___x_66_, v_self_52_);
v___x_72_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharToNatUp___closed__12, &l_Lean_Meta_Grind_propagateCharToNatUp___closed__12_once, _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__12);
lean_inc_n(v___y_62_, 2);
v___x_73_ = l_Lean_mkAppB(v___x_72_, v___x_70_, v___y_62_);
lean_inc_ref(v_e_29_);
v___x_74_ = l_Lean_mkApp6(v___x_69_, v___x_70_, v_e_29_, v___x_71_, v___y_62_, v___y_67_, v___x_73_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_29_, v_a_30_);
v___y_75_ = _res.v0;
v___y_76_ = _res.v1;
}
if (v___y_76_ == 0)
{
lean_object* v___x_78_; 
lean_inc_ref(v_e_29_);
if (v_isShared_58_ == 0)
{
lean_ctor_set(v___x_57_, 0, v_e_29_);
v___x_78_ = v___x_57_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_e_29_);
v___x_78_ = v_reuseFailAlloc_83_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
lean_object* v___x_79_; 
lean_inc(v___y_62_);
v___x_79_ = lean_grind_internalize(v___y_62_, v___y_75_, v___x_78_, v_a_30_, v_a_31_, v_a_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_);
if (lean_ptr_tag(v___x_79_) == 0)
{
uint8_t v___x_80_; 
lean_dec_ref_known(v___x_79_, 1);
v___x_80_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_29_, v___y_62_, v___x_74_, v___x_80_, v_a_30_, v_a_32_, v_a_36_, v_a_37_, v_a_38_, v_a_39_);
}
else
{
lean_dec_ref(v___x_74_);
lean_dec(v___y_62_);
lean_dec_ref(v_e_29_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_79_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_79_);
lean_dec_ref(v___x_79_);
return _res;
}
}
}
else
{
uint8_t v_tag_84_; 
lean_dec_ref(v___x_74_);
lean_dec(v___y_62_);
lean_del_object(v___x_57_);
lean_dec_ref(v_e_29_);
v_tag_84_ = 1;
struct lean_results_1 _res = {v___y_75_, v_tag_84_};
return _res;
}
}
else
{
uint8_t v_tag_85_; 
lean_dec(v___y_62_);
lean_del_object(v___x_57_);
lean_dec_ref(v_self_52_);
lean_dec_ref(v_e_29_);
v_tag_85_ = 1;
struct lean_results_1 _res = {v___y_67_, v_tag_85_};
return _res;
}
}
else
{
lean_object* v_a_86_; uint8_t v_tag_87_; 
lean_dec(v___y_62_);
lean_del_object(v___x_57_);
lean_dec_ref(v_self_52_);
lean_dec_ref(v_e_29_);
v_a_86_ = lean_ctor_get(v___x_64_, 0);
lean_inc(v_a_86_);
lean_dec_ref_known(v___x_64_, 1);
v_tag_87_ = 1;
struct lean_results_1 _res = {v_a_86_, v_tag_87_};
return _res;
}
}
else
{
uint8_t v_tag_88_; 
lean_del_object(v___x_57_);
lean_dec_ref(v_self_52_);
lean_dec_ref(v_arg_49_);
lean_dec_ref(v_e_29_);
v_tag_88_ = 1;
struct lean_results_1 _res = {v___y_62_, v_tag_88_};
return _res;
}
}
}
else
{
lean_object* v___x_90_; uint8_t v_tag_91_; 
lean_dec(v___y_53_);
lean_dec_ref(v_self_52_);
lean_dec_ref(v_arg_49_);
lean_dec_ref(v_e_29_);
v___x_90_ = lean_box(0);
v_tag_91_ = 0;
struct lean_results_1 _res = {v___x_90_, v_tag_91_};
return _res;
}
}
else
{
uint8_t v_tag_92_; 
lean_dec_ref(v_self_52_);
lean_dec_ref(v_arg_49_);
lean_dec_ref(v_e_29_);
v_tag_92_ = 1;
struct lean_results_1 _res = {v___y_53_, v_tag_92_};
return _res;
}
}
else
{
uint8_t v_tag_93_; 
lean_dec_ref(v_arg_49_);
lean_dec_ref(v_e_29_);
v_tag_93_ = 1;
struct lean_results_1 _res = {v___y_50_, v_tag_93_};
return _res;
}
}
}
v___jp_41_:
{
lean_object* v___x_42_; uint8_t v_tag_43_; 
v___x_42_ = lean_box(0);
v_tag_43_ = 0;
struct lean_results_1 _res = {v___x_42_, v_tag_43_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCharToNatUp___boxed(lean_object* v_e_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_){
_start:
{
lean_object* v_res_106_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateCharToNatUp(v_e_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_);
v_res_106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_106_, 0, _res.v0);
}
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
lean_dec(v_a_102_);
lean_dec_ref(v_a_101_);
lean_dec(v_a_100_);
lean_dec_ref(v_a_99_);
lean_dec(v_a_98_);
lean_dec_ref(v_a_97_);
lean_dec(v_a_96_);
lean_dec(v_a_95_);
return v_res_106_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharToNatUp___regBuiltin_Lean_Meta_Grind_propagateCharToNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_2780309645____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_108_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharToNatUp___closed__2));
v___x_109_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateCharToNatUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_108_, v___x_109_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharToNatUp___regBuiltin_Lean_Meta_Grind_propagateCharToNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_2780309645____hygCtx___hyg_9____boxed(lean_object* v_a_112_){
_start:
{
lean_object* v_res_113_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharToNatUp___regBuiltin_Lean_Meta_Grind_propagateCharToNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_2780309645____hygCtx___hyg_9_();
v_res_113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_113_, 0, _res.v0);
}
return v_res_113_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateCharValUp___closed__4(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_121_ = lean_box(0);
v___x_122_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharValUp___closed__3));
v___x_123_ = l_Lean_mkConst(v___x_122_, v___x_121_);
return v___x_123_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateCharValUp___closed__5(void){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_124_ = lean_box(0);
v___x_125_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharValUp___closed__1));
v___x_126_ = l_Lean_mkConst(v___x_125_, v___x_124_);
return v___x_126_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateCharValUp(lean_object* v_e_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_142_ = l_Lean_Expr_cleanupAnnotations(v_e_127_);
v___x_143_ = l_Lean_Expr_isApp(v___x_142_);
if (v___x_143_ == 0)
{
lean_dec_ref(v___x_142_);
lean_dec_ref(v_e_127_);
goto v___jp_139_;
}
else
{
lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v___x_144_ = l_Lean_Expr_appFnCleanup___redArg(v___x_142_);
v___x_145_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharValUp___closed__1));
v___x_146_ = l_Lean_Expr_isConstOf(v___x_144_, v___x_145_);
lean_dec_ref(v___x_144_);
if (v___x_146_ == 0)
{
lean_dec_ref(v___x_142_);
lean_dec_ref(v_e_127_);
goto v___jp_139_;
}
else
{
lean_object* v_arg_147_; lean_object* v___y_148_; uint8_t v___y_149_; 
v_arg_147_ = lean_ctor_get(v___x_142_, 1);
lean_inc_ref_n(v_arg_147_, 2);
lean_dec_ref(v___x_142_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v_arg_147_, v_a_128_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
v___y_148_ = _res.v0;
v___y_149_ = _res.v1;
}
if (v___y_149_ == 0)
{
lean_object* v_self_150_; lean_object* v___y_151_; uint8_t v___y_152_; 
v_self_150_ = lean_ctor_get(v___y_148_, 0);
lean_inc_ref_n(v_self_150_, 2);
lean_dec(v___y_148_);
{
struct lean_results_1 _res = l_Lean_Meta_getCharValue_x3f(v_self_150_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
v___y_151_ = _res.v0;
v___y_152_ = _res.v1;
}
if (v___y_152_ == 0)
{
if (lean_obj_tag(v___y_151_) == 1)
{
lean_object* v_val_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_189_; 
v_val_153_ = lean_ctor_get(v___y_151_, 0);
v_isSharedCheck_189_ = !lean_is_exclusive(v___y_151_);
if (v_isSharedCheck_189_ == 0)
{
v___x_155_ = v___y_151_;
v_isShared_156_ = v_isSharedCheck_189_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_val_153_);
lean_dec(v___y_151_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_189_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_157_; uint32_t v___x_158_; lean_object* v___x_159_; lean_object* v___y_160_; uint8_t v___y_161_; 
v___x_157_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharValUp___closed__4, &l_Lean_Meta_Grind_propagateCharValUp___closed__4_once, _init_l_Lean_Meta_Grind_propagateCharValUp___closed__4);
v___x_158_ = lean_unbox_uint32(v_val_153_);
lean_dec(v_val_153_);
v___x_159_ = lean_uint32_to_nat(v___x_158_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNumeral(v___x_157_, v___x_159_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
v___y_160_ = _res.v0;
v___y_161_ = _res.v1;
}
if (v___y_161_ == 0)
{
lean_object* v___y_162_; uint8_t v___y_163_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_160_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
v___y_162_ = _res.v0;
v___y_163_ = _res.v1;
}
if (v___y_163_ == 0)
{
lean_object* v___x_164_; 
lean_inc_ref(v_self_150_);
v___x_164_ = lean_grind_mk_eq_proof(v_arg_147_, v_self_150_, v_a_128_, v_a_129_, v_a_130_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
if (lean_ptr_tag(v___x_164_) == 0)
{
lean_object* v_a_165_; lean_object* v___x_166_; lean_object* v___y_167_; uint8_t v___y_168_; 
v_a_165_ = lean_ctor_get(v___x_164_, 0);
lean_inc(v_a_165_);
lean_dec_ref_known(v___x_164_, 1);
v___x_166_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharValUp___closed__5, &l_Lean_Meta_Grind_propagateCharValUp___closed__5_once, _init_l_Lean_Meta_Grind_propagateCharValUp___closed__5);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrArg(v___x_166_, v_a_165_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
v___y_167_ = _res.v0;
v___y_168_ = _res.v1;
}
if (v___y_168_ == 0)
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___y_174_; uint8_t v___y_175_; 
v___x_169_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharToNatUp___closed__9, &l_Lean_Meta_Grind_propagateCharToNatUp___closed__9_once, _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__9);
v___x_170_ = l_Lean_Expr_app___override(v___x_166_, v_self_150_);
v___x_171_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharToNatUp___closed__12, &l_Lean_Meta_Grind_propagateCharToNatUp___closed__12_once, _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__12);
lean_inc_n(v___y_162_, 2);
v___x_172_ = l_Lean_mkAppB(v___x_171_, v___x_157_, v___y_162_);
lean_inc_ref(v_e_127_);
v___x_173_ = l_Lean_mkApp6(v___x_169_, v___x_157_, v_e_127_, v___x_170_, v___y_162_, v___y_167_, v___x_172_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_127_, v_a_128_);
v___y_174_ = _res.v0;
v___y_175_ = _res.v1;
}
if (v___y_175_ == 0)
{
lean_object* v___x_177_; 
lean_inc_ref(v_e_127_);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 0, v_e_127_);
v___x_177_ = v___x_155_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v_e_127_);
v___x_177_ = v_reuseFailAlloc_182_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
lean_object* v___x_178_; 
lean_inc(v___y_162_);
v___x_178_ = lean_grind_internalize(v___y_162_, v___y_174_, v___x_177_, v_a_128_, v_a_129_, v_a_130_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
if (lean_ptr_tag(v___x_178_) == 0)
{
uint8_t v___x_179_; 
lean_dec_ref_known(v___x_178_, 1);
v___x_179_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_127_, v___y_162_, v___x_173_, v___x_179_, v_a_128_, v_a_130_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
}
else
{
lean_dec_ref(v___x_173_);
lean_dec(v___y_162_);
lean_dec_ref(v_e_127_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_178_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_178_);
lean_dec_ref(v___x_178_);
return _res;
}
}
}
else
{
uint8_t v_tag_183_; 
lean_dec_ref(v___x_173_);
lean_dec(v___y_162_);
lean_del_object(v___x_155_);
lean_dec_ref(v_e_127_);
v_tag_183_ = 1;
struct lean_results_1 _res = {v___y_174_, v_tag_183_};
return _res;
}
}
else
{
uint8_t v_tag_184_; 
lean_dec(v___y_162_);
lean_del_object(v___x_155_);
lean_dec_ref(v_self_150_);
lean_dec_ref(v_e_127_);
v_tag_184_ = 1;
struct lean_results_1 _res = {v___y_167_, v_tag_184_};
return _res;
}
}
else
{
lean_object* v_a_185_; uint8_t v_tag_186_; 
lean_dec(v___y_162_);
lean_del_object(v___x_155_);
lean_dec_ref(v_self_150_);
lean_dec_ref(v_e_127_);
v_a_185_ = lean_ctor_get(v___x_164_, 0);
lean_inc(v_a_185_);
lean_dec_ref_known(v___x_164_, 1);
v_tag_186_ = 1;
struct lean_results_1 _res = {v_a_185_, v_tag_186_};
return _res;
}
}
else
{
uint8_t v_tag_187_; 
lean_del_object(v___x_155_);
lean_dec_ref(v_self_150_);
lean_dec_ref(v_arg_147_);
lean_dec_ref(v_e_127_);
v_tag_187_ = 1;
struct lean_results_1 _res = {v___y_162_, v_tag_187_};
return _res;
}
}
else
{
uint8_t v_tag_188_; 
lean_del_object(v___x_155_);
lean_dec_ref(v_self_150_);
lean_dec_ref(v_arg_147_);
lean_dec_ref(v_e_127_);
v_tag_188_ = 1;
struct lean_results_1 _res = {v___y_160_, v_tag_188_};
return _res;
}
}
}
else
{
lean_object* v___x_190_; uint8_t v_tag_191_; 
lean_dec(v___y_151_);
lean_dec_ref(v_self_150_);
lean_dec_ref(v_arg_147_);
lean_dec_ref(v_e_127_);
v___x_190_ = lean_box(0);
v_tag_191_ = 0;
struct lean_results_1 _res = {v___x_190_, v_tag_191_};
return _res;
}
}
else
{
uint8_t v_tag_192_; 
lean_dec_ref(v_self_150_);
lean_dec_ref(v_arg_147_);
lean_dec_ref(v_e_127_);
v_tag_192_ = 1;
struct lean_results_1 _res = {v___y_151_, v_tag_192_};
return _res;
}
}
else
{
uint8_t v_tag_193_; 
lean_dec_ref(v_arg_147_);
lean_dec_ref(v_e_127_);
v_tag_193_ = 1;
struct lean_results_1 _res = {v___y_148_, v_tag_193_};
return _res;
}
}
}
v___jp_139_:
{
lean_object* v___x_140_; uint8_t v_tag_141_; 
v___x_140_ = lean_box(0);
v_tag_141_ = 0;
struct lean_results_1 _res = {v___x_140_, v_tag_141_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCharValUp___boxed(lean_object* v_e_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateCharValUp(v_e_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_, v_a_203_, v_a_204_);
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
lean_dec(v_a_204_);
lean_dec_ref(v_a_203_);
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec(v_a_196_);
lean_dec(v_a_195_);
return v_res_206_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharValUp___regBuiltin_Lean_Meta_Grind_propagateCharValUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_3780693866____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_208_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharValUp___closed__1));
v___x_209_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateCharValUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_208_, v___x_209_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharValUp___regBuiltin_Lean_Meta_Grind_propagateCharValUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_3780693866____hygCtx___hyg_9____boxed(lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharValUp___regBuiltin_Lean_Meta_Grind_propagateCharValUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_3780693866____hygCtx___hyg_9_();
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
return v_res_213_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateCharOfNatUp___closed__2(void){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_218_ = lean_box(0);
v___x_219_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharOfNatUp___closed__1));
v___x_220_ = l_Lean_mkConst(v___x_219_, v___x_218_);
return v___x_220_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateCharOfNatUp___closed__4(void){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_223_ = lean_box(0);
v___x_224_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharOfNatUp___closed__3));
v___x_225_ = l_Lean_mkConst(v___x_224_, v___x_223_);
return v___x_225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateCharOfNatUp(lean_object* v_e_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_){
_start:
{
lean_object* v___x_241_; uint8_t v___x_242_; 
v___x_241_ = l_Lean_Expr_cleanupAnnotations(v_e_226_);
v___x_242_ = l_Lean_Expr_isApp(v___x_241_);
if (v___x_242_ == 0)
{
lean_dec_ref(v___x_241_);
lean_dec_ref(v_e_226_);
goto v___jp_238_;
}
else
{
lean_object* v___x_243_; lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_243_ = l_Lean_Expr_appFnCleanup___redArg(v___x_241_);
v___x_244_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharOfNatUp___closed__1));
v___x_245_ = l_Lean_Expr_isConstOf(v___x_243_, v___x_244_);
lean_dec_ref(v___x_243_);
if (v___x_245_ == 0)
{
lean_dec_ref(v___x_241_);
lean_dec_ref(v_e_226_);
goto v___jp_238_;
}
else
{
uint8_t v___x_246_; 
v___x_246_ = l_Lean_Expr_isCharLit(v_e_226_);
if (v___x_246_ == 0)
{
lean_object* v_arg_247_; lean_object* v___y_248_; uint8_t v___y_249_; 
v_arg_247_ = lean_ctor_get(v___x_241_, 1);
lean_inc_ref_n(v_arg_247_, 2);
lean_dec_ref(v___x_241_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v_arg_247_, v_a_227_, v_a_233_, v_a_234_, v_a_235_, v_a_236_);
v___y_248_ = _res.v0;
v___y_249_ = _res.v1;
}
if (v___y_249_ == 0)
{
lean_object* v_self_250_; lean_object* v___y_251_; uint8_t v___y_252_; 
v_self_250_ = lean_ctor_get(v___y_248_, 0);
lean_inc_ref(v_self_250_);
lean_dec(v___y_248_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_self_250_, v_a_233_, v_a_234_, v_a_235_, v_a_236_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
if (v___y_252_ == 0)
{
if (lean_obj_tag(v___y_251_) == 1)
{
lean_object* v_val_253_; lean_object* v___x_255_; uint8_t v_isShared_256_; uint8_t v_isSharedCheck_287_; 
v_val_253_ = lean_ctor_get(v___y_251_, 0);
v_isSharedCheck_287_ = !lean_is_exclusive(v___y_251_);
if (v_isSharedCheck_287_ == 0)
{
v___x_255_ = v___y_251_;
v_isShared_256_ = v_isSharedCheck_287_;
goto v_resetjp_254_;
}
else
{
lean_inc(v_val_253_);
lean_dec(v___y_251_);
v___x_255_ = lean_box(0);
v_isShared_256_ = v_isSharedCheck_287_;
goto v_resetjp_254_;
}
v_resetjp_254_:
{
uint32_t v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___y_262_; uint8_t v___y_263_; 
v___x_257_ = l_Char_ofNat(v_val_253_);
lean_dec(v_val_253_);
v___x_258_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharOfNatUp___closed__2, &l_Lean_Meta_Grind_propagateCharOfNatUp___closed__2_once, _init_l_Lean_Meta_Grind_propagateCharOfNatUp___closed__2);
v___x_259_ = lean_uint32_to_nat(v___x_257_);
v___x_260_ = l_Lean_mkRawNatLit(v___x_259_);
v___x_261_ = l_Lean_Expr_app___override(v___x_258_, v___x_260_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_261_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_);
v___y_262_ = _res.v0;
v___y_263_ = _res.v1;
}
if (v___y_263_ == 0)
{
lean_object* v___x_264_; 
lean_inc_ref(v_self_250_);
v___x_264_ = lean_grind_mk_eq_proof(v_arg_247_, v_self_250_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_);
if (lean_ptr_tag(v___x_264_) == 0)
{
lean_object* v_a_265_; lean_object* v___y_266_; uint8_t v___y_267_; 
v_a_265_ = lean_ctor_get(v___x_264_, 0);
lean_inc(v_a_265_);
lean_dec_ref_known(v___x_264_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrArg(v___x_258_, v_a_265_, v_a_233_, v_a_234_, v_a_235_, v_a_236_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___y_274_; uint8_t v___y_275_; 
v___x_268_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharToNatUp___closed__9, &l_Lean_Meta_Grind_propagateCharToNatUp___closed__9_once, _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__9);
v___x_269_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharOfNatUp___closed__4, &l_Lean_Meta_Grind_propagateCharOfNatUp___closed__4_once, _init_l_Lean_Meta_Grind_propagateCharOfNatUp___closed__4);
v___x_270_ = l_Lean_Expr_app___override(v___x_258_, v_self_250_);
v___x_271_ = lean_obj_once(&l_Lean_Meta_Grind_propagateCharToNatUp___closed__12, &l_Lean_Meta_Grind_propagateCharToNatUp___closed__12_once, _init_l_Lean_Meta_Grind_propagateCharToNatUp___closed__12);
lean_inc_n(v___y_262_, 2);
v___x_272_ = l_Lean_mkAppB(v___x_271_, v___x_269_, v___y_262_);
lean_inc_ref(v_e_226_);
v___x_273_ = l_Lean_mkApp6(v___x_268_, v___x_269_, v_e_226_, v___x_270_, v___y_262_, v___y_266_, v___x_272_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_226_, v_a_227_);
v___y_274_ = _res.v0;
v___y_275_ = _res.v1;
}
if (v___y_275_ == 0)
{
lean_object* v___x_277_; 
lean_inc_ref(v_e_226_);
if (v_isShared_256_ == 0)
{
lean_ctor_set(v___x_255_, 0, v_e_226_);
v___x_277_ = v___x_255_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v_e_226_);
v___x_277_ = v_reuseFailAlloc_281_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
lean_object* v___x_278_; 
lean_inc(v___y_262_);
v___x_278_ = lean_grind_internalize(v___y_262_, v___y_274_, v___x_277_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_);
if (lean_ptr_tag(v___x_278_) == 0)
{
lean_dec_ref_known(v___x_278_, 1);
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_226_, v___y_262_, v___x_273_, v___x_246_, v_a_227_, v_a_229_, v_a_233_, v_a_234_, v_a_235_, v_a_236_);
}
else
{
lean_dec_ref(v___x_273_);
lean_dec(v___y_262_);
lean_dec_ref(v_e_226_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_278_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_278_);
lean_dec_ref(v___x_278_);
return _res;
}
}
}
else
{
uint8_t v_tag_282_; 
lean_dec_ref(v___x_273_);
lean_dec(v___y_262_);
lean_del_object(v___x_255_);
lean_dec_ref(v_e_226_);
v_tag_282_ = 1;
struct lean_results_1 _res = {v___y_274_, v_tag_282_};
return _res;
}
}
else
{
uint8_t v_tag_283_; 
lean_dec(v___y_262_);
lean_del_object(v___x_255_);
lean_dec_ref(v_self_250_);
lean_dec_ref(v_e_226_);
v_tag_283_ = 1;
struct lean_results_1 _res = {v___y_266_, v_tag_283_};
return _res;
}
}
else
{
lean_object* v_a_284_; uint8_t v_tag_285_; 
lean_dec(v___y_262_);
lean_del_object(v___x_255_);
lean_dec_ref(v_self_250_);
lean_dec_ref(v_e_226_);
v_a_284_ = lean_ctor_get(v___x_264_, 0);
lean_inc(v_a_284_);
lean_dec_ref_known(v___x_264_, 1);
v_tag_285_ = 1;
struct lean_results_1 _res = {v_a_284_, v_tag_285_};
return _res;
}
}
else
{
uint8_t v_tag_286_; 
lean_del_object(v___x_255_);
lean_dec_ref(v_self_250_);
lean_dec_ref(v_arg_247_);
lean_dec_ref(v_e_226_);
v_tag_286_ = 1;
struct lean_results_1 _res = {v___y_262_, v_tag_286_};
return _res;
}
}
}
else
{
lean_object* v___x_288_; uint8_t v_tag_289_; 
lean_dec(v___y_251_);
lean_dec_ref(v_self_250_);
lean_dec_ref(v_arg_247_);
lean_dec_ref(v_e_226_);
v___x_288_ = lean_box(0);
v_tag_289_ = 0;
struct lean_results_1 _res = {v___x_288_, v_tag_289_};
return _res;
}
}
else
{
uint8_t v_tag_290_; 
lean_dec_ref(v_self_250_);
lean_dec_ref(v_arg_247_);
lean_dec_ref(v_e_226_);
v_tag_290_ = 1;
struct lean_results_1 _res = {v___y_251_, v_tag_290_};
return _res;
}
}
else
{
uint8_t v_tag_291_; 
lean_dec_ref(v_arg_247_);
lean_dec_ref(v_e_226_);
v_tag_291_ = 1;
struct lean_results_1 _res = {v___y_248_, v_tag_291_};
return _res;
}
}
else
{
lean_object* v___x_292_; uint8_t v_tag_293_; 
lean_dec_ref(v___x_241_);
lean_dec_ref(v_e_226_);
v___x_292_ = lean_box(0);
v_tag_293_ = 0;
struct lean_results_1 _res = {v___x_292_, v_tag_293_};
return _res;
}
}
}
v___jp_238_:
{
lean_object* v___x_239_; uint8_t v_tag_240_; 
v___x_239_ = lean_box(0);
v_tag_240_ = 0;
struct lean_results_1 _res = {v___x_239_, v_tag_240_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateCharOfNatUp___boxed(lean_object* v_e_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_){
_start:
{
lean_object* v_res_306_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateCharOfNatUp(v_e_294_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_, v_a_300_, v_a_301_, v_a_302_, v_a_303_, v_a_304_);
v_res_306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_306_, 0, _res.v0);
}
lean_dec(v_a_304_);
lean_dec_ref(v_a_303_);
lean_dec(v_a_302_);
lean_dec_ref(v_a_301_);
lean_dec(v_a_300_);
lean_dec_ref(v_a_299_);
lean_dec(v_a_298_);
lean_dec_ref(v_a_297_);
lean_dec(v_a_296_);
lean_dec(v_a_295_);
return v_res_306_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharOfNatUp___regBuiltin_Lean_Meta_Grind_propagateCharOfNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_1207922169____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_308_ = ((lean_object*)(l_Lean_Meta_Grind_propagateCharOfNatUp___closed__1));
v___x_309_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateCharOfNatUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_308_, v___x_309_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharOfNatUp___regBuiltin_Lean_Meta_Grind_propagateCharOfNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_1207922169____hygCtx___hyg_9____boxed(lean_object* v_a_312_){
_start:
{
lean_object* v_res_313_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharOfNatUp___regBuiltin_Lean_Meta_Grind_propagateCharOfNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_1207922169____hygCtx___hyg_9_();
v_res_313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_313_, 0, _res.v0);
}
return v_res_313_;
}
}
lean_object* runtime_initialize_Init_Grind_Propagator(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_LitValues(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PropagateChar(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharToNatUp___regBuiltin_Lean_Meta_Grind_propagateCharToNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_2780309645____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharValUp___regBuiltin_Lean_Meta_Grind_propagateCharValUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_3780693866____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_PropagateChar_0__Lean_Meta_Grind_propagateCharOfNatUp___regBuiltin_Lean_Meta_Grind_propagateCharOfNatUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateChar_1207922169____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_PropagateChar(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Propagator(uint8_t builtin);
lean_object* initialize_Lean_Meta_LitValues(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_PropagateChar(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PropagateChar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_PropagateChar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_PropagateChar(builtin);
}
#ifdef __cplusplus
}
#endif
