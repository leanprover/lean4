// Lean compiler output
// Module: Init.Data.Ord.Basic
// Imports: import Init.ByCases import Init.Ext public import Init.PropLemmas public import Init.Data.Char.Basic import Init.Classical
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
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_Ordering_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Ordering_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ordering_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ordering_lt_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_lt_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_lt_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ordering_lt_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ordering_eq_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_eq_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_eq_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ordering_eq_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ordering_gt_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_gt_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_gt_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ordering_gt_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instInhabitedOrdering_default;
LEAN_EXPORT uint8_t l_instInhabitedOrdering;
LEAN_EXPORT uint8_t l_Ordering_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqOrdering(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_instDecidableEqOrdering___boxed(lean_object*, lean_object*);
static const lean_string_object l_instReprOrdering_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Ordering.lt"};
static const lean_object* l_instReprOrdering_repr___closed__0 = (const lean_object*)&l_instReprOrdering_repr___closed__0_value;
static const lean_ctor_object l_instReprOrdering_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_instReprOrdering_repr___closed__0_value)}};
static const lean_object* l_instReprOrdering_repr___closed__1 = (const lean_object*)&l_instReprOrdering_repr___closed__1_value;
static const lean_string_object l_instReprOrdering_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Ordering.eq"};
static const lean_object* l_instReprOrdering_repr___closed__2 = (const lean_object*)&l_instReprOrdering_repr___closed__2_value;
static const lean_ctor_object l_instReprOrdering_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_instReprOrdering_repr___closed__2_value)}};
static const lean_object* l_instReprOrdering_repr___closed__3 = (const lean_object*)&l_instReprOrdering_repr___closed__3_value;
static const lean_string_object l_instReprOrdering_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Ordering.gt"};
static const lean_object* l_instReprOrdering_repr___closed__4 = (const lean_object*)&l_instReprOrdering_repr___closed__4_value;
static const lean_ctor_object l_instReprOrdering_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_instReprOrdering_repr___closed__4_value)}};
static const lean_object* l_instReprOrdering_repr___closed__5 = (const lean_object*)&l_instReprOrdering_repr___closed__5_value;
static lean_once_cell_t l_instReprOrdering_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_instReprOrdering_repr___closed__6;
static lean_once_cell_t l_instReprOrdering_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_instReprOrdering_repr___closed__7;
LEAN_EXPORT lean_object* l_instReprOrdering_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_instReprOrdering_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instReprOrdering___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instReprOrdering_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instReprOrdering___closed__0 = (const lean_object*)&l_instReprOrdering___closed__0_value;
LEAN_EXPORT const lean_object* l_instReprOrdering = (const lean_object*)&l_instReprOrdering___closed__0_value;
LEAN_EXPORT uint8_t l_Ordering_swap(uint8_t);
LEAN_EXPORT lean_object* l_Ordering_swap___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Ordering_isEq(uint8_t);
LEAN_EXPORT lean_object* l_Ordering_isEq___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Ordering_isNe(uint8_t);
LEAN_EXPORT lean_object* l_Ordering_isNe___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Ordering_isLE(uint8_t);
LEAN_EXPORT lean_object* l_Ordering_isLE___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Ordering_isLT(uint8_t);
LEAN_EXPORT lean_object* l_Ordering_isLT___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Ordering_isGT(uint8_t);
LEAN_EXPORT lean_object* l_Ordering_isGT___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Ordering_isGE(uint8_t);
LEAN_EXPORT lean_object* l_Ordering_isGE___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Ordering_instDecidableForallOfDecidablePred___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_instDecidableForallOfDecidablePred___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Ordering_instDecidableForallOfDecidablePred(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ordering_instDecidableForallOfDecidablePred___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Ordering_instDecidableExistsOfDecidablePred___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Ordering_instDecidableExistsOfDecidablePred___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Ordering_instDecidableExistsOfDecidablePred(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ordering_instDecidableExistsOfDecidablePred___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_compareOfLessAndEq___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_compareOfLessAndEq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_compareOfLessAndEq(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_compareOfLessAndEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_compareOfLessAndBEq___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_compareOfLessAndBEq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_compareOfLessAndBEq(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_compareOfLessAndBEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_compareLex___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_compareLex___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_compareLex(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_compareLex___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_compareOn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_compareOn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_compareOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_compareOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instOrdNat___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instOrdNat___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instOrdNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instOrdNat___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instOrdNat___closed__0 = (const lean_object*)&l_instOrdNat___closed__0_value;
LEAN_EXPORT const lean_object* l_instOrdNat = (const lean_object*)&l_instOrdNat___closed__0_value;
LEAN_EXPORT uint8_t l_instOrdInt___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instOrdInt___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instOrdInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instOrdInt___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instOrdInt___closed__0 = (const lean_object*)&l_instOrdInt___closed__0_value;
LEAN_EXPORT const lean_object* l_instOrdInt = (const lean_object*)&l_instOrdInt___closed__0_value;
LEAN_EXPORT uint8_t l_instOrdBool___lam__0(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_instOrdBool___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instOrdBool___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instOrdBool___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instOrdBool___closed__0 = (const lean_object*)&l_instOrdBool___closed__0_value;
LEAN_EXPORT const lean_object* l_instOrdBool = (const lean_object*)&l_instOrdBool___closed__0_value;
LEAN_EXPORT lean_object* l_instOrdFin___redArg();
LEAN_EXPORT lean_object* l_instOrdFin___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_instOrdFin(lean_object*);
LEAN_EXPORT lean_object* l_instOrdFin___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instOrdChar___lam__0(uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_instOrdChar___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instOrdChar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instOrdChar___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instOrdChar___closed__0 = (const lean_object*)&l_instOrdChar___closed__0_value;
LEAN_EXPORT const lean_object* l_instOrdChar = (const lean_object*)&l_instOrdChar___closed__0_value;
LEAN_EXPORT lean_object* l_instOrdBitVec___redArg();
LEAN_EXPORT lean_object* l_instOrdBitVec___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_instOrdBitVec(lean_object*);
LEAN_EXPORT lean_object* l_instOrdBitVec___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instOrdOption___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instOrdOption___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instOrdOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instOrdOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instOrdOrdering___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_instOrdOrdering___lam__0___boxed(lean_object*);
static const lean_closure_object l_instOrdOrdering___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instOrdOrdering___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instOrdOrdering___closed__0 = (const lean_object*)&l_instOrdOrdering___closed__0_value;
static const lean_closure_object l_instOrdOrdering___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_compareOn___boxed, .m_arity = 6, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_instOrdNat___closed__0_value),((lean_object*)&l_instOrdOrdering___closed__0_value)} };
static const lean_object* l_instOrdOrdering___closed__1 = (const lean_object*)&l_instOrdOrdering___closed__1_value;
LEAN_EXPORT const lean_object* l_instOrdOrdering = (const lean_object*)&l_instOrdOrdering___closed__1_value;
LEAN_EXPORT uint8_t l_List_compareLex___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_compareLex___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_compareLex(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_compareLex___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instOrd___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_instOrd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_lexOrd___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_lexOrd___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_lexOrd___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_lexOrd___redArg___lam__1___boxed(lean_object*);
static const lean_closure_object l_lexOrd___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_lexOrd___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_lexOrd___redArg___closed__0 = (const lean_object*)&l_lexOrd___redArg___closed__0_value;
static const lean_closure_object l_lexOrd___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_lexOrd___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_lexOrd___redArg___closed__1 = (const lean_object*)&l_lexOrd___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_lexOrd___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_lexOrd(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_beqOfOrd___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_beqOfOrd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_beqOfOrd___redArg(lean_object*);
LEAN_EXPORT lean_object* l_beqOfOrd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ltOfOrd___redArg();
LEAN_EXPORT lean_object* l_ltOfOrd___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ltOfOrd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ltOfOrd___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableRelLt___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instDecidableRelLt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableRelLt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instDecidableRelLt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_leOfOrd___redArg();
LEAN_EXPORT lean_object* l_leOfOrd___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_leOfOrd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_leOfOrd___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableRelLe___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instDecidableRelLe___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableRelLe(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instDecidableRelLe___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_toBEq___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Ord_toBEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_toLT___redArg();
LEAN_EXPORT lean_object* l_Ord_toLT___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Ord_toLT(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_toLT___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_toLE___redArg();
LEAN_EXPORT lean_object* l_Ord_toLE___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Ord_toLE(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_toLE___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Ord_opposite___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_opposite___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_opposite___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Ord_opposite(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_on___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_on(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_lex___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_lex(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_lex_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ord_lex_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Ordering_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Ordering_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Ordering_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Ordering_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Ordering_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Ordering_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Ordering_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Ordering_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Ordering_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Ordering_lt_elim___redArg(lean_object* v_lt_22_){
_start:
{
lean_inc(v_lt_22_);
return v_lt_22_;
}
}
LEAN_EXPORT lean_object* l_Ordering_lt_elim___redArg___boxed(lean_object* v_lt_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Ordering_lt_elim___redArg(v_lt_23_);
lean_dec(v_lt_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Ordering_lt_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_lt_28_){
_start:
{
lean_inc(v_lt_28_);
return v_lt_28_;
}
}
LEAN_EXPORT lean_object* l_Ordering_lt_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_lt_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Ordering_lt_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_lt_32_);
lean_dec(v_lt_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Ordering_eq_elim___redArg(lean_object* v_eq_35_){
_start:
{
lean_inc(v_eq_35_);
return v_eq_35_;
}
}
LEAN_EXPORT lean_object* l_Ordering_eq_elim___redArg___boxed(lean_object* v_eq_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Ordering_eq_elim___redArg(v_eq_36_);
lean_dec(v_eq_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Ordering_eq_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_eq_41_){
_start:
{
lean_inc(v_eq_41_);
return v_eq_41_;
}
}
LEAN_EXPORT lean_object* l_Ordering_eq_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_eq_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Ordering_eq_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_eq_45_);
lean_dec(v_eq_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Ordering_gt_elim___redArg(lean_object* v_gt_48_){
_start:
{
lean_inc(v_gt_48_);
return v_gt_48_;
}
}
LEAN_EXPORT lean_object* l_Ordering_gt_elim___redArg___boxed(lean_object* v_gt_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Ordering_gt_elim___redArg(v_gt_49_);
lean_dec(v_gt_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Ordering_gt_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_gt_54_){
_start:
{
lean_inc(v_gt_54_);
return v_gt_54_;
}
}
LEAN_EXPORT lean_object* l_Ordering_gt_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_gt_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Ordering_gt_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_gt_58_);
lean_dec(v_gt_58_);
return v_res_60_;
}
}
static uint8_t _init_l_instInhabitedOrdering_default(void){
_start:
{
uint8_t v___x_61_; 
v___x_61_ = 0;
return v___x_61_;
}
}
static uint8_t _init_l_instInhabitedOrdering(void){
_start:
{
uint8_t v___x_62_; 
v___x_62_ = 0;
return v___x_62_;
}
}
LEAN_EXPORT uint8_t l_Ordering_ofNat(lean_object* v_n_63_){
_start:
{
lean_object* v___x_64_; uint8_t v___x_65_; 
v___x_64_ = lean_unsigned_to_nat(0u);
v___x_65_ = lean_nat_dec_le(v_n_63_, v___x_64_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_66_ = lean_unsigned_to_nat(1u);
v___x_67_ = lean_nat_dec_le(v_n_63_, v___x_66_);
if (v___x_67_ == 0)
{
uint8_t v___x_68_; 
v___x_68_ = 2;
return v___x_68_;
}
else
{
uint8_t v___x_69_; 
v___x_69_ = 1;
return v___x_69_;
}
}
else
{
uint8_t v___x_70_; 
v___x_70_ = 0;
return v___x_70_;
}
}
}
LEAN_EXPORT lean_object* l_Ordering_ofNat___boxed(lean_object* v_n_71_){
_start:
{
uint8_t v_res_72_; lean_object* v_r_73_; 
v_res_72_ = l_Ordering_ofNat(v_n_71_);
lean_dec(v_n_71_);
v_r_73_ = lean_box(v_res_72_);
return v_r_73_;
}
}
LEAN_EXPORT uint8_t l_instDecidableEqOrdering(uint8_t v_x_74_, uint8_t v_y_75_){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_76_ = lean_box(v_x_74_);
v___x_77_ = lean_obj_tag_nat(v___x_76_);
lean_dec(v___x_76_);
v___x_78_ = lean_box(v_y_75_);
v___x_79_ = lean_obj_tag_nat(v___x_78_);
lean_dec(v___x_78_);
v___x_80_ = lean_nat_dec_eq(v___x_77_, v___x_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_instDecidableEqOrdering___boxed(lean_object* v_x_81_, lean_object* v_y_82_){
_start:
{
uint8_t v_x_23__boxed_83_; uint8_t v_y_24__boxed_84_; uint8_t v_res_85_; lean_object* v_r_86_; 
v_x_23__boxed_83_ = lean_unbox(v_x_81_);
v_y_24__boxed_84_ = lean_unbox(v_y_82_);
v_res_85_ = l_instDecidableEqOrdering(v_x_23__boxed_83_, v_y_24__boxed_84_);
v_r_86_ = lean_box(v_res_85_);
return v_r_86_;
}
}
static lean_object* _init_l_instReprOrdering_repr___closed__6(void){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_96_ = lean_unsigned_to_nat(2u);
v___x_97_ = lean_nat_to_int(v___x_96_);
return v___x_97_;
}
}
static lean_object* _init_l_instReprOrdering_repr___closed__7(void){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = lean_unsigned_to_nat(1u);
v___x_99_ = lean_nat_to_int(v___x_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_instReprOrdering_repr(uint8_t v_x_100_, lean_object* v_prec_101_){
_start:
{
lean_object* v___y_103_; lean_object* v___y_110_; lean_object* v___y_117_; 
switch(v_x_100_)
{
case 0:
{
lean_object* v___x_123_; uint8_t v___x_124_; 
v___x_123_ = lean_unsigned_to_nat(1024u);
v___x_124_ = lean_nat_dec_le(v___x_123_, v_prec_101_);
if (v___x_124_ == 0)
{
lean_object* v___x_125_; 
v___x_125_ = lean_obj_once(&l_instReprOrdering_repr___closed__6, &l_instReprOrdering_repr___closed__6_once, _init_l_instReprOrdering_repr___closed__6);
v___y_103_ = v___x_125_;
goto v___jp_102_;
}
else
{
lean_object* v___x_126_; 
v___x_126_ = lean_obj_once(&l_instReprOrdering_repr___closed__7, &l_instReprOrdering_repr___closed__7_once, _init_l_instReprOrdering_repr___closed__7);
v___y_103_ = v___x_126_;
goto v___jp_102_;
}
}
case 1:
{
lean_object* v___x_127_; uint8_t v___x_128_; 
v___x_127_ = lean_unsigned_to_nat(1024u);
v___x_128_ = lean_nat_dec_le(v___x_127_, v_prec_101_);
if (v___x_128_ == 0)
{
lean_object* v___x_129_; 
v___x_129_ = lean_obj_once(&l_instReprOrdering_repr___closed__6, &l_instReprOrdering_repr___closed__6_once, _init_l_instReprOrdering_repr___closed__6);
v___y_110_ = v___x_129_;
goto v___jp_109_;
}
else
{
lean_object* v___x_130_; 
v___x_130_ = lean_obj_once(&l_instReprOrdering_repr___closed__7, &l_instReprOrdering_repr___closed__7_once, _init_l_instReprOrdering_repr___closed__7);
v___y_110_ = v___x_130_;
goto v___jp_109_;
}
}
case 2:
{
lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_131_ = lean_unsigned_to_nat(1024u);
v___x_132_ = lean_nat_dec_le(v___x_131_, v_prec_101_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; 
v___x_133_ = lean_obj_once(&l_instReprOrdering_repr___closed__6, &l_instReprOrdering_repr___closed__6_once, _init_l_instReprOrdering_repr___closed__6);
v___y_117_ = v___x_133_;
goto v___jp_116_;
}
else
{
lean_object* v___x_134_; 
v___x_134_ = lean_obj_once(&l_instReprOrdering_repr___closed__7, &l_instReprOrdering_repr___closed__7_once, _init_l_instReprOrdering_repr___closed__7);
v___y_117_ = v___x_134_;
goto v___jp_116_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_102_:
{
lean_object* v___x_104_; lean_object* v___x_105_; uint8_t v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_104_ = ((lean_object*)(l_instReprOrdering_repr___closed__1));
lean_inc(v___y_103_);
v___x_105_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_105_, 0, v___y_103_);
lean_ctor_set(v___x_105_, 1, v___x_104_);
v___x_106_ = 0;
v___x_107_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_107_, 0, v___x_105_);
lean_ctor_set_uint8(v___x_107_, sizeof(void*)*1, v___x_106_);
v___x_108_ = l_Repr_addAppParen(v___x_107_, v_prec_101_);
return v___x_108_;
}
v___jp_109_:
{
lean_object* v___x_111_; lean_object* v___x_112_; uint8_t v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_111_ = ((lean_object*)(l_instReprOrdering_repr___closed__3));
lean_inc(v___y_110_);
v___x_112_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_112_, 0, v___y_110_);
lean_ctor_set(v___x_112_, 1, v___x_111_);
v___x_113_ = 0;
v___x_114_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_114_, 0, v___x_112_);
lean_ctor_set_uint8(v___x_114_, sizeof(void*)*1, v___x_113_);
v___x_115_ = l_Repr_addAppParen(v___x_114_, v_prec_101_);
return v___x_115_;
}
v___jp_116_:
{
lean_object* v___x_118_; lean_object* v___x_119_; uint8_t v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_118_ = ((lean_object*)(l_instReprOrdering_repr___closed__5));
lean_inc(v___y_117_);
v___x_119_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_119_, 0, v___y_117_);
lean_ctor_set(v___x_119_, 1, v___x_118_);
v___x_120_ = 0;
v___x_121_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_121_, 0, v___x_119_);
lean_ctor_set_uint8(v___x_121_, sizeof(void*)*1, v___x_120_);
v___x_122_ = l_Repr_addAppParen(v___x_121_, v_prec_101_);
return v___x_122_;
}
}
}
LEAN_EXPORT lean_object* l_instReprOrdering_repr___boxed(lean_object* v_x_135_, lean_object* v_prec_136_){
_start:
{
uint8_t v_x_171__boxed_137_; lean_object* v_res_138_; 
v_x_171__boxed_137_ = lean_unbox(v_x_135_);
v_res_138_ = l_instReprOrdering_repr(v_x_171__boxed_137_, v_prec_136_);
lean_dec(v_prec_136_);
return v_res_138_;
}
}
LEAN_EXPORT uint8_t l_Ordering_swap(uint8_t v_x_141_){
_start:
{
switch(v_x_141_)
{
case 0:
{
uint8_t v___x_142_; 
v___x_142_ = 2;
return v___x_142_;
}
case 1:
{
return v_x_141_;
}
case 2:
{
uint8_t v___x_143_; 
v___x_143_ = 0;
return v___x_143_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Ordering_swap___boxed(lean_object* v_x_144_){
_start:
{
uint8_t v_x_25__boxed_145_; uint8_t v_res_146_; lean_object* v_r_147_; 
v_x_25__boxed_145_ = lean_unbox(v_x_144_);
v_res_146_ = l_Ordering_swap(v_x_25__boxed_145_);
v_r_147_ = lean_box(v_res_146_);
return v_r_147_;
}
}
LEAN_EXPORT uint8_t l_Ordering_isEq(uint8_t v_x_148_){
_start:
{
if (v_x_148_ == 1)
{
uint8_t v___x_149_; 
v___x_149_ = 1;
return v___x_149_;
}
else
{
uint8_t v___x_150_; 
v___x_150_ = 0;
return v___x_150_;
}
}
}
LEAN_EXPORT lean_object* l_Ordering_isEq___boxed(lean_object* v_x_151_){
_start:
{
uint8_t v_x_21__boxed_152_; uint8_t v_res_153_; lean_object* v_r_154_; 
v_x_21__boxed_152_ = lean_unbox(v_x_151_);
v_res_153_ = l_Ordering_isEq(v_x_21__boxed_152_);
v_r_154_ = lean_box(v_res_153_);
return v_r_154_;
}
}
LEAN_EXPORT uint8_t l_Ordering_isNe(uint8_t v_x_155_){
_start:
{
if (v_x_155_ == 1)
{
uint8_t v___x_156_; 
v___x_156_ = 0;
return v___x_156_;
}
else
{
uint8_t v___x_157_; 
v___x_157_ = 1;
return v___x_157_;
}
}
}
LEAN_EXPORT lean_object* l_Ordering_isNe___boxed(lean_object* v_x_158_){
_start:
{
uint8_t v_x_21__boxed_159_; uint8_t v_res_160_; lean_object* v_r_161_; 
v_x_21__boxed_159_ = lean_unbox(v_x_158_);
v_res_160_ = l_Ordering_isNe(v_x_21__boxed_159_);
v_r_161_ = lean_box(v_res_160_);
return v_r_161_;
}
}
LEAN_EXPORT uint8_t l_Ordering_isLE(uint8_t v_x_162_){
_start:
{
if (v_x_162_ == 2)
{
uint8_t v___x_163_; 
v___x_163_ = 0;
return v___x_163_;
}
else
{
uint8_t v___x_164_; 
v___x_164_ = 1;
return v___x_164_;
}
}
}
LEAN_EXPORT lean_object* l_Ordering_isLE___boxed(lean_object* v_x_165_){
_start:
{
uint8_t v_x_21__boxed_166_; uint8_t v_res_167_; lean_object* v_r_168_; 
v_x_21__boxed_166_ = lean_unbox(v_x_165_);
v_res_167_ = l_Ordering_isLE(v_x_21__boxed_166_);
v_r_168_ = lean_box(v_res_167_);
return v_r_168_;
}
}
LEAN_EXPORT uint8_t l_Ordering_isLT(uint8_t v_x_169_){
_start:
{
if (v_x_169_ == 0)
{
uint8_t v___x_170_; 
v___x_170_ = 1;
return v___x_170_;
}
else
{
uint8_t v___x_171_; 
v___x_171_ = 0;
return v___x_171_;
}
}
}
LEAN_EXPORT lean_object* l_Ordering_isLT___boxed(lean_object* v_x_172_){
_start:
{
uint8_t v_x_21__boxed_173_; uint8_t v_res_174_; lean_object* v_r_175_; 
v_x_21__boxed_173_ = lean_unbox(v_x_172_);
v_res_174_ = l_Ordering_isLT(v_x_21__boxed_173_);
v_r_175_ = lean_box(v_res_174_);
return v_r_175_;
}
}
LEAN_EXPORT uint8_t l_Ordering_isGT(uint8_t v_x_176_){
_start:
{
if (v_x_176_ == 2)
{
uint8_t v___x_177_; 
v___x_177_ = 1;
return v___x_177_;
}
else
{
uint8_t v___x_178_; 
v___x_178_ = 0;
return v___x_178_;
}
}
}
LEAN_EXPORT lean_object* l_Ordering_isGT___boxed(lean_object* v_x_179_){
_start:
{
uint8_t v_x_21__boxed_180_; uint8_t v_res_181_; lean_object* v_r_182_; 
v_x_21__boxed_180_ = lean_unbox(v_x_179_);
v_res_181_ = l_Ordering_isGT(v_x_21__boxed_180_);
v_r_182_ = lean_box(v_res_181_);
return v_r_182_;
}
}
LEAN_EXPORT uint8_t l_Ordering_isGE(uint8_t v_x_183_){
_start:
{
if (v_x_183_ == 0)
{
uint8_t v___x_184_; 
v___x_184_ = 0;
return v___x_184_;
}
else
{
uint8_t v___x_185_; 
v___x_185_ = 1;
return v___x_185_;
}
}
}
LEAN_EXPORT lean_object* l_Ordering_isGE___boxed(lean_object* v_x_186_){
_start:
{
uint8_t v_x_21__boxed_187_; uint8_t v_res_188_; lean_object* v_r_189_; 
v_x_21__boxed_187_ = lean_unbox(v_x_186_);
v_res_188_ = l_Ordering_isGE(v_x_21__boxed_187_);
v_r_189_ = lean_box(v_res_188_);
return v_r_189_;
}
}
LEAN_EXPORT uint8_t l_Ordering_instDecidableForallOfDecidablePred___redArg(lean_object* v_inst_190_){
_start:
{
uint8_t v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; uint8_t v___x_194_; 
v___x_191_ = 0;
v___x_192_ = lean_box(v___x_191_);
lean_inc_ref(v_inst_190_);
v___x_193_ = lean_apply_1(v_inst_190_, v___x_192_);
v___x_194_ = lean_unbox(v___x_193_);
if (v___x_194_ == 0)
{
uint8_t v___x_195_; 
lean_dec_ref(v_inst_190_);
v___x_195_ = lean_unbox(v___x_193_);
return v___x_195_;
}
else
{
uint8_t v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; uint8_t v___x_199_; 
v___x_196_ = 1;
v___x_197_ = lean_box(v___x_196_);
lean_inc_ref(v_inst_190_);
v___x_198_ = lean_apply_1(v_inst_190_, v___x_197_);
v___x_199_ = lean_unbox(v___x_198_);
if (v___x_199_ == 0)
{
uint8_t v___x_200_; 
lean_dec_ref(v_inst_190_);
v___x_200_ = lean_unbox(v___x_198_);
return v___x_200_;
}
else
{
uint8_t v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_201_ = 2;
v___x_202_ = lean_box(v___x_201_);
v___x_203_ = lean_apply_1(v_inst_190_, v___x_202_);
v___x_204_ = lean_unbox(v___x_203_);
return v___x_204_;
}
}
}
}
LEAN_EXPORT lean_object* l_Ordering_instDecidableForallOfDecidablePred___redArg___boxed(lean_object* v_inst_205_){
_start:
{
uint8_t v_res_206_; lean_object* v_r_207_; 
v_res_206_ = l_Ordering_instDecidableForallOfDecidablePred___redArg(v_inst_205_);
v_r_207_ = lean_box(v_res_206_);
return v_r_207_;
}
}
LEAN_EXPORT uint8_t l_Ordering_instDecidableForallOfDecidablePred(lean_object* v_p_208_, lean_object* v_inst_209_){
_start:
{
uint8_t v___x_210_; 
v___x_210_ = l_Ordering_instDecidableForallOfDecidablePred___redArg(v_inst_209_);
return v___x_210_;
}
}
LEAN_EXPORT lean_object* l_Ordering_instDecidableForallOfDecidablePred___boxed(lean_object* v_p_211_, lean_object* v_inst_212_){
_start:
{
uint8_t v_res_213_; lean_object* v_r_214_; 
v_res_213_ = l_Ordering_instDecidableForallOfDecidablePred(v_p_211_, v_inst_212_);
v_r_214_ = lean_box(v_res_213_);
return v_r_214_;
}
}
LEAN_EXPORT uint8_t l_Ordering_instDecidableExistsOfDecidablePred___redArg(lean_object* v_inst_215_){
_start:
{
uint8_t v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; uint8_t v___x_219_; 
v___x_216_ = 0;
v___x_217_ = lean_box(v___x_216_);
lean_inc_ref(v_inst_215_);
v___x_218_ = lean_apply_1(v_inst_215_, v___x_217_);
v___x_219_ = lean_unbox(v___x_218_);
if (v___x_219_ == 0)
{
uint8_t v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_220_ = 1;
v___x_221_ = lean_box(v___x_220_);
lean_inc_ref(v_inst_215_);
v___x_222_ = lean_apply_1(v_inst_215_, v___x_221_);
v___x_223_ = lean_unbox(v___x_222_);
if (v___x_223_ == 0)
{
uint8_t v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; uint8_t v___x_227_; 
v___x_224_ = 2;
v___x_225_ = lean_box(v___x_224_);
v___x_226_ = lean_apply_1(v_inst_215_, v___x_225_);
v___x_227_ = lean_unbox(v___x_226_);
return v___x_227_;
}
else
{
uint8_t v___x_228_; 
lean_dec_ref(v_inst_215_);
v___x_228_ = lean_unbox(v___x_222_);
return v___x_228_;
}
}
else
{
uint8_t v___x_229_; 
lean_dec_ref(v_inst_215_);
v___x_229_ = lean_unbox(v___x_218_);
return v___x_229_;
}
}
}
LEAN_EXPORT lean_object* l_Ordering_instDecidableExistsOfDecidablePred___redArg___boxed(lean_object* v_inst_230_){
_start:
{
uint8_t v_res_231_; lean_object* v_r_232_; 
v_res_231_ = l_Ordering_instDecidableExistsOfDecidablePred___redArg(v_inst_230_);
v_r_232_ = lean_box(v_res_231_);
return v_r_232_;
}
}
LEAN_EXPORT uint8_t l_Ordering_instDecidableExistsOfDecidablePred(lean_object* v_p_233_, lean_object* v_inst_234_){
_start:
{
uint8_t v___x_235_; 
v___x_235_ = l_Ordering_instDecidableExistsOfDecidablePred___redArg(v_inst_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Ordering_instDecidableExistsOfDecidablePred___boxed(lean_object* v_p_236_, lean_object* v_inst_237_){
_start:
{
uint8_t v_res_238_; lean_object* v_r_239_; 
v_res_238_ = l_Ordering_instDecidableExistsOfDecidablePred(v_p_236_, v_inst_237_);
v_r_239_ = lean_box(v_res_238_);
return v_r_239_;
}
}
LEAN_EXPORT uint8_t l_compareOfLessAndEq___redArg(lean_object* v_x_240_, lean_object* v_y_241_, uint8_t v_inst_242_, lean_object* v_inst_243_){
_start:
{
if (v_inst_242_ == 0)
{
lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_244_ = lean_apply_2(v_inst_243_, v_x_240_, v_y_241_);
v___x_245_ = lean_unbox(v___x_244_);
if (v___x_245_ == 0)
{
uint8_t v___x_246_; 
v___x_246_ = 2;
return v___x_246_;
}
else
{
uint8_t v___x_247_; 
v___x_247_ = 1;
return v___x_247_;
}
}
else
{
uint8_t v___x_248_; 
lean_dec_ref(v_inst_243_);
lean_dec(v_y_241_);
lean_dec(v_x_240_);
v___x_248_ = 0;
return v___x_248_;
}
}
}
LEAN_EXPORT lean_object* l_compareOfLessAndEq___redArg___boxed(lean_object* v_x_249_, lean_object* v_y_250_, lean_object* v_inst_251_, lean_object* v_inst_252_){
_start:
{
uint8_t v_inst_21__boxed_253_; uint8_t v_res_254_; lean_object* v_r_255_; 
v_inst_21__boxed_253_ = lean_unbox(v_inst_251_);
v_res_254_ = l_compareOfLessAndEq___redArg(v_x_249_, v_y_250_, v_inst_21__boxed_253_, v_inst_252_);
v_r_255_ = lean_box(v_res_254_);
return v_r_255_;
}
}
LEAN_EXPORT uint8_t l_compareOfLessAndEq(lean_object* v_00_u03b1_256_, lean_object* v_x_257_, lean_object* v_y_258_, lean_object* v_inst_259_, uint8_t v_inst_260_, lean_object* v_inst_261_){
_start:
{
if (v_inst_260_ == 0)
{
lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_262_ = lean_apply_2(v_inst_261_, v_x_257_, v_y_258_);
v___x_263_ = lean_unbox(v___x_262_);
if (v___x_263_ == 0)
{
uint8_t v___x_264_; 
v___x_264_ = 2;
return v___x_264_;
}
else
{
uint8_t v___x_265_; 
v___x_265_ = 1;
return v___x_265_;
}
}
else
{
uint8_t v___x_266_; 
lean_dec_ref(v_inst_261_);
lean_dec(v_y_258_);
lean_dec(v_x_257_);
v___x_266_ = 0;
return v___x_266_;
}
}
}
LEAN_EXPORT lean_object* l_compareOfLessAndEq___boxed(lean_object* v_00_u03b1_267_, lean_object* v_x_268_, lean_object* v_y_269_, lean_object* v_inst_270_, lean_object* v_inst_271_, lean_object* v_inst_272_){
_start:
{
uint8_t v_inst_38__boxed_273_; uint8_t v_res_274_; lean_object* v_r_275_; 
v_inst_38__boxed_273_ = lean_unbox(v_inst_271_);
v_res_274_ = l_compareOfLessAndEq(v_00_u03b1_267_, v_x_268_, v_y_269_, v_inst_270_, v_inst_38__boxed_273_, v_inst_272_);
v_r_275_ = lean_box(v_res_274_);
return v_r_275_;
}
}
LEAN_EXPORT uint8_t l_compareOfLessAndBEq___redArg(lean_object* v_x_276_, lean_object* v_y_277_, uint8_t v_inst_278_, lean_object* v_inst_279_){
_start:
{
if (v_inst_278_ == 0)
{
lean_object* v___x_280_; uint8_t v___x_281_; 
v___x_280_ = lean_apply_2(v_inst_279_, v_x_276_, v_y_277_);
v___x_281_ = lean_unbox(v___x_280_);
if (v___x_281_ == 0)
{
uint8_t v___x_282_; 
v___x_282_ = 2;
return v___x_282_;
}
else
{
uint8_t v___x_283_; 
v___x_283_ = 1;
return v___x_283_;
}
}
else
{
uint8_t v___x_284_; 
lean_dec_ref(v_inst_279_);
lean_dec(v_y_277_);
lean_dec(v_x_276_);
v___x_284_ = 0;
return v___x_284_;
}
}
}
LEAN_EXPORT lean_object* l_compareOfLessAndBEq___redArg___boxed(lean_object* v_x_285_, lean_object* v_y_286_, lean_object* v_inst_287_, lean_object* v_inst_288_){
_start:
{
uint8_t v_inst_28__boxed_289_; uint8_t v_res_290_; lean_object* v_r_291_; 
v_inst_28__boxed_289_ = lean_unbox(v_inst_287_);
v_res_290_ = l_compareOfLessAndBEq___redArg(v_x_285_, v_y_286_, v_inst_28__boxed_289_, v_inst_288_);
v_r_291_ = lean_box(v_res_290_);
return v_r_291_;
}
}
LEAN_EXPORT uint8_t l_compareOfLessAndBEq(lean_object* v_00_u03b1_292_, lean_object* v_x_293_, lean_object* v_y_294_, lean_object* v_inst_295_, uint8_t v_inst_296_, lean_object* v_inst_297_){
_start:
{
if (v_inst_296_ == 0)
{
lean_object* v___x_298_; uint8_t v___x_299_; 
v___x_298_ = lean_apply_2(v_inst_297_, v_x_293_, v_y_294_);
v___x_299_ = lean_unbox(v___x_298_);
if (v___x_299_ == 0)
{
uint8_t v___x_300_; 
v___x_300_ = 2;
return v___x_300_;
}
else
{
uint8_t v___x_301_; 
v___x_301_ = 1;
return v___x_301_;
}
}
else
{
uint8_t v___x_302_; 
lean_dec_ref(v_inst_297_);
lean_dec(v_y_294_);
lean_dec(v_x_293_);
v___x_302_ = 0;
return v___x_302_;
}
}
}
LEAN_EXPORT lean_object* l_compareOfLessAndBEq___boxed(lean_object* v_00_u03b1_303_, lean_object* v_x_304_, lean_object* v_y_305_, lean_object* v_inst_306_, lean_object* v_inst_307_, lean_object* v_inst_308_){
_start:
{
uint8_t v_inst_45__boxed_309_; uint8_t v_res_310_; lean_object* v_r_311_; 
v_inst_45__boxed_309_ = lean_unbox(v_inst_307_);
v_res_310_ = l_compareOfLessAndBEq(v_00_u03b1_303_, v_x_304_, v_y_305_, v_inst_306_, v_inst_45__boxed_309_, v_inst_308_);
v_r_311_ = lean_box(v_res_310_);
return v_r_311_;
}
}
LEAN_EXPORT uint8_t l_compareLex___redArg(lean_object* v_cmp_u2081_312_, lean_object* v_cmp_u2082_313_, lean_object* v_a_314_, lean_object* v_b_315_){
_start:
{
lean_object* v___x_316_; uint8_t v___x_317_; 
lean_inc(v_b_315_);
lean_inc(v_a_314_);
v___x_316_ = lean_apply_2(v_cmp_u2081_312_, v_a_314_, v_b_315_);
v___x_317_ = lean_unbox(v___x_316_);
if (v___x_317_ == 1)
{
lean_object* v___x_318_; uint8_t v___x_319_; 
v___x_318_ = lean_apply_2(v_cmp_u2082_313_, v_a_314_, v_b_315_);
v___x_319_ = lean_unbox(v___x_318_);
return v___x_319_;
}
else
{
uint8_t v___x_320_; 
lean_dec(v_b_315_);
lean_dec(v_a_314_);
lean_dec_ref(v_cmp_u2082_313_);
v___x_320_ = lean_unbox(v___x_316_);
return v___x_320_;
}
}
}
LEAN_EXPORT lean_object* l_compareLex___redArg___boxed(lean_object* v_cmp_u2081_321_, lean_object* v_cmp_u2082_322_, lean_object* v_a_323_, lean_object* v_b_324_){
_start:
{
uint8_t v_res_325_; lean_object* v_r_326_; 
v_res_325_ = l_compareLex___redArg(v_cmp_u2081_321_, v_cmp_u2082_322_, v_a_323_, v_b_324_);
v_r_326_ = lean_box(v_res_325_);
return v_r_326_;
}
}
LEAN_EXPORT uint8_t l_compareLex(lean_object* v_00_u03b1_327_, lean_object* v_00_u03b2_328_, lean_object* v_cmp_u2081_329_, lean_object* v_cmp_u2082_330_, lean_object* v_a_331_, lean_object* v_b_332_){
_start:
{
lean_object* v___x_333_; uint8_t v___x_334_; 
lean_inc(v_b_332_);
lean_inc(v_a_331_);
v___x_333_ = lean_apply_2(v_cmp_u2081_329_, v_a_331_, v_b_332_);
v___x_334_ = lean_unbox(v___x_333_);
if (v___x_334_ == 1)
{
lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_335_ = lean_apply_2(v_cmp_u2082_330_, v_a_331_, v_b_332_);
v___x_336_ = lean_unbox(v___x_335_);
return v___x_336_;
}
else
{
uint8_t v___x_337_; 
lean_dec(v_b_332_);
lean_dec(v_a_331_);
lean_dec_ref(v_cmp_u2082_330_);
v___x_337_ = lean_unbox(v___x_333_);
return v___x_337_;
}
}
}
LEAN_EXPORT lean_object* l_compareLex___boxed(lean_object* v_00_u03b1_338_, lean_object* v_00_u03b2_339_, lean_object* v_cmp_u2081_340_, lean_object* v_cmp_u2082_341_, lean_object* v_a_342_, lean_object* v_b_343_){
_start:
{
uint8_t v_res_344_; lean_object* v_r_345_; 
v_res_344_ = l_compareLex(v_00_u03b1_338_, v_00_u03b2_339_, v_cmp_u2081_340_, v_cmp_u2082_341_, v_a_342_, v_b_343_);
v_r_345_ = lean_box(v_res_344_);
return v_r_345_;
}
}
LEAN_EXPORT uint8_t l_compareOn___redArg(lean_object* v_ord_346_, lean_object* v_f_347_, lean_object* v_x_348_, lean_object* v_y_349_){
_start:
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
lean_inc(v_f_347_);
v___x_350_ = lean_apply_1(v_f_347_, v_x_348_);
v___x_351_ = lean_apply_1(v_f_347_, v_y_349_);
v___x_352_ = lean_apply_2(v_ord_346_, v___x_350_, v___x_351_);
v___x_353_ = lean_unbox(v___x_352_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_compareOn___redArg___boxed(lean_object* v_ord_354_, lean_object* v_f_355_, lean_object* v_x_356_, lean_object* v_y_357_){
_start:
{
uint8_t v_res_358_; lean_object* v_r_359_; 
v_res_358_ = l_compareOn___redArg(v_ord_354_, v_f_355_, v_x_356_, v_y_357_);
v_r_359_ = lean_box(v_res_358_);
return v_r_359_;
}
}
LEAN_EXPORT uint8_t l_compareOn(lean_object* v_00_u03b2_360_, lean_object* v_00_u03b1_361_, lean_object* v_ord_362_, lean_object* v_f_363_, lean_object* v_x_364_, lean_object* v_y_365_){
_start:
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; uint8_t v___x_369_; 
lean_inc(v_f_363_);
v___x_366_ = lean_apply_1(v_f_363_, v_x_364_);
v___x_367_ = lean_apply_1(v_f_363_, v_y_365_);
v___x_368_ = lean_apply_2(v_ord_362_, v___x_366_, v___x_367_);
v___x_369_ = lean_unbox(v___x_368_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_compareOn___boxed(lean_object* v_00_u03b2_370_, lean_object* v_00_u03b1_371_, lean_object* v_ord_372_, lean_object* v_f_373_, lean_object* v_x_374_, lean_object* v_y_375_){
_start:
{
uint8_t v_res_376_; lean_object* v_r_377_; 
v_res_376_ = l_compareOn(v_00_u03b2_370_, v_00_u03b1_371_, v_ord_372_, v_f_373_, v_x_374_, v_y_375_);
v_r_377_ = lean_box(v_res_376_);
return v_r_377_;
}
}
LEAN_EXPORT uint8_t l_instOrdNat___lam__0(lean_object* v_x_378_, lean_object* v_y_379_){
_start:
{
uint8_t v___x_380_; 
v___x_380_ = lean_nat_dec_lt(v_x_378_, v_y_379_);
if (v___x_380_ == 0)
{
uint8_t v___x_381_; 
v___x_381_ = lean_nat_dec_eq(v_x_378_, v_y_379_);
if (v___x_381_ == 0)
{
uint8_t v___x_382_; 
v___x_382_ = 2;
return v___x_382_;
}
else
{
uint8_t v___x_383_; 
v___x_383_ = 1;
return v___x_383_;
}
}
else
{
uint8_t v___x_384_; 
v___x_384_ = 0;
return v___x_384_;
}
}
}
LEAN_EXPORT lean_object* l_instOrdNat___lam__0___boxed(lean_object* v_x_385_, lean_object* v_y_386_){
_start:
{
uint8_t v_res_387_; lean_object* v_r_388_; 
v_res_387_ = l_instOrdNat___lam__0(v_x_385_, v_y_386_);
lean_dec(v_y_386_);
lean_dec(v_x_385_);
v_r_388_ = lean_box(v_res_387_);
return v_r_388_;
}
}
LEAN_EXPORT uint8_t l_instOrdInt___lam__0(lean_object* v_x_391_, lean_object* v_y_392_){
_start:
{
uint8_t v___x_393_; 
v___x_393_ = lean_int_dec_lt(v_x_391_, v_y_392_);
if (v___x_393_ == 0)
{
uint8_t v___x_394_; 
v___x_394_ = lean_int_dec_eq(v_x_391_, v_y_392_);
if (v___x_394_ == 0)
{
uint8_t v___x_395_; 
v___x_395_ = 2;
return v___x_395_;
}
else
{
uint8_t v___x_396_; 
v___x_396_ = 1;
return v___x_396_;
}
}
else
{
uint8_t v___x_397_; 
v___x_397_ = 0;
return v___x_397_;
}
}
}
LEAN_EXPORT lean_object* l_instOrdInt___lam__0___boxed(lean_object* v_x_398_, lean_object* v_y_399_){
_start:
{
uint8_t v_res_400_; lean_object* v_r_401_; 
v_res_400_ = l_instOrdInt___lam__0(v_x_398_, v_y_399_);
lean_dec(v_y_399_);
lean_dec(v_x_398_);
v_r_401_ = lean_box(v_res_400_);
return v_r_401_;
}
}
LEAN_EXPORT uint8_t l_instOrdBool___lam__0(uint8_t v_x_404_, uint8_t v_x_405_){
_start:
{
if (v_x_404_ == 0)
{
if (v_x_405_ == 0)
{
uint8_t v___x_406_; 
v___x_406_ = 1;
return v___x_406_;
}
else
{
uint8_t v___x_407_; 
v___x_407_ = 0;
return v___x_407_;
}
}
else
{
if (v_x_405_ == 0)
{
uint8_t v___x_408_; 
v___x_408_ = 2;
return v___x_408_;
}
else
{
uint8_t v___x_409_; 
v___x_409_ = 1;
return v___x_409_;
}
}
}
}
LEAN_EXPORT lean_object* l_instOrdBool___lam__0___boxed(lean_object* v_x_410_, lean_object* v_x_411_){
_start:
{
uint8_t v_x_39__boxed_412_; uint8_t v_x_40__boxed_413_; uint8_t v_res_414_; lean_object* v_r_415_; 
v_x_39__boxed_412_ = lean_unbox(v_x_410_);
v_x_40__boxed_413_ = lean_unbox(v_x_411_);
v_res_414_ = l_instOrdBool___lam__0(v_x_39__boxed_412_, v_x_40__boxed_413_);
v_r_415_ = lean_box(v_res_414_);
return v_r_415_;
}
}
LEAN_EXPORT lean_object* l_instOrdFin___redArg(){
_start:
{
lean_object* v___f_419_; 
v___f_419_ = ((lean_object*)(l_instOrdNat___closed__0));
return v___f_419_;
}
}
LEAN_EXPORT lean_object* l_instOrdFin___redArg___boxed(lean_object* v___dummy_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_instOrdFin___redArg();
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_instOrdFin(lean_object* v_n_422_){
_start:
{
lean_object* v___f_423_; 
v___f_423_ = ((lean_object*)(l_instOrdNat___closed__0));
return v___f_423_;
}
}
LEAN_EXPORT lean_object* l_instOrdFin___boxed(lean_object* v_n_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l_instOrdFin(v_n_424_);
lean_dec(v_n_424_);
return v_res_425_;
}
}
LEAN_EXPORT uint8_t l_instOrdChar___lam__0(uint32_t v_x_426_, uint32_t v_y_427_){
_start:
{
uint8_t v___x_428_; 
v___x_428_ = lean_uint32_dec_lt(v_x_426_, v_y_427_);
if (v___x_428_ == 0)
{
uint8_t v___x_429_; 
v___x_429_ = lean_uint32_dec_eq(v_x_426_, v_y_427_);
if (v___x_429_ == 0)
{
uint8_t v___x_430_; 
v___x_430_ = 2;
return v___x_430_;
}
else
{
uint8_t v___x_431_; 
v___x_431_ = 1;
return v___x_431_;
}
}
else
{
uint8_t v___x_432_; 
v___x_432_ = 0;
return v___x_432_;
}
}
}
LEAN_EXPORT lean_object* l_instOrdChar___lam__0___boxed(lean_object* v_x_433_, lean_object* v_y_434_){
_start:
{
uint32_t v_x_boxed_435_; uint32_t v_y_boxed_436_; uint8_t v_res_437_; lean_object* v_r_438_; 
v_x_boxed_435_ = lean_unbox_uint32(v_x_433_);
lean_dec(v_x_433_);
v_y_boxed_436_ = lean_unbox_uint32(v_y_434_);
lean_dec(v_y_434_);
v_res_437_ = l_instOrdChar___lam__0(v_x_boxed_435_, v_y_boxed_436_);
v_r_438_ = lean_box(v_res_437_);
return v_r_438_;
}
}
LEAN_EXPORT lean_object* l_instOrdBitVec___redArg(){
_start:
{
lean_object* v___f_442_; 
v___f_442_ = ((lean_object*)(l_instOrdNat___closed__0));
return v___f_442_;
}
}
LEAN_EXPORT lean_object* l_instOrdBitVec___redArg___boxed(lean_object* v___dummy_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_instOrdBitVec___redArg();
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_instOrdBitVec(lean_object* v_n_445_){
_start:
{
lean_object* v___f_446_; 
v___f_446_ = ((lean_object*)(l_instOrdNat___closed__0));
return v___f_446_;
}
}
LEAN_EXPORT lean_object* l_instOrdBitVec___boxed(lean_object* v_n_447_){
_start:
{
lean_object* v_res_448_; 
v_res_448_ = l_instOrdBitVec(v_n_447_);
lean_dec(v_n_447_);
return v_res_448_;
}
}
LEAN_EXPORT uint8_t l_instOrdOption___redArg___lam__0(lean_object* v_inst_449_, lean_object* v_x_450_, lean_object* v_x_451_){
_start:
{
if (!lean_is_scalar(v_x_450_))
{
if (!lean_is_scalar(v_x_451_))
{
lean_object* v_val_455_; lean_object* v_val_456_; lean_object* v___x_457_; uint8_t v___x_458_; 
v_val_455_ = lean_ctor_get(v_x_450_, 0);
lean_inc(v_val_455_);
lean_dec_ref_known(v_x_450_, 1);
v_val_456_ = lean_ctor_get(v_x_451_, 0);
lean_inc(v_val_456_);
lean_dec_ref_known(v_x_451_, 1);
v___x_457_ = lean_apply_2(v_inst_449_, v_val_455_, v_val_456_);
v___x_458_ = lean_unbox(v___x_457_);
return v___x_458_;
}
else
{
uint8_t v___x_454_; 
lean_dec_ref_known(v_x_450_, 1);
lean_dec_ref(v_inst_449_);
v___x_454_ = 2;
return v___x_454_;
}
}
else
{
lean_dec_ref(v_inst_449_);
if (!lean_is_scalar(v_x_451_))
{
uint8_t v___x_453_; 
lean_dec_ref_known(v_x_451_, 1);
v___x_453_ = 0;
return v___x_453_;
}
else
{
uint8_t v___x_452_; 
v___x_452_ = 1;
return v___x_452_;
}
}
}
}
LEAN_EXPORT lean_object* l_instOrdOption___redArg___lam__0___boxed(lean_object* v_inst_459_, lean_object* v_x_460_, lean_object* v_x_461_){
_start:
{
uint8_t v_res_462_; lean_object* v_r_463_; 
v_res_462_ = l_instOrdOption___redArg___lam__0(v_inst_459_, v_x_460_, v_x_461_);
v_r_463_ = lean_box(v_res_462_);
return v_r_463_;
}
}
LEAN_EXPORT lean_object* l_instOrdOption___redArg(lean_object* v_inst_464_){
_start:
{
lean_object* v___f_465_; 
v___f_465_ = lean_alloc_closure((void*)(l_instOrdOption___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_465_, 0, v_inst_464_);
return v___f_465_;
}
}
LEAN_EXPORT lean_object* l_instOrdOption(lean_object* v_00_u03b1_466_, lean_object* v_inst_467_){
_start:
{
lean_object* v___f_468_; 
v___f_468_ = lean_alloc_closure((void*)(l_instOrdOption___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_468_, 0, v_inst_467_);
return v___f_468_;
}
}
LEAN_EXPORT lean_object* l_instOrdOrdering___lam__0(uint8_t v_x_469_){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_470_ = lean_box(v_x_469_);
v___x_471_ = lean_obj_tag_nat(v___x_470_);
lean_dec(v___x_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_instOrdOrdering___lam__0___boxed(lean_object* v_x_472_){
_start:
{
uint8_t v_x_11__boxed_473_; lean_object* v_res_474_; 
v_x_11__boxed_473_ = lean_unbox(v_x_472_);
v_res_474_ = l_instOrdOrdering___lam__0(v_x_11__boxed_473_);
return v_res_474_;
}
}
LEAN_EXPORT uint8_t l_List_compareLex___redArg(lean_object* v_cmp_480_, lean_object* v_x_481_, lean_object* v_x_482_){
_start:
{
if (!lean_is_scalar(v_x_481_))
{
if (!lean_is_scalar(v_x_482_))
{
lean_object* v_head_486_; lean_object* v_tail_487_; lean_object* v_head_488_; lean_object* v_tail_489_; lean_object* v___x_490_; uint8_t v___x_491_; 
v_head_486_ = lean_ctor_get(v_x_481_, 0);
lean_inc(v_head_486_);
v_tail_487_ = lean_ctor_get(v_x_481_, 1);
lean_inc(v_tail_487_);
lean_dec_ref_known(v_x_481_, 2);
v_head_488_ = lean_ctor_get(v_x_482_, 0);
lean_inc(v_head_488_);
v_tail_489_ = lean_ctor_get(v_x_482_, 1);
lean_inc(v_tail_489_);
lean_dec_ref_known(v_x_482_, 2);
lean_inc_ref(v_cmp_480_);
v___x_490_ = lean_apply_2(v_cmp_480_, v_head_486_, v_head_488_);
v___x_491_ = lean_unbox(v___x_490_);
if (v___x_491_ == 1)
{
v_x_481_ = v_tail_487_;
v_x_482_ = v_tail_489_;
goto _start;
}
else
{
uint8_t v___x_493_; 
lean_dec(v_tail_489_);
lean_dec(v_tail_487_);
lean_dec_ref(v_cmp_480_);
v___x_493_ = lean_unbox(v___x_490_);
return v___x_493_;
}
}
else
{
uint8_t v___x_485_; 
lean_dec_ref_known(v_x_481_, 2);
lean_dec_ref(v_cmp_480_);
v___x_485_ = 2;
return v___x_485_;
}
}
else
{
lean_dec_ref(v_cmp_480_);
if (!lean_is_scalar(v_x_482_))
{
uint8_t v___x_484_; 
lean_dec_ref_known(v_x_482_, 2);
v___x_484_ = 0;
return v___x_484_;
}
else
{
uint8_t v___x_483_; 
v___x_483_ = 1;
return v___x_483_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_compareLex___redArg___boxed(lean_object* v_cmp_494_, lean_object* v_x_495_, lean_object* v_x_496_){
_start:
{
uint8_t v_res_497_; lean_object* v_r_498_; 
v_res_497_ = l_List_compareLex___redArg(v_cmp_494_, v_x_495_, v_x_496_);
v_r_498_ = lean_box(v_res_497_);
return v_r_498_;
}
}
LEAN_EXPORT uint8_t l_List_compareLex(lean_object* v_00_u03b1_499_, lean_object* v_cmp_500_, lean_object* v_x_501_, lean_object* v_x_502_){
_start:
{
uint8_t v___x_503_; 
v___x_503_ = l_List_compareLex___redArg(v_cmp_500_, v_x_501_, v_x_502_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_List_compareLex___boxed(lean_object* v_00_u03b1_504_, lean_object* v_cmp_505_, lean_object* v_x_506_, lean_object* v_x_507_){
_start:
{
uint8_t v_res_508_; lean_object* v_r_509_; 
v_res_508_ = l_List_compareLex(v_00_u03b1_504_, v_cmp_505_, v_x_506_, v_x_507_);
v_r_509_ = lean_box(v_res_508_);
return v_r_509_;
}
}
LEAN_EXPORT lean_object* l_List_instOrd___redArg(lean_object* v_inst_510_){
_start:
{
lean_object* v___x_511_; 
v___x_511_ = lean_alloc_closure((void*)(l_List_compareLex___boxed), 4, 2);
lean_closure_set(v___x_511_, 0, lean_box(0));
lean_closure_set(v___x_511_, 1, v_inst_510_);
return v___x_511_;
}
}
LEAN_EXPORT lean_object* l_List_instOrd(lean_object* v_00_u03b1_512_, lean_object* v_inst_513_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = lean_alloc_closure((void*)(l_List_compareLex___boxed), 4, 2);
lean_closure_set(v___x_514_, 0, lean_box(0));
lean_closure_set(v___x_514_, 1, v_inst_513_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_lexOrd___redArg___lam__0(lean_object* v_x_515_){
_start:
{
lean_object* v_fst_516_; 
v_fst_516_ = lean_ctor_get(v_x_515_, 0);
lean_inc(v_fst_516_);
return v_fst_516_;
}
}
LEAN_EXPORT lean_object* l_lexOrd___redArg___lam__0___boxed(lean_object* v_x_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l_lexOrd___redArg___lam__0(v_x_517_);
lean_dec_ref(v_x_517_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_lexOrd___redArg___lam__1(lean_object* v_x_519_){
_start:
{
lean_object* v_snd_520_; 
v_snd_520_ = lean_ctor_get(v_x_519_, 1);
lean_inc(v_snd_520_);
return v_snd_520_;
}
}
LEAN_EXPORT lean_object* l_lexOrd___redArg___lam__1___boxed(lean_object* v_x_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_lexOrd___redArg___lam__1(v_x_521_);
lean_dec_ref(v_x_521_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_lexOrd___redArg(lean_object* v_inst_525_, lean_object* v_inst_526_){
_start:
{
lean_object* v___f_527_; lean_object* v___f_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; 
v___f_527_ = ((lean_object*)(l_lexOrd___redArg___closed__0));
v___f_528_ = ((lean_object*)(l_lexOrd___redArg___closed__1));
v___x_529_ = lean_alloc_closure((void*)(l_compareOn___boxed), 6, 4);
lean_closure_set(v___x_529_, 0, lean_box(0));
lean_closure_set(v___x_529_, 1, lean_box(0));
lean_closure_set(v___x_529_, 2, v_inst_525_);
lean_closure_set(v___x_529_, 3, v___f_527_);
v___x_530_ = lean_alloc_closure((void*)(l_compareOn___boxed), 6, 4);
lean_closure_set(v___x_530_, 0, lean_box(0));
lean_closure_set(v___x_530_, 1, lean_box(0));
lean_closure_set(v___x_530_, 2, v_inst_526_);
lean_closure_set(v___x_530_, 3, v___f_528_);
v___x_531_ = lean_alloc_closure((void*)(l_compareLex___boxed), 6, 4);
lean_closure_set(v___x_531_, 0, lean_box(0));
lean_closure_set(v___x_531_, 1, lean_box(0));
lean_closure_set(v___x_531_, 2, v___x_529_);
lean_closure_set(v___x_531_, 3, v___x_530_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l_lexOrd(lean_object* v_00_u03b1_532_, lean_object* v_00_u03b2_533_, lean_object* v_inst_534_, lean_object* v_inst_535_){
_start:
{
lean_object* v___x_536_; 
v___x_536_ = l_lexOrd___redArg(v_inst_534_, v_inst_535_);
return v___x_536_;
}
}
LEAN_EXPORT uint8_t l_beqOfOrd___redArg___lam__0(lean_object* v_inst_537_, lean_object* v_a_538_, lean_object* v_b_539_){
_start:
{
lean_object* v___x_540_; uint8_t v___x_541_; 
v___x_540_ = lean_apply_2(v_inst_537_, v_a_538_, v_b_539_);
v___x_541_ = lean_unbox(v___x_540_);
if (v___x_541_ == 1)
{
uint8_t v___x_542_; 
v___x_542_ = 1;
return v___x_542_;
}
else
{
uint8_t v___x_543_; 
v___x_543_ = 0;
return v___x_543_;
}
}
}
LEAN_EXPORT lean_object* l_beqOfOrd___redArg___lam__0___boxed(lean_object* v_inst_544_, lean_object* v_a_545_, lean_object* v_b_546_){
_start:
{
uint8_t v_res_547_; lean_object* v_r_548_; 
v_res_547_ = l_beqOfOrd___redArg___lam__0(v_inst_544_, v_a_545_, v_b_546_);
v_r_548_ = lean_box(v_res_547_);
return v_r_548_;
}
}
LEAN_EXPORT lean_object* l_beqOfOrd___redArg(lean_object* v_inst_549_){
_start:
{
lean_object* v___f_550_; 
v___f_550_ = lean_alloc_closure((void*)(l_beqOfOrd___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_550_, 0, v_inst_549_);
return v___f_550_;
}
}
LEAN_EXPORT lean_object* l_beqOfOrd(lean_object* v_00_u03b1_551_, lean_object* v_inst_552_){
_start:
{
lean_object* v___f_553_; 
v___f_553_ = lean_alloc_closure((void*)(l_beqOfOrd___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_553_, 0, v_inst_552_);
return v___f_553_;
}
}
LEAN_EXPORT lean_object* l_ltOfOrd___redArg(){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = lean_box(0);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_ltOfOrd___redArg___boxed(lean_object* v___dummy_556_){
_start:
{
lean_object* v_res_557_; 
v_res_557_ = l_ltOfOrd___redArg();
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_ltOfOrd(lean_object* v_00_u03b1_558_, lean_object* v_inst_559_){
_start:
{
lean_object* v___x_560_; 
v___x_560_ = lean_box(0);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l_ltOfOrd___boxed(lean_object* v_00_u03b1_561_, lean_object* v_inst_562_){
_start:
{
lean_object* v_res_563_; 
v_res_563_ = l_ltOfOrd(v_00_u03b1_561_, v_inst_562_);
lean_dec_ref(v_inst_562_);
return v_res_563_;
}
}
LEAN_EXPORT uint8_t l_instDecidableRelLt___redArg(lean_object* v_inst_564_, lean_object* v_a_565_, lean_object* v_b_566_){
_start:
{
lean_object* v___x_567_; uint8_t v___x_568_; 
v___x_567_ = lean_apply_2(v_inst_564_, v_a_565_, v_b_566_);
v___x_568_ = lean_unbox(v___x_567_);
if (v___x_568_ == 0)
{
uint8_t v___x_569_; 
v___x_569_ = 1;
return v___x_569_;
}
else
{
uint8_t v___x_570_; 
v___x_570_ = 0;
return v___x_570_;
}
}
}
LEAN_EXPORT lean_object* l_instDecidableRelLt___redArg___boxed(lean_object* v_inst_571_, lean_object* v_a_572_, lean_object* v_b_573_){
_start:
{
uint8_t v_res_574_; lean_object* v_r_575_; 
v_res_574_ = l_instDecidableRelLt___redArg(v_inst_571_, v_a_572_, v_b_573_);
v_r_575_ = lean_box(v_res_574_);
return v_r_575_;
}
}
LEAN_EXPORT uint8_t l_instDecidableRelLt(lean_object* v_00_u03b1_576_, lean_object* v_inst_577_, lean_object* v_a_578_, lean_object* v_b_579_){
_start:
{
lean_object* v___x_580_; uint8_t v___x_581_; 
v___x_580_ = lean_apply_2(v_inst_577_, v_a_578_, v_b_579_);
v___x_581_ = lean_unbox(v___x_580_);
if (v___x_581_ == 0)
{
uint8_t v___x_582_; 
v___x_582_ = 1;
return v___x_582_;
}
else
{
uint8_t v___x_583_; 
v___x_583_ = 0;
return v___x_583_;
}
}
}
LEAN_EXPORT lean_object* l_instDecidableRelLt___boxed(lean_object* v_00_u03b1_584_, lean_object* v_inst_585_, lean_object* v_a_586_, lean_object* v_b_587_){
_start:
{
uint8_t v_res_588_; lean_object* v_r_589_; 
v_res_588_ = l_instDecidableRelLt(v_00_u03b1_584_, v_inst_585_, v_a_586_, v_b_587_);
v_r_589_ = lean_box(v_res_588_);
return v_r_589_;
}
}
LEAN_EXPORT lean_object* l_leOfOrd___redArg(){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = lean_box(0);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_leOfOrd___redArg___boxed(lean_object* v___dummy_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_leOfOrd___redArg();
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_leOfOrd(lean_object* v_00_u03b1_594_, lean_object* v_inst_595_){
_start:
{
lean_object* v___x_596_; 
v___x_596_ = lean_box(0);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l_leOfOrd___boxed(lean_object* v_00_u03b1_597_, lean_object* v_inst_598_){
_start:
{
lean_object* v_res_599_; 
v_res_599_ = l_leOfOrd(v_00_u03b1_597_, v_inst_598_);
lean_dec_ref(v_inst_598_);
return v_res_599_;
}
}
LEAN_EXPORT uint8_t l_instDecidableRelLe___redArg(lean_object* v_inst_600_, lean_object* v_x_601_, lean_object* v_x_602_){
_start:
{
lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_603_ = lean_apply_2(v_inst_600_, v_x_601_, v_x_602_);
v___x_604_ = lean_unbox(v___x_603_);
if (v___x_604_ == 2)
{
uint8_t v___x_605_; 
v___x_605_ = 0;
return v___x_605_;
}
else
{
uint8_t v___x_606_; 
v___x_606_ = 1;
return v___x_606_;
}
}
}
LEAN_EXPORT lean_object* l_instDecidableRelLe___redArg___boxed(lean_object* v_inst_607_, lean_object* v_x_608_, lean_object* v_x_609_){
_start:
{
uint8_t v_res_610_; lean_object* v_r_611_; 
v_res_610_ = l_instDecidableRelLe___redArg(v_inst_607_, v_x_608_, v_x_609_);
v_r_611_ = lean_box(v_res_610_);
return v_r_611_;
}
}
LEAN_EXPORT uint8_t l_instDecidableRelLe(lean_object* v_00_u03b1_612_, lean_object* v_inst_613_, lean_object* v_x_614_, lean_object* v_x_615_){
_start:
{
lean_object* v___x_616_; uint8_t v___x_617_; 
v___x_616_ = lean_apply_2(v_inst_613_, v_x_614_, v_x_615_);
v___x_617_ = lean_unbox(v___x_616_);
if (v___x_617_ == 2)
{
uint8_t v___x_618_; 
v___x_618_ = 0;
return v___x_618_;
}
else
{
uint8_t v___x_619_; 
v___x_619_ = 1;
return v___x_619_;
}
}
}
LEAN_EXPORT lean_object* l_instDecidableRelLe___boxed(lean_object* v_00_u03b1_620_, lean_object* v_inst_621_, lean_object* v_x_622_, lean_object* v_x_623_){
_start:
{
uint8_t v_res_624_; lean_object* v_r_625_; 
v_res_624_ = l_instDecidableRelLe(v_00_u03b1_620_, v_inst_621_, v_x_622_, v_x_623_);
v_r_625_ = lean_box(v_res_624_);
return v_r_625_;
}
}
LEAN_EXPORT lean_object* l_Ord_toBEq___redArg(lean_object* v_ord_626_){
_start:
{
lean_object* v___f_627_; 
v___f_627_ = lean_alloc_closure((void*)(l_beqOfOrd___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_627_, 0, v_ord_626_);
return v___f_627_;
}
}
LEAN_EXPORT lean_object* l_Ord_toBEq(lean_object* v_00_u03b1_628_, lean_object* v_ord_629_){
_start:
{
lean_object* v___f_630_; 
v___f_630_ = lean_alloc_closure((void*)(l_beqOfOrd___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_630_, 0, v_ord_629_);
return v___f_630_;
}
}
LEAN_EXPORT lean_object* l_Ord_toLT___redArg(){
_start:
{
lean_object* v___x_632_; 
v___x_632_ = lean_box(0);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_Ord_toLT___redArg___boxed(lean_object* v___dummy_633_){
_start:
{
lean_object* v_res_634_; 
v_res_634_ = l_Ord_toLT___redArg();
return v_res_634_;
}
}
LEAN_EXPORT lean_object* l_Ord_toLT(lean_object* v_00_u03b1_635_, lean_object* v_ord_636_){
_start:
{
lean_object* v___x_637_; 
v___x_637_ = lean_box(0);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l_Ord_toLT___boxed(lean_object* v_00_u03b1_638_, lean_object* v_ord_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l_Ord_toLT(v_00_u03b1_638_, v_ord_639_);
lean_dec_ref(v_ord_639_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_Ord_toLE___redArg(){
_start:
{
lean_object* v___x_642_; 
v___x_642_ = lean_box(0);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l_Ord_toLE___redArg___boxed(lean_object* v___dummy_643_){
_start:
{
lean_object* v_res_644_; 
v_res_644_ = l_Ord_toLE___redArg();
return v_res_644_;
}
}
LEAN_EXPORT lean_object* l_Ord_toLE(lean_object* v_00_u03b1_645_, lean_object* v_ord_646_){
_start:
{
lean_object* v___x_647_; 
v___x_647_ = lean_box(0);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Ord_toLE___boxed(lean_object* v_00_u03b1_648_, lean_object* v_ord_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_Ord_toLE(v_00_u03b1_648_, v_ord_649_);
lean_dec_ref(v_ord_649_);
return v_res_650_;
}
}
LEAN_EXPORT uint8_t l_Ord_opposite___redArg___lam__0(lean_object* v_ord_651_, lean_object* v_x_652_, lean_object* v_y_653_){
_start:
{
lean_object* v___x_654_; uint8_t v___x_655_; 
v___x_654_ = lean_apply_2(v_ord_651_, v_y_653_, v_x_652_);
v___x_655_ = lean_unbox(v___x_654_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Ord_opposite___redArg___lam__0___boxed(lean_object* v_ord_656_, lean_object* v_x_657_, lean_object* v_y_658_){
_start:
{
uint8_t v_res_659_; lean_object* v_r_660_; 
v_res_659_ = l_Ord_opposite___redArg___lam__0(v_ord_656_, v_x_657_, v_y_658_);
v_r_660_ = lean_box(v_res_659_);
return v_r_660_;
}
}
LEAN_EXPORT lean_object* l_Ord_opposite___redArg(lean_object* v_ord_661_){
_start:
{
lean_object* v___f_662_; 
v___f_662_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_662_, 0, v_ord_661_);
return v___f_662_;
}
}
LEAN_EXPORT lean_object* l_Ord_opposite(lean_object* v_00_u03b1_663_, lean_object* v_ord_664_){
_start:
{
lean_object* v___f_665_; 
v___f_665_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_665_, 0, v_ord_664_);
return v___f_665_;
}
}
LEAN_EXPORT lean_object* l_Ord_on___redArg(lean_object* v_x_666_, lean_object* v_f_667_){
_start:
{
lean_object* v___x_668_; 
v___x_668_ = lean_alloc_closure((void*)(l_compareOn___boxed), 6, 4);
lean_closure_set(v___x_668_, 0, lean_box(0));
lean_closure_set(v___x_668_, 1, lean_box(0));
lean_closure_set(v___x_668_, 2, v_x_666_);
lean_closure_set(v___x_668_, 3, v_f_667_);
return v___x_668_;
}
}
LEAN_EXPORT lean_object* l_Ord_on(lean_object* v_00_u03b2_669_, lean_object* v_00_u03b1_670_, lean_object* v_x_671_, lean_object* v_f_672_){
_start:
{
lean_object* v___x_673_; 
v___x_673_ = lean_alloc_closure((void*)(l_compareOn___boxed), 6, 4);
lean_closure_set(v___x_673_, 0, lean_box(0));
lean_closure_set(v___x_673_, 1, lean_box(0));
lean_closure_set(v___x_673_, 2, v_x_671_);
lean_closure_set(v___x_673_, 3, v_f_672_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l_Ord_lex___redArg(lean_object* v_x_674_, lean_object* v_x_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = l_lexOrd___redArg(v_x_674_, v_x_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Ord_lex(lean_object* v_00_u03b1_677_, lean_object* v_00_u03b2_678_, lean_object* v_x_679_, lean_object* v_x_680_){
_start:
{
lean_object* v___x_681_; 
v___x_681_ = l_lexOrd___redArg(v_x_679_, v_x_680_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_Ord_lex_x27___redArg(lean_object* v_ord_u2081_682_, lean_object* v_ord_u2082_683_){
_start:
{
lean_object* v___x_684_; 
v___x_684_ = lean_alloc_closure((void*)(l_compareLex___boxed), 6, 4);
lean_closure_set(v___x_684_, 0, lean_box(0));
lean_closure_set(v___x_684_, 1, lean_box(0));
lean_closure_set(v___x_684_, 2, v_ord_u2081_682_);
lean_closure_set(v___x_684_, 3, v_ord_u2082_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Ord_lex_x27(lean_object* v_00_u03b1_685_, lean_object* v_ord_u2081_686_, lean_object* v_ord_u2082_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = lean_alloc_closure((void*)(l_compareLex___boxed), 6, 4);
lean_closure_set(v___x_688_, 0, lean_box(0));
lean_closure_set(v___x_688_, 1, lean_box(0));
lean_closure_set(v___x_688_, 2, v_ord_u2081_686_);
lean_closure_set(v___x_688_, 3, v_ord_u2082_687_);
return v___x_688_;
}
}
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Ext(uint8_t builtin);
lean_object* runtime_initialize_Init_PropLemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Char_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Classical(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Char_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Classical(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_instInhabitedOrdering_default = _init_l_instInhabitedOrdering_default();
l_instInhabitedOrdering = _init_l_instInhabitedOrdering();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Ord_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Ext(uint8_t builtin);
lean_object* initialize_Init_PropLemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Char_Basic(uint8_t builtin);
lean_object* initialize_Init_Classical(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Char_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Classical(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Ord_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
