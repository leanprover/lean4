// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Order.Util
// Imports: public import Lean.Meta.Tactic.Grind.Order.OrderM import Lean.Meta.Tactic.Grind.Arith.Util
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
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Order_getStruct___redArg(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_int_add(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Order_getExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_quoteIfArithTerm(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
uint8_t l_instDecidableEqOrdering(uint8_t, uint8_t);
static lean_once_cell_t l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0;
static const lean_string_object l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2;
static const lean_string_object l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " + "};
static const lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__4;
static const lean_string_object l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "≤"};
static const lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__5_value;
static const lean_string_object l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "<"};
static const lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_Cnstr_pp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_Weight_compare(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_compare___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Order_instOrdWeight___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Order_Weight_compare___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Order_instOrdWeight___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_instOrdWeight___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Order_instOrdWeight = (const lean_object*)&l_Lean_Meta_Grind_Order_instOrdWeight___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instLEWeight;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instLTWeight;
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_instDecidableLEWeight(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instDecidableLEWeight___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_instDecidableLTWeight(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instDecidableLTWeight___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_add___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Order_instAddWeight___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Order_Weight_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Order_instAddWeight___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_instAddWeight___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Order_instAddWeight = (const lean_object*)&l_Lean_Meta_Grind_Order_instAddWeight___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_Weight_isNeg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_isNeg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_Weight_isZero(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_isZero___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getDist_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getDist_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isPathViaZero___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPathViaZero___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isPathViaZero(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPathViaZero___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 2, .m_data = "-ε"};
static const lean_object* l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instToStringWeight___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Order_instToStringWeight___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Order_instToStringWeight___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_instToStringWeight___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Order_instToStringWeight = (const lean_object*)&l_Lean_Meta_Grind_Order_instToStringWeight___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "eqTrue: "};
static const lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__1;
static const lean_string_object l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3;
static const lean_string_object l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "eqFalse: "};
static const lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__5;
static const lean_string_object l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "eq: "};
static const lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_ToPropagate_pp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight___boxed(lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(0u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = ((lean_object*)(l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__1));
v___x_5_ = l_Lean_stringToMessageData(v___x_4_);
return v___x_5_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__4(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_7_ = ((lean_object*)(l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__3));
v___x_8_ = l_Lean_stringToMessageData(v___x_7_);
return v___x_8_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(lean_object* v_c_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
uint8_t v_kind_16_; lean_object* v_u_17_; lean_object* v_v_18_; lean_object* v_k_19_; lean_object* v___y_20_; uint8_t v___y_21_; 
v_kind_16_ = lean_ctor_get_uint8(v_c_11_, sizeof(void*)*5);
v_u_17_ = lean_ctor_get(v_c_11_, 0);
v_v_18_ = lean_ctor_get(v_c_11_, 1);
v_k_19_ = lean_ctor_get(v_c_11_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_17_, v_a_12_, v_a_13_, v_a_14_);
v___y_20_ = _res.v0;
v___y_21_ = _res.v1;
}
if (v___y_21_ == 0)
{
lean_object* v___y_22_; uint8_t v___y_23_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_18_, v_a_12_, v_a_13_, v_a_14_);
v___y_22_ = _res.v0;
v___y_23_ = _res.v1;
}
if (v___y_23_ == 0)
{
lean_object* v___y_25_; 
if (v_kind_16_ == 0)
{
lean_object* v___x_52_; 
v___x_52_ = ((lean_object*)(l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__5));
v___y_25_ = v___x_52_;
goto v___jp_24_;
}
else
{
lean_object* v___x_53_; 
v___x_53_ = ((lean_object*)(l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__6));
v___y_25_ = v___x_53_;
goto v___jp_24_;
}
v___jp_24_:
{
lean_object* v___x_26_; uint8_t v___x_27_; 
v___x_26_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0);
v___x_27_ = lean_int_dec_eq(v_k_19_, v___x_26_);
if (v___x_27_ == 0)
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; uint8_t v_tag_42_; 
v___x_28_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v___y_20_);
v___x_29_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2);
v___x_30_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_30_, 0, v___x_28_);
lean_ctor_set(v___x_30_, 1, v___x_29_);
lean_inc_ref(v___y_25_);
v___x_31_ = l_Lean_stringToMessageData(v___y_25_);
v___x_32_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_32_, 0, v___x_30_);
lean_ctor_set(v___x_32_, 1, v___x_31_);
v___x_33_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v___x_29_);
v___x_34_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v___y_22_);
v___x_35_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_35_, 0, v___x_33_);
lean_ctor_set(v___x_35_, 1, v___x_34_);
v___x_36_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__4, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__4_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__4);
v___x_37_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_37_, 0, v___x_35_);
lean_ctor_set(v___x_37_, 1, v___x_36_);
v___x_38_ = l_Int_repr(v_k_19_);
v___x_39_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
v___x_40_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_40_, 0, v___x_39_);
v___x_41_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_41_, 0, v___x_37_);
lean_ctor_set(v___x_41_, 1, v___x_40_);
v_tag_42_ = 0;
struct lean_results_1 _res = {v___x_41_, v_tag_42_};
return _res;
}
else
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; uint8_t v_tag_51_; 
v___x_43_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v___y_20_);
v___x_44_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2);
v___x_45_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_45_, 0, v___x_43_);
lean_ctor_set(v___x_45_, 1, v___x_44_);
lean_inc_ref(v___y_25_);
v___x_46_ = l_Lean_stringToMessageData(v___y_25_);
v___x_47_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_47_, 0, v___x_45_);
lean_ctor_set(v___x_47_, 1, v___x_46_);
v___x_48_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_48_, 0, v___x_47_);
lean_ctor_set(v___x_48_, 1, v___x_44_);
v___x_49_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v___y_22_);
v___x_50_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_50_, 0, v___x_48_);
lean_ctor_set(v___x_50_, 1, v___x_49_);
v_tag_51_ = 0;
struct lean_results_1 _res = {v___x_50_, v_tag_51_};
return _res;
}
}
}
else
{
uint8_t v_tag_54_; 
lean_dec(v___y_20_);
v_tag_54_ = 1;
struct lean_results_1 _res = {v___y_22_, v_tag_54_};
return _res;
}
}
else
{
uint8_t v_tag_55_; 
v_tag_55_ = 1;
struct lean_results_1 _res = {v___y_20_, v_tag_55_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___boxed(lean_object* v_c_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
lean_object* v_res_61_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_56_, v_a_57_, v_a_58_, v_a_59_);
v_res_61_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_61_, 0, _res.v0);
}
lean_dec_ref(v_a_59_);
lean_dec(v_a_58_);
lean_dec(v_a_57_);
lean_dec_ref(v_c_56_);
return v_res_61_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_Cnstr_pp(lean_object* v_c_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
return l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_62_, v_a_63_, v_a_64_, v_a_72_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___boxed(lean_object* v_c_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_Cnstr_pp(v_c_77_, v_a_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
lean_dec(v_a_82_);
lean_dec_ref(v_a_81_);
lean_dec(v_a_80_);
lean_dec(v_a_79_);
lean_dec(v_a_78_);
lean_dec_ref(v_c_77_);
return v_res_90_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_Weight_compare(lean_object* v_a_91_, lean_object* v_b_92_){
_start:
{
lean_object* v_k_93_; uint8_t v_strict_94_; lean_object* v_k_95_; uint8_t v_strict_96_; uint8_t v___x_101_; 
v_k_93_ = lean_ctor_get(v_a_91_, 0);
v_strict_94_ = lean_ctor_get_uint8(v_a_91_, sizeof(void*)*1);
v_k_95_ = lean_ctor_get(v_b_92_, 0);
v_strict_96_ = lean_ctor_get_uint8(v_b_92_, sizeof(void*)*1);
v___x_101_ = lean_int_dec_lt(v_k_93_, v_k_95_);
if (v___x_101_ == 0)
{
uint8_t v___x_102_; 
v___x_102_ = lean_int_dec_lt(v_k_95_, v_k_93_);
if (v___x_102_ == 0)
{
if (v_strict_96_ == 0)
{
if (v_strict_94_ == 0)
{
uint8_t v___x_103_; 
v___x_103_ = 1;
return v___x_103_;
}
else
{
goto v___jp_97_;
}
}
else
{
if (v_strict_94_ == 0)
{
goto v___jp_97_;
}
else
{
uint8_t v___x_104_; 
v___x_104_ = 1;
return v___x_104_;
}
}
}
else
{
uint8_t v___x_105_; 
v___x_105_ = 2;
return v___x_105_;
}
}
else
{
uint8_t v___x_106_; 
v___x_106_ = 0;
return v___x_106_;
}
v___jp_97_:
{
if (v_strict_94_ == 0)
{
uint8_t v___x_98_; 
v___x_98_ = 2;
return v___x_98_;
}
else
{
if (v_strict_96_ == 0)
{
uint8_t v___x_99_; 
v___x_99_ = 0;
return v___x_99_;
}
else
{
uint8_t v___x_100_; 
v___x_100_ = 2;
return v___x_100_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_compare___boxed(lean_object* v_a_107_, lean_object* v_b_108_){
_start:
{
uint8_t v_res_109_; lean_object* v_r_110_; 
v_res_109_ = l_Lean_Meta_Grind_Order_Weight_compare(v_a_107_, v_b_108_);
lean_dec_ref(v_b_108_);
lean_dec_ref(v_a_107_);
v_r_110_ = lean_box(v_res_109_);
return v_r_110_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_instLEWeight(void){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = lean_box(0);
return v___x_113_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_instLTWeight(void){
_start:
{
lean_object* v___x_114_; 
v___x_114_ = lean_box(0);
return v___x_114_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_instDecidableLEWeight(lean_object* v_a_115_, lean_object* v_b_116_){
_start:
{
uint8_t v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_117_ = l_Lean_Meta_Grind_Order_Weight_compare(v_a_115_, v_b_116_);
v___x_118_ = lean_box(v___x_117_);
v___x_119_ = lean_obj_tag_nat(v___x_118_);
lean_dec(v___x_118_);
v___x_120_ = lean_unsigned_to_nat(2u);
v___x_121_ = lean_nat_dec_eq(v___x_119_, v___x_120_);
if (v___x_121_ == 0)
{
uint8_t v___x_122_; 
v___x_122_ = 1;
return v___x_122_;
}
else
{
uint8_t v___x_123_; 
v___x_123_ = 0;
return v___x_123_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instDecidableLEWeight___boxed(lean_object* v_a_124_, lean_object* v_b_125_){
_start:
{
uint8_t v_res_126_; lean_object* v_r_127_; 
v_res_126_ = l_Lean_Meta_Grind_Order_instDecidableLEWeight(v_a_124_, v_b_125_);
lean_dec_ref(v_b_125_);
lean_dec_ref(v_a_124_);
v_r_127_ = lean_box(v_res_126_);
return v_r_127_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_instDecidableLTWeight(lean_object* v_a_128_, lean_object* v_b_129_){
_start:
{
uint8_t v___x_130_; uint8_t v___x_131_; uint8_t v___x_132_; 
v___x_130_ = l_Lean_Meta_Grind_Order_Weight_compare(v_a_128_, v_b_129_);
v___x_131_ = 0;
v___x_132_ = l_instDecidableEqOrdering(v___x_130_, v___x_131_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instDecidableLTWeight___boxed(lean_object* v_a_133_, lean_object* v_b_134_){
_start:
{
uint8_t v_res_135_; lean_object* v_r_136_; 
v_res_135_ = l_Lean_Meta_Grind_Order_instDecidableLTWeight(v_a_133_, v_b_134_);
lean_dec_ref(v_b_134_);
lean_dec_ref(v_a_133_);
v_r_136_ = lean_box(v_res_135_);
return v_r_136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_add(lean_object* v_a_137_, lean_object* v_b_138_){
_start:
{
lean_object* v_k_139_; uint8_t v_strict_140_; lean_object* v_k_141_; uint8_t v_strict_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_153_; 
v_k_139_ = lean_ctor_get(v_a_137_, 0);
v_strict_140_ = lean_ctor_get_uint8(v_a_137_, sizeof(void*)*1);
v_k_141_ = lean_ctor_get(v_b_138_, 0);
v_strict_142_ = lean_ctor_get_uint8(v_b_138_, sizeof(void*)*1);
v_isSharedCheck_153_ = !lean_is_exclusive(v_b_138_);
if (v_isSharedCheck_153_ == 0)
{
v___x_144_ = v_b_138_;
v_isShared_145_ = v_isSharedCheck_153_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_k_141_);
lean_dec(v_b_138_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_153_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v___x_146_; 
v___x_146_ = lean_int_add(v_k_139_, v_k_141_);
lean_dec(v_k_141_);
if (v_strict_140_ == 0)
{
lean_object* v___x_148_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 0, v___x_146_);
v___x_148_ = v___x_144_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v___x_146_);
lean_ctor_set_uint8(v_reuseFailAlloc_149_, sizeof(void*)*1, v_strict_142_);
v___x_148_ = v_reuseFailAlloc_149_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
return v___x_148_;
}
}
else
{
lean_object* v___x_151_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 0, v___x_146_);
v___x_151_ = v___x_144_;
goto v_reusejp_150_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v___x_146_);
v___x_151_ = v_reuseFailAlloc_152_;
goto v_reusejp_150_;
}
v_reusejp_150_:
{
lean_ctor_set_uint8(v___x_151_, sizeof(void*)*1, v_strict_140_);
return v___x_151_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_add___boxed(lean_object* v_a_154_, lean_object* v_b_155_){
_start:
{
lean_object* v_res_156_; 
v_res_156_ = l_Lean_Meta_Grind_Order_Weight_add(v_a_154_, v_b_155_);
lean_dec_ref(v_a_154_);
return v_res_156_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_Weight_isNeg(lean_object* v_a_159_){
_start:
{
lean_object* v_k_160_; uint8_t v_strict_161_; lean_object* v___x_162_; uint8_t v___x_163_; 
v_k_160_ = lean_ctor_get(v_a_159_, 0);
v_strict_161_ = lean_ctor_get_uint8(v_a_159_, sizeof(void*)*1);
v___x_162_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0);
v___x_163_ = lean_int_dec_lt(v_k_160_, v___x_162_);
if (v___x_163_ == 0)
{
uint8_t v___x_164_; 
v___x_164_ = lean_int_dec_eq(v_k_160_, v___x_162_);
if (v___x_164_ == 0)
{
return v___x_164_;
}
else
{
return v_strict_161_;
}
}
else
{
return v___x_163_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_isNeg___boxed(lean_object* v_a_165_){
_start:
{
uint8_t v_res_166_; lean_object* v_r_167_; 
v_res_166_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v_a_165_);
lean_dec_ref(v_a_165_);
v_r_167_ = lean_box(v_res_166_);
return v_r_167_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_Weight_isZero(lean_object* v_a_168_){
_start:
{
lean_object* v_k_169_; uint8_t v_strict_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v_k_169_ = lean_ctor_get(v_a_168_, 0);
v_strict_170_ = lean_ctor_get_uint8(v_a_168_, sizeof(void*)*1);
v___x_171_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0);
v___x_172_ = lean_int_dec_eq(v_k_169_, v___x_171_);
if (v___x_172_ == 0)
{
return v___x_172_;
}
else
{
if (v_strict_170_ == 0)
{
return v___x_172_;
}
else
{
uint8_t v___x_173_; 
v___x_173_ = 0;
return v___x_173_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_isZero___boxed(lean_object* v_a_174_){
_start:
{
uint8_t v_res_175_; lean_object* v_r_176_; 
v_res_175_ = l_Lean_Meta_Grind_Order_Weight_isZero(v_a_174_);
lean_dec_ref(v_a_174_);
v_r_176_ = lean_box(v_res_175_);
return v_r_176_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0(lean_object* v_xs_177_, lean_object* v_i_178_){
_start:
{
lean_object* v_size_179_; uint8_t v___x_180_; 
v_size_179_ = lean_ctor_get(v_xs_177_, 2);
v___x_180_ = lean_nat_dec_lt(v_i_178_, v_size_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0___boxed(lean_object* v_xs_181_, lean_object* v_i_182_){
_start:
{
uint8_t v_res_183_; lean_object* v_r_184_; 
v_res_183_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0(v_xs_181_, v_i_182_);
lean_dec(v_i_182_);
lean_dec_ref(v_xs_181_);
v_r_184_ = lean_box(v_res_183_);
return v_r_184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_185_, lean_object* v_vals_186_, lean_object* v_k_187_, lean_object* v_miss_188_, size_t v_i_189_){
_start:
{
size_t v___x_190_; uint8_t v___x_191_; 
v___x_190_ = lean_array_size(v_keys_185_);
v___x_191_ = lean_usize_dec_lt(v_i_189_, v___x_190_);
if (v___x_191_ == 0)
{
lean_inc(v_miss_188_);
return v_miss_188_;
}
else
{
lean_object* v_key_192_; uint8_t v___x_193_; 
v_key_192_ = lean_array_uget_borrowed(v_keys_185_, v_i_189_);
v___x_193_ = lean_nat_dec_eq(v_k_187_, v_key_192_);
if (v___x_193_ == 0)
{
size_t v___x_194_; size_t v___x_195_; 
v___x_194_ = ((size_t)1ULL);
v___x_195_ = lean_usize_add(v_i_189_, v___x_194_);
v_i_189_ = v___x_195_;
goto _start;
}
else
{
lean_object* v___x_197_; lean_object* v___x_198_; 
v___x_197_ = lean_array_uget_borrowed(v_vals_186_, v_i_189_);
lean_inc(v___x_197_);
v___x_198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_198_, 0, v___x_197_);
return v___x_198_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_199_, lean_object* v_vals_200_, lean_object* v_k_201_, lean_object* v_miss_202_, lean_object* v_i_203_){
_start:
{
size_t v_i_boxed_204_; lean_object* v_res_205_; 
v_i_boxed_204_ = lean_unbox_usize(v_i_203_);
lean_dec(v_i_203_);
v_res_205_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg(v_keys_199_, v_vals_200_, v_k_201_, v_miss_202_, v_i_boxed_204_);
lean_dec(v_miss_202_);
lean_dec(v_k_201_);
lean_dec_ref(v_vals_200_);
lean_dec_ref(v_keys_199_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg(lean_object* v_x_206_, size_t v_x_207_, lean_object* v_x_208_){
_start:
{
if (lean_ptr_tag(v_x_206_) == 0)
{
lean_object* v_es_209_; lean_object* v___x_210_; size_t v___x_211_; size_t v___x_212_; lean_object* v_j_213_; lean_object* v___x_214_; 
v_es_209_ = lean_ctor_get(v_x_206_, 0);
v___x_210_ = lean_box(2);
v___x_211_ = ((size_t)31ULL);
v___x_212_ = lean_usize_land(v_x_207_, v___x_211_);
v_j_213_ = lean_usize_to_nat(v___x_212_);
v___x_214_ = lean_array_get_borrowed(v___x_210_, v_es_209_, v_j_213_);
lean_dec(v_j_213_);
switch(lean_obj_tag(v___x_214_))
{
case 0:
{
lean_object* v_key_215_; lean_object* v_val_216_; uint8_t v___x_217_; 
v_key_215_ = lean_ctor_get(v___x_214_, 0);
v_val_216_ = lean_ctor_get(v___x_214_, 1);
v___x_217_ = lean_nat_dec_eq(v_x_208_, v_key_215_);
if (v___x_217_ == 0)
{
lean_object* v___x_218_; 
v___x_218_ = lean_box(0);
return v___x_218_;
}
else
{
lean_object* v___x_219_; 
lean_inc(v_val_216_);
v___x_219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_219_, 0, v_val_216_);
return v___x_219_;
}
}
case 1:
{
lean_object* v_node_220_; size_t v___x_221_; size_t v___x_222_; 
v_node_220_ = lean_ctor_get(v___x_214_, 0);
v___x_221_ = ((size_t)5ULL);
v___x_222_ = lean_usize_shift_right(v_x_207_, v___x_221_);
v_x_206_ = v_node_220_;
v_x_207_ = v___x_222_;
goto _start;
}
case 2:
{
lean_object* v___x_224_; 
v___x_224_ = lean_box(0);
return v___x_224_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_225_; lean_object* v_vs_226_; lean_object* v___x_227_; size_t v_i_228_; lean_object* v___x_229_; 
v_ks_225_ = lean_ctor_get(v_x_206_, 0);
v_vs_226_ = lean_ctor_get(v_x_206_, 1);
v___x_227_ = lean_box(0);
v_i_228_ = ((size_t)0ULL);
v___x_229_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg(v_ks_225_, v_vs_226_, v_x_208_, v___x_227_, v_i_228_);
return v___x_229_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_230_, lean_object* v_x_231_, lean_object* v_x_232_){
_start:
{
size_t v_x_3743__boxed_233_; lean_object* v_res_234_; 
v_x_3743__boxed_233_ = lean_unbox_usize(v_x_231_);
lean_dec(v_x_231_);
v_res_234_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg(v_x_230_, v_x_3743__boxed_233_, v_x_232_);
lean_dec(v_x_232_);
lean_dec_ref(v_x_230_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(lean_object* v_x_235_, lean_object* v_x_236_){
_start:
{
uint64_t v___x_237_; size_t v___x_238_; lean_object* v___x_239_; 
v___x_237_ = lean_uint64_of_nat(v_x_236_);
v___x_238_ = lean_uint64_to_usize(v___x_237_);
v___x_239_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg(v_x_235_, v___x_238_, v_x_236_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg___boxed(lean_object* v_x_240_, lean_object* v_x_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v_x_240_, v_x_241_);
lean_dec(v_x_241_);
lean_dec_ref(v_x_240_);
return v_res_242_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0(void){
_start:
{
lean_object* v___x_243_; 
v___x_243_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getDist_x3f___redArg(lean_object* v_u_244_, lean_object* v_v_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_){
_start:
{
lean_object* v___y_250_; uint8_t v___y_251_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_246_, v_a_247_, v_a_248_);
v___y_250_ = _res.v0;
v___y_251_ = _res.v1;
}
if (v___y_251_ == 0)
{
lean_object* v___y_253_; lean_object* v___y_257_; lean_object* v___y_258_; lean_object* v___y_259_; lean_object* v_zero_x3f_278_; lean_object* v_targets_279_; lean_object* v___x_280_; lean_object* v___y_282_; uint8_t v___x_296_; 
v_zero_x3f_278_ = lean_ctor_get(v___y_250_, 6);
lean_inc(v_zero_x3f_278_);
v_targets_279_ = lean_ctor_get(v___y_250_, 9);
lean_inc_ref(v_targets_279_);
lean_dec(v___y_250_);
v___x_280_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0, &l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0);
v___x_296_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0(v_targets_279_, v_u_244_);
if (v___x_296_ == 0)
{
lean_object* v___x_297_; 
v___x_297_ = l_outOfBounds___redArg(v___x_280_);
v___y_282_ = v___x_297_;
goto v___jp_281_;
}
else
{
lean_object* v___x_298_; 
v___x_298_ = l_Lean_PersistentArray_get_x21___redArg(v___x_280_, v_targets_279_, v_u_244_);
v___y_282_ = v___x_298_;
goto v___jp_281_;
}
v___jp_252_:
{
lean_object* v___x_254_; uint8_t v_tag_255_; 
v___x_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_254_, 0, v___y_253_);
v_tag_255_ = 0;
struct lean_results_1 _res = {v___x_254_, v_tag_255_};
return _res;
}
v___jp_256_:
{
lean_object* v___x_260_; 
v___x_260_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_259_, v_v_245_);
lean_dec_ref(v___y_259_);
if (lean_obj_tag(v___x_260_) == 1)
{
lean_object* v_val_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_276_; 
v_val_261_ = lean_ctor_get(v___x_260_, 0);
v_isSharedCheck_276_ = !lean_is_exclusive(v___x_260_);
if (v_isSharedCheck_276_ == 0)
{
v___x_263_ = v___x_260_;
v_isShared_264_ = v_isSharedCheck_276_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_val_261_);
lean_dec(v___x_260_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_276_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v___x_265_; 
v___x_265_ = l_Lean_Meta_Grind_Order_Weight_add(v___y_258_, v_val_261_);
lean_dec_ref(v___y_258_);
if (!lean_is_scalar(v___y_257_))
{
lean_object* v_val_270_; uint8_t v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v___x_275_; 
lean_del_object(v___x_263_);
v_val_270_ = lean_ctor_get(v___y_257_, 0);
lean_inc(v_val_270_);
lean_dec_ref_known(v___y_257_, 1);
v___x_271_ = l_Lean_Meta_Grind_Order_Weight_compare(v___x_265_, v_val_270_);
v___x_272_ = lean_box(v___x_271_);
v___x_273_ = lean_obj_tag_nat(v___x_272_);
lean_dec(v___x_272_);
v___x_274_ = lean_unsigned_to_nat(0u);
v___x_275_ = lean_nat_dec_eq(v___x_273_, v___x_274_);
if (v___x_275_ == 0)
{
lean_dec_ref(v___x_265_);
v___y_253_ = v_val_270_;
goto v___jp_252_;
}
else
{
lean_dec(v_val_270_);
v___y_253_ = v___x_265_;
goto v___jp_252_;
}
}
else
{
lean_object* v___x_267_; 
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 0, v___x_265_);
v___x_267_ = v___x_263_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v___x_265_);
v___x_267_ = v_reuseFailAlloc_269_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
uint8_t v_tag_268_; 
v_tag_268_ = 0;
struct lean_results_1 _res = {v___x_267_, v_tag_268_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_277_; 
lean_dec(v___x_260_);
lean_dec_ref(v___y_258_);
v_tag_277_ = 0;
struct lean_results_1 _res = {v___y_257_, v_tag_277_};
return _res;
}
}
v___jp_281_:
{
lean_object* v___x_283_; 
v___x_283_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_282_, v_v_245_);
if (lean_obj_tag(v_zero_x3f_278_) == 1)
{
lean_object* v_val_284_; uint8_t v___x_285_; 
v_val_284_ = lean_ctor_get(v_zero_x3f_278_, 0);
lean_inc(v_val_284_);
lean_dec_ref_known(v_zero_x3f_278_, 1);
v___x_285_ = lean_nat_dec_eq(v_u_244_, v_val_284_);
if (v___x_285_ == 0)
{
uint8_t v___x_286_; 
v___x_286_ = lean_nat_dec_eq(v_v_245_, v_val_284_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; 
v___x_287_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_282_, v_val_284_);
lean_dec_ref(v___y_282_);
if (lean_obj_tag(v___x_287_) == 1)
{
lean_object* v_val_288_; uint8_t v___x_289_; 
v_val_288_ = lean_ctor_get(v___x_287_, 0);
lean_inc(v_val_288_);
lean_dec_ref_known(v___x_287_, 1);
v___x_289_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0(v_targets_279_, v_val_284_);
if (v___x_289_ == 0)
{
lean_object* v___x_290_; 
lean_dec(v_val_284_);
lean_dec_ref(v_targets_279_);
v___x_290_ = l_outOfBounds___redArg(v___x_280_);
v___y_257_ = v___x_283_;
v___y_258_ = v_val_288_;
v___y_259_ = v___x_290_;
goto v___jp_256_;
}
else
{
lean_object* v___x_291_; 
v___x_291_ = l_Lean_PersistentArray_get_x21___redArg(v___x_280_, v_targets_279_, v_val_284_);
lean_dec(v_val_284_);
lean_dec_ref(v_targets_279_);
v___y_257_ = v___x_283_;
v___y_258_ = v_val_288_;
v___y_259_ = v___x_291_;
goto v___jp_256_;
}
}
else
{
uint8_t v_tag_292_; 
lean_dec(v___x_287_);
lean_dec(v_val_284_);
lean_dec_ref(v_targets_279_);
v_tag_292_ = 0;
struct lean_results_1 _res = {v___x_283_, v_tag_292_};
return _res;
}
}
else
{
uint8_t v_tag_293_; 
lean_dec(v_val_284_);
lean_dec_ref(v___y_282_);
lean_dec_ref(v_targets_279_);
v_tag_293_ = 0;
struct lean_results_1 _res = {v___x_283_, v_tag_293_};
return _res;
}
}
else
{
uint8_t v_tag_294_; 
lean_dec(v_val_284_);
lean_dec_ref(v___y_282_);
lean_dec_ref(v_targets_279_);
v_tag_294_ = 0;
struct lean_results_1 _res = {v___x_283_, v_tag_294_};
return _res;
}
}
else
{
uint8_t v_tag_295_; 
lean_dec_ref(v___y_282_);
lean_dec_ref(v_targets_279_);
lean_dec(v_zero_x3f_278_);
v_tag_295_ = 0;
struct lean_results_1 _res = {v___x_283_, v_tag_295_};
return _res;
}
}
}
else
{
uint8_t v_tag_299_; 
v_tag_299_ = 1;
struct lean_results_1 _res = {v___y_250_, v_tag_299_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___redArg___boxed(lean_object* v_u_300_, lean_object* v_v_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_){
_start:
{
lean_object* v_res_306_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_u_300_, v_v_301_, v_a_302_, v_a_303_, v_a_304_);
v_res_306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_306_, 0, _res.v0);
}
lean_dec_ref(v_a_304_);
lean_dec(v_a_303_);
lean_dec(v_a_302_);
lean_dec(v_v_301_);
lean_dec(v_u_300_);
return v_res_306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_getDist_x3f(lean_object* v_u_307_, lean_object* v_v_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_){
_start:
{
return l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_u_307_, v_v_308_, v_a_309_, v_a_310_, v_a_318_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___boxed(lean_object* v_u_323_, lean_object* v_v_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v_res_337_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getDist_x3f(v_u_323_, v_v_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_);
v_res_337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_337_, 0, _res.v0);
}
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec(v_a_333_);
lean_dec_ref(v_a_332_);
lean_dec(v_a_331_);
lean_dec_ref(v_a_330_);
lean_dec(v_a_329_);
lean_dec_ref(v_a_328_);
lean_dec(v_a_327_);
lean_dec(v_a_326_);
lean_dec(v_a_325_);
lean_dec(v_v_324_);
lean_dec(v_u_323_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0(lean_object* v_00_u03b2_338_, lean_object* v_x_339_, lean_object* v_x_340_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v_x_339_, v_x_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___boxed(lean_object* v_00_u03b2_342_, lean_object* v_x_343_, lean_object* v_x_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0(v_00_u03b2_342_, v_x_343_, v_x_344_);
lean_dec(v_x_344_);
lean_dec_ref(v_x_343_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0(lean_object* v_00_u03b2_346_, lean_object* v_x_347_, size_t v_x_348_, lean_object* v_x_349_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg(v_x_347_, v_x_348_, v_x_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_351_, lean_object* v_x_352_, lean_object* v_x_353_, lean_object* v_x_354_){
_start:
{
size_t v_x_3931__boxed_355_; lean_object* v_res_356_; 
v_x_3931__boxed_355_ = lean_unbox_usize(v_x_353_);
lean_dec(v_x_353_);
v_res_356_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0(v_00_u03b2_351_, v_x_352_, v_x_3931__boxed_355_, v_x_354_);
lean_dec(v_x_354_);
lean_dec_ref(v_x_352_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_357_, lean_object* v_keys_358_, lean_object* v_vals_359_, lean_object* v_heq_360_, lean_object* v_k_361_, lean_object* v_miss_362_, size_t v_i_363_){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg(v_keys_358_, v_vals_359_, v_k_361_, v_miss_362_, v_i_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_365_, lean_object* v_keys_366_, lean_object* v_vals_367_, lean_object* v_heq_368_, lean_object* v_k_369_, lean_object* v_miss_370_, lean_object* v_i_371_){
_start:
{
size_t v_i_boxed_372_; lean_object* v_res_373_; 
v_i_boxed_372_ = lean_unbox_usize(v_i_371_);
lean_dec(v_i_371_);
v_res_373_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1(v_00_u03b2_365_, v_keys_366_, v_vals_367_, v_heq_368_, v_k_369_, v_miss_370_, v_i_boxed_372_);
lean_dec(v_miss_370_);
lean_dec(v_k_369_);
lean_dec_ref(v_vals_367_);
lean_dec_ref(v_keys_366_);
return v_res_373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isPathViaZero___redArg(lean_object* v_u_374_, lean_object* v_v_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_){
_start:
{
lean_object* v___y_380_; uint8_t v___y_381_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_376_, v_a_377_, v_a_378_);
v___y_380_ = _res.v0;
v___y_381_ = _res.v1;
}
if (v___y_381_ == 0)
{
lean_object* v_zero_x3f_386_; 
v_zero_x3f_386_ = lean_ctor_get(v___y_380_, 6);
lean_inc(v_zero_x3f_386_);
if (lean_obj_tag(v_zero_x3f_386_) == 1)
{
lean_object* v_targets_387_; lean_object* v_val_388_; uint8_t v___x_389_; 
v_targets_387_ = lean_ctor_get(v___y_380_, 9);
lean_inc_ref(v_targets_387_);
lean_dec(v___y_380_);
v_val_388_ = lean_ctor_get(v_zero_x3f_386_, 0);
lean_inc(v_val_388_);
lean_dec_ref_known(v_zero_x3f_386_, 1);
v___x_389_ = lean_nat_dec_eq(v_u_374_, v_val_388_);
if (v___x_389_ == 0)
{
uint8_t v___x_390_; 
v___x_390_ = lean_nat_dec_eq(v_v_375_, v_val_388_);
if (v___x_390_ == 0)
{
lean_object* v_size_391_; lean_object* v___x_392_; uint8_t v___x_393_; lean_object* v___y_395_; lean_object* v___y_396_; lean_object* v___y_397_; lean_object* v___y_411_; lean_object* v___y_412_; lean_object* v___y_421_; uint8_t v___x_429_; 
v_size_391_ = lean_ctor_get(v_targets_387_, 2);
v___x_392_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0, &l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0);
v___x_393_ = 1;
v___x_429_ = lean_nat_dec_lt(v_u_374_, v_size_391_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; 
v___x_430_ = l_outOfBounds___redArg(v___x_392_);
v___y_421_ = v___x_430_;
goto v___jp_420_;
}
else
{
lean_object* v___x_431_; 
v___x_431_ = l_Lean_PersistentArray_get_x21___redArg(v___x_392_, v_targets_387_, v_u_374_);
v___y_421_ = v___x_431_;
goto v___jp_420_;
}
v___jp_394_:
{
lean_object* v___x_398_; 
v___x_398_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_397_, v_v_375_);
lean_dec_ref(v___y_397_);
if (lean_obj_tag(v___x_398_) == 1)
{
lean_object* v_val_399_; lean_object* v___x_400_; uint8_t v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; uint8_t v___x_405_; uint8_t v_tag_406_; lean_object* v___x_407_; 
v_val_399_ = lean_ctor_get(v___x_398_, 0);
lean_inc(v_val_399_);
lean_dec_ref_known(v___x_398_, 1);
v___x_400_ = l_Lean_Meta_Grind_Order_Weight_add(v___y_396_, v___y_395_);
lean_dec_ref(v___y_396_);
v___x_401_ = l_Lean_Meta_Grind_Order_Weight_compare(v___x_400_, v_val_399_);
lean_dec(v_val_399_);
lean_dec_ref(v___x_400_);
v___x_402_ = lean_box(v___x_401_);
v___x_403_ = lean_obj_tag_nat(v___x_402_);
lean_dec(v___x_402_);
v___x_404_ = lean_unsigned_to_nat(0u);
v___x_405_ = lean_nat_dec_eq(v___x_403_, v___x_404_);
v_tag_406_ = 0;
v___x_407_ = lean_box(v___x_405_);
struct lean_results_1 _res = {v___x_407_, v_tag_406_};
return _res;
}
else
{
uint8_t v_tag_408_; lean_object* v___x_409_; 
lean_dec(v___x_398_);
lean_dec_ref(v___y_396_);
lean_dec_ref(v___y_395_);
v_tag_408_ = 0;
v___x_409_ = lean_box(v___x_393_);
struct lean_results_1 _res = {v___x_409_, v_tag_408_};
return _res;
}
}
v___jp_410_:
{
lean_object* v___x_413_; 
v___x_413_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_412_, v_v_375_);
lean_dec_ref(v___y_412_);
if (lean_obj_tag(v___x_413_) == 1)
{
lean_object* v_val_414_; uint8_t v___x_415_; 
v_val_414_ = lean_ctor_get(v___x_413_, 0);
lean_inc(v_val_414_);
lean_dec_ref_known(v___x_413_, 1);
v___x_415_ = lean_nat_dec_lt(v_u_374_, v_size_391_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; 
lean_dec_ref(v_targets_387_);
v___x_416_ = l_outOfBounds___redArg(v___x_392_);
v___y_395_ = v_val_414_;
v___y_396_ = v___y_411_;
v___y_397_ = v___x_416_;
goto v___jp_394_;
}
else
{
lean_object* v___x_417_; 
v___x_417_ = l_Lean_PersistentArray_get_x21___redArg(v___x_392_, v_targets_387_, v_u_374_);
lean_dec_ref(v_targets_387_);
v___y_395_ = v_val_414_;
v___y_396_ = v___y_411_;
v___y_397_ = v___x_417_;
goto v___jp_394_;
}
}
else
{
uint8_t v_tag_418_; lean_object* v___x_419_; 
lean_dec(v___x_413_);
lean_dec_ref(v___y_411_);
lean_dec_ref(v_targets_387_);
v_tag_418_ = 0;
v___x_419_ = lean_box(v___x_390_);
struct lean_results_1 _res = {v___x_419_, v_tag_418_};
return _res;
}
}
v___jp_420_:
{
lean_object* v___x_422_; 
v___x_422_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_421_, v_val_388_);
lean_dec_ref(v___y_421_);
if (lean_obj_tag(v___x_422_) == 1)
{
lean_object* v_val_423_; uint8_t v___x_424_; 
v_val_423_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_val_423_);
lean_dec_ref_known(v___x_422_, 1);
v___x_424_ = lean_nat_dec_lt(v_val_388_, v_size_391_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; 
lean_dec(v_val_388_);
v___x_425_ = l_outOfBounds___redArg(v___x_392_);
v___y_411_ = v_val_423_;
v___y_412_ = v___x_425_;
goto v___jp_410_;
}
else
{
lean_object* v___x_426_; 
v___x_426_ = l_Lean_PersistentArray_get_x21___redArg(v___x_392_, v_targets_387_, v_val_388_);
lean_dec(v_val_388_);
v___y_411_ = v_val_423_;
v___y_412_ = v___x_426_;
goto v___jp_410_;
}
}
else
{
uint8_t v_tag_427_; lean_object* v___x_428_; 
lean_dec(v___x_422_);
lean_dec(v_val_388_);
lean_dec_ref(v_targets_387_);
v_tag_427_ = 0;
v___x_428_ = lean_box(v___x_390_);
struct lean_results_1 _res = {v___x_428_, v_tag_427_};
return _res;
}
}
}
else
{
lean_dec(v_val_388_);
lean_dec_ref(v_targets_387_);
goto v___jp_382_;
}
}
else
{
lean_dec(v_val_388_);
lean_dec_ref(v_targets_387_);
goto v___jp_382_;
}
}
else
{
uint8_t v___x_432_; uint8_t v_tag_433_; lean_object* v___x_434_; 
lean_dec(v_zero_x3f_386_);
lean_dec(v___y_380_);
v___x_432_ = 0;
v_tag_433_ = 0;
v___x_434_ = lean_box(v___x_432_);
struct lean_results_1 _res = {v___x_434_, v_tag_433_};
return _res;
}
v___jp_382_:
{
uint8_t v___x_383_; uint8_t v_tag_384_; lean_object* v___x_385_; 
v___x_383_ = 0;
v_tag_384_ = 0;
v___x_385_ = lean_box(v___x_383_);
struct lean_results_1 _res = {v___x_385_, v_tag_384_};
return _res;
}
}
else
{
uint8_t v_tag_435_; 
v_tag_435_ = 1;
struct lean_results_1 _res = {v___y_380_, v_tag_435_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPathViaZero___redArg___boxed(lean_object* v_u_436_, lean_object* v_v_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_){
_start:
{
lean_object* v_res_442_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isPathViaZero___redArg(v_u_436_, v_v_437_, v_a_438_, v_a_439_, v_a_440_);
v_res_442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_442_, 0, _res.v0);
}
lean_dec_ref(v_a_440_);
lean_dec(v_a_439_);
lean_dec(v_a_438_);
lean_dec(v_v_437_);
lean_dec(v_u_436_);
return v_res_442_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_isPathViaZero(lean_object* v_u_443_, lean_object* v_v_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_){
_start:
{
return l_Lean_Meta_Grind_Order_isPathViaZero___redArg(v_u_443_, v_v_444_, v_a_445_, v_a_446_, v_a_454_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPathViaZero___boxed(lean_object* v_u_459_, lean_object* v_v_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_){
_start:
{
lean_object* v_res_473_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_isPathViaZero(v_u_459_, v_v_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, v_a_470_, v_a_471_);
v_res_473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_473_, 0, _res.v0);
}
lean_dec(v_a_471_);
lean_dec_ref(v_a_470_);
lean_dec(v_a_469_);
lean_dec_ref(v_a_468_);
lean_dec(v_a_467_);
lean_dec_ref(v_a_466_);
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
lean_dec(v_a_463_);
lean_dec(v_a_462_);
lean_dec(v_a_461_);
lean_dec(v_v_460_);
lean_dec(v_u_459_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instToStringWeight___lam__0(lean_object* v_a_475_){
_start:
{
uint8_t v_strict_476_; 
v_strict_476_ = lean_ctor_get_uint8(v_a_475_, sizeof(void*)*1);
if (v_strict_476_ == 0)
{
lean_object* v_k_477_; lean_object* v___x_478_; 
v_k_477_ = lean_ctor_get(v_a_475_, 0);
v___x_478_ = l_Int_repr(v_k_477_);
return v___x_478_;
}
else
{
lean_object* v_k_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
v_k_479_ = lean_ctor_get(v_a_475_, 0);
v___x_480_ = l_Int_repr(v_k_479_);
v___x_481_ = ((lean_object*)(l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___closed__0));
v___x_482_ = lean_string_append(v___x_480_, v___x_481_);
return v___x_482_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___boxed(lean_object* v_a_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_Lean_Meta_Grind_Order_instToStringWeight___lam__0(v_a_483_);
lean_dec_ref(v_a_483_);
return v_res_484_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__1(void){
_start:
{
lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_488_ = ((lean_object*)(l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__0));
v___x_489_ = l_Lean_stringToMessageData(v___x_488_);
return v___x_489_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3(void){
_start:
{
lean_object* v___x_491_; lean_object* v___x_492_; 
v___x_491_ = ((lean_object*)(l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__2));
v___x_492_ = l_Lean_stringToMessageData(v___x_491_);
return v___x_492_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__5(void){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_494_ = ((lean_object*)(l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__4));
v___x_495_ = l_Lean_stringToMessageData(v___x_494_);
return v___x_495_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__7(void){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_497_ = ((lean_object*)(l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__6));
v___x_498_ = l_Lean_stringToMessageData(v___x_497_);
return v___x_498_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(lean_object* v_todo_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_){
_start:
{
switch(lean_ptr_tag(v_todo_499_))
{
case 0:
{
lean_object* v_e_504_; lean_object* v_u_505_; lean_object* v_v_506_; lean_object* v_k_x27_507_; lean_object* v___y_508_; uint8_t v___y_509_; 
v_e_504_ = lean_ctor_get(v_todo_499_, 1);
lean_inc_ref(v_e_504_);
v_u_505_ = lean_ctor_get(v_todo_499_, 2);
lean_inc(v_u_505_);
v_v_506_ = lean_ctor_get(v_todo_499_, 3);
lean_inc(v_v_506_);
v_k_x27_507_ = lean_ctor_get(v_todo_499_, 4);
lean_inc_ref(v_k_x27_507_);
lean_dec_ref_known(v_todo_499_, 5);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_505_, v_a_500_, v_a_501_, v_a_502_);
v___y_508_ = _res.v0;
v___y_509_ = _res.v1;
}
lean_dec(v_u_505_);
if (v___y_509_ == 0)
{
lean_object* v___y_510_; uint8_t v___y_511_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_506_, v_a_500_, v_a_501_, v_a_502_);
v___y_510_ = _res.v0;
v___y_511_ = _res.v1;
}
lean_dec(v_v_506_);
if (v___y_511_ == 0)
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v_k_517_; uint8_t v_strict_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___y_526_; 
v___x_512_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__1, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__1);
v___x_513_ = l_Lean_MessageData_ofExpr(v_e_504_);
v___x_514_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_514_, 0, v___x_512_);
lean_ctor_set(v___x_514_, 1, v___x_513_);
v___x_515_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3);
v___x_516_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_516_, 0, v___x_514_);
lean_ctor_set(v___x_516_, 1, v___x_515_);
v_k_517_ = lean_ctor_get(v_k_x27_507_, 0);
lean_inc(v_k_517_);
v_strict_518_ = lean_ctor_get_uint8(v_k_x27_507_, sizeof(void*)*1);
lean_dec_ref(v_k_x27_507_);
v___x_519_ = l_Lean_MessageData_ofExpr(v___y_508_);
v___x_520_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_516_);
lean_ctor_set(v___x_520_, 1, v___x_519_);
v___x_521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_521_, 0, v___x_520_);
lean_ctor_set(v___x_521_, 1, v___x_515_);
v___x_522_ = l_Lean_MessageData_ofExpr(v___y_510_);
v___x_523_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_523_, 0, v___x_521_);
lean_ctor_set(v___x_523_, 1, v___x_522_);
v___x_524_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_524_, 0, v___x_523_);
lean_ctor_set(v___x_524_, 1, v___x_515_);
if (v_strict_518_ == 0)
{
lean_object* v___x_531_; 
v___x_531_ = l_Int_repr(v_k_517_);
lean_dec(v_k_517_);
v___y_526_ = v___x_531_;
goto v___jp_525_;
}
else
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_532_ = l_Int_repr(v_k_517_);
lean_dec(v_k_517_);
v___x_533_ = ((lean_object*)(l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___closed__0));
v___x_534_ = lean_string_append(v___x_532_, v___x_533_);
v___y_526_ = v___x_534_;
goto v___jp_525_;
}
v___jp_525_:
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; uint8_t v_tag_530_; 
v___x_527_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_527_, 0, v___y_526_);
v___x_528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_528_, 0, v___x_527_);
v___x_529_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_529_, 0, v___x_524_);
lean_ctor_set(v___x_529_, 1, v___x_528_);
v_tag_530_ = 0;
struct lean_results_1 _res = {v___x_529_, v_tag_530_};
return _res;
}
}
else
{
uint8_t v_tag_535_; 
lean_dec(v___y_508_);
lean_dec_ref(v_k_x27_507_);
lean_dec_ref(v_e_504_);
v_tag_535_ = 1;
struct lean_results_1 _res = {v___y_510_, v_tag_535_};
return _res;
}
}
else
{
uint8_t v_tag_536_; 
lean_dec_ref(v_k_x27_507_);
lean_dec(v_v_506_);
lean_dec_ref(v_e_504_);
v_tag_536_ = 1;
struct lean_results_1 _res = {v___y_508_, v_tag_536_};
return _res;
}
}
case 1:
{
lean_object* v_e_537_; lean_object* v_u_538_; lean_object* v_v_539_; lean_object* v_k_x27_540_; lean_object* v___y_541_; uint8_t v___y_542_; 
v_e_537_ = lean_ctor_get(v_todo_499_, 1);
lean_inc_ref(v_e_537_);
v_u_538_ = lean_ctor_get(v_todo_499_, 2);
lean_inc(v_u_538_);
v_v_539_ = lean_ctor_get(v_todo_499_, 3);
lean_inc(v_v_539_);
v_k_x27_540_ = lean_ctor_get(v_todo_499_, 4);
lean_inc_ref(v_k_x27_540_);
lean_dec_ref_known(v_todo_499_, 5);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_538_, v_a_500_, v_a_501_, v_a_502_);
v___y_541_ = _res.v0;
v___y_542_ = _res.v1;
}
lean_dec(v_u_538_);
if (v___y_542_ == 0)
{
lean_object* v___y_543_; uint8_t v___y_544_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_539_, v_a_500_, v_a_501_, v_a_502_);
v___y_543_ = _res.v0;
v___y_544_ = _res.v1;
}
lean_dec(v_v_539_);
if (v___y_544_ == 0)
{
lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v_k_550_; uint8_t v_strict_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___y_559_; 
v___x_545_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__5, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__5_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__5);
v___x_546_ = l_Lean_MessageData_ofExpr(v_e_537_);
v___x_547_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_547_, 0, v___x_545_);
lean_ctor_set(v___x_547_, 1, v___x_546_);
v___x_548_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3);
v___x_549_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_549_, 0, v___x_547_);
lean_ctor_set(v___x_549_, 1, v___x_548_);
v_k_550_ = lean_ctor_get(v_k_x27_540_, 0);
lean_inc(v_k_550_);
v_strict_551_ = lean_ctor_get_uint8(v_k_x27_540_, sizeof(void*)*1);
lean_dec_ref(v_k_x27_540_);
v___x_552_ = l_Lean_MessageData_ofExpr(v___y_541_);
v___x_553_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_553_, 0, v___x_549_);
lean_ctor_set(v___x_553_, 1, v___x_552_);
v___x_554_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
lean_ctor_set(v___x_554_, 1, v___x_548_);
v___x_555_ = l_Lean_MessageData_ofExpr(v___y_543_);
v___x_556_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_556_, 0, v___x_554_);
lean_ctor_set(v___x_556_, 1, v___x_555_);
v___x_557_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_557_, 0, v___x_556_);
lean_ctor_set(v___x_557_, 1, v___x_548_);
if (v_strict_551_ == 0)
{
lean_object* v___x_564_; 
v___x_564_ = l_Int_repr(v_k_550_);
lean_dec(v_k_550_);
v___y_559_ = v___x_564_;
goto v___jp_558_;
}
else
{
lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; 
v___x_565_ = l_Int_repr(v_k_550_);
lean_dec(v_k_550_);
v___x_566_ = ((lean_object*)(l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___closed__0));
v___x_567_ = lean_string_append(v___x_565_, v___x_566_);
v___y_559_ = v___x_567_;
goto v___jp_558_;
}
v___jp_558_:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; uint8_t v_tag_563_; 
v___x_560_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_560_, 0, v___y_559_);
v___x_561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_561_, 0, v___x_560_);
v___x_562_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_562_, 0, v___x_557_);
lean_ctor_set(v___x_562_, 1, v___x_561_);
v_tag_563_ = 0;
struct lean_results_1 _res = {v___x_562_, v_tag_563_};
return _res;
}
}
else
{
uint8_t v_tag_568_; 
lean_dec(v___y_541_);
lean_dec_ref(v_k_x27_540_);
lean_dec_ref(v_e_537_);
v_tag_568_ = 1;
struct lean_results_1 _res = {v___y_543_, v_tag_568_};
return _res;
}
}
else
{
uint8_t v_tag_569_; 
lean_dec_ref(v_k_x27_540_);
lean_dec(v_v_539_);
lean_dec_ref(v_e_537_);
v_tag_569_ = 1;
struct lean_results_1 _res = {v___y_541_, v_tag_569_};
return _res;
}
}
case 2:
{
lean_object* v_u_570_; lean_object* v_v_571_; lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_591_; 
v_u_570_ = lean_ctor_get(v_todo_499_, 0);
v_v_571_ = lean_ctor_get(v_todo_499_, 1);
v_isSharedCheck_591_ = !lean_is_exclusive(v_todo_499_);
if (v_isSharedCheck_591_ == 0)
{
v___x_573_ = v_todo_499_;
v_isShared_574_ = v_isSharedCheck_591_;
goto v_resetjp_572_;
}
else
{
lean_inc(v_v_571_);
lean_inc(v_u_570_);
lean_dec(v_todo_499_);
v___x_573_ = lean_box(0);
v_isShared_574_ = v_isSharedCheck_591_;
goto v_resetjp_572_;
}
v_resetjp_572_:
{
lean_object* v___y_575_; uint8_t v___y_576_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_570_, v_a_500_, v_a_501_, v_a_502_);
v___y_575_ = _res.v0;
v___y_576_ = _res.v1;
}
lean_dec(v_u_570_);
if (v___y_576_ == 0)
{
lean_object* v___y_577_; uint8_t v___y_578_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_571_, v_a_500_, v_a_501_, v_a_502_);
v___y_577_ = _res.v0;
v___y_578_ = _res.v1;
}
lean_dec(v_v_571_);
if (v___y_578_ == 0)
{
lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_582_; 
v___x_579_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__7, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__7_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__7);
v___x_580_ = l_Lean_MessageData_ofExpr(v___y_575_);
if (v_isShared_574_ == 0)
{
lean_ctor_set_tag(v___x_573_, 8);
lean_ctor_set(v___x_573_, 1, v___x_580_);
lean_ctor_set(v___x_573_, 0, v___x_579_);
v___x_582_ = v___x_573_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v___x_579_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v___x_580_);
v___x_582_ = v_reuseFailAlloc_588_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; uint8_t v_tag_587_; 
v___x_583_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3);
v___x_584_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_584_, 0, v___x_582_);
lean_ctor_set(v___x_584_, 1, v___x_583_);
v___x_585_ = l_Lean_MessageData_ofExpr(v___y_577_);
v___x_586_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_586_, 0, v___x_584_);
lean_ctor_set(v___x_586_, 1, v___x_585_);
v_tag_587_ = 0;
struct lean_results_1 _res = {v___x_586_, v_tag_587_};
return _res;
}
}
else
{
uint8_t v_tag_589_; 
lean_dec(v___y_575_);
lean_del_object(v___x_573_);
v_tag_589_ = 1;
struct lean_results_1 _res = {v___y_577_, v_tag_589_};
return _res;
}
}
else
{
uint8_t v_tag_590_; 
lean_del_object(v___x_573_);
lean_dec(v_v_571_);
v_tag_590_ = 1;
struct lean_results_1 _res = {v___y_575_, v_tag_590_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___boxed(lean_object* v_todo_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
lean_object* v_res_597_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(v_todo_592_, v_a_593_, v_a_594_, v_a_595_);
v_res_597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_597_, 0, _res.v0);
}
lean_dec_ref(v_a_595_);
lean_dec(v_a_594_);
lean_dec(v_a_593_);
return v_res_597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Order_ToPropagate_pp(lean_object* v_todo_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_){
_start:
{
return l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(v_todo_598_, v_a_599_, v_a_600_, v_a_608_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___boxed(lean_object* v_todo_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_){
_start:
{
lean_object* v_res_626_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Order_ToPropagate_pp(v_todo_613_, v_a_614_, v_a_615_, v_a_616_, v_a_617_, v_a_618_, v_a_619_, v_a_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_);
v_res_626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_626_, 0, _res.v0);
}
lean_dec(v_a_624_);
lean_dec_ref(v_a_623_);
lean_dec(v_a_622_);
lean_dec_ref(v_a_621_);
lean_dec(v_a_620_);
lean_dec_ref(v_a_619_);
lean_dec(v_a_618_);
lean_dec_ref(v_a_617_);
lean_dec(v_a_616_);
lean_dec(v_a_615_);
lean_dec(v_a_614_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(lean_object* v_c_627_){
_start:
{
uint8_t v_kind_628_; 
v_kind_628_ = lean_ctor_get_uint8(v_c_627_, sizeof(void*)*5);
if (v_kind_628_ == 0)
{
lean_object* v_k_629_; uint8_t v___x_630_; lean_object* v___x_631_; 
v_k_629_ = lean_ctor_get(v_c_627_, 2);
v___x_630_ = 0;
lean_inc(v_k_629_);
v___x_631_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_631_, 0, v_k_629_);
lean_ctor_set_uint8(v___x_631_, sizeof(void*)*1, v___x_630_);
return v___x_631_;
}
else
{
lean_object* v_k_632_; uint8_t v___x_633_; lean_object* v___x_634_; 
v_k_632_ = lean_ctor_get(v_c_627_, 2);
v___x_633_ = 1;
lean_inc(v_k_632_);
v___x_634_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_634_, 0, v_k_632_);
lean_ctor_set_uint8(v___x_634_, sizeof(void*)*1, v___x_633_);
return v___x_634_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg___boxed(lean_object* v_c_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_635_);
lean_dec_ref(v_c_635_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight(lean_object* v_00_u03b1_637_, lean_object* v_c_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight___boxed(lean_object* v_00_u03b1_640_, lean_object* v_c_641_){
_start:
{
lean_object* v_res_642_; 
v_res_642_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight(v_00_u03b1_640_, v_c_641_);
lean_dec_ref(v_c_641_);
return v_res_642_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Order_OrderM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Order_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Order_OrderM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Grind_Order_instLEWeight = _init_l_Lean_Meta_Grind_Order_instLEWeight();
lean_mark_persistent(l_Lean_Meta_Grind_Order_instLEWeight);
l_Lean_Meta_Grind_Order_instLTWeight = _init_l_Lean_Meta_Grind_Order_instLTWeight();
lean_mark_persistent(l_Lean_Meta_Grind_Order_instLTWeight);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Order_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Order_OrderM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Order_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Order_OrderM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Order_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Order_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Order_Util(builtin);
}
#ifdef __cplusplus
}
#endif
