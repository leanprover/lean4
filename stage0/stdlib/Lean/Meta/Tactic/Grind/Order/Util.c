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
lean_object* l_Lean_Meta_Grind_Order_getStruct___redArg(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_Order_getExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPathViaZero___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPathViaZero___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPathViaZero(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(lean_object* v_c_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
uint8_t v_kind_16_; lean_object* v_u_17_; lean_object* v_v_18_; lean_object* v_k_19_; lean_object* v___x_20_; 
v_kind_16_ = lean_ctor_get_uint8(v_c_11_, sizeof(void*)*5);
v_u_17_ = lean_ctor_get(v_c_11_, 0);
v_v_18_ = lean_ctor_get(v_c_11_, 1);
v_k_19_ = lean_ctor_get(v_c_11_, 2);
v___x_20_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_17_, v_a_12_, v_a_13_, v_a_14_);
if (lean_ptr_tag(v___x_20_) == 0)
{
lean_object* v_a_21_; lean_object* v___x_22_; 
v_a_21_ = lean_ctor_get(v___x_20_, 0);
lean_inc(v_a_21_);
lean_dec_ref_known(v___x_20_, 1);
v___x_22_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_18_, v_a_12_, v_a_13_, v_a_14_);
if (lean_ptr_tag(v___x_22_) == 0)
{
lean_object* v_a_23_; lean_object* v___x_25_; uint8_t v_isShared_26_; uint8_t v_isSharedCheck_61_; 
v_a_23_ = lean_ctor_get(v___x_22_, 0);
v_isSharedCheck_61_ = !lean_is_exclusive(v___x_22_);
if (v_isSharedCheck_61_ == 0)
{
v___x_25_ = v___x_22_;
v_isShared_26_ = v_isSharedCheck_61_;
goto v_resetjp_24_;
}
else
{
lean_inc(v_a_23_);
lean_dec(v___x_22_);
v___x_25_ = lean_box(0);
v_isShared_26_ = v_isSharedCheck_61_;
goto v_resetjp_24_;
}
v_resetjp_24_:
{
lean_object* v___y_28_; 
if (v_kind_16_ == 0)
{
lean_object* v___x_59_; 
v___x_59_ = ((lean_object*)(l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__5));
v___y_28_ = v___x_59_;
goto v___jp_27_;
}
else
{
lean_object* v___x_60_; 
v___x_60_ = ((lean_object*)(l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__6));
v___y_28_ = v___x_60_;
goto v___jp_27_;
}
v___jp_27_:
{
lean_object* v___x_29_; uint8_t v___x_30_; 
v___x_29_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0);
v___x_30_ = lean_int_dec_eq(v_k_19_, v___x_29_);
if (v___x_30_ == 0)
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_46_; 
v___x_31_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v_a_21_);
v___x_32_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2);
v___x_33_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_31_);
lean_ctor_set(v___x_33_, 1, v___x_32_);
lean_inc_ref(v___y_28_);
v___x_34_ = l_Lean_stringToMessageData(v___y_28_);
v___x_35_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_35_, 0, v___x_33_);
lean_ctor_set(v___x_35_, 1, v___x_34_);
v___x_36_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
lean_ctor_set(v___x_36_, 1, v___x_32_);
v___x_37_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v_a_23_);
v___x_38_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_38_, 0, v___x_36_);
lean_ctor_set(v___x_38_, 1, v___x_37_);
v___x_39_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__4, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__4_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__4);
v___x_40_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_40_, 0, v___x_38_);
lean_ctor_set(v___x_40_, 1, v___x_39_);
v___x_41_ = l_Int_repr(v_k_19_);
v___x_42_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_42_, 0, v___x_41_);
v___x_43_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_43_, 0, v___x_42_);
v___x_44_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_44_, 0, v___x_40_);
lean_ctor_set(v___x_44_, 1, v___x_43_);
if (v_isShared_26_ == 0)
{
lean_ctor_set(v___x_25_, 0, v___x_44_);
v___x_46_ = v___x_25_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_47_, 0, v___x_44_);
v___x_46_ = v_reuseFailAlloc_47_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
return v___x_46_;
}
}
else
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_57_; 
v___x_48_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v_a_21_);
v___x_49_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__2);
v___x_50_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_50_, 0, v___x_48_);
lean_ctor_set(v___x_50_, 1, v___x_49_);
lean_inc_ref(v___y_28_);
v___x_51_ = l_Lean_stringToMessageData(v___y_28_);
v___x_52_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_52_, 0, v___x_50_);
lean_ctor_set(v___x_52_, 1, v___x_51_);
v___x_53_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_53_, 0, v___x_52_);
lean_ctor_set(v___x_53_, 1, v___x_49_);
v___x_54_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v_a_23_);
v___x_55_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_55_, 0, v___x_53_);
lean_ctor_set(v___x_55_, 1, v___x_54_);
if (v_isShared_26_ == 0)
{
lean_ctor_set(v___x_25_, 0, v___x_55_);
v___x_57_ = v___x_25_;
goto v_reusejp_56_;
}
else
{
lean_object* v_reuseFailAlloc_58_; 
v_reuseFailAlloc_58_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_58_, 0, v___x_55_);
v___x_57_ = v_reuseFailAlloc_58_;
goto v_reusejp_56_;
}
v_reusejp_56_:
{
return v___x_57_;
}
}
}
}
}
else
{
lean_object* v_a_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_69_; 
lean_dec(v_a_21_);
v_a_62_ = lean_ctor_get(v___x_22_, 0);
v_isSharedCheck_69_ = !lean_is_exclusive(v___x_22_);
if (v_isSharedCheck_69_ == 0)
{
v___x_64_ = v___x_22_;
v_isShared_65_ = v_isSharedCheck_69_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_a_62_);
lean_dec(v___x_22_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_69_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v___x_67_; 
if (v_isShared_65_ == 0)
{
v___x_67_ = v___x_64_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v_a_62_);
v___x_67_ = v_reuseFailAlloc_68_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
return v___x_67_;
}
}
}
}
else
{
lean_object* v_a_70_; lean_object* v___x_72_; uint8_t v_isShared_73_; uint8_t v_isSharedCheck_77_; 
v_a_70_ = lean_ctor_get(v___x_20_, 0);
v_isSharedCheck_77_ = !lean_is_exclusive(v___x_20_);
if (v_isSharedCheck_77_ == 0)
{
v___x_72_ = v___x_20_;
v_isShared_73_ = v_isSharedCheck_77_;
goto v_resetjp_71_;
}
else
{
lean_inc(v_a_70_);
lean_dec(v___x_20_);
v___x_72_ = lean_box(0);
v_isShared_73_ = v_isSharedCheck_77_;
goto v_resetjp_71_;
}
v_resetjp_71_:
{
lean_object* v___x_75_; 
if (v_isShared_73_ == 0)
{
v___x_75_ = v___x_72_;
goto v_reusejp_74_;
}
else
{
lean_object* v_reuseFailAlloc_76_; 
v_reuseFailAlloc_76_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_76_, 0, v_a_70_);
v___x_75_ = v_reuseFailAlloc_76_;
goto v_reusejp_74_;
}
v_reusejp_74_:
{
return v___x_75_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___boxed(lean_object* v_c_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_78_, v_a_79_, v_a_80_, v_a_81_);
lean_dec_ref(v_a_81_);
lean_dec(v_a_80_);
lean_dec(v_a_79_);
lean_dec_ref(v_c_78_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp(lean_object* v_c_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = l_Lean_Meta_Grind_Order_Cnstr_pp___redArg(v_c_84_, v_a_85_, v_a_86_, v_a_94_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_pp___boxed(lean_object* v_c_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l_Lean_Meta_Grind_Order_Cnstr_pp(v_c_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_);
lean_dec(v_a_109_);
lean_dec_ref(v_a_108_);
lean_dec(v_a_107_);
lean_dec_ref(v_a_106_);
lean_dec(v_a_105_);
lean_dec_ref(v_a_104_);
lean_dec(v_a_103_);
lean_dec_ref(v_a_102_);
lean_dec(v_a_101_);
lean_dec(v_a_100_);
lean_dec(v_a_99_);
lean_dec_ref(v_c_98_);
return v_res_111_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_Weight_compare(lean_object* v_a_112_, lean_object* v_b_113_){
_start:
{
lean_object* v_k_114_; uint8_t v_strict_115_; lean_object* v_k_116_; uint8_t v_strict_117_; uint8_t v___x_122_; 
v_k_114_ = lean_ctor_get(v_a_112_, 0);
v_strict_115_ = lean_ctor_get_uint8(v_a_112_, sizeof(void*)*1);
v_k_116_ = lean_ctor_get(v_b_113_, 0);
v_strict_117_ = lean_ctor_get_uint8(v_b_113_, sizeof(void*)*1);
v___x_122_ = lean_int_dec_lt(v_k_114_, v_k_116_);
if (v___x_122_ == 0)
{
uint8_t v___x_123_; 
v___x_123_ = lean_int_dec_lt(v_k_116_, v_k_114_);
if (v___x_123_ == 0)
{
if (v_strict_117_ == 0)
{
if (v_strict_115_ == 0)
{
uint8_t v___x_124_; 
v___x_124_ = 1;
return v___x_124_;
}
else
{
goto v___jp_118_;
}
}
else
{
if (v_strict_115_ == 0)
{
goto v___jp_118_;
}
else
{
uint8_t v___x_125_; 
v___x_125_ = 1;
return v___x_125_;
}
}
}
else
{
uint8_t v___x_126_; 
v___x_126_ = 2;
return v___x_126_;
}
}
else
{
uint8_t v___x_127_; 
v___x_127_ = 0;
return v___x_127_;
}
v___jp_118_:
{
if (v_strict_115_ == 0)
{
uint8_t v___x_119_; 
v___x_119_ = 2;
return v___x_119_;
}
else
{
if (v_strict_117_ == 0)
{
uint8_t v___x_120_; 
v___x_120_ = 0;
return v___x_120_;
}
else
{
uint8_t v___x_121_; 
v___x_121_ = 2;
return v___x_121_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_compare___boxed(lean_object* v_a_128_, lean_object* v_b_129_){
_start:
{
uint8_t v_res_130_; lean_object* v_r_131_; 
v_res_130_ = l_Lean_Meta_Grind_Order_Weight_compare(v_a_128_, v_b_129_);
lean_dec_ref(v_b_129_);
lean_dec_ref(v_a_128_);
v_r_131_ = lean_box(v_res_130_);
return v_r_131_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_instLEWeight(void){
_start:
{
lean_object* v___x_134_; 
v___x_134_ = lean_box(0);
return v___x_134_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_instLTWeight(void){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = lean_box(0);
return v___x_135_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_instDecidableLEWeight(lean_object* v_a_136_, lean_object* v_b_137_){
_start:
{
uint8_t v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; uint8_t v___x_142_; 
v___x_138_ = l_Lean_Meta_Grind_Order_Weight_compare(v_a_136_, v_b_137_);
v___x_139_ = lean_box(v___x_138_);
v___x_140_ = lean_obj_tag_nat(v___x_139_);
lean_dec(v___x_139_);
v___x_141_ = lean_unsigned_to_nat(2u);
v___x_142_ = lean_nat_dec_eq(v___x_140_, v___x_141_);
if (v___x_142_ == 0)
{
uint8_t v___x_143_; 
v___x_143_ = 1;
return v___x_143_;
}
else
{
uint8_t v___x_144_; 
v___x_144_ = 0;
return v___x_144_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instDecidableLEWeight___boxed(lean_object* v_a_145_, lean_object* v_b_146_){
_start:
{
uint8_t v_res_147_; lean_object* v_r_148_; 
v_res_147_ = l_Lean_Meta_Grind_Order_instDecidableLEWeight(v_a_145_, v_b_146_);
lean_dec_ref(v_b_146_);
lean_dec_ref(v_a_145_);
v_r_148_ = lean_box(v_res_147_);
return v_r_148_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_instDecidableLTWeight(lean_object* v_a_149_, lean_object* v_b_150_){
_start:
{
uint8_t v___x_151_; uint8_t v___x_152_; uint8_t v___x_153_; 
v___x_151_ = l_Lean_Meta_Grind_Order_Weight_compare(v_a_149_, v_b_150_);
v___x_152_ = 0;
v___x_153_ = l_instDecidableEqOrdering(v___x_151_, v___x_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instDecidableLTWeight___boxed(lean_object* v_a_154_, lean_object* v_b_155_){
_start:
{
uint8_t v_res_156_; lean_object* v_r_157_; 
v_res_156_ = l_Lean_Meta_Grind_Order_instDecidableLTWeight(v_a_154_, v_b_155_);
lean_dec_ref(v_b_155_);
lean_dec_ref(v_a_154_);
v_r_157_ = lean_box(v_res_156_);
return v_r_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_add(lean_object* v_a_158_, lean_object* v_b_159_){
_start:
{
lean_object* v_k_160_; uint8_t v_strict_161_; lean_object* v_k_162_; uint8_t v_strict_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_174_; 
v_k_160_ = lean_ctor_get(v_a_158_, 0);
v_strict_161_ = lean_ctor_get_uint8(v_a_158_, sizeof(void*)*1);
v_k_162_ = lean_ctor_get(v_b_159_, 0);
v_strict_163_ = lean_ctor_get_uint8(v_b_159_, sizeof(void*)*1);
v_isSharedCheck_174_ = !lean_is_exclusive(v_b_159_);
if (v_isSharedCheck_174_ == 0)
{
v___x_165_ = v_b_159_;
v_isShared_166_ = v_isSharedCheck_174_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_k_162_);
lean_dec(v_b_159_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_174_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
lean_object* v___x_167_; 
v___x_167_ = lean_int_add(v_k_160_, v_k_162_);
lean_dec(v_k_162_);
if (v_strict_161_ == 0)
{
lean_object* v___x_169_; 
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_167_);
v___x_169_ = v___x_165_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v___x_167_);
lean_ctor_set_uint8(v_reuseFailAlloc_170_, sizeof(void*)*1, v_strict_163_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
else
{
lean_object* v___x_172_; 
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_167_);
v___x_172_ = v___x_165_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v___x_167_);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
lean_ctor_set_uint8(v___x_172_, sizeof(void*)*1, v_strict_161_);
return v___x_172_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_add___boxed(lean_object* v_a_175_, lean_object* v_b_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Lean_Meta_Grind_Order_Weight_add(v_a_175_, v_b_176_);
lean_dec_ref(v_a_175_);
return v_res_177_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_Weight_isNeg(lean_object* v_a_180_){
_start:
{
lean_object* v_k_181_; uint8_t v_strict_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v_k_181_ = lean_ctor_get(v_a_180_, 0);
v_strict_182_ = lean_ctor_get_uint8(v_a_180_, sizeof(void*)*1);
v___x_183_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0);
v___x_184_ = lean_int_dec_lt(v_k_181_, v___x_183_);
if (v___x_184_ == 0)
{
uint8_t v___x_185_; 
v___x_185_ = lean_int_dec_eq(v_k_181_, v___x_183_);
if (v___x_185_ == 0)
{
return v___x_185_;
}
else
{
return v_strict_182_;
}
}
else
{
return v___x_184_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_isNeg___boxed(lean_object* v_a_186_){
_start:
{
uint8_t v_res_187_; lean_object* v_r_188_; 
v_res_187_ = l_Lean_Meta_Grind_Order_Weight_isNeg(v_a_186_);
lean_dec_ref(v_a_186_);
v_r_188_ = lean_box(v_res_187_);
return v_r_188_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_Weight_isZero(lean_object* v_a_189_){
_start:
{
lean_object* v_k_190_; uint8_t v_strict_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v_k_190_ = lean_ctor_get(v_a_189_, 0);
v_strict_191_ = lean_ctor_get_uint8(v_a_189_, sizeof(void*)*1);
v___x_192_ = lean_obj_once(&l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0, &l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_Cnstr_pp___redArg___closed__0);
v___x_193_ = lean_int_dec_eq(v_k_190_, v___x_192_);
if (v___x_193_ == 0)
{
return v___x_193_;
}
else
{
if (v_strict_191_ == 0)
{
return v___x_193_;
}
else
{
uint8_t v___x_194_; 
v___x_194_ = 0;
return v___x_194_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Weight_isZero___boxed(lean_object* v_a_195_){
_start:
{
uint8_t v_res_196_; lean_object* v_r_197_; 
v_res_196_ = l_Lean_Meta_Grind_Order_Weight_isZero(v_a_195_);
lean_dec_ref(v_a_195_);
v_r_197_ = lean_box(v_res_196_);
return v_r_197_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0(lean_object* v_xs_198_, lean_object* v_i_199_){
_start:
{
lean_object* v_size_200_; uint8_t v___x_201_; 
v_size_200_ = lean_ctor_get(v_xs_198_, 2);
v___x_201_ = lean_nat_dec_lt(v_i_199_, v_size_200_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0___boxed(lean_object* v_xs_202_, lean_object* v_i_203_){
_start:
{
uint8_t v_res_204_; lean_object* v_r_205_; 
v_res_204_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0(v_xs_202_, v_i_203_);
lean_dec(v_i_203_);
lean_dec_ref(v_xs_202_);
v_r_205_ = lean_box(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_206_, lean_object* v_vals_207_, lean_object* v_k_208_, lean_object* v_miss_209_, size_t v_i_210_){
_start:
{
size_t v___x_211_; uint8_t v___x_212_; 
v___x_211_ = lean_array_size(v_keys_206_);
v___x_212_ = lean_usize_dec_lt(v_i_210_, v___x_211_);
if (v___x_212_ == 0)
{
lean_inc(v_miss_209_);
return v_miss_209_;
}
else
{
lean_object* v_key_213_; uint8_t v___x_214_; 
v_key_213_ = lean_array_uget_borrowed(v_keys_206_, v_i_210_);
v___x_214_ = lean_nat_dec_eq(v_k_208_, v_key_213_);
if (v___x_214_ == 0)
{
size_t v___x_215_; size_t v___x_216_; 
v___x_215_ = ((size_t)1ULL);
v___x_216_ = lean_usize_add(v_i_210_, v___x_215_);
v_i_210_ = v___x_216_;
goto _start;
}
else
{
lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_218_ = lean_array_uget_borrowed(v_vals_207_, v_i_210_);
lean_inc(v___x_218_);
v___x_219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_219_, 0, v___x_218_);
return v___x_219_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_220_, lean_object* v_vals_221_, lean_object* v_k_222_, lean_object* v_miss_223_, lean_object* v_i_224_){
_start:
{
size_t v_i_boxed_225_; lean_object* v_res_226_; 
v_i_boxed_225_ = lean_unbox_usize(v_i_224_);
lean_dec(v_i_224_);
v_res_226_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg(v_keys_220_, v_vals_221_, v_k_222_, v_miss_223_, v_i_boxed_225_);
lean_dec(v_miss_223_);
lean_dec(v_k_222_);
lean_dec_ref(v_vals_221_);
lean_dec_ref(v_keys_220_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg(lean_object* v_x_227_, size_t v_x_228_, lean_object* v_x_229_){
_start:
{
if (lean_ptr_tag(v_x_227_) == 0)
{
lean_object* v_es_230_; lean_object* v___x_231_; size_t v___x_232_; size_t v___x_233_; lean_object* v_j_234_; lean_object* v___x_235_; 
v_es_230_ = lean_ctor_get(v_x_227_, 0);
v___x_231_ = lean_box(2);
v___x_232_ = ((size_t)31ULL);
v___x_233_ = lean_usize_land(v_x_228_, v___x_232_);
v_j_234_ = lean_usize_to_nat(v___x_233_);
v___x_235_ = lean_array_get_borrowed(v___x_231_, v_es_230_, v_j_234_);
lean_dec(v_j_234_);
switch(lean_obj_tag(v___x_235_))
{
case 0:
{
lean_object* v_key_236_; lean_object* v_val_237_; uint8_t v___x_238_; 
v_key_236_ = lean_ctor_get(v___x_235_, 0);
v_val_237_ = lean_ctor_get(v___x_235_, 1);
v___x_238_ = lean_nat_dec_eq(v_x_229_, v_key_236_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; 
v___x_239_ = lean_box(0);
return v___x_239_;
}
else
{
lean_object* v___x_240_; 
lean_inc(v_val_237_);
v___x_240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_240_, 0, v_val_237_);
return v___x_240_;
}
}
case 1:
{
lean_object* v_node_241_; size_t v___x_242_; size_t v___x_243_; 
v_node_241_ = lean_ctor_get(v___x_235_, 0);
v___x_242_ = ((size_t)5ULL);
v___x_243_ = lean_usize_shift_right(v_x_228_, v___x_242_);
v_x_227_ = v_node_241_;
v_x_228_ = v___x_243_;
goto _start;
}
case 2:
{
lean_object* v___x_245_; 
v___x_245_ = lean_box(0);
return v___x_245_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_246_; lean_object* v_vs_247_; lean_object* v___x_248_; size_t v_i_249_; lean_object* v___x_250_; 
v_ks_246_ = lean_ctor_get(v_x_227_, 0);
v_vs_247_ = lean_ctor_get(v_x_227_, 1);
v___x_248_ = lean_box(0);
v_i_249_ = ((size_t)0ULL);
v___x_250_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg(v_ks_246_, v_vs_247_, v_x_229_, v___x_248_, v_i_249_);
return v___x_250_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_251_, lean_object* v_x_252_, lean_object* v_x_253_){
_start:
{
size_t v_x_3743__boxed_254_; lean_object* v_res_255_; 
v_x_3743__boxed_254_ = lean_unbox_usize(v_x_252_);
lean_dec(v_x_252_);
v_res_255_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg(v_x_251_, v_x_3743__boxed_254_, v_x_253_);
lean_dec(v_x_253_);
lean_dec_ref(v_x_251_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(lean_object* v_x_256_, lean_object* v_x_257_){
_start:
{
uint64_t v___x_258_; size_t v___x_259_; lean_object* v___x_260_; 
v___x_258_ = lean_uint64_of_nat(v_x_257_);
v___x_259_ = lean_uint64_to_usize(v___x_258_);
v___x_260_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg(v_x_256_, v___x_259_, v_x_257_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg___boxed(lean_object* v_x_261_, lean_object* v_x_262_){
_start:
{
lean_object* v_res_263_; 
v_res_263_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v_x_261_, v_x_262_);
lean_dec(v_x_262_);
lean_dec_ref(v_x_261_);
return v_res_263_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0(void){
_start:
{
lean_object* v___x_264_; 
v___x_264_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___redArg(lean_object* v_u_265_, lean_object* v_v_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
lean_object* v___x_271_; 
v___x_271_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_267_, v_a_268_, v_a_269_);
if (lean_ptr_tag(v___x_271_) == 0)
{
lean_object* v_a_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_335_; 
v_a_272_ = lean_ctor_get(v___x_271_, 0);
v_isSharedCheck_335_ = !lean_is_exclusive(v___x_271_);
if (v_isSharedCheck_335_ == 0)
{
v___x_274_ = v___x_271_;
v_isShared_275_ = v_isSharedCheck_335_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_a_272_);
lean_dec(v___x_271_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_335_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___y_277_; lean_object* v___y_283_; lean_object* v___y_284_; lean_object* v___y_285_; lean_object* v_zero_x3f_304_; lean_object* v_targets_305_; lean_object* v___x_306_; lean_object* v___y_308_; uint8_t v___x_332_; 
v_zero_x3f_304_ = lean_ctor_get(v_a_272_, 6);
lean_inc(v_zero_x3f_304_);
v_targets_305_ = lean_ctor_get(v_a_272_, 9);
lean_inc_ref(v_targets_305_);
lean_dec(v_a_272_);
v___x_306_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0, &l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0);
v___x_332_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0(v_targets_305_, v_u_265_);
if (v___x_332_ == 0)
{
lean_object* v___x_333_; 
v___x_333_ = l_outOfBounds___redArg(v___x_306_);
v___y_308_ = v___x_333_;
goto v___jp_307_;
}
else
{
lean_object* v___x_334_; 
v___x_334_ = l_Lean_PersistentArray_get_x21___redArg(v___x_306_, v_targets_305_, v_u_265_);
v___y_308_ = v___x_334_;
goto v___jp_307_;
}
v___jp_276_:
{
lean_object* v___x_278_; lean_object* v___x_280_; 
v___x_278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_278_, 0, v___y_277_);
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 0, v___x_278_);
v___x_280_ = v___x_274_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v___x_278_);
v___x_280_ = v_reuseFailAlloc_281_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
return v___x_280_;
}
}
v___jp_282_:
{
lean_object* v___x_286_; 
v___x_286_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_285_, v_v_266_);
lean_dec_ref(v___y_285_);
if (lean_obj_tag(v___x_286_) == 1)
{
lean_object* v_val_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_302_; 
v_val_287_ = lean_ctor_get(v___x_286_, 0);
v_isSharedCheck_302_ = !lean_is_exclusive(v___x_286_);
if (v_isSharedCheck_302_ == 0)
{
v___x_289_ = v___x_286_;
v_isShared_290_ = v_isSharedCheck_302_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_val_287_);
lean_dec(v___x_286_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_302_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v___x_291_; 
v___x_291_ = l_Lean_Meta_Grind_Order_Weight_add(v___y_284_, v_val_287_);
lean_dec_ref(v___y_284_);
if (!lean_is_scalar(v___y_283_))
{
lean_object* v_val_296_; uint8_t v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v___x_301_; 
lean_del_object(v___x_289_);
v_val_296_ = lean_ctor_get(v___y_283_, 0);
lean_inc(v_val_296_);
lean_dec_ref_known(v___y_283_, 1);
v___x_297_ = l_Lean_Meta_Grind_Order_Weight_compare(v___x_291_, v_val_296_);
v___x_298_ = lean_box(v___x_297_);
v___x_299_ = lean_obj_tag_nat(v___x_298_);
lean_dec(v___x_298_);
v___x_300_ = lean_unsigned_to_nat(0u);
v___x_301_ = lean_nat_dec_eq(v___x_299_, v___x_300_);
if (v___x_301_ == 0)
{
lean_dec_ref(v___x_291_);
v___y_277_ = v_val_296_;
goto v___jp_276_;
}
else
{
lean_dec(v_val_296_);
v___y_277_ = v___x_291_;
goto v___jp_276_;
}
}
else
{
lean_object* v___x_293_; 
lean_del_object(v___x_274_);
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 0, v___x_291_);
v___x_293_ = v___x_289_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_295_; 
v_reuseFailAlloc_295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_295_, 0, v___x_291_);
v___x_293_ = v_reuseFailAlloc_295_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
lean_object* v___x_294_; 
v___x_294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
return v___x_294_;
}
}
}
}
else
{
lean_object* v___x_303_; 
lean_dec(v___x_286_);
lean_dec_ref(v___y_284_);
lean_del_object(v___x_274_);
v___x_303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_303_, 0, v___y_283_);
return v___x_303_;
}
}
v___jp_307_:
{
lean_object* v___x_309_; 
v___x_309_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_308_, v_v_266_);
if (lean_obj_tag(v_zero_x3f_304_) == 1)
{
lean_object* v_val_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_330_; 
v_val_310_ = lean_ctor_get(v_zero_x3f_304_, 0);
v_isSharedCheck_330_ = !lean_is_exclusive(v_zero_x3f_304_);
if (v_isSharedCheck_330_ == 0)
{
v___x_312_ = v_zero_x3f_304_;
v_isShared_313_ = v_isSharedCheck_330_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_val_310_);
lean_dec(v_zero_x3f_304_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_330_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
uint8_t v___x_314_; 
v___x_314_ = lean_nat_dec_eq(v_u_265_, v_val_310_);
if (v___x_314_ == 0)
{
uint8_t v___x_315_; 
v___x_315_ = lean_nat_dec_eq(v_v_266_, v_val_310_);
if (v___x_315_ == 0)
{
lean_object* v___x_316_; 
v___x_316_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_308_, v_val_310_);
lean_dec_ref(v___y_308_);
if (lean_obj_tag(v___x_316_) == 1)
{
lean_object* v_val_317_; uint8_t v___x_318_; 
lean_del_object(v___x_312_);
v_val_317_ = lean_ctor_get(v___x_316_, 0);
lean_inc(v_val_317_);
lean_dec_ref_known(v___x_316_, 1);
v___x_318_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg___lam__0(v_targets_305_, v_val_310_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; 
lean_dec(v_val_310_);
lean_dec_ref(v_targets_305_);
v___x_319_ = l_outOfBounds___redArg(v___x_306_);
v___y_283_ = v___x_309_;
v___y_284_ = v_val_317_;
v___y_285_ = v___x_319_;
goto v___jp_282_;
}
else
{
lean_object* v___x_320_; 
v___x_320_ = l_Lean_PersistentArray_get_x21___redArg(v___x_306_, v_targets_305_, v_val_310_);
lean_dec(v_val_310_);
lean_dec_ref(v_targets_305_);
v___y_283_ = v___x_309_;
v___y_284_ = v_val_317_;
v___y_285_ = v___x_320_;
goto v___jp_282_;
}
}
else
{
lean_object* v___x_322_; 
lean_dec(v___x_316_);
lean_dec(v_val_310_);
lean_dec_ref(v_targets_305_);
lean_del_object(v___x_274_);
if (v_isShared_313_ == 0)
{
lean_ctor_set_tag(v___x_312_, 0);
lean_ctor_set(v___x_312_, 0, v___x_309_);
v___x_322_ = v___x_312_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v___x_309_);
v___x_322_ = v_reuseFailAlloc_323_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
return v___x_322_;
}
}
}
else
{
lean_object* v___x_325_; 
lean_dec(v_val_310_);
lean_dec_ref(v___y_308_);
lean_dec_ref(v_targets_305_);
lean_del_object(v___x_274_);
if (v_isShared_313_ == 0)
{
lean_ctor_set_tag(v___x_312_, 0);
lean_ctor_set(v___x_312_, 0, v___x_309_);
v___x_325_ = v___x_312_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v___x_309_);
v___x_325_ = v_reuseFailAlloc_326_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
return v___x_325_;
}
}
}
else
{
lean_object* v___x_328_; 
lean_dec(v_val_310_);
lean_dec_ref(v___y_308_);
lean_dec_ref(v_targets_305_);
lean_del_object(v___x_274_);
if (v_isShared_313_ == 0)
{
lean_ctor_set_tag(v___x_312_, 0);
lean_ctor_set(v___x_312_, 0, v___x_309_);
v___x_328_ = v___x_312_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v___x_309_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
}
}
else
{
lean_object* v___x_331_; 
lean_dec_ref(v___y_308_);
lean_dec_ref(v_targets_305_);
lean_dec(v_zero_x3f_304_);
lean_del_object(v___x_274_);
v___x_331_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_331_, 0, v___x_309_);
return v___x_331_;
}
}
}
}
else
{
lean_object* v_a_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_343_; 
v_a_336_ = lean_ctor_get(v___x_271_, 0);
v_isSharedCheck_343_ = !lean_is_exclusive(v___x_271_);
if (v_isSharedCheck_343_ == 0)
{
v___x_338_ = v___x_271_;
v_isShared_339_ = v_isSharedCheck_343_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_a_336_);
lean_dec(v___x_271_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_343_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
lean_object* v___x_341_; 
if (v_isShared_339_ == 0)
{
v___x_341_ = v___x_338_;
goto v_reusejp_340_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v_a_336_);
v___x_341_ = v_reuseFailAlloc_342_;
goto v_reusejp_340_;
}
v_reusejp_340_:
{
return v___x_341_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___redArg___boxed(lean_object* v_u_344_, lean_object* v_v_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_u_344_, v_v_345_, v_a_346_, v_a_347_, v_a_348_);
lean_dec_ref(v_a_348_);
lean_dec(v_a_347_);
lean_dec(v_a_346_);
lean_dec(v_v_345_);
lean_dec(v_u_344_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f(lean_object* v_u_351_, lean_object* v_v_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = l_Lean_Meta_Grind_Order_getDist_x3f___redArg(v_u_351_, v_v_352_, v_a_353_, v_a_354_, v_a_362_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_getDist_x3f___boxed(lean_object* v_u_366_, lean_object* v_v_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_){
_start:
{
lean_object* v_res_380_; 
v_res_380_ = l_Lean_Meta_Grind_Order_getDist_x3f(v_u_366_, v_v_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_);
lean_dec(v_a_378_);
lean_dec_ref(v_a_377_);
lean_dec(v_a_376_);
lean_dec_ref(v_a_375_);
lean_dec(v_a_374_);
lean_dec_ref(v_a_373_);
lean_dec(v_a_372_);
lean_dec_ref(v_a_371_);
lean_dec(v_a_370_);
lean_dec(v_a_369_);
lean_dec(v_a_368_);
lean_dec(v_v_367_);
lean_dec(v_u_366_);
return v_res_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0(lean_object* v_00_u03b2_381_, lean_object* v_x_382_, lean_object* v_x_383_){
_start:
{
lean_object* v___x_384_; 
v___x_384_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v_x_382_, v_x_383_);
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___boxed(lean_object* v_00_u03b2_385_, lean_object* v_x_386_, lean_object* v_x_387_){
_start:
{
lean_object* v_res_388_; 
v_res_388_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0(v_00_u03b2_385_, v_x_386_, v_x_387_);
lean_dec(v_x_387_);
lean_dec_ref(v_x_386_);
return v_res_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0(lean_object* v_00_u03b2_389_, lean_object* v_x_390_, size_t v_x_391_, lean_object* v_x_392_){
_start:
{
lean_object* v___x_393_; 
v___x_393_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___redArg(v_x_390_, v_x_391_, v_x_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_394_, lean_object* v_x_395_, lean_object* v_x_396_, lean_object* v_x_397_){
_start:
{
size_t v_x_3963__boxed_398_; lean_object* v_res_399_; 
v_x_3963__boxed_398_ = lean_unbox_usize(v_x_396_);
lean_dec(v_x_396_);
v_res_399_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0(v_00_u03b2_394_, v_x_395_, v_x_3963__boxed_398_, v_x_397_);
lean_dec(v_x_397_);
lean_dec_ref(v_x_395_);
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_400_, lean_object* v_keys_401_, lean_object* v_vals_402_, lean_object* v_heq_403_, lean_object* v_k_404_, lean_object* v_miss_405_, size_t v_i_406_){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___redArg(v_keys_401_, v_vals_402_, v_k_404_, v_miss_405_, v_i_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_408_, lean_object* v_keys_409_, lean_object* v_vals_410_, lean_object* v_heq_411_, lean_object* v_k_412_, lean_object* v_miss_413_, lean_object* v_i_414_){
_start:
{
size_t v_i_boxed_415_; lean_object* v_res_416_; 
v_i_boxed_415_ = lean_unbox_usize(v_i_414_);
lean_dec(v_i_414_);
v_res_416_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0_spec__0_spec__1(v_00_u03b2_408_, v_keys_409_, v_vals_410_, v_heq_411_, v_k_412_, v_miss_413_, v_i_boxed_415_);
lean_dec(v_miss_413_);
lean_dec(v_k_412_);
lean_dec_ref(v_vals_410_);
lean_dec_ref(v_keys_409_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPathViaZero___redArg(lean_object* v_u_417_, lean_object* v_v_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_){
_start:
{
lean_object* v___x_423_; 
v___x_423_ = l_Lean_Meta_Grind_Order_getStruct___redArg(v_a_419_, v_a_420_, v_a_421_);
if (lean_ptr_tag(v___x_423_) == 0)
{
lean_object* v_a_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_495_; 
v_a_424_ = lean_ctor_get(v___x_423_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v___x_423_);
if (v_isSharedCheck_495_ == 0)
{
v___x_426_ = v___x_423_;
v_isShared_427_ = v_isSharedCheck_495_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_a_424_);
lean_dec(v___x_423_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_495_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v_zero_x3f_434_; 
v_zero_x3f_434_ = lean_ctor_get(v_a_424_, 6);
lean_inc(v_zero_x3f_434_);
if (lean_obj_tag(v_zero_x3f_434_) == 1)
{
lean_object* v_targets_435_; lean_object* v_val_436_; lean_object* v___x_438_; uint8_t v_isShared_439_; uint8_t v_isSharedCheck_491_; 
v_targets_435_ = lean_ctor_get(v_a_424_, 9);
lean_inc_ref(v_targets_435_);
lean_dec(v_a_424_);
v_val_436_ = lean_ctor_get(v_zero_x3f_434_, 0);
v_isSharedCheck_491_ = !lean_is_exclusive(v_zero_x3f_434_);
if (v_isSharedCheck_491_ == 0)
{
v___x_438_ = v_zero_x3f_434_;
v_isShared_439_ = v_isSharedCheck_491_;
goto v_resetjp_437_;
}
else
{
lean_inc(v_val_436_);
lean_dec(v_zero_x3f_434_);
v___x_438_ = lean_box(0);
v_isShared_439_ = v_isSharedCheck_491_;
goto v_resetjp_437_;
}
v_resetjp_437_:
{
uint8_t v___x_440_; 
v___x_440_ = lean_nat_dec_eq(v_u_417_, v_val_436_);
if (v___x_440_ == 0)
{
uint8_t v___x_441_; 
v___x_441_ = lean_nat_dec_eq(v_v_418_, v_val_436_);
if (v___x_441_ == 0)
{
lean_object* v_size_442_; lean_object* v___x_443_; uint8_t v___x_444_; lean_object* v___y_446_; lean_object* v___y_447_; lean_object* v___y_448_; lean_object* v___y_470_; lean_object* v___y_471_; lean_object* v___y_480_; uint8_t v___x_488_; 
lean_del_object(v___x_426_);
v_size_442_ = lean_ctor_get(v_targets_435_, 2);
v___x_443_ = lean_obj_once(&l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0, &l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Order_getDist_x3f___redArg___closed__0);
v___x_444_ = 1;
v___x_488_ = lean_nat_dec_lt(v_u_417_, v_size_442_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; 
v___x_489_ = l_outOfBounds___redArg(v___x_443_);
v___y_480_ = v___x_489_;
goto v___jp_479_;
}
else
{
lean_object* v___x_490_; 
v___x_490_ = l_Lean_PersistentArray_get_x21___redArg(v___x_443_, v_targets_435_, v_u_417_);
v___y_480_ = v___x_490_;
goto v___jp_479_;
}
v___jp_445_:
{
lean_object* v___x_449_; 
v___x_449_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_448_, v_v_418_);
lean_dec_ref(v___y_448_);
if (lean_obj_tag(v___x_449_) == 1)
{
lean_object* v_val_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_464_; 
lean_del_object(v___x_438_);
v_val_450_ = lean_ctor_get(v___x_449_, 0);
v_isSharedCheck_464_ = !lean_is_exclusive(v___x_449_);
if (v_isSharedCheck_464_ == 0)
{
v___x_452_ = v___x_449_;
v_isShared_453_ = v_isSharedCheck_464_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_val_450_);
lean_dec(v___x_449_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_464_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_454_; uint8_t v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; uint8_t v___x_459_; lean_object* v___x_460_; lean_object* v___x_462_; 
v___x_454_ = l_Lean_Meta_Grind_Order_Weight_add(v___y_447_, v___y_446_);
lean_dec_ref(v___y_447_);
v___x_455_ = l_Lean_Meta_Grind_Order_Weight_compare(v___x_454_, v_val_450_);
lean_dec(v_val_450_);
lean_dec_ref(v___x_454_);
v___x_456_ = lean_box(v___x_455_);
v___x_457_ = lean_obj_tag_nat(v___x_456_);
lean_dec(v___x_456_);
v___x_458_ = lean_unsigned_to_nat(0u);
v___x_459_ = lean_nat_dec_eq(v___x_457_, v___x_458_);
v___x_460_ = lean_box(v___x_459_);
if (v_isShared_453_ == 0)
{
lean_ctor_set_tag(v___x_452_, 0);
lean_ctor_set(v___x_452_, 0, v___x_460_);
v___x_462_ = v___x_452_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_460_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
}
else
{
lean_object* v___x_465_; lean_object* v___x_467_; 
lean_dec(v___x_449_);
lean_dec_ref(v___y_447_);
lean_dec_ref(v___y_446_);
v___x_465_ = lean_box(v___x_444_);
if (v_isShared_439_ == 0)
{
lean_ctor_set_tag(v___x_438_, 0);
lean_ctor_set(v___x_438_, 0, v___x_465_);
v___x_467_ = v___x_438_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v___x_465_);
v___x_467_ = v_reuseFailAlloc_468_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
return v___x_467_;
}
}
}
v___jp_469_:
{
lean_object* v___x_472_; 
v___x_472_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_471_, v_v_418_);
lean_dec_ref(v___y_471_);
if (lean_obj_tag(v___x_472_) == 1)
{
lean_object* v_val_473_; uint8_t v___x_474_; 
v_val_473_ = lean_ctor_get(v___x_472_, 0);
lean_inc(v_val_473_);
lean_dec_ref_known(v___x_472_, 1);
v___x_474_ = lean_nat_dec_lt(v_u_417_, v_size_442_);
if (v___x_474_ == 0)
{
lean_object* v___x_475_; 
lean_dec_ref(v_targets_435_);
v___x_475_ = l_outOfBounds___redArg(v___x_443_);
v___y_446_ = v_val_473_;
v___y_447_ = v___y_470_;
v___y_448_ = v___x_475_;
goto v___jp_445_;
}
else
{
lean_object* v___x_476_; 
v___x_476_ = l_Lean_PersistentArray_get_x21___redArg(v___x_443_, v_targets_435_, v_u_417_);
lean_dec_ref(v_targets_435_);
v___y_446_ = v_val_473_;
v___y_447_ = v___y_470_;
v___y_448_ = v___x_476_;
goto v___jp_445_;
}
}
else
{
lean_object* v___x_477_; lean_object* v___x_478_; 
lean_dec(v___x_472_);
lean_dec_ref(v___y_470_);
lean_del_object(v___x_438_);
lean_dec_ref(v_targets_435_);
v___x_477_ = lean_box(v___x_441_);
v___x_478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_478_, 0, v___x_477_);
return v___x_478_;
}
}
v___jp_479_:
{
lean_object* v___x_481_; 
v___x_481_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Order_getDist_x3f_spec__0___redArg(v___y_480_, v_val_436_);
lean_dec_ref(v___y_480_);
if (lean_obj_tag(v___x_481_) == 1)
{
lean_object* v_val_482_; uint8_t v___x_483_; 
v_val_482_ = lean_ctor_get(v___x_481_, 0);
lean_inc(v_val_482_);
lean_dec_ref_known(v___x_481_, 1);
v___x_483_ = lean_nat_dec_lt(v_val_436_, v_size_442_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; 
lean_dec(v_val_436_);
v___x_484_ = l_outOfBounds___redArg(v___x_443_);
v___y_470_ = v_val_482_;
v___y_471_ = v___x_484_;
goto v___jp_469_;
}
else
{
lean_object* v___x_485_; 
v___x_485_ = l_Lean_PersistentArray_get_x21___redArg(v___x_443_, v_targets_435_, v_val_436_);
lean_dec(v_val_436_);
v___y_470_ = v_val_482_;
v___y_471_ = v___x_485_;
goto v___jp_469_;
}
}
else
{
lean_object* v___x_486_; lean_object* v___x_487_; 
lean_dec(v___x_481_);
lean_del_object(v___x_438_);
lean_dec(v_val_436_);
lean_dec_ref(v_targets_435_);
v___x_486_ = lean_box(v___x_441_);
v___x_487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_487_, 0, v___x_486_);
return v___x_487_;
}
}
}
else
{
lean_del_object(v___x_438_);
lean_dec(v_val_436_);
lean_dec_ref(v_targets_435_);
goto v___jp_428_;
}
}
else
{
lean_del_object(v___x_438_);
lean_dec(v_val_436_);
lean_dec_ref(v_targets_435_);
goto v___jp_428_;
}
}
}
else
{
uint8_t v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
lean_dec(v_zero_x3f_434_);
lean_del_object(v___x_426_);
lean_dec(v_a_424_);
v___x_492_ = 0;
v___x_493_ = lean_box(v___x_492_);
v___x_494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
return v___x_494_;
}
v___jp_428_:
{
uint8_t v___x_429_; lean_object* v___x_430_; lean_object* v___x_432_; 
v___x_429_ = 0;
v___x_430_ = lean_box(v___x_429_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 0, v___x_430_);
v___x_432_ = v___x_426_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v___x_430_);
v___x_432_ = v_reuseFailAlloc_433_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
return v___x_432_;
}
}
}
}
else
{
lean_object* v_a_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_503_; 
v_a_496_ = lean_ctor_get(v___x_423_, 0);
v_isSharedCheck_503_ = !lean_is_exclusive(v___x_423_);
if (v_isSharedCheck_503_ == 0)
{
v___x_498_ = v___x_423_;
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_a_496_);
lean_dec(v___x_423_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_501_; 
if (v_isShared_499_ == 0)
{
v___x_501_ = v___x_498_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v_a_496_);
v___x_501_ = v_reuseFailAlloc_502_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
return v___x_501_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPathViaZero___redArg___boxed(lean_object* v_u_504_, lean_object* v_v_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_){
_start:
{
lean_object* v_res_510_; 
v_res_510_ = l_Lean_Meta_Grind_Order_isPathViaZero___redArg(v_u_504_, v_v_505_, v_a_506_, v_a_507_, v_a_508_);
lean_dec_ref(v_a_508_);
lean_dec(v_a_507_);
lean_dec(v_a_506_);
lean_dec(v_v_505_);
lean_dec(v_u_504_);
return v_res_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPathViaZero(lean_object* v_u_511_, lean_object* v_v_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = l_Lean_Meta_Grind_Order_isPathViaZero___redArg(v_u_511_, v_v_512_, v_a_513_, v_a_514_, v_a_522_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_isPathViaZero___boxed(lean_object* v_u_526_, lean_object* v_v_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l_Lean_Meta_Grind_Order_isPathViaZero(v_u_526_, v_v_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_);
lean_dec(v_a_538_);
lean_dec_ref(v_a_537_);
lean_dec(v_a_536_);
lean_dec_ref(v_a_535_);
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
lean_dec(v_a_532_);
lean_dec_ref(v_a_531_);
lean_dec(v_a_530_);
lean_dec(v_a_529_);
lean_dec(v_a_528_);
lean_dec(v_v_527_);
lean_dec(v_u_526_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instToStringWeight___lam__0(lean_object* v_a_542_){
_start:
{
uint8_t v_strict_543_; 
v_strict_543_ = lean_ctor_get_uint8(v_a_542_, sizeof(void*)*1);
if (v_strict_543_ == 0)
{
lean_object* v_k_544_; lean_object* v___x_545_; 
v_k_544_ = lean_ctor_get(v_a_542_, 0);
v___x_545_ = l_Int_repr(v_k_544_);
return v___x_545_;
}
else
{
lean_object* v_k_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; 
v_k_546_ = lean_ctor_get(v_a_542_, 0);
v___x_547_ = l_Int_repr(v_k_546_);
v___x_548_ = ((lean_object*)(l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___closed__0));
v___x_549_ = lean_string_append(v___x_547_, v___x_548_);
return v___x_549_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___boxed(lean_object* v_a_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_Lean_Meta_Grind_Order_instToStringWeight___lam__0(v_a_550_);
lean_dec_ref(v_a_550_);
return v_res_551_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__1(void){
_start:
{
lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_555_ = ((lean_object*)(l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__0));
v___x_556_ = l_Lean_stringToMessageData(v___x_555_);
return v___x_556_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3(void){
_start:
{
lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_558_ = ((lean_object*)(l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__2));
v___x_559_ = l_Lean_stringToMessageData(v___x_558_);
return v___x_559_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__5(void){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_561_ = ((lean_object*)(l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__4));
v___x_562_ = l_Lean_stringToMessageData(v___x_561_);
return v___x_562_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__7(void){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_564_ = ((lean_object*)(l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__6));
v___x_565_ = l_Lean_stringToMessageData(v___x_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(lean_object* v_todo_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_){
_start:
{
switch(lean_ptr_tag(v_todo_566_))
{
case 0:
{
lean_object* v_e_571_; lean_object* v_u_572_; lean_object* v_v_573_; lean_object* v_k_x27_574_; lean_object* v___x_575_; 
v_e_571_ = lean_ctor_get(v_todo_566_, 1);
lean_inc_ref(v_e_571_);
v_u_572_ = lean_ctor_get(v_todo_566_, 2);
lean_inc(v_u_572_);
v_v_573_ = lean_ctor_get(v_todo_566_, 3);
lean_inc(v_v_573_);
v_k_x27_574_ = lean_ctor_get(v_todo_566_, 4);
lean_inc_ref(v_k_x27_574_);
lean_dec_ref_known(v_todo_566_, 5);
v___x_575_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_572_, v_a_567_, v_a_568_, v_a_569_);
lean_dec(v_u_572_);
if (lean_ptr_tag(v___x_575_) == 0)
{
lean_object* v_a_576_; lean_object* v___x_577_; 
v_a_576_ = lean_ctor_get(v___x_575_, 0);
lean_inc(v_a_576_);
lean_dec_ref_known(v___x_575_, 1);
v___x_577_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_573_, v_a_567_, v_a_568_, v_a_569_);
lean_dec(v_v_573_);
if (lean_ptr_tag(v___x_577_) == 0)
{
lean_object* v_a_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_607_; 
v_a_578_ = lean_ctor_get(v___x_577_, 0);
v_isSharedCheck_607_ = !lean_is_exclusive(v___x_577_);
if (v_isSharedCheck_607_ == 0)
{
v___x_580_ = v___x_577_;
v_isShared_581_ = v_isSharedCheck_607_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_a_578_);
lean_dec(v___x_577_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_607_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v_k_587_; uint8_t v_strict_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___y_596_; 
v___x_582_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__1, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__1);
v___x_583_ = l_Lean_MessageData_ofExpr(v_e_571_);
v___x_584_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_584_, 0, v___x_582_);
lean_ctor_set(v___x_584_, 1, v___x_583_);
v___x_585_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3);
v___x_586_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_586_, 0, v___x_584_);
lean_ctor_set(v___x_586_, 1, v___x_585_);
v_k_587_ = lean_ctor_get(v_k_x27_574_, 0);
lean_inc(v_k_587_);
v_strict_588_ = lean_ctor_get_uint8(v_k_x27_574_, sizeof(void*)*1);
lean_dec_ref(v_k_x27_574_);
v___x_589_ = l_Lean_MessageData_ofExpr(v_a_576_);
v___x_590_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_590_, 0, v___x_586_);
lean_ctor_set(v___x_590_, 1, v___x_589_);
v___x_591_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
lean_ctor_set(v___x_591_, 1, v___x_585_);
v___x_592_ = l_Lean_MessageData_ofExpr(v_a_578_);
v___x_593_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_593_, 0, v___x_591_);
lean_ctor_set(v___x_593_, 1, v___x_592_);
v___x_594_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_593_);
lean_ctor_set(v___x_594_, 1, v___x_585_);
if (v_strict_588_ == 0)
{
lean_object* v___x_603_; 
v___x_603_ = l_Int_repr(v_k_587_);
lean_dec(v_k_587_);
v___y_596_ = v___x_603_;
goto v___jp_595_;
}
else
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_604_ = l_Int_repr(v_k_587_);
lean_dec(v_k_587_);
v___x_605_ = ((lean_object*)(l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___closed__0));
v___x_606_ = lean_string_append(v___x_604_, v___x_605_);
v___y_596_ = v___x_606_;
goto v___jp_595_;
}
v___jp_595_:
{
lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_601_; 
v___x_597_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_597_, 0, v___y_596_);
v___x_598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_598_, 0, v___x_597_);
v___x_599_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_599_, 0, v___x_594_);
lean_ctor_set(v___x_599_, 1, v___x_598_);
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 0, v___x_599_);
v___x_601_ = v___x_580_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v___x_599_);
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
lean_object* v_a_608_; lean_object* v___x_610_; uint8_t v_isShared_611_; uint8_t v_isSharedCheck_615_; 
lean_dec(v_a_576_);
lean_dec_ref(v_k_x27_574_);
lean_dec_ref(v_e_571_);
v_a_608_ = lean_ctor_get(v___x_577_, 0);
v_isSharedCheck_615_ = !lean_is_exclusive(v___x_577_);
if (v_isSharedCheck_615_ == 0)
{
v___x_610_ = v___x_577_;
v_isShared_611_ = v_isSharedCheck_615_;
goto v_resetjp_609_;
}
else
{
lean_inc(v_a_608_);
lean_dec(v___x_577_);
v___x_610_ = lean_box(0);
v_isShared_611_ = v_isSharedCheck_615_;
goto v_resetjp_609_;
}
v_resetjp_609_:
{
lean_object* v___x_613_; 
if (v_isShared_611_ == 0)
{
v___x_613_ = v___x_610_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v_a_608_);
v___x_613_ = v_reuseFailAlloc_614_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
return v___x_613_;
}
}
}
}
else
{
lean_object* v_a_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_623_; 
lean_dec_ref(v_k_x27_574_);
lean_dec(v_v_573_);
lean_dec_ref(v_e_571_);
v_a_616_ = lean_ctor_get(v___x_575_, 0);
v_isSharedCheck_623_ = !lean_is_exclusive(v___x_575_);
if (v_isSharedCheck_623_ == 0)
{
v___x_618_ = v___x_575_;
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_a_616_);
lean_dec(v___x_575_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_623_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_621_; 
if (v_isShared_619_ == 0)
{
v___x_621_ = v___x_618_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_a_616_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
return v___x_621_;
}
}
}
}
case 1:
{
lean_object* v_e_624_; lean_object* v_u_625_; lean_object* v_v_626_; lean_object* v_k_x27_627_; lean_object* v___x_628_; 
v_e_624_ = lean_ctor_get(v_todo_566_, 1);
lean_inc_ref(v_e_624_);
v_u_625_ = lean_ctor_get(v_todo_566_, 2);
lean_inc(v_u_625_);
v_v_626_ = lean_ctor_get(v_todo_566_, 3);
lean_inc(v_v_626_);
v_k_x27_627_ = lean_ctor_get(v_todo_566_, 4);
lean_inc_ref(v_k_x27_627_);
lean_dec_ref_known(v_todo_566_, 5);
v___x_628_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_625_, v_a_567_, v_a_568_, v_a_569_);
lean_dec(v_u_625_);
if (lean_ptr_tag(v___x_628_) == 0)
{
lean_object* v_a_629_; lean_object* v___x_630_; 
v_a_629_ = lean_ctor_get(v___x_628_, 0);
lean_inc(v_a_629_);
lean_dec_ref_known(v___x_628_, 1);
v___x_630_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_626_, v_a_567_, v_a_568_, v_a_569_);
lean_dec(v_v_626_);
if (lean_ptr_tag(v___x_630_) == 0)
{
lean_object* v_a_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_660_; 
v_a_631_ = lean_ctor_get(v___x_630_, 0);
v_isSharedCheck_660_ = !lean_is_exclusive(v___x_630_);
if (v_isSharedCheck_660_ == 0)
{
v___x_633_ = v___x_630_;
v_isShared_634_ = v_isSharedCheck_660_;
goto v_resetjp_632_;
}
else
{
lean_inc(v_a_631_);
lean_dec(v___x_630_);
v___x_633_ = lean_box(0);
v_isShared_634_ = v_isSharedCheck_660_;
goto v_resetjp_632_;
}
v_resetjp_632_:
{
lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v_k_640_; uint8_t v_strict_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___y_649_; 
v___x_635_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__5, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__5_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__5);
v___x_636_ = l_Lean_MessageData_ofExpr(v_e_624_);
v___x_637_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_637_, 0, v___x_635_);
lean_ctor_set(v___x_637_, 1, v___x_636_);
v___x_638_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3);
v___x_639_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_639_, 0, v___x_637_);
lean_ctor_set(v___x_639_, 1, v___x_638_);
v_k_640_ = lean_ctor_get(v_k_x27_627_, 0);
lean_inc(v_k_640_);
v_strict_641_ = lean_ctor_get_uint8(v_k_x27_627_, sizeof(void*)*1);
lean_dec_ref(v_k_x27_627_);
v___x_642_ = l_Lean_MessageData_ofExpr(v_a_629_);
v___x_643_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_643_, 0, v___x_639_);
lean_ctor_set(v___x_643_, 1, v___x_642_);
v___x_644_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_644_, 0, v___x_643_);
lean_ctor_set(v___x_644_, 1, v___x_638_);
v___x_645_ = l_Lean_MessageData_ofExpr(v_a_631_);
v___x_646_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_646_, 0, v___x_644_);
lean_ctor_set(v___x_646_, 1, v___x_645_);
v___x_647_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_647_, 0, v___x_646_);
lean_ctor_set(v___x_647_, 1, v___x_638_);
if (v_strict_641_ == 0)
{
lean_object* v___x_656_; 
v___x_656_ = l_Int_repr(v_k_640_);
lean_dec(v_k_640_);
v___y_649_ = v___x_656_;
goto v___jp_648_;
}
else
{
lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; 
v___x_657_ = l_Int_repr(v_k_640_);
lean_dec(v_k_640_);
v___x_658_ = ((lean_object*)(l_Lean_Meta_Grind_Order_instToStringWeight___lam__0___closed__0));
v___x_659_ = lean_string_append(v___x_657_, v___x_658_);
v___y_649_ = v___x_659_;
goto v___jp_648_;
}
v___jp_648_:
{
lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_654_; 
v___x_650_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_650_, 0, v___y_649_);
v___x_651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_651_, 0, v___x_650_);
v___x_652_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_652_, 0, v___x_647_);
lean_ctor_set(v___x_652_, 1, v___x_651_);
if (v_isShared_634_ == 0)
{
lean_ctor_set(v___x_633_, 0, v___x_652_);
v___x_654_ = v___x_633_;
goto v_reusejp_653_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v___x_652_);
v___x_654_ = v_reuseFailAlloc_655_;
goto v_reusejp_653_;
}
v_reusejp_653_:
{
return v___x_654_;
}
}
}
}
else
{
lean_object* v_a_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_668_; 
lean_dec(v_a_629_);
lean_dec_ref(v_k_x27_627_);
lean_dec_ref(v_e_624_);
v_a_661_ = lean_ctor_get(v___x_630_, 0);
v_isSharedCheck_668_ = !lean_is_exclusive(v___x_630_);
if (v_isSharedCheck_668_ == 0)
{
v___x_663_ = v___x_630_;
v_isShared_664_ = v_isSharedCheck_668_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_a_661_);
lean_dec(v___x_630_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_668_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v___x_666_; 
if (v_isShared_664_ == 0)
{
v___x_666_ = v___x_663_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v_a_661_);
v___x_666_ = v_reuseFailAlloc_667_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
return v___x_666_;
}
}
}
}
else
{
lean_object* v_a_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_676_; 
lean_dec_ref(v_k_x27_627_);
lean_dec(v_v_626_);
lean_dec_ref(v_e_624_);
v_a_669_ = lean_ctor_get(v___x_628_, 0);
v_isSharedCheck_676_ = !lean_is_exclusive(v___x_628_);
if (v_isSharedCheck_676_ == 0)
{
v___x_671_ = v___x_628_;
v_isShared_672_ = v_isSharedCheck_676_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_a_669_);
lean_dec(v___x_628_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_676_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_674_; 
if (v_isShared_672_ == 0)
{
v___x_674_ = v___x_671_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_a_669_);
v___x_674_ = v_reuseFailAlloc_675_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
return v___x_674_;
}
}
}
}
case 2:
{
lean_object* v_u_677_; lean_object* v_v_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_718_; 
v_u_677_ = lean_ctor_get(v_todo_566_, 0);
v_v_678_ = lean_ctor_get(v_todo_566_, 1);
v_isSharedCheck_718_ = !lean_is_exclusive(v_todo_566_);
if (v_isSharedCheck_718_ == 0)
{
v___x_680_ = v_todo_566_;
v_isShared_681_ = v_isSharedCheck_718_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_v_678_);
lean_inc(v_u_677_);
lean_dec(v_todo_566_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_718_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_682_; 
v___x_682_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_u_677_, v_a_567_, v_a_568_, v_a_569_);
lean_dec(v_u_677_);
if (lean_ptr_tag(v___x_682_) == 0)
{
lean_object* v_a_683_; lean_object* v___x_684_; 
v_a_683_ = lean_ctor_get(v___x_682_, 0);
lean_inc(v_a_683_);
lean_dec_ref_known(v___x_682_, 1);
v___x_684_ = l_Lean_Meta_Grind_Order_getExpr___redArg(v_v_678_, v_a_567_, v_a_568_, v_a_569_);
lean_dec(v_v_678_);
if (lean_ptr_tag(v___x_684_) == 0)
{
lean_object* v_a_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_701_; 
v_a_685_ = lean_ctor_get(v___x_684_, 0);
v_isSharedCheck_701_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_701_ == 0)
{
v___x_687_ = v___x_684_;
v_isShared_688_ = v_isSharedCheck_701_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_a_685_);
lean_dec(v___x_684_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_701_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_692_; 
v___x_689_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__7, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__7_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__7);
v___x_690_ = l_Lean_MessageData_ofExpr(v_a_683_);
if (v_isShared_681_ == 0)
{
lean_ctor_set_tag(v___x_680_, 8);
lean_ctor_set(v___x_680_, 1, v___x_690_);
lean_ctor_set(v___x_680_, 0, v___x_689_);
v___x_692_ = v___x_680_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v___x_689_);
lean_ctor_set(v_reuseFailAlloc_700_, 1, v___x_690_);
v___x_692_ = v_reuseFailAlloc_700_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_698_; 
v___x_693_ = lean_obj_once(&l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3, &l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___closed__3);
v___x_694_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_694_, 0, v___x_692_);
lean_ctor_set(v___x_694_, 1, v___x_693_);
v___x_695_ = l_Lean_MessageData_ofExpr(v_a_685_);
v___x_696_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_696_, 0, v___x_694_);
lean_ctor_set(v___x_696_, 1, v___x_695_);
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 0, v___x_696_);
v___x_698_ = v___x_687_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_696_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
return v___x_698_;
}
}
}
}
else
{
lean_object* v_a_702_; lean_object* v___x_704_; uint8_t v_isShared_705_; uint8_t v_isSharedCheck_709_; 
lean_dec(v_a_683_);
lean_del_object(v___x_680_);
v_a_702_ = lean_ctor_get(v___x_684_, 0);
v_isSharedCheck_709_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_709_ == 0)
{
v___x_704_ = v___x_684_;
v_isShared_705_ = v_isSharedCheck_709_;
goto v_resetjp_703_;
}
else
{
lean_inc(v_a_702_);
lean_dec(v___x_684_);
v___x_704_ = lean_box(0);
v_isShared_705_ = v_isSharedCheck_709_;
goto v_resetjp_703_;
}
v_resetjp_703_:
{
lean_object* v___x_707_; 
if (v_isShared_705_ == 0)
{
v___x_707_ = v___x_704_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v_a_702_);
v___x_707_ = v_reuseFailAlloc_708_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
return v___x_707_;
}
}
}
}
else
{
lean_object* v_a_710_; lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_717_; 
lean_del_object(v___x_680_);
lean_dec(v_v_678_);
v_a_710_ = lean_ctor_get(v___x_682_, 0);
v_isSharedCheck_717_ = !lean_is_exclusive(v___x_682_);
if (v_isSharedCheck_717_ == 0)
{
v___x_712_ = v___x_682_;
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
else
{
lean_inc(v_a_710_);
lean_dec(v___x_682_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v___x_715_; 
if (v_isShared_713_ == 0)
{
v___x_715_ = v___x_712_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v_a_710_);
v___x_715_ = v_reuseFailAlloc_716_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
return v___x_715_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg___boxed(lean_object* v_todo_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_){
_start:
{
lean_object* v_res_724_; 
v_res_724_ = l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(v_todo_719_, v_a_720_, v_a_721_, v_a_722_);
lean_dec_ref(v_a_722_);
lean_dec(v_a_721_);
lean_dec(v_a_720_);
return v_res_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp(lean_object* v_todo_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_){
_start:
{
lean_object* v___x_738_; 
v___x_738_ = l_Lean_Meta_Grind_Order_ToPropagate_pp___redArg(v_todo_725_, v_a_726_, v_a_727_, v_a_735_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_ToPropagate_pp___boxed(lean_object* v_todo_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_){
_start:
{
lean_object* v_res_752_; 
v_res_752_ = l_Lean_Meta_Grind_Order_ToPropagate_pp(v_todo_739_, v_a_740_, v_a_741_, v_a_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_);
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
lean_dec(v_a_748_);
lean_dec_ref(v_a_747_);
lean_dec(v_a_746_);
lean_dec_ref(v_a_745_);
lean_dec(v_a_744_);
lean_dec_ref(v_a_743_);
lean_dec(v_a_742_);
lean_dec(v_a_741_);
lean_dec(v_a_740_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(lean_object* v_c_753_){
_start:
{
uint8_t v_kind_754_; 
v_kind_754_ = lean_ctor_get_uint8(v_c_753_, sizeof(void*)*5);
if (v_kind_754_ == 0)
{
lean_object* v_k_755_; uint8_t v___x_756_; lean_object* v___x_757_; 
v_k_755_ = lean_ctor_get(v_c_753_, 2);
v___x_756_ = 0;
lean_inc(v_k_755_);
v___x_757_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_757_, 0, v_k_755_);
lean_ctor_set_uint8(v___x_757_, sizeof(void*)*1, v___x_756_);
return v___x_757_;
}
else
{
lean_object* v_k_758_; uint8_t v___x_759_; lean_object* v___x_760_; 
v_k_758_ = lean_ctor_get(v_c_753_, 2);
v___x_759_ = 1;
lean_inc(v_k_758_);
v___x_760_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_760_, 0, v_k_758_);
lean_ctor_set_uint8(v___x_760_, sizeof(void*)*1, v___x_759_);
return v___x_760_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg___boxed(lean_object* v_c_761_){
_start:
{
lean_object* v_res_762_; 
v_res_762_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_761_);
lean_dec_ref(v_c_761_);
return v_res_762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight(lean_object* v_00_u03b1_763_, lean_object* v_c_764_){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight___redArg(v_c_764_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Order_Cnstr_getWeight___boxed(lean_object* v_00_u03b1_766_, lean_object* v_c_767_){
_start:
{
lean_object* v_res_768_; 
v_res_768_ = l_Lean_Meta_Grind_Order_Cnstr_getWeight(v_00_u03b1_766_, v_c_767_);
lean_dec_ref(v_c_767_);
return v_res_768_;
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
