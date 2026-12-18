// Lean compiler output
// Module: Init.Data.String.Lemmas.Iterate
// Imports: public import Init.Data.String.Iterate public import Init.Data.Iterators.Consumers.Collect public import Init.Data.String.Lemmas.Splits import all Init.Data.String.Iterate import Init.Data.String.Termination import Init.Data.Iterators.Lemmas.Consumers.Collect import Init.ByCases import Init.Data.Iterators.Lemmas.Combinators.FilterMap import Init.Data.String.Lemmas.Basic import Init.Data.Iterators.Lemmas.Consumers.Loop public import Init.Data.String.Lemmas.Order import Init.Data.String.OrderInstances import Init.Data.Subtype.Basic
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
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_String_Slice_posLE(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Model_positionsFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Model_positionsFrom___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Model_revPositionsFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Model_revPositionsFrom___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Model_positionsFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Model_positionsFrom___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Iterate_0__String_Internal_ofToSliceWithProof_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Iterate_0__String_Internal_ofToSliceWithProof_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Iterate_0__String_Internal_ofToSliceWithProof_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Model_revPositionsFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Model_revPositionsFrom___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Model_positionsFrom(lean_object* v_s_1_, lean_object* v_p_2_){
_start:
{
lean_object* v_str_3_; lean_object* v_startInclusive_4_; lean_object* v_endExclusive_5_; lean_object* v___x_6_; uint8_t v_decide_7_; 
v_str_3_ = lean_ctor_get(v_s_1_, 0);
v_startInclusive_4_ = lean_ctor_get(v_s_1_, 1);
v_endExclusive_5_ = lean_ctor_get(v_s_1_, 2);
v___x_6_ = lean_nat_sub(v_endExclusive_5_, v_startInclusive_4_);
v_decide_7_ = lean_nat_dec_eq(v_p_2_, v___x_6_);
lean_dec(v___x_6_);
if (v_decide_7_ == 0)
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_8_ = lean_nat_add(v_startInclusive_4_, v_p_2_);
v___x_9_ = lean_string_utf8_next_fast(v_str_3_, v___x_8_);
lean_dec(v___x_8_);
v___x_10_ = lean_nat_sub(v___x_9_, v_startInclusive_4_);
v___x_11_ = l_String_Slice_Model_positionsFrom(v_s_1_, v___x_10_);
v___x_12_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_12_, 0, v_p_2_);
lean_ctor_set(v___x_12_, 1, v___x_11_);
return v___x_12_;
}
else
{
lean_object* v___x_13_; 
lean_dec(v_p_2_);
v___x_13_ = lean_box(0);
return v___x_13_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Model_positionsFrom___boxed(lean_object* v_s_14_, lean_object* v_p_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l_String_Slice_Model_positionsFrom(v_s_14_, v_p_15_);
lean_dec_ref(v_s_14_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Model_revPositionsFrom(lean_object* v_s_17_, lean_object* v_p_18_){
_start:
{
lean_object* v___x_19_; uint8_t v_decide_20_; 
v___x_19_ = lean_unsigned_to_nat(0u);
v_decide_20_ = lean_nat_dec_eq(v_p_18_, v___x_19_);
if (v_decide_20_ == 0)
{
lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_21_ = lean_unsigned_to_nat(1u);
v___x_22_ = lean_nat_sub(v_p_18_, v___x_21_);
v___x_23_ = l_String_Slice_posLE(v_s_17_, v___x_22_);
v___x_24_ = l_String_Slice_Model_revPositionsFrom(v_s_17_, v___x_23_);
v___x_25_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_25_, 0, v___x_23_);
lean_ctor_set(v___x_25_, 1, v___x_24_);
return v___x_25_;
}
else
{
lean_object* v___x_26_; 
v___x_26_ = lean_box(0);
return v___x_26_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Model_revPositionsFrom___boxed(lean_object* v_s_27_, lean_object* v_p_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = l_String_Slice_Model_revPositionsFrom(v_s_27_, v_p_28_);
lean_dec(v_p_28_);
lean_dec_ref(v_s_27_);
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l_String_Model_positionsFrom(lean_object* v_s_30_, lean_object* v_p_31_){
_start:
{
lean_object* v___x_32_; uint8_t v_decide_33_; 
v___x_32_ = lean_string_utf8_byte_size(v_s_30_);
v_decide_33_ = lean_nat_dec_eq(v_p_31_, v___x_32_);
if (v_decide_33_ == 0)
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_string_utf8_next_fast(v_s_30_, v_p_31_);
v___x_35_ = l_String_Model_positionsFrom(v_s_30_, v___x_34_);
v___x_36_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_36_, 0, v_p_31_);
lean_ctor_set(v___x_36_, 1, v___x_35_);
return v___x_36_;
}
else
{
lean_object* v___x_37_; 
lean_dec(v_p_31_);
v___x_37_ = lean_box(0);
return v___x_37_;
}
}
}
LEAN_EXPORT lean_object* l_String_Model_positionsFrom___boxed(lean_object* v_s_38_, lean_object* v_p_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_String_Model_positionsFrom(v_s_38_, v_p_39_);
lean_dec_ref(v_s_38_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Iterate_0__String_Internal_ofToSliceWithProof_match__1_splitter___redArg(lean_object* v_x_41_, lean_object* v_h__1_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = lean_apply_2(v_h__1_42_, v_x_41_, lean_box(0));
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Iterate_0__String_Internal_ofToSliceWithProof_match__1_splitter(lean_object* v_s_44_, lean_object* v_motive_45_, lean_object* v_x_46_, lean_object* v_h__1_47_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = lean_apply_2(v_h__1_47_, v_x_46_, lean_box(0));
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Lemmas_Iterate_0__String_Internal_ofToSliceWithProof_match__1_splitter___boxed(lean_object* v_s_49_, lean_object* v_motive_50_, lean_object* v_x_51_, lean_object* v_h__1_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = l___private_Init_Data_String_Lemmas_Iterate_0__String_Internal_ofToSliceWithProof_match__1_splitter(v_s_49_, v_motive_50_, v_x_51_, v_h__1_52_);
lean_dec_ref(v_s_49_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* l_String_Model_revPositionsFrom(lean_object* v_s_54_, lean_object* v_p_55_){
_start:
{
lean_object* v___x_56_; uint8_t v_decide_57_; 
v___x_56_ = lean_unsigned_to_nat(0u);
v_decide_57_ = lean_nat_dec_eq(v_p_55_, v___x_56_);
if (v_decide_57_ == 0)
{
lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_58_ = lean_string_utf8_byte_size(v_s_54_);
lean_inc_ref(v_s_54_);
v___x_59_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_59_, 0, v_s_54_);
lean_ctor_set(v___x_59_, 1, v___x_56_);
lean_ctor_set(v___x_59_, 2, v___x_58_);
v___x_60_ = lean_unsigned_to_nat(1u);
v___x_61_ = lean_nat_sub(v_p_55_, v___x_60_);
v___x_62_ = l_String_Slice_posLE(v___x_59_, v___x_61_);
lean_dec_ref_known(v___x_59_, 3);
v___x_63_ = l_String_Model_revPositionsFrom(v_s_54_, v___x_62_);
v___x_64_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_62_);
lean_ctor_set(v___x_64_, 1, v___x_63_);
return v___x_64_;
}
else
{
lean_object* v___x_65_; 
lean_dec_ref(v_s_54_);
v___x_65_ = lean_box(0);
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* l_String_Model_revPositionsFrom___boxed(lean_object* v_s_66_, lean_object* v_p_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l_String_Model_revPositionsFrom(v_s_66_, v_p_67_);
lean_dec(v_p_67_);
return v_res_68_;
}
}
lean_object* runtime_initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Splits(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Termination(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Subtype_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_String_Lemmas_Iterate(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Splits(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Termination(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Subtype_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_String_Lemmas_Iterate(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Splits(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iterate(uint8_t builtin);
lean_object* initialize_Init_Data_String_Termination(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* initialize_Init_Data_Subtype_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_String_Lemmas_Iterate(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Splits(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Termination(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Subtype_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_String_Lemmas_Iterate(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_String_Lemmas_Iterate(builtin);
}
#ifdef __cplusplus
}
#endif
