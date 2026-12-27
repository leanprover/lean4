// Lean compiler output
// Module: Init.Data.String.Defs
// Imports: public import Init.Data.String.PosRaw import Init.Data.ByteArray.Lemmas import Init.Omega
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
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
LEAN_EXPORT lean_object* l_String_fromUTF8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_fromUTF8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_toUTF8(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_append___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instAppendString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_append___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instAppendString___closed__0 = (const lean_object*)&l_instAppendString___closed__0_value;
LEAN_EXPORT const lean_object* l_instAppendString = (const lean_object*)&l_instAppendString___closed__0_value;
lean_object* lean_string_mark_linear(lean_object*);
LEAN_EXPORT lean_object* l_String_markLinear___boxed(lean_object*);
lean_object* lean_string_propagate_mark(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_propagateMark___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_rawStartPos___redArg();
LEAN_EXPORT lean_object* l_String_rawStartPos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_rawStartPos(lean_object*);
LEAN_EXPORT lean_object* l_String_rawStartPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_pushn___lam__0(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_String_pushn___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_pushn(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_String_pushn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00String_Internal_pushnImpl_spec__0(uint32_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00String_Internal_pushnImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_string_pushn(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_String_Internal_pushnImpl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_String_isEmpty___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_string_isempty(lean_object*);
LEAN_EXPORT lean_object* l_String_Internal_isEmptyImpl___boxed(lean_object*);
static const lean_string_object l_String_join___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_String_join___closed__0 = (const lean_object*)&l_String_join___closed__0_value;
LEAN_EXPORT lean_object* l_String_join(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Defs_0__String_intercalate_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Defs_0__String_intercalate_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_intercalate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_intercalate___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_string_intercalate(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableEqPos_decEq___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableEqPos_decEq___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableEqPos_decEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableEqPos_decEq___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableEqPos___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableEqPos___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableEqPos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableEqPos___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_startPos___redArg();
LEAN_EXPORT lean_object* l_String_startPos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_startPos(lean_object*);
LEAN_EXPORT lean_object* l_String_startPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instInhabitedPos___redArg();
LEAN_EXPORT lean_object* l_String_instInhabitedPos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instInhabitedPos(lean_object*);
LEAN_EXPORT lean_object* l_String_instInhabitedPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_endPos(lean_object*);
LEAN_EXPORT lean_object* l_String_endPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instLEPos___redArg();
LEAN_EXPORT lean_object* l_String_instLEPos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instLEPos(lean_object*);
LEAN_EXPORT lean_object* l_String_instLEPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instLTPos___redArg();
LEAN_EXPORT lean_object* l_String_instLTPos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instLTPos(lean_object*);
LEAN_EXPORT lean_object* l_String_instLTPos___boxed(lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableLePos___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableLePos___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableLePos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableLePos___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableLtPos___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableLtPos___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableLtPos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableLtPos___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_instInhabitedSlice___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_String_join___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_instInhabitedSlice___closed__0 = (const lean_object*)&l_String_instInhabitedSlice___closed__0_value;
LEAN_EXPORT const lean_object* l_String_instInhabitedSlice = (const lean_object*)&l_String_instInhabitedSlice___closed__0_value;
LEAN_EXPORT lean_object* l_String_toSlice(lean_object*);
static const lean_closure_object l_String_instCoeSlice___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_toSlice, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_String_instCoeSlice___closed__0 = (const lean_object*)&l_String_instCoeSlice___closed__0_value;
LEAN_EXPORT const lean_object* l_String_instCoeSlice = (const lean_object*)&l_String_instCoeSlice___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_utf8ByteSize(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_utf8ByteSize___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instHAddRawSlice___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instHAddRawSlice___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_String_instHAddRawSlice___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_instHAddRawSlice___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_String_instHAddRawSlice___closed__0 = (const lean_object*)&l_String_instHAddRawSlice___closed__0_value;
LEAN_EXPORT const lean_object* l_String_instHAddRawSlice = (const lean_object*)&l_String_instHAddRawSlice___closed__0_value;
LEAN_EXPORT lean_object* l_String_instHAddSliceRaw___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instHAddSliceRaw___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_String_instHAddSliceRaw___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_instHAddSliceRaw___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_String_instHAddSliceRaw___closed__0 = (const lean_object*)&l_String_instHAddSliceRaw___closed__0_value;
LEAN_EXPORT const lean_object* l_String_instHAddSliceRaw = (const lean_object*)&l_String_instHAddSliceRaw___closed__0_value;
LEAN_EXPORT lean_object* l_String_instHSubRawSlice___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instHSubRawSlice___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_String_instHSubRawSlice___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_instHSubRawSlice___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_String_instHSubRawSlice___closed__0 = (const lean_object*)&l_String_instHSubRawSlice___closed__0_value;
LEAN_EXPORT const lean_object* l_String_instHSubRawSlice = (const lean_object*)&l_String_instHSubRawSlice___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_rawEndPos(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_rawEndPos___boxed(lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_getUTF8Byte___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_getUTF8Byte___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_getUTF8Byte(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_getUTF8Byte___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_panic___at___00String_Slice_getUTF8Byte_x21_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_getUTF8Byte_x21_spec__0___boxed(lean_object*);
static const lean_string_object l_String_Slice_getUTF8Byte_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Init.Data.String.Defs"};
static const lean_object* l_String_Slice_getUTF8Byte_x21___closed__0 = (const lean_object*)&l_String_Slice_getUTF8Byte_x21___closed__0_value;
static const lean_string_object l_String_Slice_getUTF8Byte_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "String.Slice.getUTF8Byte!"};
static const lean_object* l_String_Slice_getUTF8Byte_x21___closed__1 = (const lean_object*)&l_String_Slice_getUTF8Byte_x21___closed__1_value;
static const lean_string_object l_String_Slice_getUTF8Byte_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "String slice access is out of bounds."};
static const lean_object* l_String_Slice_getUTF8Byte_x21___closed__2 = (const lean_object*)&l_String_Slice_getUTF8Byte_x21___closed__2_value;
static lean_once_cell_t l_String_Slice_getUTF8Byte_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_getUTF8Byte_x21___closed__3;
LEAN_EXPORT uint8_t l_String_Slice_getUTF8Byte_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_getUTF8Byte_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_instDecidableEqPos_decEq___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instDecidableEqPos_decEq___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_instDecidableEqPos_decEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instDecidableEqPos_decEq___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_instDecidableEqPos___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instDecidableEqPos___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_instDecidableEqPos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instDecidableEqPos___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_startPos___redArg();
LEAN_EXPORT lean_object* l_String_Slice_startPos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_startPos(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_startPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instInhabitedPos__1___redArg();
LEAN_EXPORT lean_object* l_String_instInhabitedPos__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instInhabitedPos__1(lean_object*);
LEAN_EXPORT lean_object* l_String_instInhabitedPos__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_endPos(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_endPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instLEPos__1___redArg();
LEAN_EXPORT lean_object* l_String_instLEPos__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instLEPos__1(lean_object*);
LEAN_EXPORT lean_object* l_String_instLEPos__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instLTPos__1___redArg();
LEAN_EXPORT lean_object* l_String_instLTPos__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_instLTPos__1(lean_object*);
LEAN_EXPORT lean_object* l_String_instLTPos__1___boxed(lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableLePos__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableLePos__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableLePos__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableLePos__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableLtPos__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableLtPos__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableLtPos__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableLtPos__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableIsAtEnd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableIsAtEnd___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_instDecidableIsAtEnd__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_instDecidableIsAtEnd__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_Pos_byte___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_byte___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_Pos_byte(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_byte___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_isEmpty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_toSubstring(lean_object*);
LEAN_EXPORT lean_object* l_String_toSubstring_x27(lean_object*);
LEAN_EXPORT lean_object* l_String_startValidPos___redArg();
LEAN_EXPORT lean_object* l_String_startValidPos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_startValidPos(lean_object*);
LEAN_EXPORT lean_object* l_String_startValidPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_endValidPos(lean_object*);
LEAN_EXPORT lean_object* l_String_endValidPos___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_bytes(lean_object*);
LEAN_EXPORT lean_object* l_String_lengthAssumingAscii(lean_object*);
LEAN_EXPORT lean_object* l_String_lengthAssumingAscii___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_fromUTF8___redArg(lean_object* v_a_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_string_from_utf8_unchecked(v_a_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_String_fromUTF8(lean_object* v_a_3_, lean_object* v_h_4_){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = lean_string_from_utf8_unchecked(v_a_3_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_String_toUTF8(lean_object* v_a_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_string_to_utf8(v_a_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_String_append___boxed(lean_object* v_s_10_, lean_object* v_t_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = lean_string_append(v_s_10_, v_t_11_);
lean_dec_ref(v_t_11_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_String_markLinear___boxed(lean_object* v_s_16_){
_start:
{
lean_object* v_res_17_; 
v_res_17_ = lean_string_mark_linear(v_s_16_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* l_String_propagateMark___boxed(lean_object* v_s_20_, lean_object* v_t_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = lean_string_propagate_mark(v_s_20_, v_t_21_);
lean_dec_ref(v_s_20_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_String_rawStartPos___redArg(){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = lean_unsigned_to_nat(0u);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_String_rawStartPos___redArg___boxed(lean_object* v___dummy_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l_String_rawStartPos___redArg();
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l_String_rawStartPos(lean_object* v___s_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = lean_unsigned_to_nat(0u);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_String_rawStartPos___boxed(lean_object* v___s_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_String_rawStartPos(v___s_29_);
lean_dec_ref(v___s_29_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_String_pushn___lam__0(uint32_t v_c_31_, lean_object* v_s_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = lean_string_push(v_s_32_, v_c_31_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_String_pushn___lam__0___boxed(lean_object* v_c_34_, lean_object* v_s_35_){
_start:
{
uint32_t v_c_boxed_36_; lean_object* v_res_37_; 
v_c_boxed_36_ = lean_unbox_uint32(v_c_34_);
lean_dec(v_c_34_);
v_res_37_ = l_String_pushn___lam__0(v_c_boxed_36_, v_s_35_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_String_pushn(lean_object* v_s_38_, uint32_t v_c_39_, lean_object* v_n_40_){
_start:
{
lean_object* v___x_41_; lean_object* v___f_42_; lean_object* v___x_43_; 
v___x_41_ = lean_box_uint32(v_c_39_);
v___f_42_ = lean_alloc_closure((void*)(l_String_pushn___lam__0___boxed), 2, 1);
lean_closure_set(v___f_42_, 0, v___x_41_);
v___x_43_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop(lean_box(0), v___f_42_, v_n_40_, v_s_38_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_String_pushn___boxed(lean_object* v_s_44_, lean_object* v_c_45_, lean_object* v_n_46_){
_start:
{
uint32_t v_c_boxed_47_; lean_object* v_res_48_; 
v_c_boxed_47_ = lean_unbox_uint32(v_c_45_);
lean_dec(v_c_45_);
v_res_48_ = l_String_pushn(v_s_44_, v_c_boxed_47_, v_n_46_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00String_Internal_pushnImpl_spec__0(uint32_t v_c_49_, lean_object* v_x_50_, lean_object* v_x_51_){
_start:
{
lean_object* v_zero_52_; uint8_t v_isZero_53_; 
v_zero_52_ = lean_unsigned_to_nat(0u);
v_isZero_53_ = lean_nat_dec_eq(v_x_50_, v_zero_52_);
if (v_isZero_53_ == 1)
{
lean_dec(v_x_50_);
return v_x_51_;
}
else
{
lean_object* v_one_54_; lean_object* v_n_55_; lean_object* v___x_56_; 
v_one_54_ = lean_unsigned_to_nat(1u);
v_n_55_ = lean_nat_sub(v_x_50_, v_one_54_);
lean_dec(v_x_50_);
v___x_56_ = lean_string_push(v_x_51_, v_c_49_);
v_x_50_ = v_n_55_;
v_x_51_ = v___x_56_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00String_Internal_pushnImpl_spec__0___boxed(lean_object* v_c_58_, lean_object* v_x_59_, lean_object* v_x_60_){
_start:
{
uint32_t v_c_boxed_61_; lean_object* v_res_62_; 
v_c_boxed_61_ = lean_unbox_uint32(v_c_58_);
lean_dec(v_c_58_);
v_res_62_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00String_Internal_pushnImpl_spec__0(v_c_boxed_61_, v_x_59_, v_x_60_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* lean_string_pushn(lean_object* v_s_63_, uint32_t v_c_64_, lean_object* v_n_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00String_Internal_pushnImpl_spec__0(v_c_64_, v_n_65_, v_s_63_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_String_Internal_pushnImpl___boxed(lean_object* v_s_67_, lean_object* v_c_68_, lean_object* v_n_69_){
_start:
{
uint32_t v_c_boxed_70_; lean_object* v_res_71_; 
v_c_boxed_70_ = lean_unbox_uint32(v_c_68_);
lean_dec(v_c_68_);
v_res_71_ = lean_string_pushn(v_s_67_, v_c_boxed_70_, v_n_69_);
return v_res_71_;
}
}
LEAN_EXPORT uint8_t l_String_isEmpty(lean_object* v_s_72_){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; uint8_t v___x_75_; 
v___x_73_ = lean_string_utf8_byte_size(v_s_72_);
v___x_74_ = lean_unsigned_to_nat(0u);
v___x_75_ = lean_nat_dec_eq(v___x_73_, v___x_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_String_isEmpty___boxed(lean_object* v_s_76_){
_start:
{
uint8_t v_res_77_; lean_object* v_r_78_; 
v_res_77_ = l_String_isEmpty(v_s_76_);
lean_dec_ref(v_s_76_);
v_r_78_ = lean_box(v_res_77_);
return v_r_78_;
}
}
LEAN_EXPORT uint8_t lean_string_isempty(lean_object* v_s_79_){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; 
v___x_80_ = lean_string_utf8_byte_size(v_s_79_);
lean_dec_ref(v_s_79_);
v___x_81_ = lean_unsigned_to_nat(0u);
v___x_82_ = lean_nat_dec_eq(v___x_80_, v___x_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_String_Internal_isEmptyImpl___boxed(lean_object* v_s_83_){
_start:
{
uint8_t v_res_84_; lean_object* v_r_85_; 
v_res_84_ = lean_string_isempty(v_s_83_);
v_r_85_ = lean_box(v_res_84_);
return v_r_85_;
}
}
LEAN_EXPORT lean_object* l_String_join(lean_object* v_l_87_){
_start:
{
lean_object* v___f_88_; lean_object* v___x_89_; lean_object* v___x_90_; 
v___f_88_ = ((lean_object*)(l_instAppendString___closed__0));
v___x_89_ = ((lean_object*)(l_String_join___closed__0));
v___x_90_ = l_List_foldl___redArg(v___f_88_, v___x_89_, v_l_87_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Defs_0__String_intercalate_go(lean_object* v_acc_91_, lean_object* v_s_92_, lean_object* v_a_93_){
_start:
{
if (!lean_is_scalar(v_a_93_))
{
lean_object* v_head_94_; lean_object* v_tail_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v_head_94_ = lean_ctor_get(v_a_93_, 0);
v_tail_95_ = lean_ctor_get(v_a_93_, 1);
v___x_96_ = lean_string_append(v_acc_91_, v_s_92_);
v___x_97_ = lean_string_append(v___x_96_, v_head_94_);
v_acc_91_ = v___x_97_;
v_a_93_ = v_tail_95_;
goto _start;
}
else
{
return v_acc_91_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Defs_0__String_intercalate_go___boxed(lean_object* v_acc_99_, lean_object* v_s_100_, lean_object* v_a_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l___private_Init_Data_String_Defs_0__String_intercalate_go(v_acc_99_, v_s_100_, v_a_101_);
lean_dec(v_a_101_);
lean_dec_ref(v_s_100_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l_String_intercalate(lean_object* v_s_103_, lean_object* v_x_104_){
_start:
{
if (!lean_is_scalar(v_x_104_))
{
lean_object* v_head_106_; lean_object* v_tail_107_; lean_object* v___x_108_; 
v_head_106_ = lean_ctor_get(v_x_104_, 0);
lean_inc(v_head_106_);
v_tail_107_ = lean_ctor_get(v_x_104_, 1);
lean_inc(v_tail_107_);
lean_dec_ref_known(v_x_104_, 2);
v___x_108_ = l___private_Init_Data_String_Defs_0__String_intercalate_go(v_head_106_, v_s_103_, v_tail_107_);
lean_dec(v_tail_107_);
return v___x_108_;
}
else
{
lean_object* v___x_105_; 
v___x_105_ = ((lean_object*)(l_String_join___closed__0));
return v___x_105_;
}
}
}
LEAN_EXPORT lean_object* l_String_intercalate___boxed(lean_object* v_s_109_, lean_object* v_x_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l_String_intercalate(v_s_109_, v_x_110_);
lean_dec_ref(v_s_109_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* lean_string_intercalate(lean_object* v_s_112_, lean_object* v_a_113_){
_start:
{
lean_object* v___x_114_; 
v___x_114_ = l_String_intercalate(v_s_112_, v_a_113_);
lean_dec_ref(v_s_112_);
return v___x_114_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableEqPos_decEq___redArg(lean_object* v_x_115_, lean_object* v_x_116_){
_start:
{
uint8_t v_decide_117_; 
v_decide_117_ = lean_nat_dec_eq(v_x_115_, v_x_116_);
return v_decide_117_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableEqPos_decEq___redArg___boxed(lean_object* v_x_118_, lean_object* v_x_119_){
_start:
{
uint8_t v_res_120_; lean_object* v_r_121_; 
v_res_120_ = l_String_instDecidableEqPos_decEq___redArg(v_x_118_, v_x_119_);
lean_dec(v_x_119_);
lean_dec(v_x_118_);
v_r_121_ = lean_box(v_res_120_);
return v_r_121_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableEqPos_decEq(lean_object* v_s_122_, lean_object* v_x_123_, lean_object* v_x_124_){
_start:
{
uint8_t v_decide_125_; 
v_decide_125_ = lean_nat_dec_eq(v_x_123_, v_x_124_);
return v_decide_125_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableEqPos_decEq___boxed(lean_object* v_s_126_, lean_object* v_x_127_, lean_object* v_x_128_){
_start:
{
uint8_t v_res_129_; lean_object* v_r_130_; 
v_res_129_ = l_String_instDecidableEqPos_decEq(v_s_126_, v_x_127_, v_x_128_);
lean_dec(v_x_128_);
lean_dec(v_x_127_);
lean_dec_ref(v_s_126_);
v_r_130_ = lean_box(v_res_129_);
return v_r_130_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableEqPos___redArg(lean_object* v_x_131_, lean_object* v_x_132_){
_start:
{
uint8_t v_decide_133_; 
v_decide_133_ = lean_nat_dec_eq(v_x_131_, v_x_132_);
return v_decide_133_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableEqPos___redArg___boxed(lean_object* v_x_134_, lean_object* v_x_135_){
_start:
{
uint8_t v_res_136_; lean_object* v_r_137_; 
v_res_136_ = l_String_instDecidableEqPos___redArg(v_x_134_, v_x_135_);
lean_dec(v_x_135_);
lean_dec(v_x_134_);
v_r_137_ = lean_box(v_res_136_);
return v_r_137_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableEqPos(lean_object* v_s_138_, lean_object* v_x_139_, lean_object* v_x_140_){
_start:
{
uint8_t v_decide_141_; 
v_decide_141_ = lean_nat_dec_eq(v_x_139_, v_x_140_);
return v_decide_141_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableEqPos___boxed(lean_object* v_s_142_, lean_object* v_x_143_, lean_object* v_x_144_){
_start:
{
uint8_t v_res_145_; lean_object* v_r_146_; 
v_res_145_ = l_String_instDecidableEqPos(v_s_142_, v_x_143_, v_x_144_);
lean_dec(v_x_144_);
lean_dec(v_x_143_);
lean_dec_ref(v_s_142_);
v_r_146_ = lean_box(v_res_145_);
return v_r_146_;
}
}
LEAN_EXPORT lean_object* l_String_startPos___redArg(){
_start:
{
lean_object* v___x_148_; 
v___x_148_ = lean_unsigned_to_nat(0u);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_String_startPos___redArg___boxed(lean_object* v___dummy_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l_String_startPos___redArg();
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_String_startPos(lean_object* v_s_151_){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = lean_unsigned_to_nat(0u);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_String_startPos___boxed(lean_object* v_s_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l_String_startPos(v_s_153_);
lean_dec_ref(v_s_153_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l_String_instInhabitedPos___redArg(){
_start:
{
lean_object* v___x_156_; 
v___x_156_ = lean_unsigned_to_nat(0u);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l_String_instInhabitedPos___redArg___boxed(lean_object* v___dummy_157_){
_start:
{
lean_object* v_res_158_; 
v_res_158_ = l_String_instInhabitedPos___redArg();
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_String_instInhabitedPos(lean_object* v_s_159_){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = lean_unsigned_to_nat(0u);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_String_instInhabitedPos___boxed(lean_object* v_s_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l_String_instInhabitedPos(v_s_161_);
lean_dec_ref(v_s_161_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_String_endPos(lean_object* v_s_163_){
_start:
{
lean_object* v___x_164_; 
v___x_164_ = lean_string_utf8_byte_size(v_s_163_);
return v___x_164_;
}
}
LEAN_EXPORT lean_object* l_String_endPos___boxed(lean_object* v_s_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = l_String_endPos(v_s_165_);
lean_dec_ref(v_s_165_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l_String_instLEPos___redArg(){
_start:
{
lean_object* v___x_168_; 
v___x_168_ = lean_box(0);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l_String_instLEPos___redArg___boxed(lean_object* v___dummy_169_){
_start:
{
lean_object* v_res_170_; 
v_res_170_ = l_String_instLEPos___redArg();
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l_String_instLEPos(lean_object* v_s_171_){
_start:
{
lean_object* v___x_172_; 
v___x_172_ = lean_box(0);
return v___x_172_;
}
}
LEAN_EXPORT lean_object* l_String_instLEPos___boxed(lean_object* v_s_173_){
_start:
{
lean_object* v_res_174_; 
v_res_174_ = l_String_instLEPos(v_s_173_);
lean_dec_ref(v_s_173_);
return v_res_174_;
}
}
LEAN_EXPORT lean_object* l_String_instLTPos___redArg(){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = lean_box(0);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_String_instLTPos___redArg___boxed(lean_object* v___dummy_177_){
_start:
{
lean_object* v_res_178_; 
v_res_178_ = l_String_instLTPos___redArg();
return v_res_178_;
}
}
LEAN_EXPORT lean_object* l_String_instLTPos(lean_object* v_s_179_){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = lean_box(0);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_String_instLTPos___boxed(lean_object* v_s_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = l_String_instLTPos(v_s_181_);
lean_dec_ref(v_s_181_);
return v_res_182_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableLePos___redArg(lean_object* v_l_183_, lean_object* v_r_184_){
_start:
{
uint8_t v___x_185_; 
v___x_185_ = lean_nat_dec_le(v_l_183_, v_r_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableLePos___redArg___boxed(lean_object* v_l_186_, lean_object* v_r_187_){
_start:
{
uint8_t v_res_188_; lean_object* v_r_189_; 
v_res_188_ = l_String_instDecidableLePos___redArg(v_l_186_, v_r_187_);
lean_dec(v_r_187_);
lean_dec(v_l_186_);
v_r_189_ = lean_box(v_res_188_);
return v_r_189_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableLePos(lean_object* v_s_190_, lean_object* v_l_191_, lean_object* v_r_192_){
_start:
{
uint8_t v___x_193_; 
v___x_193_ = lean_nat_dec_le(v_l_191_, v_r_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableLePos___boxed(lean_object* v_s_194_, lean_object* v_l_195_, lean_object* v_r_196_){
_start:
{
uint8_t v_res_197_; lean_object* v_r_198_; 
v_res_197_ = l_String_instDecidableLePos(v_s_194_, v_l_195_, v_r_196_);
lean_dec(v_r_196_);
lean_dec(v_l_195_);
lean_dec_ref(v_s_194_);
v_r_198_ = lean_box(v_res_197_);
return v_r_198_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableLtPos___redArg(lean_object* v_l_199_, lean_object* v_r_200_){
_start:
{
uint8_t v___x_201_; 
v___x_201_ = lean_nat_dec_lt(v_l_199_, v_r_200_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableLtPos___redArg___boxed(lean_object* v_l_202_, lean_object* v_r_203_){
_start:
{
uint8_t v_res_204_; lean_object* v_r_205_; 
v_res_204_ = l_String_instDecidableLtPos___redArg(v_l_202_, v_r_203_);
lean_dec(v_r_203_);
lean_dec(v_l_202_);
v_r_205_ = lean_box(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableLtPos(lean_object* v_s_206_, lean_object* v_l_207_, lean_object* v_r_208_){
_start:
{
uint8_t v___x_209_; 
v___x_209_ = lean_nat_dec_lt(v_l_207_, v_r_208_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableLtPos___boxed(lean_object* v_s_210_, lean_object* v_l_211_, lean_object* v_r_212_){
_start:
{
uint8_t v_res_213_; lean_object* v_r_214_; 
v_res_213_ = l_String_instDecidableLtPos(v_s_210_, v_l_211_, v_r_212_);
lean_dec(v_r_212_);
lean_dec(v_l_211_);
lean_dec_ref(v_s_210_);
v_r_214_ = lean_box(v_res_213_);
return v_r_214_;
}
}
LEAN_EXPORT lean_object* l_String_toSlice(lean_object* v_s_219_){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_220_ = lean_unsigned_to_nat(0u);
v___x_221_ = lean_string_utf8_byte_size(v_s_219_);
v___x_222_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_222_, 0, v_s_219_);
lean_ctor_set(v___x_222_, 1, v___x_220_);
lean_ctor_set(v___x_222_, 2, v___x_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_utf8ByteSize(lean_object* v_s_225_){
_start:
{
lean_object* v_startInclusive_226_; lean_object* v_endExclusive_227_; lean_object* v___x_228_; 
v_startInclusive_226_ = lean_ctor_get(v_s_225_, 1);
v_endExclusive_227_ = lean_ctor_get(v_s_225_, 2);
v___x_228_ = lean_nat_sub(v_endExclusive_227_, v_startInclusive_226_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_utf8ByteSize___boxed(lean_object* v_s_229_){
_start:
{
lean_object* v_res_230_; 
v_res_230_ = l_String_Slice_utf8ByteSize(v_s_229_);
lean_dec_ref(v_s_229_);
return v_res_230_;
}
}
LEAN_EXPORT lean_object* l_String_instHAddRawSlice___lam__0(lean_object* v_p_231_, lean_object* v_s_232_){
_start:
{
lean_object* v_startInclusive_233_; lean_object* v_endExclusive_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v_startInclusive_233_ = lean_ctor_get(v_s_232_, 1);
v_endExclusive_234_ = lean_ctor_get(v_s_232_, 2);
v___x_235_ = lean_nat_sub(v_endExclusive_234_, v_startInclusive_233_);
v___x_236_ = lean_nat_add(v_p_231_, v___x_235_);
lean_dec(v___x_235_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_String_instHAddRawSlice___lam__0___boxed(lean_object* v_p_237_, lean_object* v_s_238_){
_start:
{
lean_object* v_res_239_; 
v_res_239_ = l_String_instHAddRawSlice___lam__0(v_p_237_, v_s_238_);
lean_dec_ref(v_s_238_);
lean_dec(v_p_237_);
return v_res_239_;
}
}
LEAN_EXPORT lean_object* l_String_instHAddSliceRaw___lam__0(lean_object* v_s_242_, lean_object* v_p_243_){
_start:
{
lean_object* v_startInclusive_244_; lean_object* v_endExclusive_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
v_startInclusive_244_ = lean_ctor_get(v_s_242_, 1);
v_endExclusive_245_ = lean_ctor_get(v_s_242_, 2);
v___x_246_ = lean_nat_sub(v_endExclusive_245_, v_startInclusive_244_);
v___x_247_ = lean_nat_add(v___x_246_, v_p_243_);
lean_dec(v___x_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l_String_instHAddSliceRaw___lam__0___boxed(lean_object* v_s_248_, lean_object* v_p_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l_String_instHAddSliceRaw___lam__0(v_s_248_, v_p_249_);
lean_dec(v_p_249_);
lean_dec_ref(v_s_248_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_String_instHSubRawSlice___lam__0(lean_object* v_p_253_, lean_object* v_s_254_){
_start:
{
lean_object* v_startInclusive_255_; lean_object* v_endExclusive_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v_startInclusive_255_ = lean_ctor_get(v_s_254_, 1);
v_endExclusive_256_ = lean_ctor_get(v_s_254_, 2);
v___x_257_ = lean_nat_sub(v_endExclusive_256_, v_startInclusive_255_);
v___x_258_ = lean_nat_sub(v_p_253_, v___x_257_);
lean_dec(v___x_257_);
return v___x_258_;
}
}
LEAN_EXPORT lean_object* l_String_instHSubRawSlice___lam__0___boxed(lean_object* v_p_259_, lean_object* v_s_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_String_instHSubRawSlice___lam__0(v_p_259_, v_s_260_);
lean_dec_ref(v_s_260_);
lean_dec(v_p_259_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_rawEndPos(lean_object* v_s_264_){
_start:
{
lean_object* v_startInclusive_265_; lean_object* v_endExclusive_266_; lean_object* v___x_267_; 
v_startInclusive_265_ = lean_ctor_get(v_s_264_, 1);
v_endExclusive_266_ = lean_ctor_get(v_s_264_, 2);
v___x_267_ = lean_nat_sub(v_endExclusive_266_, v_startInclusive_265_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_rawEndPos___boxed(lean_object* v_s_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_String_Slice_rawEndPos(v_s_268_);
lean_dec_ref(v_s_268_);
return v_res_269_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_getUTF8Byte___redArg(lean_object* v_s_270_, lean_object* v_p_271_){
_start:
{
lean_object* v_str_272_; lean_object* v_startInclusive_273_; lean_object* v___x_274_; uint8_t v___x_275_; 
v_str_272_ = lean_ctor_get(v_s_270_, 0);
v_startInclusive_273_ = lean_ctor_get(v_s_270_, 1);
v___x_274_ = lean_nat_add(v_startInclusive_273_, v_p_271_);
v___x_275_ = lean_string_get_byte_fast(v_str_272_, v___x_274_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_getUTF8Byte___redArg___boxed(lean_object* v_s_276_, lean_object* v_p_277_){
_start:
{
uint8_t v_res_278_; lean_object* v_r_279_; 
v_res_278_ = l_String_Slice_getUTF8Byte___redArg(v_s_276_, v_p_277_);
lean_dec(v_p_277_);
lean_dec_ref(v_s_276_);
v_r_279_ = lean_box(v_res_278_);
return v_r_279_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_getUTF8Byte(lean_object* v_s_280_, lean_object* v_p_281_, lean_object* v_h_282_){
_start:
{
lean_object* v_str_283_; lean_object* v_startInclusive_284_; lean_object* v___x_285_; uint8_t v___x_286_; 
v_str_283_ = lean_ctor_get(v_s_280_, 0);
v_startInclusive_284_ = lean_ctor_get(v_s_280_, 1);
v___x_285_ = lean_nat_add(v_startInclusive_284_, v_p_281_);
v___x_286_ = lean_string_get_byte_fast(v_str_283_, v___x_285_);
return v___x_286_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_getUTF8Byte___boxed(lean_object* v_s_287_, lean_object* v_p_288_, lean_object* v_h_289_){
_start:
{
uint8_t v_res_290_; lean_object* v_r_291_; 
v_res_290_ = l_String_Slice_getUTF8Byte(v_s_287_, v_p_288_, v_h_289_);
lean_dec(v_p_288_);
lean_dec_ref(v_s_287_);
v_r_291_ = lean_box(v_res_290_);
return v_r_291_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00String_Slice_getUTF8Byte_x21_spec__0(lean_object* v_msg_292_){
_start:
{
uint8_t v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_293_ = 0;
v___x_294_ = lean_box(v___x_293_);
v___x_295_ = lean_panic_fn_borrowed(v___x_294_, v_msg_292_);
lean_dec(v___x_294_);
v___x_296_ = lean_unbox(v___x_295_);
lean_dec(v___x_295_);
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00String_Slice_getUTF8Byte_x21_spec__0___boxed(lean_object* v_msg_297_){
_start:
{
uint8_t v_res_298_; lean_object* v_r_299_; 
v_res_298_ = l_panic___at___00String_Slice_getUTF8Byte_x21_spec__0(v_msg_297_);
v_r_299_ = lean_box(v_res_298_);
return v_r_299_;
}
}
static lean_object* _init_l_String_Slice_getUTF8Byte_x21___closed__3(void){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_303_ = ((lean_object*)(l_String_Slice_getUTF8Byte_x21___closed__2));
v___x_304_ = lean_unsigned_to_nat(4u);
v___x_305_ = lean_unsigned_to_nat(543u);
v___x_306_ = ((lean_object*)(l_String_Slice_getUTF8Byte_x21___closed__1));
v___x_307_ = ((lean_object*)(l_String_Slice_getUTF8Byte_x21___closed__0));
v___x_308_ = l_mkPanicMessageWithDecl(v___x_307_, v___x_306_, v___x_305_, v___x_304_, v___x_303_);
return v___x_308_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_getUTF8Byte_x21(lean_object* v_s_309_, lean_object* v_p_310_){
_start:
{
lean_object* v_str_311_; lean_object* v_startInclusive_312_; lean_object* v_endExclusive_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
v_str_311_ = lean_ctor_get(v_s_309_, 0);
v_startInclusive_312_ = lean_ctor_get(v_s_309_, 1);
v_endExclusive_313_ = lean_ctor_get(v_s_309_, 2);
v___x_314_ = lean_nat_sub(v_endExclusive_313_, v_startInclusive_312_);
v___x_315_ = lean_nat_dec_lt(v_p_310_, v___x_314_);
lean_dec(v___x_314_);
if (v___x_315_ == 0)
{
lean_object* v___x_316_; uint8_t v___x_317_; 
v___x_316_ = lean_obj_once(&l_String_Slice_getUTF8Byte_x21___closed__3, &l_String_Slice_getUTF8Byte_x21___closed__3_once, _init_l_String_Slice_getUTF8Byte_x21___closed__3);
v___x_317_ = l_panic___at___00String_Slice_getUTF8Byte_x21_spec__0(v___x_316_);
return v___x_317_;
}
else
{
lean_object* v___x_318_; uint8_t v___x_319_; 
v___x_318_ = lean_nat_add(v_startInclusive_312_, v_p_310_);
v___x_319_ = lean_string_get_byte_fast(v_str_311_, v___x_318_);
return v___x_319_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_getUTF8Byte_x21___boxed(lean_object* v_s_320_, lean_object* v_p_321_){
_start:
{
uint8_t v_res_322_; lean_object* v_r_323_; 
v_res_322_ = l_String_Slice_getUTF8Byte_x21(v_s_320_, v_p_321_);
lean_dec(v_p_321_);
lean_dec_ref(v_s_320_);
v_r_323_ = lean_box(v_res_322_);
return v_r_323_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_instDecidableEqPos_decEq___redArg(lean_object* v_x_324_, lean_object* v_x_325_){
_start:
{
uint8_t v_decide_326_; 
v_decide_326_ = lean_nat_dec_eq(v_x_324_, v_x_325_);
return v_decide_326_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instDecidableEqPos_decEq___redArg___boxed(lean_object* v_x_327_, lean_object* v_x_328_){
_start:
{
uint8_t v_res_329_; lean_object* v_r_330_; 
v_res_329_ = l_String_Slice_instDecidableEqPos_decEq___redArg(v_x_327_, v_x_328_);
lean_dec(v_x_328_);
lean_dec(v_x_327_);
v_r_330_ = lean_box(v_res_329_);
return v_r_330_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_instDecidableEqPos_decEq(lean_object* v_s_331_, lean_object* v_x_332_, lean_object* v_x_333_){
_start:
{
uint8_t v_decide_334_; 
v_decide_334_ = lean_nat_dec_eq(v_x_332_, v_x_333_);
return v_decide_334_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instDecidableEqPos_decEq___boxed(lean_object* v_s_335_, lean_object* v_x_336_, lean_object* v_x_337_){
_start:
{
uint8_t v_res_338_; lean_object* v_r_339_; 
v_res_338_ = l_String_Slice_instDecidableEqPos_decEq(v_s_335_, v_x_336_, v_x_337_);
lean_dec(v_x_337_);
lean_dec(v_x_336_);
lean_dec_ref(v_s_335_);
v_r_339_ = lean_box(v_res_338_);
return v_r_339_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_instDecidableEqPos___redArg(lean_object* v_x_340_, lean_object* v_x_341_){
_start:
{
uint8_t v_decide_342_; 
v_decide_342_ = lean_nat_dec_eq(v_x_340_, v_x_341_);
return v_decide_342_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instDecidableEqPos___redArg___boxed(lean_object* v_x_343_, lean_object* v_x_344_){
_start:
{
uint8_t v_res_345_; lean_object* v_r_346_; 
v_res_345_ = l_String_Slice_instDecidableEqPos___redArg(v_x_343_, v_x_344_);
lean_dec(v_x_344_);
lean_dec(v_x_343_);
v_r_346_ = lean_box(v_res_345_);
return v_r_346_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_instDecidableEqPos(lean_object* v_s_347_, lean_object* v_x_348_, lean_object* v_x_349_){
_start:
{
uint8_t v_decide_350_; 
v_decide_350_ = lean_nat_dec_eq(v_x_348_, v_x_349_);
return v_decide_350_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instDecidableEqPos___boxed(lean_object* v_s_351_, lean_object* v_x_352_, lean_object* v_x_353_){
_start:
{
uint8_t v_res_354_; lean_object* v_r_355_; 
v_res_354_ = l_String_Slice_instDecidableEqPos(v_s_351_, v_x_352_, v_x_353_);
lean_dec(v_x_353_);
lean_dec(v_x_352_);
lean_dec_ref(v_s_351_);
v_r_355_ = lean_box(v_res_354_);
return v_r_355_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_startPos___redArg(){
_start:
{
lean_object* v___x_357_; 
v___x_357_ = lean_unsigned_to_nat(0u);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_startPos___redArg___boxed(lean_object* v___dummy_358_){
_start:
{
lean_object* v_res_359_; 
v_res_359_ = l_String_Slice_startPos___redArg();
return v_res_359_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_startPos(lean_object* v_s_360_){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = lean_unsigned_to_nat(0u);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_startPos___boxed(lean_object* v_s_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l_String_Slice_startPos(v_s_362_);
lean_dec_ref(v_s_362_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l_String_instInhabitedPos__1___redArg(){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = lean_unsigned_to_nat(0u);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_String_instInhabitedPos__1___redArg___boxed(lean_object* v___dummy_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l_String_instInhabitedPos__1___redArg();
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l_String_instInhabitedPos__1(lean_object* v_s_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = lean_unsigned_to_nat(0u);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_String_instInhabitedPos__1___boxed(lean_object* v_s_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_String_instInhabitedPos__1(v_s_370_);
lean_dec_ref(v_s_370_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_endPos(lean_object* v_s_372_){
_start:
{
lean_object* v_startInclusive_373_; lean_object* v_endExclusive_374_; lean_object* v___x_375_; 
v_startInclusive_373_ = lean_ctor_get(v_s_372_, 1);
v_endExclusive_374_ = lean_ctor_get(v_s_372_, 2);
v___x_375_ = lean_nat_sub(v_endExclusive_374_, v_startInclusive_373_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_endPos___boxed(lean_object* v_s_376_){
_start:
{
lean_object* v_res_377_; 
v_res_377_ = l_String_Slice_endPos(v_s_376_);
lean_dec_ref(v_s_376_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l_String_instLEPos__1___redArg(){
_start:
{
lean_object* v___x_379_; 
v___x_379_ = lean_box(0);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_String_instLEPos__1___redArg___boxed(lean_object* v___dummy_380_){
_start:
{
lean_object* v_res_381_; 
v_res_381_ = l_String_instLEPos__1___redArg();
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_String_instLEPos__1(lean_object* v_s_382_){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = lean_box(0);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* l_String_instLEPos__1___boxed(lean_object* v_s_384_){
_start:
{
lean_object* v_res_385_; 
v_res_385_ = l_String_instLEPos__1(v_s_384_);
lean_dec_ref(v_s_384_);
return v_res_385_;
}
}
LEAN_EXPORT lean_object* l_String_instLTPos__1___redArg(){
_start:
{
lean_object* v___x_387_; 
v___x_387_ = lean_box(0);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l_String_instLTPos__1___redArg___boxed(lean_object* v___dummy_388_){
_start:
{
lean_object* v_res_389_; 
v_res_389_ = l_String_instLTPos__1___redArg();
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l_String_instLTPos__1(lean_object* v_s_390_){
_start:
{
lean_object* v___x_391_; 
v___x_391_ = lean_box(0);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l_String_instLTPos__1___boxed(lean_object* v_s_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l_String_instLTPos__1(v_s_392_);
lean_dec_ref(v_s_392_);
return v_res_393_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableLePos__1___redArg(lean_object* v_l_394_, lean_object* v_r_395_){
_start:
{
uint8_t v___x_396_; 
v___x_396_ = lean_nat_dec_le(v_l_394_, v_r_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableLePos__1___redArg___boxed(lean_object* v_l_397_, lean_object* v_r_398_){
_start:
{
uint8_t v_res_399_; lean_object* v_r_400_; 
v_res_399_ = l_String_instDecidableLePos__1___redArg(v_l_397_, v_r_398_);
lean_dec(v_r_398_);
lean_dec(v_l_397_);
v_r_400_ = lean_box(v_res_399_);
return v_r_400_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableLePos__1(lean_object* v_s_401_, lean_object* v_l_402_, lean_object* v_r_403_){
_start:
{
uint8_t v___x_404_; 
v___x_404_ = lean_nat_dec_le(v_l_402_, v_r_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableLePos__1___boxed(lean_object* v_s_405_, lean_object* v_l_406_, lean_object* v_r_407_){
_start:
{
uint8_t v_res_408_; lean_object* v_r_409_; 
v_res_408_ = l_String_instDecidableLePos__1(v_s_405_, v_l_406_, v_r_407_);
lean_dec(v_r_407_);
lean_dec(v_l_406_);
lean_dec_ref(v_s_405_);
v_r_409_ = lean_box(v_res_408_);
return v_r_409_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableLtPos__1___redArg(lean_object* v_l_410_, lean_object* v_r_411_){
_start:
{
uint8_t v___x_412_; 
v___x_412_ = lean_nat_dec_lt(v_l_410_, v_r_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableLtPos__1___redArg___boxed(lean_object* v_l_413_, lean_object* v_r_414_){
_start:
{
uint8_t v_res_415_; lean_object* v_r_416_; 
v_res_415_ = l_String_instDecidableLtPos__1___redArg(v_l_413_, v_r_414_);
lean_dec(v_r_414_);
lean_dec(v_l_413_);
v_r_416_ = lean_box(v_res_415_);
return v_r_416_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableLtPos__1(lean_object* v_s_417_, lean_object* v_l_418_, lean_object* v_r_419_){
_start:
{
uint8_t v___x_420_; 
v___x_420_ = lean_nat_dec_lt(v_l_418_, v_r_419_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableLtPos__1___boxed(lean_object* v_s_421_, lean_object* v_l_422_, lean_object* v_r_423_){
_start:
{
uint8_t v_res_424_; lean_object* v_r_425_; 
v_res_424_ = l_String_instDecidableLtPos__1(v_s_421_, v_l_422_, v_r_423_);
lean_dec(v_r_423_);
lean_dec(v_l_422_);
lean_dec_ref(v_s_421_);
v_r_425_ = lean_box(v_res_424_);
return v_r_425_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableIsAtEnd(lean_object* v_s_426_, lean_object* v_pos_427_){
_start:
{
lean_object* v___x_428_; uint8_t v_decide_429_; 
v___x_428_ = lean_string_utf8_byte_size(v_s_426_);
v_decide_429_ = lean_nat_dec_eq(v_pos_427_, v___x_428_);
return v_decide_429_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableIsAtEnd___boxed(lean_object* v_s_430_, lean_object* v_pos_431_){
_start:
{
uint8_t v_res_432_; lean_object* v_r_433_; 
v_res_432_ = l_String_instDecidableIsAtEnd(v_s_430_, v_pos_431_);
lean_dec(v_pos_431_);
lean_dec_ref(v_s_430_);
v_r_433_ = lean_box(v_res_432_);
return v_r_433_;
}
}
LEAN_EXPORT uint8_t l_String_instDecidableIsAtEnd__1(lean_object* v_s_434_, lean_object* v_pos_435_){
_start:
{
lean_object* v_startInclusive_436_; lean_object* v_endExclusive_437_; lean_object* v___x_438_; uint8_t v_decide_439_; 
v_startInclusive_436_ = lean_ctor_get(v_s_434_, 1);
v_endExclusive_437_ = lean_ctor_get(v_s_434_, 2);
v___x_438_ = lean_nat_sub(v_endExclusive_437_, v_startInclusive_436_);
v_decide_439_ = lean_nat_dec_eq(v_pos_435_, v___x_438_);
lean_dec(v___x_438_);
return v_decide_439_;
}
}
LEAN_EXPORT lean_object* l_String_instDecidableIsAtEnd__1___boxed(lean_object* v_s_440_, lean_object* v_pos_441_){
_start:
{
uint8_t v_res_442_; lean_object* v_r_443_; 
v_res_442_ = l_String_instDecidableIsAtEnd__1(v_s_440_, v_pos_441_);
lean_dec(v_pos_441_);
lean_dec_ref(v_s_440_);
v_r_443_ = lean_box(v_res_442_);
return v_r_443_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_Pos_byte___redArg(lean_object* v_s_444_, lean_object* v_pos_445_){
_start:
{
lean_object* v_str_446_; lean_object* v_startInclusive_447_; lean_object* v___x_448_; uint8_t v___x_449_; 
v_str_446_ = lean_ctor_get(v_s_444_, 0);
v_startInclusive_447_ = lean_ctor_get(v_s_444_, 1);
v___x_448_ = lean_nat_add(v_startInclusive_447_, v_pos_445_);
v___x_449_ = lean_string_get_byte_fast(v_str_446_, v___x_448_);
return v___x_449_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_byte___redArg___boxed(lean_object* v_s_450_, lean_object* v_pos_451_){
_start:
{
uint8_t v_res_452_; lean_object* v_r_453_; 
v_res_452_ = l_String_Slice_Pos_byte___redArg(v_s_450_, v_pos_451_);
lean_dec(v_pos_451_);
lean_dec_ref(v_s_450_);
v_r_453_ = lean_box(v_res_452_);
return v_r_453_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_Pos_byte(lean_object* v_s_454_, lean_object* v_pos_455_, lean_object* v_h_456_){
_start:
{
lean_object* v_str_457_; lean_object* v_startInclusive_458_; lean_object* v___x_459_; uint8_t v___x_460_; 
v_str_457_ = lean_ctor_get(v_s_454_, 0);
v_startInclusive_458_ = lean_ctor_get(v_s_454_, 1);
v___x_459_ = lean_nat_add(v_startInclusive_458_, v_pos_455_);
v___x_460_ = lean_string_get_byte_fast(v_str_457_, v___x_459_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_byte___boxed(lean_object* v_s_461_, lean_object* v_pos_462_, lean_object* v_h_463_){
_start:
{
uint8_t v_res_464_; lean_object* v_r_465_; 
v_res_464_ = l_String_Slice_Pos_byte(v_s_461_, v_pos_462_, v_h_463_);
lean_dec(v_pos_462_);
lean_dec_ref(v_s_461_);
v_r_465_ = lean_box(v_res_464_);
return v_r_465_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_isEmpty(lean_object* v_s_466_){
_start:
{
lean_object* v_startInclusive_467_; lean_object* v_endExclusive_468_; lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v___x_471_; 
v_startInclusive_467_ = lean_ctor_get(v_s_466_, 1);
v_endExclusive_468_ = lean_ctor_get(v_s_466_, 2);
v___x_469_ = lean_nat_sub(v_endExclusive_468_, v_startInclusive_467_);
v___x_470_ = lean_unsigned_to_nat(0u);
v___x_471_ = lean_nat_dec_eq(v___x_469_, v___x_470_);
lean_dec(v___x_469_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_isEmpty___boxed(lean_object* v_s_472_){
_start:
{
uint8_t v_res_473_; lean_object* v_r_474_; 
v_res_473_ = l_String_Slice_isEmpty(v_s_472_);
lean_dec_ref(v_s_472_);
v_r_474_ = lean_box(v_res_473_);
return v_r_474_;
}
}
LEAN_EXPORT lean_object* l_String_toSubstring(lean_object* v_s_475_){
_start:
{
lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_476_ = lean_unsigned_to_nat(0u);
v___x_477_ = lean_string_utf8_byte_size(v_s_475_);
v___x_478_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_478_, 0, v_s_475_);
lean_ctor_set(v___x_478_, 1, v___x_476_);
lean_ctor_set(v___x_478_, 2, v___x_477_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l_String_toSubstring_x27(lean_object* v_s_479_){
_start:
{
lean_object* v___x_480_; 
v___x_480_ = l_String_toRawSubstring_x27(v_s_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_String_startValidPos___redArg(){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = lean_unsigned_to_nat(0u);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_String_startValidPos___redArg___boxed(lean_object* v___dummy_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_String_startValidPos___redArg();
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l_String_startValidPos(lean_object* v_s_485_){
_start:
{
lean_object* v___x_486_; 
v___x_486_ = lean_unsigned_to_nat(0u);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_String_startValidPos___boxed(lean_object* v_s_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_String_startValidPos(v_s_487_);
lean_dec_ref(v_s_487_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_String_endValidPos(lean_object* v_s_489_){
_start:
{
lean_object* v___x_490_; 
v___x_490_ = lean_string_utf8_byte_size(v_s_489_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_String_endValidPos___boxed(lean_object* v_s_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_String_endValidPos(v_s_491_);
lean_dec_ref(v_s_491_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_String_bytes(lean_object* v_s_493_){
_start:
{
lean_object* v___x_494_; 
v___x_494_ = lean_string_to_utf8(v_s_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_String_lengthAssumingAscii(lean_object* v_s_495_){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = lean_string_utf8_byte_size(v_s_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_String_lengthAssumingAscii___boxed(lean_object* v_s_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l_String_lengthAssumingAscii(v_s_497_);
lean_dec_ref(v_s_497_);
return v_res_498_;
}
}
lean_object* runtime_initialize_Init_Data_String_PosRaw(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_PosRaw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_String_Defs(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_PosRaw(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_String_Defs(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_PosRaw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_String_Defs(builtin);
}
#ifdef __cplusplus
}
#endif
