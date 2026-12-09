// Lean compiler output
// Module: Lake.Toml.Data.DateTime
// Imports: public import Lake.Util.Date import Lake.Util.String import Init.Data.String.Search import Init.Data.Iterators.Consumers.Collect import Init.Data.Iterators.Consumers.Loop import Init.Data.ToString.Macro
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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lake_zpad(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lake_rpadAscii(lean_object*, uint32_t, lean_object*);
uint8_t l_Lake_instDecidableEqDate_decEq(lean_object*, lean_object*);
uint8_t l_instDecidableEqProd___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Option_instDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lake_instInhabitedDate_default;
lean_object* l_Lake_Date_toString(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_Slice_toNat_x3f(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Date_ofString_x3f(lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_get_x3f(lean_object*, lean_object*);
static const lean_ctor_object l_Lake_Toml_instInhabitedTime_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_Toml_instInhabitedTime_default___closed__0 = (const lean_object*)&l_Lake_Toml_instInhabitedTime_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_instInhabitedTime_default = (const lean_object*)&l_Lake_Toml_instInhabitedTime_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_instInhabitedTime = (const lean_object*)&l_Lake_Toml_instInhabitedTime_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqTime_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqTime_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqTime(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqTime___boxed(lean_object*, lean_object*);
LEAN_EXPORT const lean_object* l_Lake_Toml_Time_zero = (const lean_object*)&l_Lake_Toml_instInhabitedTime_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_Time_instOfNat = (const lean_object*)&l_Lake_Toml_instInhabitedTime_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Toml_Time_ofValid_x3f(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_Toml_Time_ofString_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Toml_Time_ofString_x3f___closed__0 = (const lean_object*)&l_Lake_Toml_Time_ofString_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Toml_Time_ofString_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Toml_Time_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lake_Toml_Time_toString___closed__0 = (const lean_object*)&l_Lake_Toml_Time_toString___closed__0_value;
static const lean_string_object l_Lake_Toml_Time_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lake_Toml_Time_toString___closed__1 = (const lean_object*)&l_Lake_Toml_Time_toString___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Toml_Time_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_Time_toString___boxed(lean_object*);
static const lean_closure_object l_Lake_Toml_Time_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Toml_Time_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_Time_instToString___closed__0 = (const lean_object*)&l_Lake_Toml_Time_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_Time_instToString = (const lean_object*)&l_Lake_Toml_Time_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_offsetDateTime_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_offsetDateTime_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localDateTime_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localDateTime_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localDate_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localDate_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localTime_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localTime_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Toml_instInhabitedDateTime_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Toml_instInhabitedDateTime_default___closed__0;
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedDateTime_default;
LEAN_EXPORT lean_object* l_Lake_Toml_instInhabitedDateTime;
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqDateTime_decEq___lam__0(uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqDateTime_decEq___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqDateTime_decEq___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqDateTime_decEq___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqDateTime_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqDateTime_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqDateTime(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqDateTime___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_instCoeDateDateTime___lam__0(lean_object*);
static const lean_closure_object l_Lake_Toml_instCoeDateDateTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Toml_instCoeDateDateTime___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_instCoeDateDateTime___closed__0 = (const lean_object*)&l_Lake_Toml_instCoeDateDateTime___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_instCoeDateDateTime = (const lean_object*)&l_Lake_Toml_instCoeDateDateTime___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Toml_instCoeTimeDateTime___lam__0(lean_object*);
static const lean_closure_object l_Lake_Toml_instCoeTimeDateTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Toml_instCoeTimeDateTime___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_instCoeTimeDateTime___closed__0 = (const lean_object*)&l_Lake_Toml_instCoeTimeDateTime___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_instCoeTimeDateTime = (const lean_object*)&l_Lake_Toml_instCoeTimeDateTime___closed__0_value;
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ofString_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Toml_DateTime_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "T"};
static const lean_object* l_Lake_Toml_DateTime_toString___closed__0 = (const lean_object*)&l_Lake_Toml_DateTime_toString___closed__0_value;
static const lean_string_object l_Lake_Toml_DateTime_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "+"};
static const lean_object* l_Lake_Toml_DateTime_toString___closed__1 = (const lean_object*)&l_Lake_Toml_DateTime_toString___closed__1_value;
static const lean_string_object l_Lake_Toml_DateTime_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Lake_Toml_DateTime_toString___closed__2 = (const lean_object*)&l_Lake_Toml_DateTime_toString___closed__2_value;
static const lean_string_object l_Lake_Toml_DateTime_toString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "Z"};
static const lean_object* l_Lake_Toml_DateTime_toString___closed__3 = (const lean_object*)&l_Lake_Toml_DateTime_toString___closed__3_value;
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_toString___boxed(lean_object*);
static const lean_closure_object l_Lake_Toml_DateTime_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Toml_DateTime_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_DateTime_instToString___closed__0 = (const lean_object*)&l_Lake_Toml_DateTime_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_DateTime_instToString = (const lean_object*)&l_Lake_Toml_DateTime_instToString___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqTime_decEq(lean_object* v_x_5_, lean_object* v_x_6_){
_start:
{
lean_object* v_hour_7_; lean_object* v_minute_8_; lean_object* v_second_9_; lean_object* v_fracExponent_10_; lean_object* v_fracMantissa_11_; lean_object* v_hour_12_; lean_object* v_minute_13_; lean_object* v_second_14_; lean_object* v_fracExponent_15_; lean_object* v_fracMantissa_16_; uint8_t v___x_17_; 
v_hour_7_ = lean_ctor_get(v_x_5_, 0);
v_minute_8_ = lean_ctor_get(v_x_5_, 1);
v_second_9_ = lean_ctor_get(v_x_5_, 2);
v_fracExponent_10_ = lean_ctor_get(v_x_5_, 3);
v_fracMantissa_11_ = lean_ctor_get(v_x_5_, 4);
v_hour_12_ = lean_ctor_get(v_x_6_, 0);
v_minute_13_ = lean_ctor_get(v_x_6_, 1);
v_second_14_ = lean_ctor_get(v_x_6_, 2);
v_fracExponent_15_ = lean_ctor_get(v_x_6_, 3);
v_fracMantissa_16_ = lean_ctor_get(v_x_6_, 4);
v___x_17_ = lean_nat_dec_eq(v_hour_7_, v_hour_12_);
if (v___x_17_ == 0)
{
return v___x_17_;
}
else
{
uint8_t v___x_18_; 
v___x_18_ = lean_nat_dec_eq(v_minute_8_, v_minute_13_);
if (v___x_18_ == 0)
{
return v___x_18_;
}
else
{
uint8_t v___x_19_; 
v___x_19_ = lean_nat_dec_eq(v_second_9_, v_second_14_);
if (v___x_19_ == 0)
{
return v___x_19_;
}
else
{
uint8_t v___x_20_; 
v___x_20_ = lean_nat_dec_eq(v_fracExponent_10_, v_fracExponent_15_);
if (v___x_20_ == 0)
{
return v___x_20_;
}
else
{
uint8_t v___x_21_; 
v___x_21_ = lean_nat_dec_eq(v_fracMantissa_11_, v_fracMantissa_16_);
return v___x_21_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqTime_decEq___boxed(lean_object* v_x_22_, lean_object* v_x_23_){
_start:
{
uint8_t v_res_24_; lean_object* v_r_25_; 
v_res_24_ = l_Lake_Toml_instDecidableEqTime_decEq(v_x_22_, v_x_23_);
lean_dec_ref(v_x_23_);
lean_dec_ref(v_x_22_);
v_r_25_ = lean_box(v_res_24_);
return v_r_25_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqTime(lean_object* v_x_26_, lean_object* v_x_27_){
_start:
{
uint8_t v___x_28_; 
v___x_28_ = l_Lake_Toml_instDecidableEqTime_decEq(v_x_26_, v_x_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqTime___boxed(lean_object* v_x_29_, lean_object* v_x_30_){
_start:
{
uint8_t v_res_31_; lean_object* v_r_32_; 
v_res_31_ = l_Lake_Toml_instDecidableEqTime(v_x_29_, v_x_30_);
lean_dec_ref(v_x_30_);
lean_dec_ref(v_x_29_);
v_r_32_ = lean_box(v_res_31_);
return v_r_32_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Time_ofValid_x3f(lean_object* v_hour_35_, lean_object* v_minute_36_, lean_object* v_second_37_){
_start:
{
lean_object* v___x_38_; uint8_t v___x_39_; 
v___x_38_ = lean_unsigned_to_nat(23u);
v___x_39_ = lean_nat_dec_le(v_hour_35_, v___x_38_);
if (v___x_39_ == 0)
{
lean_object* v___x_40_; 
lean_dec(v_second_37_);
lean_dec(v_minute_36_);
lean_dec(v_hour_35_);
v___x_40_ = lean_box(0);
return v___x_40_;
}
else
{
lean_object* v___x_41_; uint8_t v___x_42_; 
v___x_41_ = lean_unsigned_to_nat(59u);
v___x_42_ = lean_nat_dec_le(v_minute_36_, v___x_41_);
if (v___x_42_ == 0)
{
lean_object* v___x_43_; 
lean_dec(v_second_37_);
lean_dec(v_minute_36_);
lean_dec(v_hour_35_);
v___x_43_ = lean_box(0);
return v___x_43_;
}
else
{
lean_object* v___x_44_; uint8_t v___x_45_; 
v___x_44_ = lean_unsigned_to_nat(60u);
v___x_45_ = lean_nat_dec_le(v_second_37_, v___x_44_);
if (v___x_45_ == 0)
{
lean_object* v___x_46_; 
lean_dec(v_second_37_);
lean_dec(v_minute_36_);
lean_dec(v_hour_35_);
v___x_46_ = lean_box(0);
return v___x_46_;
}
else
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_47_ = lean_unsigned_to_nat(0u);
v___x_48_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_48_, 0, v_hour_35_);
lean_ctor_set(v___x_48_, 1, v_minute_36_);
lean_ctor_set(v___x_48_, 2, v_second_37_);
lean_ctor_set(v___x_48_, 3, v___x_47_);
lean_ctor_set(v___x_48_, 4, v___x_47_);
v___x_49_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_49_, 0, v___x_48_);
return v___x_49_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg(){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg___closed__0));
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg___boxed(lean_object* v___dummy_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg();
return v_res_55_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___closed__0(void){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg();
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0(lean_object* v_s_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___closed__0);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___boxed(lean_object* v_s_59_){
_start:
{
lean_object* v_res_60_; 
v_res_60_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0(v_s_59_);
lean_dec_ref(v_s_59_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___redArg(){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg___closed__0));
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___redArg___boxed(lean_object* v___dummy_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___redArg();
return v_res_64_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___closed__0(void){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___redArg();
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2(lean_object* v_s_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___closed__0);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___boxed(lean_object* v_s_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2(v_s_68_);
lean_dec_ref(v_s_68_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3___redArg(lean_object* v_head_70_, lean_object* v_a_71_, lean_object* v_b_72_){
_start:
{
if (lean_obj_tag(v_a_71_) == 0)
{
lean_object* v_currPos_73_; lean_object* v_searcher_74_; lean_object* v___x_76_; uint8_t v_isShared_77_; uint8_t v_isSharedCheck_112_; 
v_currPos_73_ = lean_ctor_get(v_a_71_, 0);
v_searcher_74_ = lean_ctor_get(v_a_71_, 1);
v_isSharedCheck_112_ = !lean_is_exclusive(v_a_71_);
if (v_isSharedCheck_112_ == 0)
{
v___x_76_ = v_a_71_;
v_isShared_77_ = v_isSharedCheck_112_;
goto v_resetjp_75_;
}
else
{
lean_inc(v_searcher_74_);
lean_inc(v_currPos_73_);
lean_dec(v_a_71_);
v___x_76_ = lean_box(0);
v_isShared_77_ = v_isSharedCheck_112_;
goto v_resetjp_75_;
}
v_resetjp_75_:
{
lean_object* v_str_78_; lean_object* v_startInclusive_79_; lean_object* v_endExclusive_80_; lean_object* v_it_82_; lean_object* v_startInclusive_83_; lean_object* v_endExclusive_84_; lean_object* v___x_90_; uint8_t v_decide_91_; 
v_str_78_ = lean_ctor_get(v_head_70_, 0);
v_startInclusive_79_ = lean_ctor_get(v_head_70_, 1);
v_endExclusive_80_ = lean_ctor_get(v_head_70_, 2);
v___x_90_ = lean_nat_sub(v_endExclusive_80_, v_startInclusive_79_);
v_decide_91_ = lean_nat_dec_eq(v_searcher_74_, v___x_90_);
if (v_decide_91_ == 0)
{
uint32_t v___x_92_; lean_object* v___x_93_; uint32_t v___x_94_; uint8_t v___x_95_; 
lean_dec(v___x_90_);
v___x_92_ = 46;
v___x_93_ = lean_nat_add(v_startInclusive_79_, v_searcher_74_);
v___x_94_ = lean_string_utf8_get_fast(v_str_78_, v___x_93_);
v___x_95_ = lean_uint32_dec_eq(v___x_94_, v___x_92_);
if (v___x_95_ == 0)
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_99_; 
lean_dec(v_searcher_74_);
v___x_96_ = lean_string_utf8_next_fast(v_str_78_, v___x_93_);
lean_dec(v___x_93_);
v___x_97_ = lean_nat_sub(v___x_96_, v_startInclusive_79_);
if (v_isShared_77_ == 0)
{
lean_ctor_set(v___x_76_, 1, v___x_97_);
v___x_99_ = v___x_76_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v_currPos_73_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v___x_97_);
v___x_99_ = v_reuseFailAlloc_101_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
v_a_71_ = v___x_99_;
goto _start;
}
}
else
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v_slice_105_; lean_object* v_nextIt_107_; 
v___x_102_ = lean_string_utf8_next_fast(v_str_78_, v___x_93_);
v___x_103_ = lean_nat_sub(v___x_102_, v___x_93_);
lean_dec(v___x_93_);
v___x_104_ = lean_nat_add(v_searcher_74_, v___x_103_);
lean_dec(v___x_103_);
v_slice_105_ = l_String_Slice_subslice_x21(v_head_70_, v_currPos_73_, v_searcher_74_);
lean_inc(v___x_104_);
if (v_isShared_77_ == 0)
{
lean_ctor_set(v___x_76_, 1, v___x_104_);
lean_ctor_set(v___x_76_, 0, v___x_104_);
v_nextIt_107_ = v___x_76_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_110_; 
v_reuseFailAlloc_110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_110_, 0, v___x_104_);
lean_ctor_set(v_reuseFailAlloc_110_, 1, v___x_104_);
v_nextIt_107_ = v_reuseFailAlloc_110_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
lean_object* v_startInclusive_108_; lean_object* v_endExclusive_109_; 
v_startInclusive_108_ = lean_ctor_get(v_slice_105_, 0);
lean_inc(v_startInclusive_108_);
v_endExclusive_109_ = lean_ctor_get(v_slice_105_, 1);
lean_inc(v_endExclusive_109_);
lean_dec_ref(v_slice_105_);
v_it_82_ = v_nextIt_107_;
v_startInclusive_83_ = v_startInclusive_108_;
v_endExclusive_84_ = v_endExclusive_109_;
goto v___jp_81_;
}
}
}
else
{
lean_object* v___x_111_; 
lean_del_object(v___x_76_);
lean_dec(v_searcher_74_);
v___x_111_ = lean_box(1);
v_it_82_ = v___x_111_;
v_startInclusive_83_ = v_currPos_73_;
v_endExclusive_84_ = v___x_90_;
goto v___jp_81_;
}
v___jp_81_:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_85_ = lean_nat_add(v_startInclusive_79_, v_startInclusive_83_);
lean_dec(v_startInclusive_83_);
v___x_86_ = lean_nat_add(v_startInclusive_79_, v_endExclusive_84_);
lean_dec(v_endExclusive_84_);
lean_inc_ref(v_str_78_);
v___x_87_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_87_, 0, v_str_78_);
lean_ctor_set(v___x_87_, 1, v___x_85_);
lean_ctor_set(v___x_87_, 2, v___x_86_);
v___x_88_ = lean_array_push(v_b_72_, v___x_87_);
v_a_71_ = v_it_82_;
v_b_72_ = v___x_88_;
goto _start;
}
}
}
else
{
return v_b_72_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3___redArg___boxed(lean_object* v_head_113_, lean_object* v_a_114_, lean_object* v_b_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3___redArg(v_head_113_, v_a_114_, v_b_115_);
lean_dec_ref(v_head_113_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1___redArg(lean_object* v_t_117_, lean_object* v___x_118_, lean_object* v___x_119_, lean_object* v_a_120_, lean_object* v_b_121_){
_start:
{
lean_object* v_it_123_; lean_object* v_startInclusive_124_; lean_object* v_endExclusive_125_; 
if (lean_obj_tag(v_a_120_) == 0)
{
lean_object* v_currPos_129_; lean_object* v_searcher_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_153_; 
v_currPos_129_ = lean_ctor_get(v_a_120_, 0);
v_searcher_130_ = lean_ctor_get(v_a_120_, 1);
v_isSharedCheck_153_ = !lean_is_exclusive(v_a_120_);
if (v_isSharedCheck_153_ == 0)
{
v___x_132_ = v_a_120_;
v_isShared_133_ = v_isSharedCheck_153_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_searcher_130_);
lean_inc(v_currPos_129_);
lean_dec(v_a_120_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_153_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
uint8_t v_decide_134_; 
v_decide_134_ = lean_nat_dec_eq(v_searcher_130_, v___x_119_);
if (v_decide_134_ == 0)
{
uint32_t v___x_135_; uint32_t v___x_136_; uint8_t v___x_137_; 
v___x_135_ = 58;
v___x_136_ = lean_string_utf8_get_fast(v_t_117_, v_searcher_130_);
v___x_137_ = lean_uint32_dec_eq(v___x_136_, v___x_135_);
if (v___x_137_ == 0)
{
lean_object* v___x_138_; lean_object* v___x_140_; 
v___x_138_ = lean_string_utf8_next_fast(v_t_117_, v_searcher_130_);
lean_dec(v_searcher_130_);
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 1, v___x_138_);
v___x_140_ = v___x_132_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v_currPos_129_);
lean_ctor_set(v_reuseFailAlloc_142_, 1, v___x_138_);
v___x_140_ = v_reuseFailAlloc_142_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
v_a_120_ = v___x_140_;
goto _start;
}
}
else
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v_slice_146_; lean_object* v_nextIt_148_; 
v___x_143_ = lean_string_utf8_next_fast(v_t_117_, v_searcher_130_);
v___x_144_ = lean_nat_sub(v___x_143_, v_searcher_130_);
v___x_145_ = lean_nat_add(v_searcher_130_, v___x_144_);
lean_dec(v___x_144_);
v_slice_146_ = l_String_Slice_subslice_x21(v___x_118_, v_currPos_129_, v_searcher_130_);
lean_inc(v___x_145_);
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 1, v___x_145_);
lean_ctor_set(v___x_132_, 0, v___x_145_);
v_nextIt_148_ = v___x_132_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v___x_145_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v___x_145_);
v_nextIt_148_ = v_reuseFailAlloc_151_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
lean_object* v_startInclusive_149_; lean_object* v_endExclusive_150_; 
v_startInclusive_149_ = lean_ctor_get(v_slice_146_, 0);
lean_inc(v_startInclusive_149_);
v_endExclusive_150_ = lean_ctor_get(v_slice_146_, 1);
lean_inc(v_endExclusive_150_);
lean_dec_ref(v_slice_146_);
v_it_123_ = v_nextIt_148_;
v_startInclusive_124_ = v_startInclusive_149_;
v_endExclusive_125_ = v_endExclusive_150_;
goto v___jp_122_;
}
}
}
else
{
lean_object* v___x_152_; 
lean_del_object(v___x_132_);
lean_dec(v_searcher_130_);
v___x_152_ = lean_box(1);
lean_inc(v___x_119_);
v_it_123_ = v___x_152_;
v_startInclusive_124_ = v_currPos_129_;
v_endExclusive_125_ = v___x_119_;
goto v___jp_122_;
}
}
}
else
{
lean_dec(v___x_119_);
lean_dec_ref(v_t_117_);
return v_b_121_;
}
v___jp_122_:
{
lean_object* v___x_126_; lean_object* v___x_127_; 
lean_inc_ref(v_t_117_);
v___x_126_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_126_, 0, v_t_117_);
lean_ctor_set(v___x_126_, 1, v_startInclusive_124_);
lean_ctor_set(v___x_126_, 2, v_endExclusive_125_);
v___x_127_ = lean_array_push(v_b_121_, v___x_126_);
v_a_120_ = v_it_123_;
v_b_121_ = v___x_127_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1___redArg___boxed(lean_object* v_t_154_, lean_object* v___x_155_, lean_object* v___x_156_, lean_object* v_a_157_, lean_object* v_b_158_){
_start:
{
lean_object* v_res_159_; 
v_res_159_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1___redArg(v_t_154_, v___x_155_, v___x_156_, v_a_157_, v_b_158_);
lean_dec_ref(v___x_155_);
return v_res_159_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4___redArg(lean_object* v_head_160_, lean_object* v_a_161_, lean_object* v_b_162_){
_start:
{
lean_object* v_str_163_; lean_object* v_startInclusive_164_; lean_object* v_endExclusive_165_; lean_object* v___x_166_; uint8_t v_decide_167_; 
v_str_163_ = lean_ctor_get(v_head_160_, 0);
v_startInclusive_164_ = lean_ctor_get(v_head_160_, 1);
v_endExclusive_165_ = lean_ctor_get(v_head_160_, 2);
v___x_166_ = lean_nat_sub(v_endExclusive_165_, v_startInclusive_164_);
v_decide_167_ = lean_nat_dec_eq(v_a_161_, v___x_166_);
lean_dec(v___x_166_);
if (v_decide_167_ == 0)
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_168_ = lean_nat_add(v_startInclusive_164_, v_a_161_);
lean_dec(v_a_161_);
v___x_169_ = lean_string_utf8_next_fast(v_str_163_, v___x_168_);
lean_dec(v___x_168_);
v___x_170_ = lean_nat_sub(v___x_169_, v_startInclusive_164_);
v___x_171_ = lean_unsigned_to_nat(1u);
v___x_172_ = lean_nat_add(v_b_162_, v___x_171_);
lean_dec(v_b_162_);
v_a_161_ = v___x_170_;
v_b_162_ = v___x_172_;
goto _start;
}
else
{
lean_dec(v_a_161_);
return v_b_162_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4___redArg___boxed(lean_object* v_head_174_, lean_object* v_a_175_, lean_object* v_b_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4___redArg(v_head_174_, v_a_175_, v_b_176_);
lean_dec_ref(v_head_174_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Time_ofString_x3f(lean_object* v_t_180_){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_181_ = lean_unsigned_to_nat(0u);
v___x_182_ = lean_string_utf8_byte_size(v_t_180_);
lean_inc_ref(v_t_180_);
v___x_183_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_183_, 0, v_t_180_);
lean_ctor_set(v___x_183_, 1, v___x_181_);
lean_ctor_set(v___x_183_, 2, v___x_182_);
v___x_184_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___closed__0);
v___x_185_ = ((lean_object*)(l_Lake_Toml_Time_ofString_x3f___closed__0));
v___x_186_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1___redArg(v_t_180_, v___x_183_, v___x_182_, v___x_184_, v___x_185_);
lean_dec_ref_known(v___x_183_, 3);
v___x_187_ = lean_array_to_list(v___x_186_);
if (lean_obj_tag(v___x_187_) == 1)
{
lean_object* v_tail_188_; 
v_tail_188_ = lean_ctor_get(v___x_187_, 1);
lean_inc(v_tail_188_);
if (lean_obj_tag(v_tail_188_) == 1)
{
lean_object* v_tail_189_; 
v_tail_189_ = lean_ctor_get(v_tail_188_, 1);
if (lean_obj_tag(v_tail_189_) == 0)
{
lean_object* v_head_190_; lean_object* v_head_191_; lean_object* v___x_192_; 
v_head_190_ = lean_ctor_get(v___x_187_, 0);
lean_inc(v_head_190_);
lean_dec_ref_known(v___x_187_, 2);
v_head_191_ = lean_ctor_get(v_tail_188_, 0);
lean_inc(v_head_191_);
lean_dec_ref_known(v_tail_188_, 2);
v___x_192_ = l_String_Slice_toNat_x3f(v_head_190_);
lean_dec(v_head_190_);
if (lean_obj_tag(v___x_192_) == 0)
{
lean_object* v___x_193_; 
lean_dec(v_head_191_);
v___x_193_ = lean_box(0);
return v___x_193_;
}
else
{
lean_object* v_val_194_; lean_object* v___x_195_; 
v_val_194_ = lean_ctor_get(v___x_192_, 0);
lean_inc(v_val_194_);
lean_dec_ref_known(v___x_192_, 1);
v___x_195_ = l_String_Slice_toNat_x3f(v_head_191_);
lean_dec(v_head_191_);
if (lean_obj_tag(v___x_195_) == 0)
{
lean_object* v___x_196_; 
lean_dec(v_val_194_);
v___x_196_ = lean_box(0);
return v___x_196_;
}
else
{
lean_object* v_val_197_; lean_object* v___x_198_; 
v_val_197_ = lean_ctor_get(v___x_195_, 0);
lean_inc(v_val_197_);
lean_dec_ref_known(v___x_195_, 1);
v___x_198_ = l_Lake_Toml_Time_ofValid_x3f(v_val_194_, v_val_197_, v___x_181_);
return v___x_198_;
}
}
}
else
{
lean_object* v_tail_199_; 
lean_inc_ref(v_tail_189_);
v_tail_199_ = lean_ctor_get(v_tail_189_, 1);
if (lean_obj_tag(v_tail_199_) == 0)
{
lean_object* v_head_200_; lean_object* v_head_201_; lean_object* v_head_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; 
v_head_200_ = lean_ctor_get(v___x_187_, 0);
lean_inc(v_head_200_);
lean_dec_ref_known(v___x_187_, 2);
v_head_201_ = lean_ctor_get(v_tail_188_, 0);
lean_inc(v_head_201_);
lean_dec_ref_known(v_tail_188_, 2);
v_head_202_ = lean_ctor_get(v_tail_189_, 0);
lean_inc(v_head_202_);
lean_dec_ref_known(v_tail_189_, 2);
v___x_203_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__2___closed__0);
v___x_204_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3___redArg(v_head_202_, v___x_203_, v___x_185_);
lean_dec(v_head_202_);
v___x_205_ = lean_array_to_list(v___x_204_);
if (lean_obj_tag(v___x_205_) == 1)
{
lean_object* v_tail_206_; 
v_tail_206_ = lean_ctor_get(v___x_205_, 1);
if (lean_obj_tag(v_tail_206_) == 0)
{
lean_object* v_head_207_; lean_object* v___x_208_; 
v_head_207_ = lean_ctor_get(v___x_205_, 0);
lean_inc(v_head_207_);
lean_dec_ref_known(v___x_205_, 2);
v___x_208_ = l_String_Slice_toNat_x3f(v_head_200_);
lean_dec(v_head_200_);
if (lean_obj_tag(v___x_208_) == 0)
{
lean_object* v___x_209_; 
lean_dec(v_head_207_);
lean_dec(v_head_201_);
v___x_209_ = lean_box(0);
return v___x_209_;
}
else
{
lean_object* v_val_210_; lean_object* v___x_211_; 
v_val_210_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_val_210_);
lean_dec_ref_known(v___x_208_, 1);
v___x_211_ = l_String_Slice_toNat_x3f(v_head_201_);
lean_dec(v_head_201_);
if (lean_obj_tag(v___x_211_) == 0)
{
lean_object* v___x_212_; 
lean_dec(v_val_210_);
lean_dec(v_head_207_);
v___x_212_ = lean_box(0);
return v___x_212_;
}
else
{
lean_object* v_val_213_; lean_object* v___x_214_; 
v_val_213_ = lean_ctor_get(v___x_211_, 0);
lean_inc(v_val_213_);
lean_dec_ref_known(v___x_211_, 1);
v___x_214_ = l_String_Slice_toNat_x3f(v_head_207_);
lean_dec(v_head_207_);
if (lean_obj_tag(v___x_214_) == 0)
{
lean_object* v___x_215_; 
lean_dec(v_val_213_);
lean_dec(v_val_210_);
v___x_215_ = lean_box(0);
return v___x_215_;
}
else
{
lean_object* v_val_216_; lean_object* v___x_217_; 
v_val_216_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_val_216_);
lean_dec_ref_known(v___x_214_, 1);
v___x_217_ = l_Lake_Toml_Time_ofValid_x3f(v_val_210_, v_val_213_, v_val_216_);
return v___x_217_;
}
}
}
}
else
{
lean_object* v_tail_218_; 
lean_inc_ref(v_tail_206_);
v_tail_218_ = lean_ctor_get(v_tail_206_, 1);
if (lean_obj_tag(v_tail_218_) == 0)
{
lean_object* v_head_219_; lean_object* v_head_220_; lean_object* v___x_221_; 
v_head_219_ = lean_ctor_get(v___x_205_, 0);
lean_inc(v_head_219_);
lean_dec_ref_known(v___x_205_, 2);
v_head_220_ = lean_ctor_get(v_tail_206_, 0);
lean_inc(v_head_220_);
lean_dec_ref_known(v_tail_206_, 2);
v___x_221_ = l_String_Slice_toNat_x3f(v_head_200_);
lean_dec(v_head_200_);
if (lean_obj_tag(v___x_221_) == 0)
{
lean_object* v___x_222_; 
lean_dec(v_head_220_);
lean_dec(v_head_219_);
lean_dec(v_head_201_);
v___x_222_ = lean_box(0);
return v___x_222_;
}
else
{
lean_object* v_val_223_; lean_object* v___x_224_; 
v_val_223_ = lean_ctor_get(v___x_221_, 0);
lean_inc(v_val_223_);
lean_dec_ref_known(v___x_221_, 1);
v___x_224_ = l_String_Slice_toNat_x3f(v_head_201_);
lean_dec(v_head_201_);
if (lean_obj_tag(v___x_224_) == 0)
{
lean_object* v___x_225_; 
lean_dec(v_val_223_);
lean_dec(v_head_220_);
lean_dec(v_head_219_);
v___x_225_ = lean_box(0);
return v___x_225_;
}
else
{
lean_object* v_val_226_; lean_object* v___x_227_; 
v_val_226_ = lean_ctor_get(v___x_224_, 0);
lean_inc(v_val_226_);
lean_dec_ref_known(v___x_224_, 1);
v___x_227_ = l_String_Slice_toNat_x3f(v_head_219_);
lean_dec(v_head_219_);
if (lean_obj_tag(v___x_227_) == 0)
{
lean_object* v___x_228_; 
lean_dec(v_val_226_);
lean_dec(v_val_223_);
lean_dec(v_head_220_);
v___x_228_ = lean_box(0);
return v___x_228_;
}
else
{
lean_object* v_val_229_; lean_object* v___x_230_; 
v_val_229_ = lean_ctor_get(v___x_227_, 0);
lean_inc(v_val_229_);
lean_dec_ref_known(v___x_227_, 1);
v___x_230_ = l_Lake_Toml_Time_ofValid_x3f(v_val_223_, v_val_226_, v_val_229_);
if (lean_obj_tag(v___x_230_) == 0)
{
lean_dec(v_head_220_);
return v___x_230_;
}
else
{
lean_object* v_val_231_; lean_object* v___x_232_; 
v_val_231_ = lean_ctor_get(v___x_230_, 0);
lean_inc(v_val_231_);
lean_dec_ref_known(v___x_230_, 1);
v___x_232_ = l_String_Slice_toNat_x3f(v_head_220_);
if (lean_obj_tag(v___x_232_) == 0)
{
lean_object* v___x_233_; 
lean_dec(v_val_231_);
lean_dec(v_head_220_);
v___x_233_ = lean_box(0);
return v___x_233_;
}
else
{
lean_object* v_val_234_; lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_256_; 
v_val_234_ = lean_ctor_get(v___x_232_, 0);
v_isSharedCheck_256_ = !lean_is_exclusive(v___x_232_);
if (v_isSharedCheck_256_ == 0)
{
v___x_236_ = v___x_232_;
v_isShared_237_ = v_isSharedCheck_256_;
goto v_resetjp_235_;
}
else
{
lean_inc(v_val_234_);
lean_dec(v___x_232_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_256_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v_hour_238_; lean_object* v_minute_239_; lean_object* v_second_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_253_; 
v_hour_238_ = lean_ctor_get(v_val_231_, 0);
v_minute_239_ = lean_ctor_get(v_val_231_, 1);
v_second_240_ = lean_ctor_get(v_val_231_, 2);
v_isSharedCheck_253_ = !lean_is_exclusive(v_val_231_);
if (v_isSharedCheck_253_ == 0)
{
lean_object* v_unused_254_; lean_object* v_unused_255_; 
v_unused_254_ = lean_ctor_get(v_val_231_, 4);
lean_dec(v_unused_254_);
v_unused_255_ = lean_ctor_get(v_val_231_, 3);
lean_dec(v_unused_255_);
v___x_242_ = v_val_231_;
v_isShared_243_ = v_isSharedCheck_253_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_second_240_);
lean_inc(v_minute_239_);
lean_inc(v_hour_238_);
lean_dec(v_val_231_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_253_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_248_; 
v___x_244_ = l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4___redArg(v_head_220_, v___x_181_, v___x_181_);
lean_dec(v_head_220_);
v___x_245_ = lean_unsigned_to_nat(1u);
v___x_246_ = lean_nat_sub(v___x_244_, v___x_245_);
lean_dec(v___x_244_);
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 4, v_val_234_);
lean_ctor_set(v___x_242_, 3, v___x_246_);
v___x_248_ = v___x_242_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_hour_238_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v_minute_239_);
lean_ctor_set(v_reuseFailAlloc_252_, 2, v_second_240_);
lean_ctor_set(v_reuseFailAlloc_252_, 3, v___x_246_);
lean_ctor_set(v_reuseFailAlloc_252_, 4, v_val_234_);
v___x_248_ = v_reuseFailAlloc_252_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
lean_object* v___x_250_; 
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 0, v___x_248_);
v___x_250_ = v___x_236_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v___x_248_);
v___x_250_ = v_reuseFailAlloc_251_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
return v___x_250_;
}
}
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
lean_object* v___x_257_; 
lean_dec_ref_known(v_tail_206_, 2);
lean_dec_ref_known(v___x_205_, 2);
lean_dec(v_head_201_);
lean_dec(v_head_200_);
v___x_257_ = lean_box(0);
return v___x_257_;
}
}
}
else
{
lean_object* v___x_258_; 
lean_dec(v___x_205_);
lean_dec(v_head_201_);
lean_dec(v_head_200_);
v___x_258_ = lean_box(0);
return v___x_258_;
}
}
else
{
lean_object* v___x_259_; 
lean_dec_ref_known(v_tail_189_, 2);
lean_dec_ref_known(v_tail_188_, 2);
lean_dec_ref_known(v___x_187_, 2);
v___x_259_ = lean_box(0);
return v___x_259_;
}
}
}
else
{
lean_object* v___x_260_; 
lean_dec_ref_known(v___x_187_, 2);
lean_dec(v_tail_188_);
v___x_260_ = lean_box(0);
return v___x_260_;
}
}
else
{
lean_object* v___x_261_; 
lean_dec(v___x_187_);
v___x_261_ = lean_box(0);
return v___x_261_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1(lean_object* v_t_262_, lean_object* v___x_263_, lean_object* v___x_264_, lean_object* v_inst_265_, lean_object* v_R_266_, lean_object* v_a_267_, lean_object* v_b_268_){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1___redArg(v_t_262_, v___x_263_, v___x_264_, v_a_267_, v_b_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1___boxed(lean_object* v_t_270_, lean_object* v___x_271_, lean_object* v___x_272_, lean_object* v_inst_273_, lean_object* v_R_274_, lean_object* v_a_275_, lean_object* v_b_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__1(v_t_270_, v___x_271_, v___x_272_, v_inst_273_, v_R_274_, v_a_275_, v_b_276_);
lean_dec_ref(v___x_271_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3(lean_object* v_head_278_, lean_object* v_inst_279_, lean_object* v_R_280_, lean_object* v_a_281_, lean_object* v_b_282_){
_start:
{
lean_object* v___x_283_; 
v___x_283_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3___redArg(v_head_278_, v_a_281_, v_b_282_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3___boxed(lean_object* v_head_284_, lean_object* v_inst_285_, lean_object* v_R_286_, lean_object* v_a_287_, lean_object* v_b_288_){
_start:
{
lean_object* v_res_289_; 
v_res_289_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_Time_ofString_x3f_spec__3(v_head_284_, v_inst_285_, v_R_286_, v_a_287_, v_b_288_);
lean_dec_ref(v_head_284_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4(lean_object* v_head_290_, lean_object* v_inst_291_, lean_object* v_R_292_, lean_object* v_a_293_, lean_object* v_b_294_, lean_object* v_c_295_){
_start:
{
lean_object* v___x_296_; 
v___x_296_ = l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4___redArg(v_head_290_, v_a_293_, v_b_294_);
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4___boxed(lean_object* v_head_297_, lean_object* v_inst_298_, lean_object* v_R_299_, lean_object* v_a_300_, lean_object* v_b_301_, lean_object* v_c_302_){
_start:
{
lean_object* v_res_303_; 
v_res_303_ = l_WellFounded_opaqueFix_u2083___at___00Lake_Toml_Time_ofString_x3f_spec__4(v_head_297_, v_inst_298_, v_R_299_, v_a_300_, v_b_301_, v_c_302_);
lean_dec_ref(v_head_297_);
return v_res_303_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Time_toString(lean_object* v_t_306_){
_start:
{
lean_object* v_hour_307_; lean_object* v_minute_308_; lean_object* v_second_309_; lean_object* v_fracExponent_310_; lean_object* v_fracMantissa_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v_s_320_; lean_object* v___x_321_; uint8_t v___x_322_; 
v_hour_307_ = lean_ctor_get(v_t_306_, 0);
v_minute_308_ = lean_ctor_get(v_t_306_, 1);
v_second_309_ = lean_ctor_get(v_t_306_, 2);
v_fracExponent_310_ = lean_ctor_get(v_t_306_, 3);
v_fracMantissa_311_ = lean_ctor_get(v_t_306_, 4);
v___x_312_ = lean_unsigned_to_nat(2u);
v___x_313_ = l_Lake_zpad(v_hour_307_, v___x_312_);
v___x_314_ = ((lean_object*)(l_Lake_Toml_Time_toString___closed__0));
v___x_315_ = lean_string_append(v___x_313_, v___x_314_);
v___x_316_ = l_Lake_zpad(v_minute_308_, v___x_312_);
v___x_317_ = lean_string_append(v___x_315_, v___x_316_);
lean_dec_ref(v___x_316_);
v___x_318_ = lean_string_append(v___x_317_, v___x_314_);
v___x_319_ = l_Lake_zpad(v_second_309_, v___x_312_);
v_s_320_ = lean_string_append(v___x_318_, v___x_319_);
lean_dec_ref(v___x_319_);
v___x_321_ = lean_unsigned_to_nat(0u);
v___x_322_ = lean_nat_dec_eq(v_fracMantissa_311_, v___x_321_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; uint32_t v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_323_ = ((lean_object*)(l_Lake_Toml_Time_toString___closed__1));
v___x_324_ = lean_string_append(v_s_320_, v___x_323_);
v___x_325_ = l_Lake_zpad(v_fracMantissa_311_, v_fracExponent_310_);
v___x_326_ = 48;
v___x_327_ = lean_unsigned_to_nat(3u);
v___x_328_ = l_Lake_rpadAscii(v___x_325_, v___x_326_, v___x_327_);
v___x_329_ = lean_string_append(v___x_324_, v___x_328_);
lean_dec_ref(v___x_328_);
return v___x_329_;
}
else
{
return v_s_320_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_Time_toString___boxed(lean_object* v_t_330_){
_start:
{
lean_object* v_res_331_; 
v_res_331_ = l_Lake_Toml_Time_toString(v_t_330_);
lean_dec_ref(v_t_330_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ctorIdx___impl(lean_object* v_x_334_){
_start:
{
lean_object* v___x_335_; 
v___x_335_ = lean_obj_tag_nat(v_x_334_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ctorIdx___impl___boxed(lean_object* v_x_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l_Lake_Toml_DateTime_ctorIdx___impl(v_x_336_);
lean_dec_ref(v_x_336_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ctorElim___redArg(lean_object* v_t_338_, lean_object* v_k_339_){
_start:
{
switch(lean_obj_tag(v_t_338_))
{
case 0:
{
lean_object* v_date_340_; lean_object* v_time_341_; lean_object* v_offset_x3f_342_; lean_object* v___x_343_; 
v_date_340_ = lean_ctor_get(v_t_338_, 0);
lean_inc_ref(v_date_340_);
v_time_341_ = lean_ctor_get(v_t_338_, 1);
lean_inc_ref(v_time_341_);
v_offset_x3f_342_ = lean_ctor_get(v_t_338_, 2);
lean_inc(v_offset_x3f_342_);
lean_dec_ref_known(v_t_338_, 3);
v___x_343_ = lean_apply_3(v_k_339_, v_date_340_, v_time_341_, v_offset_x3f_342_);
return v___x_343_;
}
case 1:
{
lean_object* v_date_344_; lean_object* v_time_345_; lean_object* v___x_346_; 
v_date_344_ = lean_ctor_get(v_t_338_, 0);
lean_inc_ref(v_date_344_);
v_time_345_ = lean_ctor_get(v_t_338_, 1);
lean_inc_ref(v_time_345_);
lean_dec_ref_known(v_t_338_, 2);
v___x_346_ = lean_apply_2(v_k_339_, v_date_344_, v_time_345_);
return v___x_346_;
}
default: 
{
lean_object* v_date_347_; lean_object* v___x_348_; 
v_date_347_ = lean_ctor_get(v_t_338_, 0);
lean_inc_ref(v_date_347_);
lean_dec_ref(v_t_338_);
v___x_348_ = lean_apply_1(v_k_339_, v_date_347_);
return v___x_348_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ctorElim(lean_object* v_motive_349_, lean_object* v_ctorIdx_350_, lean_object* v_t_351_, lean_object* v_h_352_, lean_object* v_k_353_){
_start:
{
lean_object* v___x_354_; 
v___x_354_ = l_Lake_Toml_DateTime_ctorElim___redArg(v_t_351_, v_k_353_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ctorElim___boxed(lean_object* v_motive_355_, lean_object* v_ctorIdx_356_, lean_object* v_t_357_, lean_object* v_h_358_, lean_object* v_k_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l_Lake_Toml_DateTime_ctorElim(v_motive_355_, v_ctorIdx_356_, v_t_357_, v_h_358_, v_k_359_);
lean_dec(v_ctorIdx_356_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_offsetDateTime_elim___redArg(lean_object* v_t_361_, lean_object* v_offsetDateTime_362_){
_start:
{
lean_object* v___x_363_; 
v___x_363_ = l_Lake_Toml_DateTime_ctorElim___redArg(v_t_361_, v_offsetDateTime_362_);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_offsetDateTime_elim(lean_object* v_motive_364_, lean_object* v_t_365_, lean_object* v_h_366_, lean_object* v_offsetDateTime_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = l_Lake_Toml_DateTime_ctorElim___redArg(v_t_365_, v_offsetDateTime_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localDateTime_elim___redArg(lean_object* v_t_369_, lean_object* v_localDateTime_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = l_Lake_Toml_DateTime_ctorElim___redArg(v_t_369_, v_localDateTime_370_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localDateTime_elim(lean_object* v_motive_372_, lean_object* v_t_373_, lean_object* v_h_374_, lean_object* v_localDateTime_375_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = l_Lake_Toml_DateTime_ctorElim___redArg(v_t_373_, v_localDateTime_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localDate_elim___redArg(lean_object* v_t_377_, lean_object* v_localDate_378_){
_start:
{
lean_object* v___x_379_; 
v___x_379_ = l_Lake_Toml_DateTime_ctorElim___redArg(v_t_377_, v_localDate_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localDate_elim(lean_object* v_motive_380_, lean_object* v_t_381_, lean_object* v_h_382_, lean_object* v_localDate_383_){
_start:
{
lean_object* v___x_384_; 
v___x_384_ = l_Lake_Toml_DateTime_ctorElim___redArg(v_t_381_, v_localDate_383_);
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localTime_elim___redArg(lean_object* v_t_385_, lean_object* v_localTime_386_){
_start:
{
lean_object* v___x_387_; 
v___x_387_ = l_Lake_Toml_DateTime_ctorElim___redArg(v_t_385_, v_localTime_386_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_localTime_elim(lean_object* v_motive_388_, lean_object* v_t_389_, lean_object* v_h_390_, lean_object* v_localTime_391_){
_start:
{
lean_object* v___x_392_; 
v___x_392_ = l_Lake_Toml_DateTime_ctorElim___redArg(v_t_389_, v_localTime_391_);
return v___x_392_;
}
}
static lean_object* _init_l_Lake_Toml_instInhabitedDateTime_default___closed__0(void){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_393_ = lean_box(0);
v___x_394_ = ((lean_object*)(l_Lake_Toml_instInhabitedTime_default));
v___x_395_ = l_Lake_instInhabitedDate_default;
v___x_396_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_396_, 0, v___x_395_);
lean_ctor_set(v___x_396_, 1, v___x_394_);
lean_ctor_set(v___x_396_, 2, v___x_393_);
return v___x_396_;
}
}
static lean_object* _init_l_Lake_Toml_instInhabitedDateTime_default(void){
_start:
{
lean_object* v___x_397_; 
v___x_397_ = lean_obj_once(&l_Lake_Toml_instInhabitedDateTime_default___closed__0, &l_Lake_Toml_instInhabitedDateTime_default___closed__0_once, _init_l_Lake_Toml_instInhabitedDateTime_default___closed__0);
return v___x_397_;
}
}
static lean_object* _init_l_Lake_Toml_instInhabitedDateTime(void){
_start:
{
lean_object* v___x_398_; 
v___x_398_ = l_Lake_Toml_instInhabitedDateTime_default;
return v___x_398_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqDateTime_decEq___lam__0(uint8_t v___x_399_, uint8_t v___y_400_, uint8_t v___y_401_){
_start:
{
if (v___y_401_ == 0)
{
if (v___y_400_ == 0)
{
return v___x_399_;
}
else
{
return v___y_401_;
}
}
else
{
return v___y_400_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqDateTime_decEq___lam__0___boxed(lean_object* v___x_402_, lean_object* v___y_403_, lean_object* v___y_404_){
_start:
{
uint8_t v___x_876__boxed_405_; uint8_t v___y_877__boxed_406_; uint8_t v___y_878__boxed_407_; uint8_t v_res_408_; lean_object* v_r_409_; 
v___x_876__boxed_405_ = lean_unbox(v___x_402_);
v___y_877__boxed_406_ = lean_unbox(v___y_403_);
v___y_878__boxed_407_ = lean_unbox(v___y_404_);
v_res_408_ = l_Lake_Toml_instDecidableEqDateTime_decEq___lam__0(v___x_876__boxed_405_, v___y_877__boxed_406_, v___y_878__boxed_407_);
v_r_409_ = lean_box(v_res_408_);
return v_r_409_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqDateTime_decEq___lam__1(lean_object* v___f_410_, lean_object* v_a_411_, lean_object* v_b_412_){
_start:
{
lean_object* v___x_413_; uint8_t v___x_414_; 
v___x_413_ = lean_alloc_closure((void*)(l_Lake_Toml_instDecidableEqTime___boxed), 2, 0);
v___x_414_ = l_instDecidableEqProd___redArg(v___f_410_, v___x_413_, v_a_411_, v_b_412_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqDateTime_decEq___lam__1___boxed(lean_object* v___f_415_, lean_object* v_a_416_, lean_object* v_b_417_){
_start:
{
uint8_t v_res_418_; lean_object* v_r_419_; 
v_res_418_ = l_Lake_Toml_instDecidableEqDateTime_decEq___lam__1(v___f_415_, v_a_416_, v_b_417_);
v_r_419_ = lean_box(v_res_418_);
return v_r_419_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqDateTime_decEq(lean_object* v_x_420_, lean_object* v_x_421_){
_start:
{
switch(lean_obj_tag(v_x_420_))
{
case 0:
{
if (lean_obj_tag(v_x_421_) == 0)
{
lean_object* v_date_422_; lean_object* v_time_423_; lean_object* v_offset_x3f_424_; lean_object* v_date_425_; lean_object* v_time_426_; lean_object* v_offset_x3f_427_; uint8_t v___x_428_; 
v_date_422_ = lean_ctor_get(v_x_420_, 0);
lean_inc_ref(v_date_422_);
v_time_423_ = lean_ctor_get(v_x_420_, 1);
lean_inc_ref(v_time_423_);
v_offset_x3f_424_ = lean_ctor_get(v_x_420_, 2);
lean_inc(v_offset_x3f_424_);
lean_dec_ref_known(v_x_420_, 3);
v_date_425_ = lean_ctor_get(v_x_421_, 0);
lean_inc_ref(v_date_425_);
v_time_426_ = lean_ctor_get(v_x_421_, 1);
lean_inc_ref(v_time_426_);
v_offset_x3f_427_ = lean_ctor_get(v_x_421_, 2);
lean_inc(v_offset_x3f_427_);
lean_dec_ref_known(v_x_421_, 3);
v___x_428_ = l_Lake_instDecidableEqDate_decEq(v_date_422_, v_date_425_);
lean_dec_ref(v_date_425_);
lean_dec_ref(v_date_422_);
if (v___x_428_ == 0)
{
lean_dec(v_offset_x3f_427_);
lean_dec_ref(v_time_426_);
lean_dec(v_offset_x3f_424_);
lean_dec_ref(v_time_423_);
return v___x_428_;
}
else
{
uint8_t v___x_429_; 
v___x_429_ = l_Lake_Toml_instDecidableEqTime_decEq(v_time_423_, v_time_426_);
lean_dec_ref(v_time_426_);
lean_dec_ref(v_time_423_);
if (v___x_429_ == 0)
{
lean_dec(v_offset_x3f_427_);
lean_dec(v_offset_x3f_424_);
return v___x_429_;
}
else
{
lean_object* v___x_430_; lean_object* v___f_431_; lean_object* v___f_432_; uint8_t v___x_433_; 
v___x_430_ = lean_box(v___x_429_);
v___f_431_ = lean_alloc_closure((void*)(l_Lake_Toml_instDecidableEqDateTime_decEq___lam__0___boxed), 3, 1);
lean_closure_set(v___f_431_, 0, v___x_430_);
v___f_432_ = lean_alloc_closure((void*)(l_Lake_Toml_instDecidableEqDateTime_decEq___lam__1___boxed), 3, 1);
lean_closure_set(v___f_432_, 0, v___f_431_);
v___x_433_ = l_Option_instDecidableEq___redArg(v___f_432_, v_offset_x3f_424_, v_offset_x3f_427_);
return v___x_433_;
}
}
}
else
{
uint8_t v___x_434_; 
lean_dec_ref_known(v_x_420_, 3);
lean_dec_ref(v_x_421_);
v___x_434_ = 0;
return v___x_434_;
}
}
case 1:
{
if (lean_obj_tag(v_x_421_) == 1)
{
lean_object* v_date_435_; lean_object* v_time_436_; lean_object* v_date_437_; lean_object* v_time_438_; uint8_t v___x_439_; 
v_date_435_ = lean_ctor_get(v_x_420_, 0);
lean_inc_ref(v_date_435_);
v_time_436_ = lean_ctor_get(v_x_420_, 1);
lean_inc_ref(v_time_436_);
lean_dec_ref_known(v_x_420_, 2);
v_date_437_ = lean_ctor_get(v_x_421_, 0);
lean_inc_ref(v_date_437_);
v_time_438_ = lean_ctor_get(v_x_421_, 1);
lean_inc_ref(v_time_438_);
lean_dec_ref_known(v_x_421_, 2);
v___x_439_ = l_Lake_instDecidableEqDate_decEq(v_date_435_, v_date_437_);
lean_dec_ref(v_date_437_);
lean_dec_ref(v_date_435_);
if (v___x_439_ == 0)
{
lean_dec_ref(v_time_438_);
lean_dec_ref(v_time_436_);
return v___x_439_;
}
else
{
uint8_t v___x_440_; 
v___x_440_ = l_Lake_Toml_instDecidableEqTime_decEq(v_time_436_, v_time_438_);
lean_dec_ref(v_time_438_);
lean_dec_ref(v_time_436_);
return v___x_440_;
}
}
else
{
uint8_t v___x_441_; 
lean_dec_ref_known(v_x_420_, 2);
lean_dec_ref(v_x_421_);
v___x_441_ = 0;
return v___x_441_;
}
}
case 2:
{
if (lean_obj_tag(v_x_421_) == 2)
{
lean_object* v_date_442_; lean_object* v_date_443_; uint8_t v___x_444_; 
v_date_442_ = lean_ctor_get(v_x_420_, 0);
lean_inc_ref(v_date_442_);
lean_dec_ref_known(v_x_420_, 1);
v_date_443_ = lean_ctor_get(v_x_421_, 0);
lean_inc_ref(v_date_443_);
lean_dec_ref_known(v_x_421_, 1);
v___x_444_ = l_Lake_instDecidableEqDate_decEq(v_date_442_, v_date_443_);
lean_dec_ref(v_date_443_);
lean_dec_ref(v_date_442_);
return v___x_444_;
}
else
{
uint8_t v___x_445_; 
lean_dec_ref_known(v_x_420_, 1);
lean_dec_ref(v_x_421_);
v___x_445_ = 0;
return v___x_445_;
}
}
default: 
{
if (lean_obj_tag(v_x_421_) == 3)
{
lean_object* v_time_446_; lean_object* v_time_447_; uint8_t v___x_448_; 
v_time_446_ = lean_ctor_get(v_x_420_, 0);
lean_inc_ref(v_time_446_);
lean_dec_ref_known(v_x_420_, 1);
v_time_447_ = lean_ctor_get(v_x_421_, 0);
lean_inc_ref(v_time_447_);
lean_dec_ref_known(v_x_421_, 1);
v___x_448_ = l_Lake_Toml_instDecidableEqTime_decEq(v_time_446_, v_time_447_);
lean_dec_ref(v_time_447_);
lean_dec_ref(v_time_446_);
return v___x_448_;
}
else
{
uint8_t v___x_449_; 
lean_dec_ref_known(v_x_420_, 1);
lean_dec_ref(v_x_421_);
v___x_449_ = 0;
return v___x_449_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqDateTime_decEq___boxed(lean_object* v_x_450_, lean_object* v_x_451_){
_start:
{
uint8_t v_res_452_; lean_object* v_r_453_; 
v_res_452_ = l_Lake_Toml_instDecidableEqDateTime_decEq(v_x_450_, v_x_451_);
v_r_453_ = lean_box(v_res_452_);
return v_r_453_;
}
}
LEAN_EXPORT uint8_t l_Lake_Toml_instDecidableEqDateTime(lean_object* v_x_454_, lean_object* v_x_455_){
_start:
{
uint8_t v___x_456_; 
v___x_456_ = l_Lake_Toml_instDecidableEqDateTime_decEq(v_x_454_, v_x_455_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instDecidableEqDateTime___boxed(lean_object* v_x_457_, lean_object* v_x_458_){
_start:
{
uint8_t v_res_459_; lean_object* v_r_460_; 
v_res_459_ = l_Lake_Toml_instDecidableEqDateTime(v_x_457_, v_x_458_);
v_r_460_ = lean_box(v_res_459_);
return v_r_460_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instCoeDateDateTime___lam__0(lean_object* v_date_461_){
_start:
{
lean_object* v___x_462_; 
v___x_462_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_462_, 0, v_date_461_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_instCoeTimeDateTime___lam__0(lean_object* v_time_465_){
_start:
{
lean_object* v___x_466_; 
v___x_466_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_466_, 0, v_time_465_);
return v___x_466_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___redArg(){
_start:
{
lean_object* v___x_472_; 
v___x_472_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___redArg___closed__0));
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___redArg___boxed(lean_object* v___dummy_473_){
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___redArg();
return v_res_474_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___closed__0(void){
_start:
{
lean_object* v___x_475_; 
v___x_475_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___redArg();
return v___x_475_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0(lean_object* v_s_476_){
_start:
{
lean_object* v___x_477_; 
v___x_477_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___closed__0);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___boxed(lean_object* v_s_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0(v_s_478_);
lean_dec_ref(v_s_478_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___redArg(){
_start:
{
lean_object* v___x_481_; 
v___x_481_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg___closed__0));
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___redArg___boxed(lean_object* v___dummy_482_){
_start:
{
lean_object* v_res_483_; 
v_res_483_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___redArg();
return v_res_483_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___closed__0(void){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___redArg();
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3(lean_object* v_s_485_){
_start:
{
lean_object* v___x_486_; 
v___x_486_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___closed__0);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___boxed(lean_object* v_s_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3(v_s_487_);
lean_dec_ref(v_s_487_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___redArg(){
_start:
{
lean_object* v___x_490_; 
v___x_490_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lake_Toml_Time_ofString_x3f_spec__0___redArg___closed__0));
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___redArg___boxed(lean_object* v___dummy_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___redArg();
return v_res_492_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___closed__0(void){
_start:
{
lean_object* v___x_493_; 
v___x_493_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___redArg();
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5(lean_object* v_s_494_){
_start:
{
lean_object* v___x_495_; 
v___x_495_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___closed__0);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___boxed(lean_object* v_s_496_){
_start:
{
lean_object* v_res_497_; 
v_res_497_ = l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5(v_s_496_);
lean_dec_ref(v_s_496_);
return v_res_497_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6___redArg(lean_object* v_head_498_, lean_object* v_a_499_, lean_object* v_b_500_){
_start:
{
if (lean_obj_tag(v_a_499_) == 0)
{
lean_object* v_currPos_501_; lean_object* v_searcher_502_; lean_object* v___x_504_; uint8_t v_isShared_505_; uint8_t v_isSharedCheck_541_; 
v_currPos_501_ = lean_ctor_get(v_a_499_, 0);
v_searcher_502_ = lean_ctor_get(v_a_499_, 1);
v_isSharedCheck_541_ = !lean_is_exclusive(v_a_499_);
if (v_isSharedCheck_541_ == 0)
{
v___x_504_ = v_a_499_;
v_isShared_505_ = v_isSharedCheck_541_;
goto v_resetjp_503_;
}
else
{
lean_inc(v_searcher_502_);
lean_inc(v_currPos_501_);
lean_dec(v_a_499_);
v___x_504_ = lean_box(0);
v_isShared_505_ = v_isSharedCheck_541_;
goto v_resetjp_503_;
}
v_resetjp_503_:
{
lean_object* v_str_506_; lean_object* v_startInclusive_507_; lean_object* v_endExclusive_508_; lean_object* v_it_510_; lean_object* v_startInclusive_511_; lean_object* v_endExclusive_512_; lean_object* v___x_519_; uint8_t v_decide_520_; 
v_str_506_ = lean_ctor_get(v_head_498_, 0);
v_startInclusive_507_ = lean_ctor_get(v_head_498_, 1);
v_endExclusive_508_ = lean_ctor_get(v_head_498_, 2);
v___x_519_ = lean_nat_sub(v_endExclusive_508_, v_startInclusive_507_);
v_decide_520_ = lean_nat_dec_eq(v_searcher_502_, v___x_519_);
if (v_decide_520_ == 0)
{
uint32_t v___x_521_; lean_object* v___x_522_; uint32_t v___x_523_; uint8_t v___x_524_; 
lean_dec(v___x_519_);
v___x_521_ = 43;
v___x_522_ = lean_nat_add(v_startInclusive_507_, v_searcher_502_);
v___x_523_ = lean_string_utf8_get_fast(v_str_506_, v___x_522_);
v___x_524_ = lean_uint32_dec_eq(v___x_523_, v___x_521_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_528_; 
lean_dec(v_searcher_502_);
v___x_525_ = lean_string_utf8_next_fast(v_str_506_, v___x_522_);
lean_dec(v___x_522_);
v___x_526_ = lean_nat_sub(v___x_525_, v_startInclusive_507_);
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 1, v___x_526_);
v___x_528_ = v___x_504_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_currPos_501_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v___x_526_);
v___x_528_ = v_reuseFailAlloc_530_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
v_a_499_ = v___x_528_;
goto _start;
}
}
else
{
lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v_slice_534_; lean_object* v_nextIt_536_; 
v___x_531_ = lean_string_utf8_next_fast(v_str_506_, v___x_522_);
v___x_532_ = lean_nat_sub(v___x_531_, v___x_522_);
lean_dec(v___x_522_);
v___x_533_ = lean_nat_add(v_searcher_502_, v___x_532_);
lean_dec(v___x_532_);
v_slice_534_ = l_String_Slice_subslice_x21(v_head_498_, v_currPos_501_, v_searcher_502_);
lean_inc(v___x_533_);
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 1, v___x_533_);
lean_ctor_set(v___x_504_, 0, v___x_533_);
v_nextIt_536_ = v___x_504_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v___x_533_);
lean_ctor_set(v_reuseFailAlloc_539_, 1, v___x_533_);
v_nextIt_536_ = v_reuseFailAlloc_539_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
lean_object* v_startInclusive_537_; lean_object* v_endExclusive_538_; 
v_startInclusive_537_ = lean_ctor_get(v_slice_534_, 0);
lean_inc(v_startInclusive_537_);
v_endExclusive_538_ = lean_ctor_get(v_slice_534_, 1);
lean_inc(v_endExclusive_538_);
lean_dec_ref(v_slice_534_);
v_it_510_ = v_nextIt_536_;
v_startInclusive_511_ = v_startInclusive_537_;
v_endExclusive_512_ = v_endExclusive_538_;
goto v___jp_509_;
}
}
}
else
{
lean_object* v___x_540_; 
lean_del_object(v___x_504_);
lean_dec(v_searcher_502_);
v___x_540_ = lean_box(1);
v_it_510_ = v___x_540_;
v_startInclusive_511_ = v_currPos_501_;
v_endExclusive_512_ = v___x_519_;
goto v___jp_509_;
}
v___jp_509_:
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_513_ = lean_nat_add(v_startInclusive_507_, v_startInclusive_511_);
lean_dec(v_startInclusive_511_);
v___x_514_ = lean_nat_add(v_startInclusive_507_, v_endExclusive_512_);
lean_dec(v_endExclusive_512_);
lean_inc_ref(v_str_506_);
v___x_515_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_515_, 0, v_str_506_);
lean_ctor_set(v___x_515_, 1, v___x_513_);
lean_ctor_set(v___x_515_, 2, v___x_514_);
v___x_516_ = l_String_Slice_toString(v___x_515_);
lean_dec_ref_known(v___x_515_, 3);
v___x_517_ = lean_array_push(v_b_500_, v___x_516_);
v_a_499_ = v_it_510_;
v_b_500_ = v___x_517_;
goto _start;
}
}
}
else
{
return v_b_500_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6___redArg___boxed(lean_object* v_head_542_, lean_object* v_a_543_, lean_object* v_b_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6___redArg(v_head_542_, v_a_543_, v_b_544_);
lean_dec_ref(v_head_542_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1___redArg(lean_object* v_dt_546_, lean_object* v___x_547_, lean_object* v___x_548_, lean_object* v_a_549_, lean_object* v_b_550_){
_start:
{
lean_object* v_it_552_; lean_object* v_startInclusive_553_; lean_object* v_endExclusive_554_; 
if (lean_obj_tag(v_a_549_) == 0)
{
lean_object* v_currPos_558_; lean_object* v_searcher_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_585_; 
v_currPos_558_ = lean_ctor_get(v_a_549_, 0);
v_searcher_559_ = lean_ctor_get(v_a_549_, 1);
v_isSharedCheck_585_ = !lean_is_exclusive(v_a_549_);
if (v_isSharedCheck_585_ == 0)
{
v___x_561_ = v_a_549_;
v_isShared_562_ = v_isSharedCheck_585_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_searcher_559_);
lean_inc(v_currPos_558_);
lean_dec(v_a_549_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_585_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
uint8_t v_decide_573_; 
v_decide_573_ = lean_nat_dec_eq(v_searcher_559_, v___x_548_);
if (v_decide_573_ == 0)
{
uint32_t v___x_574_; uint32_t v___x_575_; uint8_t v___x_576_; 
v___x_574_ = lean_string_utf8_get_fast(v_dt_546_, v_searcher_559_);
v___x_575_ = 84;
v___x_576_ = lean_uint32_dec_eq(v___x_574_, v___x_575_);
if (v___x_576_ == 0)
{
uint32_t v___x_577_; uint8_t v___x_578_; 
v___x_577_ = 116;
v___x_578_ = lean_uint32_dec_eq(v___x_574_, v___x_577_);
if (v___x_578_ == 0)
{
uint32_t v___x_579_; uint8_t v___x_580_; 
v___x_579_ = 32;
v___x_580_ = lean_uint32_dec_eq(v___x_574_, v___x_579_);
if (v___x_580_ == 0)
{
lean_object* v___x_581_; lean_object* v___x_582_; 
lean_del_object(v___x_561_);
v___x_581_ = lean_string_utf8_next_fast(v_dt_546_, v_searcher_559_);
lean_dec(v_searcher_559_);
v___x_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_582_, 0, v_currPos_558_);
lean_ctor_set(v___x_582_, 1, v___x_581_);
v_a_549_ = v___x_582_;
goto _start;
}
else
{
goto v___jp_563_;
}
}
else
{
goto v___jp_563_;
}
}
else
{
goto v___jp_563_;
}
}
else
{
lean_object* v___x_584_; 
lean_del_object(v___x_561_);
lean_dec(v_searcher_559_);
v___x_584_ = lean_box(1);
lean_inc(v___x_548_);
v_it_552_ = v___x_584_;
v_startInclusive_553_ = v_currPos_558_;
v_endExclusive_554_ = v___x_548_;
goto v___jp_551_;
}
v___jp_563_:
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v_slice_567_; lean_object* v_nextIt_569_; 
v___x_564_ = lean_string_utf8_next_fast(v_dt_546_, v_searcher_559_);
v___x_565_ = lean_nat_sub(v___x_564_, v_searcher_559_);
v___x_566_ = lean_nat_add(v_searcher_559_, v___x_565_);
lean_dec(v___x_565_);
v_slice_567_ = l_String_Slice_subslice_x21(v___x_547_, v_currPos_558_, v_searcher_559_);
lean_inc(v___x_566_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 1, v___x_566_);
lean_ctor_set(v___x_561_, 0, v___x_566_);
v_nextIt_569_ = v___x_561_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v___x_566_);
lean_ctor_set(v_reuseFailAlloc_572_, 1, v___x_566_);
v_nextIt_569_ = v_reuseFailAlloc_572_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
lean_object* v_startInclusive_570_; lean_object* v_endExclusive_571_; 
v_startInclusive_570_ = lean_ctor_get(v_slice_567_, 0);
lean_inc(v_startInclusive_570_);
v_endExclusive_571_ = lean_ctor_get(v_slice_567_, 1);
lean_inc(v_endExclusive_571_);
lean_dec_ref(v_slice_567_);
v_it_552_ = v_nextIt_569_;
v_startInclusive_553_ = v_startInclusive_570_;
v_endExclusive_554_ = v_endExclusive_571_;
goto v___jp_551_;
}
}
}
}
else
{
lean_dec(v___x_548_);
lean_dec_ref(v_dt_546_);
return v_b_550_;
}
v___jp_551_:
{
lean_object* v___x_555_; lean_object* v___x_556_; 
lean_inc_ref(v_dt_546_);
v___x_555_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_555_, 0, v_dt_546_);
lean_ctor_set(v___x_555_, 1, v_startInclusive_553_);
lean_ctor_set(v___x_555_, 2, v_endExclusive_554_);
v___x_556_ = lean_array_push(v_b_550_, v___x_555_);
v_a_549_ = v_it_552_;
v_b_550_ = v___x_556_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1___redArg___boxed(lean_object* v_dt_586_, lean_object* v___x_587_, lean_object* v___x_588_, lean_object* v_a_589_, lean_object* v_b_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1___redArg(v_dt_586_, v___x_587_, v___x_588_, v_a_589_, v_b_590_);
lean_dec_ref(v___x_587_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4___redArg(lean_object* v_head_592_, lean_object* v_a_593_, lean_object* v_b_594_){
_start:
{
if (lean_obj_tag(v_a_593_) == 0)
{
lean_object* v_currPos_595_; lean_object* v_searcher_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_635_; 
v_currPos_595_ = lean_ctor_get(v_a_593_, 0);
v_searcher_596_ = lean_ctor_get(v_a_593_, 1);
v_isSharedCheck_635_ = !lean_is_exclusive(v_a_593_);
if (v_isSharedCheck_635_ == 0)
{
v___x_598_ = v_a_593_;
v_isShared_599_ = v_isSharedCheck_635_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_searcher_596_);
lean_inc(v_currPos_595_);
lean_dec(v_a_593_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_635_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v_str_600_; lean_object* v_startInclusive_601_; lean_object* v_endExclusive_602_; lean_object* v_it_604_; lean_object* v_startInclusive_605_; lean_object* v_endExclusive_606_; lean_object* v___x_613_; uint8_t v_decide_614_; 
v_str_600_ = lean_ctor_get(v_head_592_, 0);
v_startInclusive_601_ = lean_ctor_get(v_head_592_, 1);
v_endExclusive_602_ = lean_ctor_get(v_head_592_, 2);
v___x_613_ = lean_nat_sub(v_endExclusive_602_, v_startInclusive_601_);
v_decide_614_ = lean_nat_dec_eq(v_searcher_596_, v___x_613_);
if (v_decide_614_ == 0)
{
uint32_t v___x_615_; lean_object* v___x_616_; uint32_t v___x_617_; uint8_t v___x_618_; 
lean_dec(v___x_613_);
v___x_615_ = 45;
v___x_616_ = lean_nat_add(v_startInclusive_601_, v_searcher_596_);
v___x_617_ = lean_string_utf8_get_fast(v_str_600_, v___x_616_);
v___x_618_ = lean_uint32_dec_eq(v___x_617_, v___x_615_);
if (v___x_618_ == 0)
{
lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_622_; 
lean_dec(v_searcher_596_);
v___x_619_ = lean_string_utf8_next_fast(v_str_600_, v___x_616_);
lean_dec(v___x_616_);
v___x_620_ = lean_nat_sub(v___x_619_, v_startInclusive_601_);
if (v_isShared_599_ == 0)
{
lean_ctor_set(v___x_598_, 1, v___x_620_);
v___x_622_ = v___x_598_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v_currPos_595_);
lean_ctor_set(v_reuseFailAlloc_624_, 1, v___x_620_);
v___x_622_ = v_reuseFailAlloc_624_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
v_a_593_ = v___x_622_;
goto _start;
}
}
else
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v_slice_628_; lean_object* v_nextIt_630_; 
v___x_625_ = lean_string_utf8_next_fast(v_str_600_, v___x_616_);
v___x_626_ = lean_nat_sub(v___x_625_, v___x_616_);
lean_dec(v___x_616_);
v___x_627_ = lean_nat_add(v_searcher_596_, v___x_626_);
lean_dec(v___x_626_);
v_slice_628_ = l_String_Slice_subslice_x21(v_head_592_, v_currPos_595_, v_searcher_596_);
lean_inc(v___x_627_);
if (v_isShared_599_ == 0)
{
lean_ctor_set(v___x_598_, 1, v___x_627_);
lean_ctor_set(v___x_598_, 0, v___x_627_);
v_nextIt_630_ = v___x_598_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v___x_627_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v___x_627_);
v_nextIt_630_ = v_reuseFailAlloc_633_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
lean_object* v_startInclusive_631_; lean_object* v_endExclusive_632_; 
v_startInclusive_631_ = lean_ctor_get(v_slice_628_, 0);
lean_inc(v_startInclusive_631_);
v_endExclusive_632_ = lean_ctor_get(v_slice_628_, 1);
lean_inc(v_endExclusive_632_);
lean_dec_ref(v_slice_628_);
v_it_604_ = v_nextIt_630_;
v_startInclusive_605_ = v_startInclusive_631_;
v_endExclusive_606_ = v_endExclusive_632_;
goto v___jp_603_;
}
}
}
else
{
lean_object* v___x_634_; 
lean_del_object(v___x_598_);
lean_dec(v_searcher_596_);
v___x_634_ = lean_box(1);
v_it_604_ = v___x_634_;
v_startInclusive_605_ = v_currPos_595_;
v_endExclusive_606_ = v___x_613_;
goto v___jp_603_;
}
v___jp_603_:
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_607_ = lean_nat_add(v_startInclusive_601_, v_startInclusive_605_);
lean_dec(v_startInclusive_605_);
v___x_608_ = lean_nat_add(v_startInclusive_601_, v_endExclusive_606_);
lean_dec(v_endExclusive_606_);
lean_inc_ref(v_str_600_);
v___x_609_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_609_, 0, v_str_600_);
lean_ctor_set(v___x_609_, 1, v___x_607_);
lean_ctor_set(v___x_609_, 2, v___x_608_);
v___x_610_ = l_String_Slice_toString(v___x_609_);
lean_dec_ref_known(v___x_609_, 3);
v___x_611_ = lean_array_push(v_b_594_, v___x_610_);
v_a_593_ = v_it_604_;
v_b_594_ = v___x_611_;
goto _start;
}
}
}
else
{
return v_b_594_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4___redArg___boxed(lean_object* v_head_636_, lean_object* v_a_637_, lean_object* v_b_638_){
_start:
{
lean_object* v_res_639_; 
v_res_639_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4___redArg(v_head_636_, v_a_637_, v_b_638_);
lean_dec_ref(v_head_636_);
return v_res_639_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2___redArg(lean_object* v_s_640_, lean_object* v_a_641_, uint8_t v_b_642_){
_start:
{
lean_object* v_str_643_; lean_object* v_startInclusive_644_; lean_object* v_endExclusive_645_; lean_object* v___x_646_; uint8_t v_decide_647_; 
v_str_643_ = lean_ctor_get(v_s_640_, 0);
v_startInclusive_644_ = lean_ctor_get(v_s_640_, 1);
v_endExclusive_645_ = lean_ctor_get(v_s_640_, 2);
v___x_646_ = lean_nat_sub(v_endExclusive_645_, v_startInclusive_644_);
v_decide_647_ = lean_nat_dec_eq(v_a_641_, v___x_646_);
lean_dec(v___x_646_);
if (v_decide_647_ == 0)
{
lean_object* v___x_648_; uint32_t v___x_649_; uint32_t v___x_650_; uint8_t v___x_651_; 
v___x_648_ = lean_nat_add(v_startInclusive_644_, v_a_641_);
lean_dec(v_a_641_);
v___x_649_ = lean_string_utf8_get_fast(v_str_643_, v___x_648_);
v___x_650_ = 58;
v___x_651_ = lean_uint32_dec_eq(v___x_649_, v___x_650_);
if (v___x_651_ == 0)
{
lean_object* v___x_652_; lean_object* v___x_653_; 
v___x_652_ = lean_string_utf8_next_fast(v_str_643_, v___x_648_);
lean_dec(v___x_648_);
v___x_653_ = lean_nat_sub(v___x_652_, v_startInclusive_644_);
v_a_641_ = v___x_653_;
v_b_642_ = v___x_651_;
goto _start;
}
else
{
lean_dec(v___x_648_);
return v___x_651_;
}
}
else
{
lean_dec(v_a_641_);
return v_b_642_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2___redArg___boxed(lean_object* v_s_655_, lean_object* v_a_656_, lean_object* v_b_657_){
_start:
{
uint8_t v_b_boxed_658_; uint8_t v_res_659_; lean_object* v_r_660_; 
v_b_boxed_658_ = lean_unbox(v_b_657_);
v_res_659_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2___redArg(v_s_655_, v_a_656_, v_b_boxed_658_);
lean_dec_ref(v_s_655_);
v_r_660_ = lean_box(v_res_659_);
return v_r_660_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2(lean_object* v_s_661_){
_start:
{
lean_object* v_searcher_662_; uint8_t v___x_663_; uint8_t v___x_664_; 
v_searcher_662_ = lean_unsigned_to_nat(0u);
v___x_663_ = 0;
v___x_664_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2___redArg(v_s_661_, v_searcher_662_, v___x_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2___boxed(lean_object* v_s_665_){
_start:
{
uint8_t v_res_666_; lean_object* v_r_667_; 
v_res_666_ = l_String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2(v_s_665_);
lean_dec_ref(v_s_665_);
v_r_667_ = lean_box(v_res_666_);
return v_r_667_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_ofString_x3f(lean_object* v_dt_668_){
_start:
{
lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_669_ = lean_unsigned_to_nat(0u);
v___x_670_ = lean_string_utf8_byte_size(v_dt_668_);
lean_inc_ref(v_dt_668_);
v___x_671_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_671_, 0, v_dt_668_);
lean_ctor_set(v___x_671_, 1, v___x_669_);
lean_ctor_set(v___x_671_, 2, v___x_670_);
v___x_672_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__0___closed__0);
v___x_673_ = ((lean_object*)(l_Lake_Toml_Time_ofString_x3f___closed__0));
v___x_674_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1___redArg(v_dt_668_, v___x_671_, v___x_670_, v___x_672_, v___x_673_);
lean_dec_ref_known(v___x_671_, 3);
v___x_675_ = lean_array_to_list(v___x_674_);
if (lean_obj_tag(v___x_675_) == 1)
{
lean_object* v_tail_676_; 
v_tail_676_ = lean_ctor_get(v___x_675_, 1);
lean_inc(v_tail_676_);
if (lean_obj_tag(v_tail_676_) == 0)
{
lean_object* v_head_677_; uint8_t v___x_678_; 
v_head_677_ = lean_ctor_get(v___x_675_, 0);
lean_inc(v_head_677_);
lean_dec_ref_known(v___x_675_, 2);
v___x_678_ = l_String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2(v_head_677_);
if (v___x_678_ == 0)
{
lean_object* v_str_679_; lean_object* v_startInclusive_680_; lean_object* v_endExclusive_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v_str_679_ = lean_ctor_get(v_head_677_, 0);
lean_inc_ref(v_str_679_);
v_startInclusive_680_ = lean_ctor_get(v_head_677_, 1);
lean_inc(v_startInclusive_680_);
v_endExclusive_681_ = lean_ctor_get(v_head_677_, 2);
lean_inc(v_endExclusive_681_);
lean_dec(v_head_677_);
v___x_682_ = lean_string_utf8_extract_fast(v_str_679_, v_startInclusive_680_, v_endExclusive_681_);
lean_dec(v_endExclusive_681_);
lean_dec(v_startInclusive_680_);
lean_dec_ref(v_str_679_);
v___x_683_ = l_Lake_Date_ofString_x3f(v___x_682_);
if (lean_obj_tag(v___x_683_) == 0)
{
lean_object* v___x_684_; 
v___x_684_ = lean_box(0);
return v___x_684_;
}
else
{
lean_object* v_val_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_693_; 
v_val_685_ = lean_ctor_get(v___x_683_, 0);
v_isSharedCheck_693_ = !lean_is_exclusive(v___x_683_);
if (v_isSharedCheck_693_ == 0)
{
v___x_687_ = v___x_683_;
v_isShared_688_ = v_isSharedCheck_693_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_val_685_);
lean_dec(v___x_683_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_693_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_689_; lean_object* v___x_691_; 
v___x_689_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_689_, 0, v_val_685_);
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 0, v___x_689_);
v___x_691_ = v___x_687_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_689_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
}
}
else
{
lean_object* v_str_694_; lean_object* v_startInclusive_695_; lean_object* v_endExclusive_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v_str_694_ = lean_ctor_get(v_head_677_, 0);
lean_inc_ref(v_str_694_);
v_startInclusive_695_ = lean_ctor_get(v_head_677_, 1);
lean_inc(v_startInclusive_695_);
v_endExclusive_696_ = lean_ctor_get(v_head_677_, 2);
lean_inc(v_endExclusive_696_);
lean_dec(v_head_677_);
v___x_697_ = lean_string_utf8_extract_fast(v_str_694_, v_startInclusive_695_, v_endExclusive_696_);
lean_dec(v_endExclusive_696_);
lean_dec(v_startInclusive_695_);
lean_dec_ref(v_str_694_);
v___x_698_ = l_Lake_Toml_Time_ofString_x3f(v___x_697_);
if (lean_obj_tag(v___x_698_) == 0)
{
lean_object* v___x_699_; 
v___x_699_ = lean_box(0);
return v___x_699_;
}
else
{
lean_object* v_val_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_708_; 
v_val_700_ = lean_ctor_get(v___x_698_, 0);
v_isSharedCheck_708_ = !lean_is_exclusive(v___x_698_);
if (v_isSharedCheck_708_ == 0)
{
v___x_702_ = v___x_698_;
v_isShared_703_ = v_isSharedCheck_708_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_val_700_);
lean_dec(v___x_698_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_708_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___x_704_; lean_object* v___x_706_; 
v___x_704_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_704_, 0, v_val_700_);
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 0, v___x_704_);
v___x_706_ = v___x_702_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v___x_704_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
return v___x_706_;
}
}
}
}
}
else
{
lean_object* v_tail_709_; 
v_tail_709_ = lean_ctor_get(v_tail_676_, 1);
if (lean_obj_tag(v_tail_709_) == 0)
{
lean_object* v_head_710_; lean_object* v_head_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_886_; 
v_head_710_ = lean_ctor_get(v___x_675_, 0);
lean_inc(v_head_710_);
lean_dec_ref_known(v___x_675_, 2);
v_head_711_ = lean_ctor_get(v_tail_676_, 0);
v_isSharedCheck_886_ = !lean_is_exclusive(v_tail_676_);
if (v_isSharedCheck_886_ == 0)
{
lean_object* v_unused_887_; 
v_unused_887_ = lean_ctor_get(v_tail_676_, 1);
lean_dec(v_unused_887_);
v___x_713_ = v_tail_676_;
v_isShared_714_ = v_isSharedCheck_886_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_head_711_);
lean_dec(v_tail_676_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_886_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v_str_715_; lean_object* v_startInclusive_716_; lean_object* v_endExclusive_717_; lean_object* v___x_718_; lean_object* v___x_719_; 
v_str_715_ = lean_ctor_get(v_head_710_, 0);
lean_inc_ref(v_str_715_);
v_startInclusive_716_ = lean_ctor_get(v_head_710_, 1);
lean_inc(v_startInclusive_716_);
v_endExclusive_717_ = lean_ctor_get(v_head_710_, 2);
lean_inc(v_endExclusive_717_);
lean_dec(v_head_710_);
v___x_718_ = lean_string_utf8_extract_fast(v_str_715_, v_startInclusive_716_, v_endExclusive_717_);
lean_dec(v_endExclusive_717_);
lean_dec(v_startInclusive_716_);
lean_dec_ref(v_str_715_);
v___x_719_ = l_Lake_Date_ofString_x3f(v___x_718_);
if (lean_obj_tag(v___x_719_) == 0)
{
lean_object* v___x_720_; 
lean_del_object(v___x_713_);
lean_dec(v_head_711_);
v___x_720_ = lean_box(0);
return v___x_720_;
}
else
{
lean_object* v_val_721_; lean_object* v_str_722_; lean_object* v_startInclusive_723_; lean_object* v_endExclusive_724_; uint8_t v___y_741_; uint32_t v___y_816_; uint32_t v___y_869_; lean_object* v___x_880_; lean_object* v___x_881_; 
v_val_721_ = lean_ctor_get(v___x_719_, 0);
lean_inc(v_val_721_);
lean_dec_ref_known(v___x_719_, 1);
v_str_722_ = lean_ctor_get(v_head_711_, 0);
v_startInclusive_723_ = lean_ctor_get(v_head_711_, 1);
v_endExclusive_724_ = lean_ctor_get(v_head_711_, 2);
v___x_880_ = lean_nat_sub(v_endExclusive_724_, v_startInclusive_723_);
v___x_881_ = l_String_Slice_Pos_prev_x3f(v_head_711_, v___x_880_);
lean_dec(v___x_880_);
if (lean_obj_tag(v___x_881_) == 0)
{
goto v___jp_878_;
}
else
{
lean_object* v_val_882_; lean_object* v___x_883_; 
v_val_882_ = lean_ctor_get(v___x_881_, 0);
lean_inc(v_val_882_);
lean_dec_ref_known(v___x_881_, 1);
v___x_883_ = l_String_Slice_Pos_get_x3f(v_head_711_, v_val_882_);
lean_dec(v_val_882_);
if (lean_obj_tag(v___x_883_) == 0)
{
goto v___jp_878_;
}
else
{
lean_object* v_val_884_; uint32_t v___x_885_; 
v_val_884_ = lean_ctor_get(v___x_883_, 0);
lean_inc(v_val_884_);
lean_dec_ref_known(v___x_883_, 1);
v___x_885_ = lean_unbox_uint32(v_val_884_);
lean_dec(v_val_884_);
v___y_869_ = v___x_885_;
goto v___jp_868_;
}
}
v___jp_725_:
{
lean_object* v___x_726_; lean_object* v___x_727_; 
v___x_726_ = lean_string_utf8_extract_fast(v_str_722_, v_startInclusive_723_, v_endExclusive_724_);
lean_dec(v_endExclusive_724_);
lean_dec(v_startInclusive_723_);
lean_dec_ref(v_str_722_);
v___x_727_ = l_Lake_Toml_Time_ofString_x3f(v___x_726_);
if (lean_obj_tag(v___x_727_) == 0)
{
lean_object* v___x_728_; 
lean_dec(v_val_721_);
lean_del_object(v___x_713_);
v___x_728_ = lean_box(0);
return v___x_728_;
}
else
{
lean_object* v_val_729_; lean_object* v___x_731_; uint8_t v_isShared_732_; uint8_t v_isSharedCheck_739_; 
v_val_729_ = lean_ctor_get(v___x_727_, 0);
v_isSharedCheck_739_ = !lean_is_exclusive(v___x_727_);
if (v_isSharedCheck_739_ == 0)
{
v___x_731_ = v___x_727_;
v_isShared_732_ = v_isSharedCheck_739_;
goto v_resetjp_730_;
}
else
{
lean_inc(v_val_729_);
lean_dec(v___x_727_);
v___x_731_ = lean_box(0);
v_isShared_732_ = v_isSharedCheck_739_;
goto v_resetjp_730_;
}
v_resetjp_730_:
{
lean_object* v___x_734_; 
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 1, v_val_729_);
lean_ctor_set(v___x_713_, 0, v_val_721_);
v___x_734_ = v___x_713_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v_val_721_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v_val_729_);
v___x_734_ = v_reuseFailAlloc_738_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
lean_object* v___x_736_; 
if (v_isShared_732_ == 0)
{
lean_ctor_set(v___x_731_, 0, v___x_734_);
v___x_736_ = v___x_731_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_734_);
v___x_736_ = v_reuseFailAlloc_737_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
return v___x_736_;
}
}
}
}
}
v___jp_740_:
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_784_; 
v___x_742_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__3___closed__0);
v___x_743_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4___redArg(v_head_711_, v___x_742_, v___x_673_);
v_isSharedCheck_784_ = !lean_is_exclusive(v_head_711_);
if (v_isSharedCheck_784_ == 0)
{
lean_object* v_unused_785_; lean_object* v_unused_786_; lean_object* v_unused_787_; 
v_unused_785_ = lean_ctor_get(v_head_711_, 2);
lean_dec(v_unused_785_);
v_unused_786_ = lean_ctor_get(v_head_711_, 1);
lean_dec(v_unused_786_);
v_unused_787_ = lean_ctor_get(v_head_711_, 0);
lean_dec(v_unused_787_);
v___x_745_ = v_head_711_;
v_isShared_746_ = v_isSharedCheck_784_;
goto v_resetjp_744_;
}
else
{
lean_dec(v_head_711_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_784_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___x_747_; 
v___x_747_ = lean_array_to_list(v___x_743_);
if (lean_obj_tag(v___x_747_) == 1)
{
lean_object* v_tail_748_; 
v_tail_748_ = lean_ctor_get(v___x_747_, 1);
lean_inc(v_tail_748_);
if (lean_obj_tag(v_tail_748_) == 1)
{
lean_object* v_tail_749_; 
v_tail_749_ = lean_ctor_get(v_tail_748_, 1);
if (lean_obj_tag(v_tail_749_) == 0)
{
lean_object* v_head_750_; lean_object* v_head_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_782_; 
lean_dec(v_endExclusive_724_);
lean_dec(v_startInclusive_723_);
lean_dec_ref(v_str_722_);
lean_del_object(v___x_713_);
v_head_750_ = lean_ctor_get(v___x_747_, 0);
lean_inc(v_head_750_);
lean_dec_ref_known(v___x_747_, 2);
v_head_751_ = lean_ctor_get(v_tail_748_, 0);
v_isSharedCheck_782_ = !lean_is_exclusive(v_tail_748_);
if (v_isSharedCheck_782_ == 0)
{
lean_object* v_unused_783_; 
v_unused_783_ = lean_ctor_get(v_tail_748_, 1);
lean_dec(v_unused_783_);
v___x_753_ = v_tail_748_;
v_isShared_754_ = v_isSharedCheck_782_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_head_751_);
lean_dec(v_tail_748_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_782_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___x_755_; 
v___x_755_ = l_Lake_Toml_Time_ofString_x3f(v_head_750_);
if (lean_obj_tag(v___x_755_) == 0)
{
lean_object* v___x_756_; 
lean_del_object(v___x_753_);
lean_dec(v_head_751_);
lean_del_object(v___x_745_);
lean_dec(v_val_721_);
v___x_756_ = lean_box(0);
return v___x_756_;
}
else
{
lean_object* v_val_757_; lean_object* v___x_759_; uint8_t v_isShared_760_; uint8_t v_isSharedCheck_781_; 
v_val_757_ = lean_ctor_get(v___x_755_, 0);
v_isSharedCheck_781_ = !lean_is_exclusive(v___x_755_);
if (v_isSharedCheck_781_ == 0)
{
v___x_759_ = v___x_755_;
v_isShared_760_ = v_isSharedCheck_781_;
goto v_resetjp_758_;
}
else
{
lean_inc(v_val_757_);
lean_dec(v___x_755_);
v___x_759_ = lean_box(0);
v_isShared_760_ = v_isSharedCheck_781_;
goto v_resetjp_758_;
}
v_resetjp_758_:
{
lean_object* v___x_761_; 
v___x_761_ = l_Lake_Toml_Time_ofString_x3f(v_head_751_);
if (lean_obj_tag(v___x_761_) == 0)
{
lean_object* v___x_762_; 
lean_del_object(v___x_759_);
lean_dec(v_val_757_);
lean_del_object(v___x_753_);
lean_del_object(v___x_745_);
lean_dec(v_val_721_);
v___x_762_ = lean_box(0);
return v___x_762_;
}
else
{
lean_object* v_val_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_780_; 
v_val_763_ = lean_ctor_get(v___x_761_, 0);
v_isSharedCheck_780_ = !lean_is_exclusive(v___x_761_);
if (v_isSharedCheck_780_ == 0)
{
v___x_765_ = v___x_761_;
v_isShared_766_ = v_isSharedCheck_780_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_val_763_);
lean_dec(v___x_761_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_780_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_767_; lean_object* v___x_769_; 
v___x_767_ = lean_box(v___y_741_);
if (v_isShared_754_ == 0)
{
lean_ctor_set_tag(v___x_753_, 0);
lean_ctor_set(v___x_753_, 1, v_val_763_);
lean_ctor_set(v___x_753_, 0, v___x_767_);
v___x_769_ = v___x_753_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v___x_767_);
lean_ctor_set(v_reuseFailAlloc_779_, 1, v_val_763_);
v___x_769_ = v_reuseFailAlloc_779_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
lean_object* v___x_771_; 
if (v_isShared_766_ == 0)
{
lean_ctor_set(v___x_765_, 0, v___x_769_);
v___x_771_ = v___x_765_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v___x_769_);
v___x_771_ = v_reuseFailAlloc_778_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
lean_object* v___x_773_; 
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 2, v___x_771_);
lean_ctor_set(v___x_745_, 1, v_val_757_);
lean_ctor_set(v___x_745_, 0, v_val_721_);
v___x_773_ = v___x_745_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v_val_721_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v_val_757_);
lean_ctor_set(v_reuseFailAlloc_777_, 2, v___x_771_);
v___x_773_ = v_reuseFailAlloc_777_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
lean_object* v___x_775_; 
if (v_isShared_760_ == 0)
{
lean_ctor_set(v___x_759_, 0, v___x_773_);
v___x_775_ = v___x_759_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v___x_773_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
return v___x_775_;
}
}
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
lean_dec_ref_known(v_tail_748_, 2);
lean_dec_ref_known(v___x_747_, 2);
lean_del_object(v___x_745_);
goto v___jp_725_;
}
}
else
{
lean_dec_ref_known(v___x_747_, 2);
lean_dec(v_tail_748_);
lean_del_object(v___x_745_);
goto v___jp_725_;
}
}
else
{
lean_dec(v___x_747_);
lean_del_object(v___x_745_);
goto v___jp_725_;
}
}
}
v___jp_788_:
{
lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_793_; uint8_t v_isShared_794_; uint8_t v_isSharedCheck_811_; 
v___x_789_ = lean_unsigned_to_nat(1u);
v___x_790_ = lean_nat_sub(v_endExclusive_724_, v_startInclusive_723_);
v___x_791_ = l_String_Slice_Pos_prevn(v_head_711_, v___x_790_, v___x_789_);
v_isSharedCheck_811_ = !lean_is_exclusive(v_head_711_);
if (v_isSharedCheck_811_ == 0)
{
lean_object* v_unused_812_; lean_object* v_unused_813_; lean_object* v_unused_814_; 
v_unused_812_ = lean_ctor_get(v_head_711_, 2);
lean_dec(v_unused_812_);
v_unused_813_ = lean_ctor_get(v_head_711_, 1);
lean_dec(v_unused_813_);
v_unused_814_ = lean_ctor_get(v_head_711_, 0);
lean_dec(v_unused_814_);
v___x_793_ = v_head_711_;
v_isShared_794_ = v_isSharedCheck_811_;
goto v_resetjp_792_;
}
else
{
lean_dec(v_head_711_);
v___x_793_ = lean_box(0);
v_isShared_794_ = v_isSharedCheck_811_;
goto v_resetjp_792_;
}
v_resetjp_792_:
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_795_ = lean_nat_add(v_startInclusive_723_, v___x_791_);
lean_dec(v___x_791_);
v___x_796_ = lean_string_utf8_extract_fast(v_str_722_, v_startInclusive_723_, v___x_795_);
lean_dec(v___x_795_);
lean_dec(v_startInclusive_723_);
lean_dec_ref(v_str_722_);
v___x_797_ = l_Lake_Toml_Time_ofString_x3f(v___x_796_);
if (lean_obj_tag(v___x_797_) == 0)
{
lean_object* v___x_798_; 
lean_del_object(v___x_793_);
lean_dec(v_val_721_);
v___x_798_ = lean_box(0);
return v___x_798_;
}
else
{
lean_object* v_val_799_; lean_object* v___x_801_; uint8_t v_isShared_802_; uint8_t v_isSharedCheck_810_; 
v_val_799_ = lean_ctor_get(v___x_797_, 0);
v_isSharedCheck_810_ = !lean_is_exclusive(v___x_797_);
if (v_isSharedCheck_810_ == 0)
{
v___x_801_ = v___x_797_;
v_isShared_802_ = v_isSharedCheck_810_;
goto v_resetjp_800_;
}
else
{
lean_inc(v_val_799_);
lean_dec(v___x_797_);
v___x_801_ = lean_box(0);
v_isShared_802_ = v_isSharedCheck_810_;
goto v_resetjp_800_;
}
v_resetjp_800_:
{
lean_object* v___x_803_; lean_object* v___x_805_; 
v___x_803_ = lean_box(0);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 2, v___x_803_);
lean_ctor_set(v___x_793_, 1, v_val_799_);
lean_ctor_set(v___x_793_, 0, v_val_721_);
v___x_805_ = v___x_793_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v_val_721_);
lean_ctor_set(v_reuseFailAlloc_809_, 1, v_val_799_);
lean_ctor_set(v_reuseFailAlloc_809_, 2, v___x_803_);
v___x_805_ = v_reuseFailAlloc_809_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
lean_object* v___x_807_; 
if (v_isShared_802_ == 0)
{
lean_ctor_set(v___x_801_, 0, v___x_805_);
v___x_807_ = v___x_801_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v___x_805_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
}
}
}
}
v___jp_815_:
{
uint32_t v___x_817_; uint8_t v___x_818_; 
v___x_817_ = 122;
v___x_818_ = lean_uint32_dec_eq(v___y_816_, v___x_817_);
if (v___x_818_ == 0)
{
uint8_t v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_819_ = 1;
v___x_820_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Toml_DateTime_ofString_x3f_spec__5___closed__0);
v___x_821_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6___redArg(v_head_711_, v___x_820_, v___x_673_);
v___x_822_ = lean_array_to_list(v___x_821_);
if (lean_obj_tag(v___x_822_) == 1)
{
lean_object* v_tail_823_; 
v_tail_823_ = lean_ctor_get(v___x_822_, 1);
lean_inc(v_tail_823_);
if (lean_obj_tag(v_tail_823_) == 1)
{
lean_object* v_tail_824_; 
v_tail_824_ = lean_ctor_get(v_tail_823_, 1);
if (lean_obj_tag(v_tail_824_) == 0)
{
lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_862_; 
lean_del_object(v___x_713_);
v_isSharedCheck_862_ = !lean_is_exclusive(v_head_711_);
if (v_isSharedCheck_862_ == 0)
{
lean_object* v_unused_863_; lean_object* v_unused_864_; lean_object* v_unused_865_; 
v_unused_863_ = lean_ctor_get(v_head_711_, 2);
lean_dec(v_unused_863_);
v_unused_864_ = lean_ctor_get(v_head_711_, 1);
lean_dec(v_unused_864_);
v_unused_865_ = lean_ctor_get(v_head_711_, 0);
lean_dec(v_unused_865_);
v___x_826_ = v_head_711_;
v_isShared_827_ = v_isSharedCheck_862_;
goto v_resetjp_825_;
}
else
{
lean_dec(v_head_711_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_862_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v_head_828_; lean_object* v_head_829_; lean_object* v___x_831_; uint8_t v_isShared_832_; uint8_t v_isSharedCheck_860_; 
v_head_828_ = lean_ctor_get(v___x_822_, 0);
lean_inc(v_head_828_);
lean_dec_ref_known(v___x_822_, 2);
v_head_829_ = lean_ctor_get(v_tail_823_, 0);
v_isSharedCheck_860_ = !lean_is_exclusive(v_tail_823_);
if (v_isSharedCheck_860_ == 0)
{
lean_object* v_unused_861_; 
v_unused_861_ = lean_ctor_get(v_tail_823_, 1);
lean_dec(v_unused_861_);
v___x_831_ = v_tail_823_;
v_isShared_832_ = v_isSharedCheck_860_;
goto v_resetjp_830_;
}
else
{
lean_inc(v_head_829_);
lean_dec(v_tail_823_);
v___x_831_ = lean_box(0);
v_isShared_832_ = v_isSharedCheck_860_;
goto v_resetjp_830_;
}
v_resetjp_830_:
{
lean_object* v___x_833_; 
v___x_833_ = l_Lake_Toml_Time_ofString_x3f(v_head_828_);
if (lean_obj_tag(v___x_833_) == 0)
{
lean_object* v___x_834_; 
lean_del_object(v___x_831_);
lean_dec(v_head_829_);
lean_del_object(v___x_826_);
lean_dec(v_val_721_);
v___x_834_ = lean_box(0);
return v___x_834_;
}
else
{
lean_object* v_val_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_859_; 
v_val_835_ = lean_ctor_get(v___x_833_, 0);
v_isSharedCheck_859_ = !lean_is_exclusive(v___x_833_);
if (v_isSharedCheck_859_ == 0)
{
v___x_837_ = v___x_833_;
v_isShared_838_ = v_isSharedCheck_859_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_val_835_);
lean_dec(v___x_833_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_859_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v___x_839_; 
v___x_839_ = l_Lake_Toml_Time_ofString_x3f(v_head_829_);
if (lean_obj_tag(v___x_839_) == 0)
{
lean_object* v___x_840_; 
lean_del_object(v___x_837_);
lean_dec(v_val_835_);
lean_del_object(v___x_831_);
lean_del_object(v___x_826_);
lean_dec(v_val_721_);
v___x_840_ = lean_box(0);
return v___x_840_;
}
else
{
lean_object* v_val_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_858_; 
v_val_841_ = lean_ctor_get(v___x_839_, 0);
v_isSharedCheck_858_ = !lean_is_exclusive(v___x_839_);
if (v_isSharedCheck_858_ == 0)
{
v___x_843_ = v___x_839_;
v_isShared_844_ = v_isSharedCheck_858_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_val_841_);
lean_dec(v___x_839_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_858_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v___x_845_; lean_object* v___x_847_; 
v___x_845_ = lean_box(v___x_818_);
if (v_isShared_832_ == 0)
{
lean_ctor_set_tag(v___x_831_, 0);
lean_ctor_set(v___x_831_, 1, v_val_841_);
lean_ctor_set(v___x_831_, 0, v___x_845_);
v___x_847_ = v___x_831_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v___x_845_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v_val_841_);
v___x_847_ = v_reuseFailAlloc_857_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
lean_object* v___x_849_; 
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 0, v___x_847_);
v___x_849_ = v___x_843_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___x_847_);
v___x_849_ = v_reuseFailAlloc_856_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
lean_object* v___x_851_; 
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 2, v___x_849_);
lean_ctor_set(v___x_826_, 1, v_val_835_);
lean_ctor_set(v___x_826_, 0, v_val_721_);
v___x_851_ = v___x_826_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v_val_721_);
lean_ctor_set(v_reuseFailAlloc_855_, 1, v_val_835_);
lean_ctor_set(v_reuseFailAlloc_855_, 2, v___x_849_);
v___x_851_ = v_reuseFailAlloc_855_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
lean_object* v___x_853_; 
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 0, v___x_851_);
v___x_853_ = v___x_837_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v___x_851_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
}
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
lean_inc(v_endExclusive_724_);
lean_inc(v_startInclusive_723_);
lean_inc_ref(v_str_722_);
lean_dec_ref_known(v_tail_823_, 2);
lean_dec_ref_known(v___x_822_, 2);
v___y_741_ = v___x_819_;
goto v___jp_740_;
}
}
else
{
lean_inc(v_endExclusive_724_);
lean_inc(v_startInclusive_723_);
lean_inc_ref(v_str_722_);
lean_dec_ref_known(v___x_822_, 2);
lean_dec(v_tail_823_);
v___y_741_ = v___x_819_;
goto v___jp_740_;
}
}
else
{
lean_inc(v_endExclusive_724_);
lean_inc(v_startInclusive_723_);
lean_inc_ref(v_str_722_);
lean_dec(v___x_822_);
v___y_741_ = v___x_819_;
goto v___jp_740_;
}
}
else
{
lean_inc(v_startInclusive_723_);
lean_inc_ref(v_str_722_);
lean_del_object(v___x_713_);
goto v___jp_788_;
}
}
v___jp_866_:
{
uint32_t v___x_867_; 
v___x_867_ = 65;
v___y_816_ = v___x_867_;
goto v___jp_815_;
}
v___jp_868_:
{
uint32_t v___x_870_; uint8_t v___x_871_; 
v___x_870_ = 90;
v___x_871_ = lean_uint32_dec_eq(v___y_869_, v___x_870_);
if (v___x_871_ == 0)
{
lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_872_ = lean_nat_sub(v_endExclusive_724_, v_startInclusive_723_);
v___x_873_ = l_String_Slice_Pos_prev_x3f(v_head_711_, v___x_872_);
lean_dec(v___x_872_);
if (lean_obj_tag(v___x_873_) == 0)
{
goto v___jp_866_;
}
else
{
lean_object* v_val_874_; lean_object* v___x_875_; 
v_val_874_ = lean_ctor_get(v___x_873_, 0);
lean_inc(v_val_874_);
lean_dec_ref_known(v___x_873_, 1);
v___x_875_ = l_String_Slice_Pos_get_x3f(v_head_711_, v_val_874_);
lean_dec(v_val_874_);
if (lean_obj_tag(v___x_875_) == 0)
{
goto v___jp_866_;
}
else
{
lean_object* v_val_876_; uint32_t v___x_877_; 
v_val_876_ = lean_ctor_get(v___x_875_, 0);
lean_inc(v_val_876_);
lean_dec_ref_known(v___x_875_, 1);
v___x_877_ = lean_unbox_uint32(v_val_876_);
lean_dec(v_val_876_);
v___y_816_ = v___x_877_;
goto v___jp_815_;
}
}
}
else
{
lean_inc(v_startInclusive_723_);
lean_inc_ref(v_str_722_);
lean_del_object(v___x_713_);
goto v___jp_788_;
}
}
v___jp_878_:
{
uint32_t v___x_879_; 
v___x_879_ = 65;
v___y_869_ = v___x_879_;
goto v___jp_868_;
}
}
}
}
else
{
lean_object* v___x_888_; 
lean_dec_ref_known(v_tail_676_, 2);
lean_dec_ref_known(v___x_675_, 2);
v___x_888_ = lean_box(0);
return v___x_888_;
}
}
}
else
{
lean_object* v___x_889_; 
lean_dec(v___x_675_);
v___x_889_ = lean_box(0);
return v___x_889_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1(lean_object* v_dt_890_, lean_object* v___x_891_, lean_object* v___x_892_, lean_object* v_inst_893_, lean_object* v_R_894_, lean_object* v_a_895_, lean_object* v_b_896_){
_start:
{
lean_object* v___x_897_; 
v___x_897_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1___redArg(v_dt_890_, v___x_891_, v___x_892_, v_a_895_, v_b_896_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1___boxed(lean_object* v_dt_898_, lean_object* v___x_899_, lean_object* v___x_900_, lean_object* v_inst_901_, lean_object* v_R_902_, lean_object* v_a_903_, lean_object* v_b_904_){
_start:
{
lean_object* v_res_905_; 
v_res_905_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__1(v_dt_898_, v___x_899_, v___x_900_, v_inst_901_, v_R_902_, v_a_903_, v_b_904_);
lean_dec_ref(v___x_899_);
return v_res_905_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4(lean_object* v_head_906_, lean_object* v_inst_907_, lean_object* v_R_908_, lean_object* v_a_909_, lean_object* v_b_910_){
_start:
{
lean_object* v___x_911_; 
v___x_911_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4___redArg(v_head_906_, v_a_909_, v_b_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4___boxed(lean_object* v_head_912_, lean_object* v_inst_913_, lean_object* v_R_914_, lean_object* v_a_915_, lean_object* v_b_916_){
_start:
{
lean_object* v_res_917_; 
v_res_917_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__4(v_head_912_, v_inst_913_, v_R_914_, v_a_915_, v_b_916_);
lean_dec_ref(v_head_912_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6(lean_object* v_head_918_, lean_object* v_inst_919_, lean_object* v_R_920_, lean_object* v_a_921_, lean_object* v_b_922_){
_start:
{
lean_object* v___x_923_; 
v___x_923_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6___redArg(v_head_918_, v_a_921_, v_b_922_);
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6___boxed(lean_object* v_head_924_, lean_object* v_inst_925_, lean_object* v_R_926_, lean_object* v_a_927_, lean_object* v_b_928_){
_start:
{
lean_object* v_res_929_; 
v_res_929_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Toml_DateTime_ofString_x3f_spec__6(v_head_924_, v_inst_925_, v_R_926_, v_a_927_, v_b_928_);
lean_dec_ref(v_head_924_);
return v_res_929_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2(lean_object* v_s_930_, lean_object* v_inst_931_, lean_object* v_R_932_, lean_object* v_a_933_, uint8_t v_b_934_, lean_object* v_c_935_){
_start:
{
uint8_t v___x_936_; 
v___x_936_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2___redArg(v_s_930_, v_a_933_, v_b_934_);
return v___x_936_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2___boxed(lean_object* v_s_937_, lean_object* v_inst_938_, lean_object* v_R_939_, lean_object* v_a_940_, lean_object* v_b_941_, lean_object* v_c_942_){
_start:
{
uint8_t v_b_boxed_943_; uint8_t v_res_944_; lean_object* v_r_945_; 
v_b_boxed_943_ = lean_unbox(v_b_941_);
v_res_944_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lake_Toml_DateTime_ofString_x3f_spec__2_spec__2(v_s_937_, v_inst_938_, v_R_939_, v_a_940_, v_b_boxed_943_, v_c_942_);
lean_dec_ref(v_s_937_);
v_r_945_ = lean_box(v_res_944_);
return v_r_945_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_toString(lean_object* v_dt_950_){
_start:
{
switch(lean_obj_tag(v_dt_950_))
{
case 0:
{
lean_object* v_offset_x3f_951_; 
v_offset_x3f_951_ = lean_ctor_get(v_dt_950_, 2);
if (lean_obj_tag(v_offset_x3f_951_) == 1)
{
lean_object* v_val_952_; lean_object* v_fst_953_; uint8_t v___x_954_; 
v_val_952_ = lean_ctor_get(v_offset_x3f_951_, 0);
v_fst_953_ = lean_ctor_get(v_val_952_, 0);
v___x_954_ = lean_unbox(v_fst_953_);
if (v___x_954_ == 0)
{
lean_object* v_snd_955_; lean_object* v_date_956_; lean_object* v_time_957_; lean_object* v_hour_958_; lean_object* v_minute_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v_snd_955_ = lean_ctor_get(v_val_952_, 1);
v_date_956_ = lean_ctor_get(v_dt_950_, 0);
v_time_957_ = lean_ctor_get(v_dt_950_, 1);
v_hour_958_ = lean_ctor_get(v_snd_955_, 0);
v_minute_959_ = lean_ctor_get(v_snd_955_, 1);
v___x_960_ = l_Lake_Date_toString(v_date_956_);
v___x_961_ = ((lean_object*)(l_Lake_Toml_DateTime_toString___closed__0));
v___x_962_ = lean_string_append(v___x_960_, v___x_961_);
v___x_963_ = l_Lake_Toml_Time_toString(v_time_957_);
v___x_964_ = lean_string_append(v___x_962_, v___x_963_);
lean_dec_ref(v___x_963_);
v___x_965_ = ((lean_object*)(l_Lake_Toml_DateTime_toString___closed__1));
v___x_966_ = lean_string_append(v___x_964_, v___x_965_);
v___x_967_ = lean_unsigned_to_nat(2u);
v___x_968_ = l_Lake_zpad(v_hour_958_, v___x_967_);
v___x_969_ = lean_string_append(v___x_966_, v___x_968_);
lean_dec_ref(v___x_968_);
v___x_970_ = ((lean_object*)(l_Lake_Toml_Time_toString___closed__0));
v___x_971_ = lean_string_append(v___x_969_, v___x_970_);
v___x_972_ = l_Lake_zpad(v_minute_959_, v___x_967_);
v___x_973_ = lean_string_append(v___x_971_, v___x_972_);
lean_dec_ref(v___x_972_);
return v___x_973_;
}
else
{
lean_object* v_snd_974_; lean_object* v_date_975_; lean_object* v_time_976_; lean_object* v_hour_977_; lean_object* v_minute_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; 
v_snd_974_ = lean_ctor_get(v_val_952_, 1);
v_date_975_ = lean_ctor_get(v_dt_950_, 0);
v_time_976_ = lean_ctor_get(v_dt_950_, 1);
v_hour_977_ = lean_ctor_get(v_snd_974_, 0);
v_minute_978_ = lean_ctor_get(v_snd_974_, 1);
v___x_979_ = l_Lake_Date_toString(v_date_975_);
v___x_980_ = ((lean_object*)(l_Lake_Toml_DateTime_toString___closed__0));
v___x_981_ = lean_string_append(v___x_979_, v___x_980_);
v___x_982_ = l_Lake_Toml_Time_toString(v_time_976_);
v___x_983_ = lean_string_append(v___x_981_, v___x_982_);
lean_dec_ref(v___x_982_);
v___x_984_ = ((lean_object*)(l_Lake_Toml_DateTime_toString___closed__2));
v___x_985_ = lean_string_append(v___x_983_, v___x_984_);
v___x_986_ = lean_unsigned_to_nat(2u);
v___x_987_ = l_Lake_zpad(v_hour_977_, v___x_986_);
v___x_988_ = lean_string_append(v___x_985_, v___x_987_);
lean_dec_ref(v___x_987_);
v___x_989_ = ((lean_object*)(l_Lake_Toml_Time_toString___closed__0));
v___x_990_ = lean_string_append(v___x_988_, v___x_989_);
v___x_991_ = l_Lake_zpad(v_minute_978_, v___x_986_);
v___x_992_ = lean_string_append(v___x_990_, v___x_991_);
lean_dec_ref(v___x_991_);
return v___x_992_;
}
}
else
{
lean_object* v_date_993_; lean_object* v_time_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; 
v_date_993_ = lean_ctor_get(v_dt_950_, 0);
v_time_994_ = lean_ctor_get(v_dt_950_, 1);
v___x_995_ = l_Lake_Date_toString(v_date_993_);
v___x_996_ = ((lean_object*)(l_Lake_Toml_DateTime_toString___closed__0));
v___x_997_ = lean_string_append(v___x_995_, v___x_996_);
v___x_998_ = l_Lake_Toml_Time_toString(v_time_994_);
v___x_999_ = lean_string_append(v___x_997_, v___x_998_);
lean_dec_ref(v___x_998_);
v___x_1000_ = ((lean_object*)(l_Lake_Toml_DateTime_toString___closed__3));
v___x_1001_ = lean_string_append(v___x_999_, v___x_1000_);
return v___x_1001_;
}
}
case 1:
{
lean_object* v_date_1002_; lean_object* v_time_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; 
v_date_1002_ = lean_ctor_get(v_dt_950_, 0);
v_time_1003_ = lean_ctor_get(v_dt_950_, 1);
v___x_1004_ = l_Lake_Date_toString(v_date_1002_);
v___x_1005_ = ((lean_object*)(l_Lake_Toml_DateTime_toString___closed__0));
v___x_1006_ = lean_string_append(v___x_1004_, v___x_1005_);
v___x_1007_ = l_Lake_Toml_Time_toString(v_time_1003_);
v___x_1008_ = lean_string_append(v___x_1006_, v___x_1007_);
lean_dec_ref(v___x_1007_);
return v___x_1008_;
}
case 2:
{
lean_object* v_date_1009_; lean_object* v___x_1010_; 
v_date_1009_ = lean_ctor_get(v_dt_950_, 0);
v___x_1010_ = l_Lake_Date_toString(v_date_1009_);
return v___x_1010_;
}
default: 
{
lean_object* v_time_1011_; lean_object* v___x_1012_; 
v_time_1011_ = lean_ctor_get(v_dt_950_, 0);
v___x_1012_ = l_Lake_Toml_Time_toString(v_time_1011_);
return v___x_1012_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_DateTime_toString___boxed(lean_object* v_dt_1013_){
_start:
{
lean_object* v_res_1014_; 
v_res_1014_ = l_Lake_Toml_DateTime_toString(v_dt_1013_);
lean_dec_ref(v_dt_1013_);
return v_res_1014_;
}
}
lean_object* runtime_initialize_Lake_Util_Date(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_String(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Loop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Toml_Data_DateTime(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Util_Date(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_Toml_instInhabitedDateTime_default = _init_l_Lake_Toml_instInhabitedDateTime_default();
lean_mark_persistent(l_Lake_Toml_instInhabitedDateTime_default);
l_Lake_Toml_instInhabitedDateTime = _init_l_Lake_Toml_instInhabitedDateTime();
lean_mark_persistent(l_Lake_Toml_instInhabitedDateTime);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Toml_Data_DateTime(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Util_Date(uint8_t builtin);
lean_object* initialize_Lake_Util_String(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Loop(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Toml_Data_DateTime(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Util_Date(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Toml_Data_DateTime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Toml_Data_DateTime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Toml_Data_DateTime(builtin);
}
#ifdef __cplusplus
}
#endif
