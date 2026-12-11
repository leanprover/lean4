// Lean compiler output
// Module: Lean.Syntax
// Imports: public import Init.Data.Slice public import Init.Data.Hashable public import Lean.Data.Format public import Init.Data.Option.Coe public import Init.Data.String.Hashable import Init.Data.Range.Polymorphic.Iterators import Init.Data.ToString.Macro import Init.Omega import Init.Syntax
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
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isIdent(lean_object*);
uint8_t l_Lean_Syntax_isAtom(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_instBEqPreresolved_beq(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_SourceInfo_getTrailingTailPos_x3f(lean_object*, uint8_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_substring_tostring(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_Substring_Raw_beq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t l_String_instHashableRaw_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_SourceInfo_getTailPos_x3f(lean_object*, uint8_t);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_Syntax_getNumArgs(lean_object*);
lean_object* l_Lean_Syntax_setArg(lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isMissing(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_dbg_trace(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
extern lean_object* l_String_instInhabitedSlice;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getTrailingTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailInfo_x3f(lean_object*);
lean_object* l_Lean_Syntax_setTailInfo(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Name_dropLastComponents(lean_object*, lean_object*);
lean_object* l_Lean_Name_revIter(lean_object*);
lean_object* l_Lean_Name_components(lean_object*);
lean_object* l_Lean_Name_getNumParts(lean_object*);
lean_object* l_Lean_Syntax_splitNameLit(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Syntax_instInhabitedRange_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Syntax_instInhabitedRange_default___closed__0 = (const lean_object*)&l_Lean_Syntax_instInhabitedRange_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Syntax_instInhabitedRange_default = (const lean_object*)&l_Lean_Syntax_instInhabitedRange_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Syntax_instInhabitedRange = (const lean_object*)&l_Lean_Syntax_instInhabitedRange_default___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Syntax_instReprRange_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Syntax_instReprRange_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Syntax_instReprRange_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "start"};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Syntax_instReprRange_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Syntax_instReprRange_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Syntax_instReprRange_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Syntax_instReprRange_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Syntax_instReprRange_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Syntax_instReprRange_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__7;
static const lean_string_object l_Lean_Syntax_instReprRange_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "{ byteIdx := "};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Syntax_instReprRange_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_Syntax_instReprRange_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__10 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Syntax_instReprRange_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__11_value;
static const lean_string_object l_Lean_Syntax_instReprRange_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__12_value;
static const lean_ctor_object l_Lean_Syntax_instReprRange_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__12_value)}};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__13 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__13_value;
static const lean_string_object l_Lean_Syntax_instReprRange_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "stop"};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__14 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__14_value;
static const lean_ctor_object l_Lean_Syntax_instReprRange_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__14_value)}};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__15 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__15_value;
static lean_once_cell_t l_Lean_Syntax_instReprRange_repr___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__16;
static lean_once_cell_t l_Lean_Syntax_instReprRange_repr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__17;
static lean_once_cell_t l_Lean_Syntax_instReprRange_repr___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__18;
static const lean_ctor_object l_Lean_Syntax_instReprRange_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Syntax_instReprRange_repr___redArg___closed__19 = (const lean_object*)&l_Lean_Syntax_instReprRange_repr___redArg___closed__19_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprRange_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprRange_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprRange_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Syntax_instReprRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_instReprRange_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_instReprRange___closed__0 = (const lean_object*)&l_Lean_Syntax_instReprRange___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Syntax_instReprRange = (const lean_object*)&l_Lean_Syntax_instReprRange___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Syntax_instBEqRange_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqRange_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Syntax_instBEqRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_instBEqRange_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_instBEqRange___closed__0 = (const lean_object*)&l_Lean_Syntax_instBEqRange___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Syntax_instBEqRange = (const lean_object*)&l_Lean_Syntax_instBEqRange___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Syntax_instHashableRange_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instHashableRange_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Syntax_instHashableRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_instHashableRange_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_instHashableRange___closed__0 = (const lean_object*)&l_Lean_Syntax_instHashableRange___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Syntax_instHashableRange = (const lean_object*)&l_Lean_Syntax_instHashableRange___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Syntax_Range_contains(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_contains___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_Range_includes(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_includes___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_Range_overlaps(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_overlaps___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_bsize(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_bsize___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SourceInfo_updateTrailing(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRange_x3f(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRange_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRangeWithTrailing_x3f(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRangeWithTrailing_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SourceInfo_nonCanonicalSynthetic(lean_object*);
LEAN_EXPORT uint8_t l_Lean_instBEqSourceInfo__lean_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqSourceInfo__lean_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqSourceInfo__lean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqSourceInfo__lean_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqSourceInfo__lean___closed__0 = (const lean_object*)&l_Lean_instBEqSourceInfo__lean___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqSourceInfo__lean = (const lean_object*)&l_Lean_instBEqSourceInfo__lean___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeMissing___redArg();
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeMissing___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeMissing(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeAtom___redArg();
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeAtom___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeAtom(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeAtom___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent___redArg();
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_isLitKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_isLitKind___closed__0 = (const lean_object*)&l_Lean_isLitKind___closed__0_value;
static const lean_ctor_object l_Lean_isLitKind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_isLitKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_isLitKind___closed__1 = (const lean_object*)&l_Lean_isLitKind___closed__1_value;
static const lean_string_object l_Lean_isLitKind___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_isLitKind___closed__2 = (const lean_object*)&l_Lean_isLitKind___closed__2_value;
static const lean_ctor_object l_Lean_isLitKind___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_isLitKind___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_isLitKind___closed__3 = (const lean_object*)&l_Lean_isLitKind___closed__3_value;
static const lean_string_object l_Lean_isLitKind___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "char"};
static const lean_object* l_Lean_isLitKind___closed__4 = (const lean_object*)&l_Lean_isLitKind___closed__4_value;
static const lean_ctor_object l_Lean_isLitKind___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_isLitKind___closed__4_value),LEAN_SCALAR_PTR_LITERAL(43, 243, 213, 66, 253, 140, 152, 232)}};
static const lean_object* l_Lean_isLitKind___closed__5 = (const lean_object*)&l_Lean_isLitKind___closed__5_value;
static const lean_string_object l_Lean_isLitKind___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_isLitKind___closed__6 = (const lean_object*)&l_Lean_isLitKind___closed__6_value;
static const lean_ctor_object l_Lean_isLitKind___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_isLitKind___closed__6_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 234, 130, 97, 205, 144, 82)}};
static const lean_object* l_Lean_isLitKind___closed__7 = (const lean_object*)&l_Lean_isLitKind___closed__7_value;
static const lean_string_object l_Lean_isLitKind___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "scientific"};
static const lean_object* l_Lean_isLitKind___closed__8 = (const lean_object*)&l_Lean_isLitKind___closed__8_value;
static const lean_ctor_object l_Lean_isLitKind___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_isLitKind___closed__8_value),LEAN_SCALAR_PTR_LITERAL(219, 104, 254, 176, 65, 57, 101, 179)}};
static const lean_object* l_Lean_isLitKind___closed__9 = (const lean_object*)&l_Lean_isLitKind___closed__9_value;
static const lean_string_object l_Lean_isLitKind___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "byteStr"};
static const lean_object* l_Lean_isLitKind___closed__10 = (const lean_object*)&l_Lean_isLitKind___closed__10_value;
static const lean_ctor_object l_Lean_isLitKind___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_isLitKind___closed__10_value),LEAN_SCALAR_PTR_LITERAL(170, 72, 254, 84, 252, 92, 86, 27)}};
static const lean_object* l_Lean_isLitKind___closed__11 = (const lean_object*)&l_Lean_isLitKind___closed__11_value;
LEAN_EXPORT uint8_t l_Lean_isLitKind(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLitKind___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getKind(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getKind___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_withArgs___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_withArgs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getNumArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getNumArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_modifyArgs(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEq(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_structRangeEqWithTraceReuse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___closed__0 = (const lean_object*)&l_Lean_Syntax_structRangeEqWithTraceReuse___closed__0_value;
static const lean_string_object l_Lean_Syntax_structRangeEqWithTraceReuse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___closed__1 = (const lean_object*)&l_Lean_Syntax_structRangeEqWithTraceReuse___closed__1_value;
static const lean_string_object l_Lean_Syntax_structRangeEqWithTraceReuse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "reuse"};
static const lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___closed__2 = (const lean_object*)&l_Lean_Syntax_structRangeEqWithTraceReuse___closed__2_value;
static const lean_ctor_object l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_structRangeEqWithTraceReuse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_ctor_object l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3_value_aux_0),((lean_object*)&l_Lean_Syntax_structRangeEqWithTraceReuse___closed__1_value),LEAN_SCALAR_PTR_LITERAL(46, 30, 230, 20, 64, 162, 204, 1)}};
static const lean_ctor_object l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3_value_aux_1),((lean_object*)&l_Lean_Syntax_structRangeEqWithTraceReuse___closed__2_value),LEAN_SCALAR_PTR_LITERAL(32, 17, 142, 189, 192, 166, 31, 124)}};
static const lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3 = (const lean_object*)&l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3_value;
static const lean_string_object l_Lean_Syntax_structRangeEqWithTraceReuse___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "reuse stopped:\n"};
static const lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___closed__4 = (const lean_object*)&l_Lean_Syntax_structRangeEqWithTraceReuse___closed__4_value;
static const lean_string_object l_Lean_Syntax_structRangeEqWithTraceReuse___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " !=\n"};
static const lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___closed__5 = (const lean_object*)&l_Lean_Syntax_structRangeEqWithTraceReuse___closed__5_value;
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEqWithTraceReuse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_eqWithInfo(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_eqWithInfo___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_eqWithInfoAndTraceReuse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_eqWithInfoAndTraceReuse___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_getAtomVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Syntax_getAtomVal___closed__0 = (const lean_object*)&l_Lean_Syntax_getAtomVal___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_getAtomVal(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getAtomVal___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_setAtomVal(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNode___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNode(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Syntax_asNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Syntax_asNode___closed__0 = (const lean_object*)&l_Lean_Syntax_asNode___closed__0_value;
static const lean_string_object l_Lean_Syntax_asNode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Syntax_asNode___closed__1 = (const lean_object*)&l_Lean_Syntax_asNode___closed__1_value;
static const lean_ctor_object l_Lean_Syntax_asNode___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_asNode___closed__1_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Syntax_asNode___closed__2 = (const lean_object*)&l_Lean_Syntax_asNode___closed__2_value;
static const lean_ctor_object l_Lean_Syntax_asNode___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Syntax_asNode___closed__2_value),((lean_object*)&l_Lean_Syntax_asNode___closed__0_value)}};
static const lean_object* l_Lean_Syntax_asNode___closed__3 = (const lean_object*)&l_Lean_Syntax_asNode___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_asNode(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_asNode___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getIdAt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getIdAt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_hasIdent(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_hasIdent___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArgs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUp___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Syntax_rewriteBottomUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_rewriteBottomUp___closed__0 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__0_value;
static const lean_closure_object l_Lean_Syntax_rewriteBottomUp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_rewriteBottomUp___closed__1 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__1_value;
static const lean_closure_object l_Lean_Syntax_rewriteBottomUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_rewriteBottomUp___closed__2 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__2_value;
static const lean_closure_object l_Lean_Syntax_rewriteBottomUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_rewriteBottomUp___closed__3 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__3_value;
static const lean_closure_object l_Lean_Syntax_rewriteBottomUp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_rewriteBottomUp___closed__4 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__4_value;
static const lean_closure_object l_Lean_Syntax_rewriteBottomUp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_rewriteBottomUp___closed__5 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__5_value;
static const lean_closure_object l_Lean_Syntax_rewriteBottomUp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_rewriteBottomUp___closed__6 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__6_value;
static const lean_ctor_object l_Lean_Syntax_rewriteBottomUp___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__0_value),((lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__1_value)}};
static const lean_object* l_Lean_Syntax_rewriteBottomUp___closed__7 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__7_value;
static const lean_ctor_object l_Lean_Syntax_rewriteBottomUp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__7_value),((lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__2_value),((lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__3_value),((lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__4_value),((lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__5_value)}};
static const lean_object* l_Lean_Syntax_rewriteBottomUp___closed__8 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__8_value;
static const lean_ctor_object l_Lean_Syntax_rewriteBottomUp___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__8_value),((lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__6_value)}};
static const lean_object* l_Lean_Syntax_rewriteBottomUp___closed__9 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUp___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__0(lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1___boxed(lean_object*);
static const lean_string_object l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__2 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__2_value;
static const lean_string_object l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__1 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__1_value;
static const lean_string_object l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__0 = (const lean_object*)&l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3;
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_eraseQuoteMacroScopes(lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_updateLeadingAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_updateLeading(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_updateTrailing(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_identComponents_x3f_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Syntax_getAtomVal___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0_value;
static const lean_string_object l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Syntax_identComponents_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_identComponents_x3f___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_identComponents_x3f___closed__0 = (const lean_object*)&l_Lean_Syntax_identComponents_x3f___closed__0_value;
static const lean_array_object l_Lean_Syntax_identComponents_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Syntax_identComponents_x3f___closed__1 = (const lean_object*)&l_Lean_Syntax_identComponents_x3f___closed__1_value;
static const lean_array_object l_Lean_Syntax_identComponents_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Syntax_identComponents_x3f___closed__2 = (const lean_object*)&l_Lean_Syntax_identComponents_x3f___closed__2_value;
static const lean_string_object l_Lean_Syntax_identComponents_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Lean.Syntax"};
static const lean_object* l_Lean_Syntax_identComponents_x3f___closed__3 = (const lean_object*)&l_Lean_Syntax_identComponents_x3f___closed__3_value;
static const lean_string_object l_Lean_Syntax_identComponents_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Syntax.identComponents\?"};
static const lean_object* l_Lean_Syntax_identComponents_x3f___closed__4 = (const lean_object*)&l_Lean_Syntax_identComponents_x3f___closed__4_value;
static const lean_string_object l_Lean_Syntax_identComponents_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Syntax_identComponents_x3f___closed__5 = (const lean_object*)&l_Lean_Syntax_identComponents_x3f___closed__5_value;
static lean_once_cell_t l_Lean_Syntax_identComponents_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_identComponents_x3f___closed__6;
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_identComponents_nameComps(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_identComponents_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_spec__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_identComponents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Syntax.identComponents"};
static const lean_object* l_Lean_Syntax_identComponents___closed__0 = (const lean_object*)&l_Lean_Syntax_identComponents___closed__0_value;
static lean_once_cell_t l_Lean_Syntax_identComponents___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_identComponents___closed__1;
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_topDown(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Syntax_topDown___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "choice"};
static const lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__0 = (const lean_object*)&l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 66, 148, 42, 181, 100, 85, 166)}};
static const lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1 = (const lean_object*)&l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf___closed__0 = (const lean_object*)&l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_reprint(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__0_value)}};
static const lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__0_value)}};
static const lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_hasMissing(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_hasMissing___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Syntax_getRange_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getRangeWithTrailing_x3f(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Syntax_getRangeWithTrailing_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_ofRange(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Syntax_ofRange___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Syntax_Traverser_fromSyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Syntax_Traverser_fromSyntax___closed__0 = (const lean_object*)&l_Lean_Syntax_Traverser_fromSyntax___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_fromSyntax(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_setCur(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_down(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_up(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_left(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_right(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Syntax_MonadTraverser_getCur___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg___closed__0 = (const lean_object*)&l_Lean_Syntax_MonadTraverser_getCur___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lean_Syntax_MonadTraverser_goUp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_MonadTraverser_goUp___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_MonadTraverser_goUp___redArg___closed__0 = (const lean_object*)&l_Lean_Syntax_MonadTraverser_goUp___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lean_Syntax_MonadTraverser_goLeft___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_MonadTraverser_goLeft___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_MonadTraverser_goLeft___redArg___closed__0 = (const lean_object*)&l_Lean_Syntax_MonadTraverser_goLeft___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lean_Syntax_MonadTraverser_goRight___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Syntax_MonadTraverser_goRight___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Syntax_MonadTraverser_goRight___redArg___closed__0 = (const lean_object*)&l_Lean_Syntax_MonadTraverser_goRight___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getIdAt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getIdAt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkListNode(lean_object*);
static const lean_string_object l_Lean_Syntax_isQuot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "quot"};
static const lean_object* l_Lean_Syntax_isQuot___closed__0 = (const lean_object*)&l_Lean_Syntax_isQuot___closed__0_value;
static const lean_string_object l_Lean_Syntax_isQuot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "dynamicQuot"};
static const lean_object* l_Lean_Syntax_isQuot___closed__1 = (const lean_object*)&l_Lean_Syntax_isQuot___closed__1_value;
static const lean_string_object l_Lean_Syntax_isQuot___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Syntax_isQuot___closed__2 = (const lean_object*)&l_Lean_Syntax_isQuot___closed__2_value;
static const lean_string_object l_Lean_Syntax_isQuot___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Syntax_isQuot___closed__3 = (const lean_object*)&l_Lean_Syntax_isQuot___closed__3_value;
static const lean_string_object l_Lean_Syntax_isQuot___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Syntax_isQuot___closed__4 = (const lean_object*)&l_Lean_Syntax_isQuot___closed__4_value;
LEAN_EXPORT uint8_t l_Lean_Syntax_isQuot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isQuot___boxed(lean_object*);
static const lean_ctor_object l_Lean_Syntax_getQuotContent___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_isQuot___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Syntax_getQuotContent___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_getQuotContent___closed__0_value_aux_0),((lean_object*)&l_Lean_Syntax_isQuot___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Syntax_getQuotContent___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_getQuotContent___closed__0_value_aux_1),((lean_object*)&l_Lean_Syntax_isQuot___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Syntax_getQuotContent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_getQuotContent___closed__0_value_aux_2),((lean_object*)&l_Lean_Syntax_isQuot___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 123, 139, 164, 173, 191, 116, 242)}};
static const lean_object* l_Lean_Syntax_getQuotContent___closed__0 = (const lean_object*)&l_Lean_Syntax_getQuotContent___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_getQuotContent(lean_object*);
static const lean_string_object l_Lean_Syntax_isAntiquot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "antiquot"};
static const lean_object* l_Lean_Syntax_isAntiquot___closed__0 = (const lean_object*)&l_Lean_Syntax_isAntiquot___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquot___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0(lean_object*, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquots(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquots___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getCanonicalAntiquot(lean_object*);
static const lean_string_object l_Lean_Syntax_mkAntiquotNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "$"};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__0 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__0_value;
static lean_once_cell_t l_Lean_Syntax_mkAntiquotNode___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_mkAntiquotNode___closed__1;
static const lean_ctor_object l_Lean_Syntax_mkAntiquotNode___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_isAntiquot___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 141, 12, 45, 178, 67, 53, 106)}};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__2 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__2_value;
static lean_once_cell_t l_Lean_Syntax_mkAntiquotNode___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_mkAntiquotNode___closed__3;
static const lean_string_object l_Lean_Syntax_mkAntiquotNode___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "pseudo"};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__4 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__4_value;
static const lean_ctor_object l_Lean_Syntax_mkAntiquotNode___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__4_value),LEAN_SCALAR_PTR_LITERAL(246, 255, 48, 87, 29, 98, 48, 237)}};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__5 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__5_value;
static const lean_string_object l_Lean_Syntax_mkAntiquotNode___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "antiquotName"};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__6 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__6_value;
static const lean_ctor_object l_Lean_Syntax_mkAntiquotNode___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__6_value),LEAN_SCALAR_PTR_LITERAL(67, 48, 35, 197, 163, 216, 250, 79)}};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__7 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__7_value;
static const lean_string_object l_Lean_Syntax_mkAntiquotNode___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__8 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__8_value;
static lean_once_cell_t l_Lean_Syntax_mkAntiquotNode___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_mkAntiquotNode___closed__9;
static lean_once_cell_t l_Lean_Syntax_mkAntiquotNode___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_mkAntiquotNode___closed__10;
static const lean_string_object l_Lean_Syntax_mkAntiquotNode___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__11 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__11_value;
static const lean_ctor_object l_Lean_Syntax_mkAntiquotNode___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_isQuot___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Syntax_mkAntiquotNode___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__12_value_aux_0),((lean_object*)&l_Lean_Syntax_isQuot___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Syntax_mkAntiquotNode___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__12_value_aux_1),((lean_object*)&l_Lean_Syntax_isQuot___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Syntax_mkAntiquotNode___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__12_value_aux_2),((lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__11_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__12 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__12_value;
static const lean_string_object l_Lean_Syntax_mkAntiquotNode___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "antiquotNestedExpr"};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__13 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__13_value;
static const lean_ctor_object l_Lean_Syntax_mkAntiquotNode___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__13_value),LEAN_SCALAR_PTR_LITERAL(4, 217, 111, 200, 191, 162, 168, 125)}};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__14 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__14_value;
static const lean_string_object l_Lean_Syntax_mkAntiquotNode___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__15 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__15_value;
static lean_once_cell_t l_Lean_Syntax_mkAntiquotNode___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_mkAntiquotNode___closed__16;
static const lean_string_object l_Lean_Syntax_mkAntiquotNode___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Syntax_mkAntiquotNode___closed__17 = (const lean_object*)&l_Lean_Syntax_mkAntiquotNode___closed__17_value;
static lean_once_cell_t l_Lean_Syntax_mkAntiquotNode___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_mkAntiquotNode___closed__18;
static lean_once_cell_t l_Lean_Syntax_mkAntiquotNode___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_mkAntiquotNode___closed__19;
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotNode(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotNode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_isEscapedAntiquot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isEscapedAntiquot___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_unescapeAntiquot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotTerm(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotTerm___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKind_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKind_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKinds(lean_object*);
static const lean_string_object l_Lean_Syntax_antiquotSpliceKind_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "antiquot_scope"};
static const lean_object* l_Lean_Syntax_antiquotSpliceKind_x3f___closed__0 = (const lean_object*)&l_Lean_Syntax_antiquotSpliceKind_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSpliceKind_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSpliceKind_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquotSplice(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquotSplice___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceContents(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceContents___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceSuffix(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceSuffix___boxed(lean_object*);
static const lean_string_object l_Lean_Syntax_mkAntiquotSpliceNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "antiquot_splice"};
static const lean_object* l_Lean_Syntax_mkAntiquotSpliceNode___closed__0 = (const lean_object*)&l_Lean_Syntax_mkAntiquotSpliceNode___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_mkAntiquotSpliceNode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_mkAntiquotSpliceNode___closed__0_value),LEAN_SCALAR_PTR_LITERAL(12, 54, 194, 194, 68, 126, 190, 193)}};
static const lean_object* l_Lean_Syntax_mkAntiquotSpliceNode___closed__1 = (const lean_object*)&l_Lean_Syntax_mkAntiquotSpliceNode___closed__1_value;
static const lean_string_object l_Lean_Syntax_mkAntiquotSpliceNode___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lean_Syntax_mkAntiquotSpliceNode___closed__2 = (const lean_object*)&l_Lean_Syntax_mkAntiquotSpliceNode___closed__2_value;
static lean_once_cell_t l_Lean_Syntax_mkAntiquotSpliceNode___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_mkAntiquotSpliceNode___closed__3;
static const lean_string_object l_Lean_Syntax_mkAntiquotSpliceNode___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Syntax_mkAntiquotSpliceNode___closed__4 = (const lean_object*)&l_Lean_Syntax_mkAntiquotSpliceNode___closed__4_value;
static lean_once_cell_t l_Lean_Syntax_mkAntiquotSpliceNode___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_mkAntiquotSpliceNode___closed__5;
static lean_once_cell_t l_Lean_Syntax_mkAntiquotSpliceNode___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Syntax_mkAntiquotSpliceNode___closed__6;
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotSpliceNode(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_antiquotSuffixSplice_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "antiquot_suffix_splice"};
static const lean_object* l_Lean_Syntax_antiquotSuffixSplice_x3f___closed__0 = (const lean_object*)&l_Lean_Syntax_antiquotSuffixSplice_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSuffixSplice_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSuffixSplice_x3f___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquotSuffixSplice(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquotSuffixSplice___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSuffixSpliceInner(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSuffixSpliceInner___boxed(lean_object*);
static const lean_ctor_object l_Lean_Syntax_mkAntiquotSuffixSpliceNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_antiquotSuffixSplice_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 22, 214, 220, 194, 127, 23, 217)}};
static const lean_object* l_Lean_Syntax_mkAntiquotSuffixSpliceNode___closed__0 = (const lean_object*)&l_Lean_Syntax_mkAntiquotSuffixSpliceNode___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotSuffixSpliceNode(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Syntax_isTokenAntiquot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "token_antiquot"};
static const lean_object* l_Lean_Syntax_isTokenAntiquot___closed__0 = (const lean_object*)&l_Lean_Syntax_isTokenAntiquot___closed__0_value;
static const lean_ctor_object l_Lean_Syntax_isTokenAntiquot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Syntax_isTokenAntiquot___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 159, 231, 44, 235, 156, 55, 135)}};
static const lean_object* l_Lean_Syntax_isTokenAntiquot___closed__1 = (const lean_object*)&l_Lean_Syntax_isTokenAntiquot___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Syntax_isTokenAntiquot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isTokenAntiquot___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_isAnyAntiquot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_isAnyAntiquot___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_findStack_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Syntax_Stack_matches___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_Stack_matches___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Lean_Syntax_Stack_matches_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Lean_Syntax_Stack_matches_spec__0___boxed(lean_object*);
static const lean_array_object l_Lean_Syntax_Stack_matches___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Syntax_Stack_matches___closed__0 = (const lean_object*)&l_Lean_Syntax_Stack_matches___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Syntax_Stack_matches(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_Stack_matches___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_addTrailing_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_addTrailing(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Syntax_instReprRange_repr_spec__0(lean_object* v_a_5_){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_nat_to_int(v_a_5_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprRange_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_20_ = lean_unsigned_to_nat(9u);
v___x_21_ = lean_nat_to_int(v___x_20_);
return v___x_21_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprRange_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_34_ = lean_unsigned_to_nat(8u);
v___x_35_ = lean_nat_to_int(v___x_34_);
return v___x_35_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprRange_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_36_ = ((lean_object*)(l_Lean_Syntax_instReprRange_repr___redArg___closed__0));
v___x_37_ = lean_string_length(v___x_36_);
return v___x_37_;
}
}
static lean_object* _init_l_Lean_Syntax_instReprRange_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_38_ = lean_obj_once(&l_Lean_Syntax_instReprRange_repr___redArg___closed__17, &l_Lean_Syntax_instReprRange_repr___redArg___closed__17_once, _init_l_Lean_Syntax_instReprRange_repr___redArg___closed__17);
v___x_39_ = lean_nat_to_int(v___x_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprRange_repr___redArg(lean_object* v_x_42_){
_start:
{
lean_object* v_start_43_; lean_object* v_stop_44_; lean_object* v___x_46_; uint8_t v_isShared_47_; uint8_t v_isSharedCheck_84_; 
v_start_43_ = lean_ctor_get(v_x_42_, 0);
v_stop_44_ = lean_ctor_get(v_x_42_, 1);
v_isSharedCheck_84_ = !lean_is_exclusive(v_x_42_);
if (v_isSharedCheck_84_ == 0)
{
v___x_46_ = v_x_42_;
v_isShared_47_ = v_isSharedCheck_84_;
goto v_resetjp_45_;
}
else
{
lean_inc(v_stop_44_);
lean_inc(v_start_43_);
lean_dec(v_x_42_);
v___x_46_ = lean_box(0);
v_isShared_47_ = v_isSharedCheck_84_;
goto v_resetjp_45_;
}
v_resetjp_45_:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_55_; 
v___x_48_ = ((lean_object*)(l_Lean_Syntax_instReprRange_repr___redArg___closed__5));
v___x_49_ = ((lean_object*)(l_Lean_Syntax_instReprRange_repr___redArg___closed__6));
v___x_50_ = lean_obj_once(&l_Lean_Syntax_instReprRange_repr___redArg___closed__7, &l_Lean_Syntax_instReprRange_repr___redArg___closed__7_once, _init_l_Lean_Syntax_instReprRange_repr___redArg___closed__7);
v___x_51_ = ((lean_object*)(l_Lean_Syntax_instReprRange_repr___redArg___closed__9));
v___x_52_ = l_Nat_reprFast(v_start_43_);
lean_dec(v_start_43_);
v___x_53_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_53_, 0, v___x_52_);
if (v_isShared_47_ == 0)
{
lean_ctor_set_tag(v___x_46_, 5);
lean_ctor_set(v___x_46_, 1, v___x_53_);
lean_ctor_set(v___x_46_, 0, v___x_51_);
v___x_55_ = v___x_46_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v___x_51_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v___x_53_);
v___x_55_ = v_reuseFailAlloc_83_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; uint8_t v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_56_ = ((lean_object*)(l_Lean_Syntax_instReprRange_repr___redArg___closed__11));
v___x_57_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_57_, 0, v___x_55_);
lean_ctor_set(v___x_57_, 1, v___x_56_);
v___x_58_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_58_, 0, v___x_50_);
lean_ctor_set(v___x_58_, 1, v___x_57_);
v___x_59_ = 0;
v___x_60_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_60_, 0, v___x_58_);
lean_ctor_set_uint8(v___x_60_, sizeof(void*)*1, v___x_59_);
v___x_61_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_61_, 0, v___x_49_);
lean_ctor_set(v___x_61_, 1, v___x_60_);
v___x_62_ = ((lean_object*)(l_Lean_Syntax_instReprRange_repr___redArg___closed__13));
v___x_63_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_63_, 0, v___x_61_);
lean_ctor_set(v___x_63_, 1, v___x_62_);
v___x_64_ = lean_box(1);
v___x_65_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_65_, 0, v___x_63_);
lean_ctor_set(v___x_65_, 1, v___x_64_);
v___x_66_ = ((lean_object*)(l_Lean_Syntax_instReprRange_repr___redArg___closed__15));
v___x_67_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_65_);
lean_ctor_set(v___x_67_, 1, v___x_66_);
v___x_68_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_68_, 0, v___x_67_);
lean_ctor_set(v___x_68_, 1, v___x_48_);
v___x_69_ = lean_obj_once(&l_Lean_Syntax_instReprRange_repr___redArg___closed__16, &l_Lean_Syntax_instReprRange_repr___redArg___closed__16_once, _init_l_Lean_Syntax_instReprRange_repr___redArg___closed__16);
v___x_70_ = l_Nat_reprFast(v_stop_44_);
lean_dec(v_stop_44_);
v___x_71_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_71_, 0, v___x_70_);
v___x_72_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_72_, 0, v___x_51_);
lean_ctor_set(v___x_72_, 1, v___x_71_);
v___x_73_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_73_, 0, v___x_72_);
lean_ctor_set(v___x_73_, 1, v___x_56_);
v___x_74_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_74_, 0, v___x_69_);
lean_ctor_set(v___x_74_, 1, v___x_73_);
v___x_75_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_75_, 0, v___x_74_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*1, v___x_59_);
v___x_76_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_68_);
lean_ctor_set(v___x_76_, 1, v___x_75_);
v___x_77_ = lean_obj_once(&l_Lean_Syntax_instReprRange_repr___redArg___closed__18, &l_Lean_Syntax_instReprRange_repr___redArg___closed__18_once, _init_l_Lean_Syntax_instReprRange_repr___redArg___closed__18);
v___x_78_ = ((lean_object*)(l_Lean_Syntax_instReprRange_repr___redArg___closed__19));
v___x_79_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
lean_ctor_set(v___x_79_, 1, v___x_76_);
v___x_80_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_79_);
lean_ctor_set(v___x_80_, 1, v___x_56_);
v___x_81_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_81_, 0, v___x_77_);
lean_ctor_set(v___x_81_, 1, v___x_80_);
v___x_82_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_82_, 0, v___x_81_);
lean_ctor_set_uint8(v___x_82_, sizeof(void*)*1, v___x_59_);
return v___x_82_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprRange_repr(lean_object* v_x_85_, lean_object* v_prec_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = l_Lean_Syntax_instReprRange_repr___redArg(v_x_85_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instReprRange_repr___boxed(lean_object* v_x_88_, lean_object* v_prec_89_){
_start:
{
lean_object* v_res_90_; 
v_res_90_ = l_Lean_Syntax_instReprRange_repr(v_x_88_, v_prec_89_);
lean_dec(v_prec_89_);
return v_res_90_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_instBEqRange_beq(lean_object* v_x_93_, lean_object* v_x_94_){
_start:
{
lean_object* v_start_95_; lean_object* v_stop_96_; lean_object* v_start_97_; lean_object* v_stop_98_; uint8_t v_decide_99_; 
v_start_95_ = lean_ctor_get(v_x_93_, 0);
v_stop_96_ = lean_ctor_get(v_x_93_, 1);
v_start_97_ = lean_ctor_get(v_x_94_, 0);
v_stop_98_ = lean_ctor_get(v_x_94_, 1);
v_decide_99_ = lean_nat_dec_eq(v_start_95_, v_start_97_);
if (v_decide_99_ == 0)
{
return v_decide_99_;
}
else
{
uint8_t v_decide_100_; 
v_decide_100_ = lean_nat_dec_eq(v_stop_96_, v_stop_98_);
return v_decide_100_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instBEqRange_beq___boxed(lean_object* v_x_101_, lean_object* v_x_102_){
_start:
{
uint8_t v_res_103_; lean_object* v_r_104_; 
v_res_103_ = l_Lean_Syntax_instBEqRange_beq(v_x_101_, v_x_102_);
lean_dec_ref(v_x_102_);
lean_dec_ref(v_x_101_);
v_r_104_ = lean_box(v_res_103_);
return v_r_104_;
}
}
LEAN_EXPORT uint64_t l_Lean_Syntax_instHashableRange_hash(lean_object* v_t_107_){
_start:
{
lean_object* v_start_108_; lean_object* v_stop_109_; uint64_t v___x_110_; uint64_t v___x_111_; uint64_t v___x_112_; 
v_start_108_ = lean_ctor_get(v_t_107_, 0);
v_stop_109_ = lean_ctor_get(v_t_107_, 1);
v___x_110_ = l_String_instHashableRaw_hash(v_start_108_);
v___x_111_ = l_String_instHashableRaw_hash(v_stop_109_);
v___x_112_ = lean_uint64_mix_hash(v___x_110_, v___x_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instHashableRange_hash___boxed(lean_object* v_t_113_){
_start:
{
uint64_t v_res_114_; lean_object* v_r_115_; 
v_res_114_ = l_Lean_Syntax_instHashableRange_hash(v_t_113_);
lean_dec_ref(v_t_113_);
v_r_115_ = lean_box_uint64(v_res_114_);
return v_r_115_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_Range_contains(lean_object* v_r_118_, lean_object* v_pos_119_, uint8_t v_includeStop_120_){
_start:
{
lean_object* v_start_121_; lean_object* v_stop_122_; uint8_t v___x_123_; 
v_start_121_ = lean_ctor_get(v_r_118_, 0);
v_stop_122_ = lean_ctor_get(v_r_118_, 1);
v___x_123_ = lean_nat_dec_le(v_start_121_, v_pos_119_);
if (v___x_123_ == 0)
{
return v___x_123_;
}
else
{
if (v_includeStop_120_ == 0)
{
lean_object* v___x_124_; lean_object* v___x_125_; uint8_t v___x_126_; 
v___x_124_ = lean_unsigned_to_nat(1u);
v___x_125_ = lean_nat_add(v_pos_119_, v___x_124_);
v___x_126_ = lean_nat_dec_le(v___x_125_, v_stop_122_);
lean_dec(v___x_125_);
return v___x_126_;
}
else
{
uint8_t v___x_127_; 
v___x_127_ = lean_nat_dec_le(v_pos_119_, v_stop_122_);
return v___x_127_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_contains___boxed(lean_object* v_r_128_, lean_object* v_pos_129_, lean_object* v_includeStop_130_){
_start:
{
uint8_t v_includeStop_boxed_131_; uint8_t v_res_132_; lean_object* v_r_133_; 
v_includeStop_boxed_131_ = lean_unbox(v_includeStop_130_);
v_res_132_ = l_Lean_Syntax_Range_contains(v_r_128_, v_pos_129_, v_includeStop_boxed_131_);
lean_dec(v_pos_129_);
lean_dec_ref(v_r_128_);
v_r_133_ = lean_box(v_res_132_);
return v_r_133_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_Range_includes(lean_object* v_super_134_, lean_object* v_sub_135_, uint8_t v_includeSuperStop_136_, uint8_t v_includeSubStop_137_){
_start:
{
lean_object* v_start_138_; lean_object* v_stop_139_; lean_object* v_start_140_; lean_object* v_stop_141_; uint8_t v___y_148_; uint8_t v___x_150_; 
v_start_138_ = lean_ctor_get(v_super_134_, 0);
v_stop_139_ = lean_ctor_get(v_super_134_, 1);
v_start_140_ = lean_ctor_get(v_sub_135_, 0);
v_stop_141_ = lean_ctor_get(v_sub_135_, 1);
v___x_150_ = lean_nat_dec_le(v_start_138_, v_start_140_);
if (v___x_150_ == 0)
{
return v___x_150_;
}
else
{
if (v_includeSuperStop_136_ == 0)
{
v___y_148_ = v_includeSuperStop_136_;
goto v___jp_147_;
}
else
{
if (v_includeSubStop_137_ == 0)
{
lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_151_ = lean_unsigned_to_nat(1u);
v___x_152_ = lean_nat_add(v_stop_139_, v___x_151_);
v___x_153_ = lean_nat_dec_le(v_stop_141_, v___x_152_);
lean_dec(v___x_152_);
return v___x_153_;
}
else
{
uint8_t v___x_154_; 
v___x_154_ = 0;
v___y_148_ = v___x_154_;
goto v___jp_147_;
}
}
}
v___jp_142_:
{
if (v_includeSubStop_137_ == 0)
{
uint8_t v___x_143_; 
v___x_143_ = lean_nat_dec_le(v_stop_141_, v_stop_139_);
return v___x_143_;
}
else
{
lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v___x_144_ = lean_unsigned_to_nat(1u);
v___x_145_ = lean_nat_add(v_stop_141_, v___x_144_);
v___x_146_ = lean_nat_dec_le(v___x_145_, v_stop_139_);
lean_dec(v___x_145_);
return v___x_146_;
}
}
v___jp_147_:
{
if (v_includeSuperStop_136_ == 0)
{
goto v___jp_142_;
}
else
{
if (v___y_148_ == 0)
{
uint8_t v___x_149_; 
v___x_149_ = lean_nat_dec_le(v_stop_141_, v_stop_139_);
return v___x_149_;
}
else
{
goto v___jp_142_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_includes___boxed(lean_object* v_super_155_, lean_object* v_sub_156_, lean_object* v_includeSuperStop_157_, lean_object* v_includeSubStop_158_){
_start:
{
uint8_t v_includeSuperStop_boxed_159_; uint8_t v_includeSubStop_boxed_160_; uint8_t v_res_161_; lean_object* v_r_162_; 
v_includeSuperStop_boxed_159_ = lean_unbox(v_includeSuperStop_157_);
v_includeSubStop_boxed_160_ = lean_unbox(v_includeSubStop_158_);
v_res_161_ = l_Lean_Syntax_Range_includes(v_super_155_, v_sub_156_, v_includeSuperStop_boxed_159_, v_includeSubStop_boxed_160_);
lean_dec_ref(v_sub_156_);
lean_dec_ref(v_super_155_);
v_r_162_ = lean_box(v_res_161_);
return v_r_162_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_Range_overlaps(lean_object* v_first_163_, lean_object* v_second_164_, uint8_t v_includeFirstStop_165_, uint8_t v_includeSecondStop_166_){
_start:
{
uint8_t v___y_168_; 
if (v_includeFirstStop_165_ == 0)
{
lean_object* v_start_177_; lean_object* v_stop_178_; lean_object* v___x_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v_start_177_ = lean_ctor_get(v_second_164_, 0);
v_stop_178_ = lean_ctor_get(v_first_163_, 1);
v___x_179_ = lean_unsigned_to_nat(1u);
v___x_180_ = lean_nat_add(v_start_177_, v___x_179_);
v___x_181_ = lean_nat_dec_le(v___x_180_, v_stop_178_);
lean_dec(v___x_180_);
v___y_168_ = v___x_181_;
goto v___jp_167_;
}
else
{
lean_object* v_start_182_; lean_object* v_stop_183_; uint8_t v___x_184_; 
v_start_182_ = lean_ctor_get(v_second_164_, 0);
v_stop_183_ = lean_ctor_get(v_first_163_, 1);
v___x_184_ = lean_nat_dec_le(v_start_182_, v_stop_183_);
v___y_168_ = v___x_184_;
goto v___jp_167_;
}
v___jp_167_:
{
if (v___y_168_ == 0)
{
return v___y_168_;
}
else
{
if (v_includeSecondStop_166_ == 0)
{
lean_object* v_start_169_; lean_object* v_stop_170_; lean_object* v___x_171_; lean_object* v___x_172_; uint8_t v___x_173_; 
v_start_169_ = lean_ctor_get(v_first_163_, 0);
v_stop_170_ = lean_ctor_get(v_second_164_, 1);
v___x_171_ = lean_unsigned_to_nat(1u);
v___x_172_ = lean_nat_add(v_start_169_, v___x_171_);
v___x_173_ = lean_nat_dec_le(v___x_172_, v_stop_170_);
lean_dec(v___x_172_);
return v___x_173_;
}
else
{
lean_object* v_start_174_; lean_object* v_stop_175_; uint8_t v___x_176_; 
v_start_174_ = lean_ctor_get(v_first_163_, 0);
v_stop_175_ = lean_ctor_get(v_second_164_, 1);
v___x_176_ = lean_nat_dec_le(v_start_174_, v_stop_175_);
return v___x_176_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_overlaps___boxed(lean_object* v_first_185_, lean_object* v_second_186_, lean_object* v_includeFirstStop_187_, lean_object* v_includeSecondStop_188_){
_start:
{
uint8_t v_includeFirstStop_boxed_189_; uint8_t v_includeSecondStop_boxed_190_; uint8_t v_res_191_; lean_object* v_r_192_; 
v_includeFirstStop_boxed_189_ = lean_unbox(v_includeFirstStop_187_);
v_includeSecondStop_boxed_190_ = lean_unbox(v_includeSecondStop_188_);
v_res_191_ = l_Lean_Syntax_Range_overlaps(v_first_185_, v_second_186_, v_includeFirstStop_boxed_189_, v_includeSecondStop_boxed_190_);
lean_dec_ref(v_second_186_);
lean_dec_ref(v_first_185_);
v_r_192_ = lean_box(v_res_191_);
return v_r_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_bsize(lean_object* v_r_193_){
_start:
{
lean_object* v_start_194_; lean_object* v_stop_195_; lean_object* v___x_196_; 
v_start_194_ = lean_ctor_get(v_r_193_, 0);
v_stop_195_ = lean_ctor_get(v_r_193_, 1);
v___x_196_ = lean_nat_sub(v_stop_195_, v_start_194_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_bsize___boxed(lean_object* v_r_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l_Lean_Syntax_Range_bsize(v_r_197_);
lean_dec_ref(v_r_197_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_updateTrailing(lean_object* v_trailing_199_, lean_object* v_x_200_){
_start:
{
if (lean_obj_tag(v_x_200_) == 0)
{
lean_object* v_leading_201_; lean_object* v_pos_202_; lean_object* v_endPos_203_; lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_210_; 
v_leading_201_ = lean_ctor_get(v_x_200_, 0);
v_pos_202_ = lean_ctor_get(v_x_200_, 1);
v_endPos_203_ = lean_ctor_get(v_x_200_, 3);
v_isSharedCheck_210_ = !lean_is_exclusive(v_x_200_);
if (v_isSharedCheck_210_ == 0)
{
lean_object* v_unused_211_; 
v_unused_211_ = lean_ctor_get(v_x_200_, 2);
lean_dec(v_unused_211_);
v___x_205_ = v_x_200_;
v_isShared_206_ = v_isSharedCheck_210_;
goto v_resetjp_204_;
}
else
{
lean_inc(v_endPos_203_);
lean_inc(v_pos_202_);
lean_inc(v_leading_201_);
lean_dec(v_x_200_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_210_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v___x_208_; 
if (v_isShared_206_ == 0)
{
lean_ctor_set(v___x_205_, 2, v_trailing_199_);
v___x_208_ = v___x_205_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v_leading_201_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v_pos_202_);
lean_ctor_set(v_reuseFailAlloc_209_, 2, v_trailing_199_);
lean_ctor_set(v_reuseFailAlloc_209_, 3, v_endPos_203_);
v___x_208_ = v_reuseFailAlloc_209_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
return v___x_208_;
}
}
}
else
{
lean_dec_ref(v_trailing_199_);
return v_x_200_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRange_x3f(uint8_t v_canonicalOnly_212_, lean_object* v_info_213_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = l_Lean_SourceInfo_getPos_x3f(v_info_213_, v_canonicalOnly_212_);
if (lean_obj_tag(v___x_214_) == 0)
{
lean_object* v___x_215_; 
v___x_215_ = lean_box(0);
return v___x_215_;
}
else
{
lean_object* v_val_216_; lean_object* v___x_217_; 
v_val_216_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_val_216_);
lean_dec_ref_known(v___x_214_, 1);
v___x_217_ = l_Lean_SourceInfo_getTailPos_x3f(v_info_213_, v_canonicalOnly_212_);
if (lean_obj_tag(v___x_217_) == 0)
{
lean_object* v___x_218_; 
lean_dec(v_val_216_);
v___x_218_ = lean_box(0);
return v___x_218_;
}
else
{
lean_object* v_val_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_227_; 
v_val_219_ = lean_ctor_get(v___x_217_, 0);
v_isSharedCheck_227_ = !lean_is_exclusive(v___x_217_);
if (v_isSharedCheck_227_ == 0)
{
v___x_221_ = v___x_217_;
v_isShared_222_ = v_isSharedCheck_227_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_val_219_);
lean_dec(v___x_217_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_227_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_223_; lean_object* v___x_225_; 
v___x_223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_223_, 0, v_val_216_);
lean_ctor_set(v___x_223_, 1, v_val_219_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 0, v___x_223_);
v___x_225_ = v___x_221_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v___x_223_);
v___x_225_ = v_reuseFailAlloc_226_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
return v___x_225_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRange_x3f___boxed(lean_object* v_canonicalOnly_228_, lean_object* v_info_229_){
_start:
{
uint8_t v_canonicalOnly_boxed_230_; lean_object* v_res_231_; 
v_canonicalOnly_boxed_230_ = lean_unbox(v_canonicalOnly_228_);
v_res_231_ = l_Lean_SourceInfo_getRange_x3f(v_canonicalOnly_boxed_230_, v_info_229_);
lean_dec(v_info_229_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRangeWithTrailing_x3f(uint8_t v_canonicalOnly_232_, lean_object* v_info_233_){
_start:
{
lean_object* v___x_234_; 
v___x_234_ = l_Lean_SourceInfo_getPos_x3f(v_info_233_, v_canonicalOnly_232_);
if (lean_obj_tag(v___x_234_) == 0)
{
lean_object* v___x_235_; 
v___x_235_ = lean_box(0);
return v___x_235_;
}
else
{
lean_object* v_val_236_; lean_object* v___x_237_; 
v_val_236_ = lean_ctor_get(v___x_234_, 0);
lean_inc(v_val_236_);
lean_dec_ref_known(v___x_234_, 1);
v___x_237_ = l_Lean_SourceInfo_getTrailingTailPos_x3f(v_info_233_, v_canonicalOnly_232_);
if (lean_obj_tag(v___x_237_) == 0)
{
lean_object* v___x_238_; 
lean_dec(v_val_236_);
v___x_238_ = lean_box(0);
return v___x_238_;
}
else
{
lean_object* v_val_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_247_; 
v_val_239_ = lean_ctor_get(v___x_237_, 0);
v_isSharedCheck_247_ = !lean_is_exclusive(v___x_237_);
if (v_isSharedCheck_247_ == 0)
{
v___x_241_ = v___x_237_;
v_isShared_242_ = v_isSharedCheck_247_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_val_239_);
lean_dec(v___x_237_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_247_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_243_, 0, v_val_236_);
lean_ctor_set(v___x_243_, 1, v_val_239_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 0, v___x_243_);
v___x_245_ = v___x_241_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_243_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRangeWithTrailing_x3f___boxed(lean_object* v_canonicalOnly_248_, lean_object* v_info_249_){
_start:
{
uint8_t v_canonicalOnly_boxed_250_; lean_object* v_res_251_; 
v_canonicalOnly_boxed_250_ = lean_unbox(v_canonicalOnly_248_);
v_res_251_ = l_Lean_SourceInfo_getRangeWithTrailing_x3f(v_canonicalOnly_boxed_250_, v_info_249_);
lean_dec(v_info_249_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_nonCanonicalSynthetic(lean_object* v_x_252_){
_start:
{
switch(lean_obj_tag(v_x_252_))
{
case 0:
{
lean_object* v_pos_253_; lean_object* v_endPos_254_; uint8_t v___x_255_; lean_object* v___x_256_; 
v_pos_253_ = lean_ctor_get(v_x_252_, 1);
lean_inc(v_pos_253_);
v_endPos_254_ = lean_ctor_get(v_x_252_, 3);
lean_inc(v_endPos_254_);
lean_dec_ref_known(v_x_252_, 4);
v___x_255_ = 0;
v___x_256_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_256_, 0, v_pos_253_);
lean_ctor_set(v___x_256_, 1, v_endPos_254_);
lean_ctor_set_uint8(v___x_256_, sizeof(void*)*2, v___x_255_);
return v___x_256_;
}
case 1:
{
lean_object* v_pos_257_; lean_object* v_endPos_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_266_; 
v_pos_257_ = lean_ctor_get(v_x_252_, 0);
v_endPos_258_ = lean_ctor_get(v_x_252_, 1);
v_isSharedCheck_266_ = !lean_is_exclusive(v_x_252_);
if (v_isSharedCheck_266_ == 0)
{
v___x_260_ = v_x_252_;
v_isShared_261_ = v_isSharedCheck_266_;
goto v_resetjp_259_;
}
else
{
lean_inc(v_endPos_258_);
lean_inc(v_pos_257_);
lean_dec(v_x_252_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_266_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
uint8_t v___x_262_; lean_object* v___x_264_; 
v___x_262_ = 0;
if (v_isShared_261_ == 0)
{
v___x_264_ = v___x_260_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_pos_257_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_endPos_258_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
lean_ctor_set_uint8(v___x_264_, sizeof(void*)*2, v___x_262_);
return v___x_264_;
}
}
}
default: 
{
return v_x_252_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqSourceInfo__lean_beq(lean_object* v_x_267_, lean_object* v_x_268_){
_start:
{
switch(lean_obj_tag(v_x_267_))
{
case 0:
{
if (lean_obj_tag(v_x_268_) == 0)
{
lean_object* v_leading_269_; lean_object* v_pos_270_; lean_object* v_trailing_271_; lean_object* v_endPos_272_; lean_object* v_leading_273_; lean_object* v_pos_274_; lean_object* v_trailing_275_; lean_object* v_endPos_276_; uint8_t v___x_277_; 
v_leading_269_ = lean_ctor_get(v_x_267_, 0);
lean_inc_ref(v_leading_269_);
v_pos_270_ = lean_ctor_get(v_x_267_, 1);
lean_inc(v_pos_270_);
v_trailing_271_ = lean_ctor_get(v_x_267_, 2);
lean_inc_ref(v_trailing_271_);
v_endPos_272_ = lean_ctor_get(v_x_267_, 3);
lean_inc(v_endPos_272_);
lean_dec_ref_known(v_x_267_, 4);
v_leading_273_ = lean_ctor_get(v_x_268_, 0);
lean_inc_ref(v_leading_273_);
v_pos_274_ = lean_ctor_get(v_x_268_, 1);
lean_inc(v_pos_274_);
v_trailing_275_ = lean_ctor_get(v_x_268_, 2);
lean_inc_ref(v_trailing_275_);
v_endPos_276_ = lean_ctor_get(v_x_268_, 3);
lean_inc(v_endPos_276_);
lean_dec_ref_known(v_x_268_, 4);
v___x_277_ = l_Substring_Raw_beq(v_leading_269_, v_leading_273_);
if (v___x_277_ == 0)
{
lean_dec(v_endPos_276_);
lean_dec_ref(v_trailing_275_);
lean_dec(v_pos_274_);
lean_dec(v_endPos_272_);
lean_dec_ref(v_trailing_271_);
lean_dec(v_pos_270_);
return v___x_277_;
}
else
{
uint8_t v_decide_278_; 
v_decide_278_ = lean_nat_dec_eq(v_pos_270_, v_pos_274_);
lean_dec(v_pos_274_);
lean_dec(v_pos_270_);
if (v_decide_278_ == 0)
{
lean_dec(v_endPos_276_);
lean_dec_ref(v_trailing_275_);
lean_dec(v_endPos_272_);
lean_dec_ref(v_trailing_271_);
return v_decide_278_;
}
else
{
uint8_t v___x_279_; 
v___x_279_ = l_Substring_Raw_beq(v_trailing_271_, v_trailing_275_);
if (v___x_279_ == 0)
{
lean_dec(v_endPos_276_);
lean_dec(v_endPos_272_);
return v___x_279_;
}
else
{
uint8_t v_decide_280_; 
v_decide_280_ = lean_nat_dec_eq(v_endPos_272_, v_endPos_276_);
lean_dec(v_endPos_276_);
lean_dec(v_endPos_272_);
return v_decide_280_;
}
}
}
}
else
{
uint8_t v___x_281_; 
lean_dec_ref_known(v_x_267_, 4);
lean_dec(v_x_268_);
v___x_281_ = 0;
return v___x_281_;
}
}
case 1:
{
if (lean_obj_tag(v_x_268_) == 1)
{
lean_object* v_pos_282_; lean_object* v_endPos_283_; uint8_t v_canonical_284_; lean_object* v_pos_285_; lean_object* v_endPos_286_; uint8_t v_canonical_287_; uint8_t v_decide_288_; 
v_pos_282_ = lean_ctor_get(v_x_267_, 0);
lean_inc(v_pos_282_);
v_endPos_283_ = lean_ctor_get(v_x_267_, 1);
lean_inc(v_endPos_283_);
v_canonical_284_ = lean_ctor_get_uint8(v_x_267_, sizeof(void*)*2);
lean_dec_ref_known(v_x_267_, 2);
v_pos_285_ = lean_ctor_get(v_x_268_, 0);
lean_inc(v_pos_285_);
v_endPos_286_ = lean_ctor_get(v_x_268_, 1);
lean_inc(v_endPos_286_);
v_canonical_287_ = lean_ctor_get_uint8(v_x_268_, sizeof(void*)*2);
lean_dec_ref_known(v_x_268_, 2);
v_decide_288_ = lean_nat_dec_eq(v_pos_282_, v_pos_285_);
lean_dec(v_pos_285_);
lean_dec(v_pos_282_);
if (v_decide_288_ == 0)
{
lean_dec(v_endPos_286_);
lean_dec(v_endPos_283_);
return v_decide_288_;
}
else
{
uint8_t v_decide_289_; 
v_decide_289_ = lean_nat_dec_eq(v_endPos_283_, v_endPos_286_);
lean_dec(v_endPos_286_);
lean_dec(v_endPos_283_);
if (v_decide_289_ == 0)
{
return v_decide_289_;
}
else
{
if (v_canonical_287_ == 0)
{
if (v_canonical_284_ == 0)
{
return v_decide_289_;
}
else
{
return v_canonical_287_;
}
}
else
{
return v_canonical_284_;
}
}
}
}
else
{
uint8_t v___x_290_; 
lean_dec_ref_known(v_x_267_, 2);
lean_dec(v_x_268_);
v___x_290_ = 0;
return v___x_290_;
}
}
default: 
{
if (lean_obj_tag(v_x_268_) == 2)
{
uint8_t v___x_291_; 
v___x_291_ = 1;
return v___x_291_;
}
else
{
uint8_t v___x_292_; 
lean_dec(v_x_268_);
v___x_292_ = 0;
return v___x_292_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqSourceInfo__lean_beq___boxed(lean_object* v_x_293_, lean_object* v_x_294_){
_start:
{
uint8_t v_res_295_; lean_object* v_r_296_; 
v_res_295_ = l_Lean_instBEqSourceInfo__lean_beq(v_x_293_, v_x_294_);
v_r_296_ = lean_box(v_res_295_);
return v_r_296_;
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeMissing___redArg(){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeMissing___redArg___boxed(lean_object* v___dummy_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l_Lean_unreachIsNodeMissing___redArg();
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeMissing(lean_object* v_00_u03b2_302_, lean_object* v_a_303_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeAtom___redArg(){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeAtom___redArg___boxed(lean_object* v___dummy_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l_Lean_unreachIsNodeAtom___redArg();
return v_res_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeAtom(lean_object* v_00_u03b2_307_, lean_object* v_info_308_, lean_object* v_val_309_, lean_object* v_a_310_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeAtom___boxed(lean_object* v_00_u03b2_311_, lean_object* v_info_312_, lean_object* v_val_313_, lean_object* v_a_314_){
_start:
{
lean_object* v_res_315_; 
v_res_315_ = l_Lean_unreachIsNodeAtom(v_00_u03b2_311_, v_info_312_, v_val_313_, v_a_314_);
lean_dec_ref(v_val_313_);
lean_dec(v_info_312_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent___redArg(){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent___redArg___boxed(lean_object* v___dummy_317_){
_start:
{
lean_object* v_res_318_; 
v_res_318_ = l_Lean_unreachIsNodeIdent___redArg();
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent(lean_object* v_00_u03b2_319_, lean_object* v_info_320_, lean_object* v_rawVal_321_, lean_object* v_val_322_, lean_object* v_preresolved_323_, lean_object* v_a_324_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent___boxed(lean_object* v_00_u03b2_325_, lean_object* v_info_326_, lean_object* v_rawVal_327_, lean_object* v_val_328_, lean_object* v_preresolved_329_, lean_object* v_a_330_){
_start:
{
lean_object* v_res_331_; 
v_res_331_ = l_Lean_unreachIsNodeIdent(v_00_u03b2_325_, v_info_326_, v_rawVal_327_, v_val_328_, v_preresolved_329_, v_a_330_);
lean_dec(v_preresolved_329_);
lean_dec(v_val_328_);
lean_dec_ref(v_rawVal_327_);
lean_dec(v_info_326_);
return v_res_331_;
}
}
LEAN_EXPORT uint8_t l_Lean_isLitKind(lean_object* v_k_350_){
_start:
{
lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_351_ = ((lean_object*)(l_Lean_isLitKind___closed__1));
v___x_352_ = lean_name_eq(v_k_350_, v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; uint8_t v___x_354_; 
v___x_353_ = ((lean_object*)(l_Lean_isLitKind___closed__3));
v___x_354_ = lean_name_eq(v_k_350_, v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_355_ = ((lean_object*)(l_Lean_isLitKind___closed__5));
v___x_356_ = lean_name_eq(v_k_350_, v___x_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; uint8_t v___x_358_; 
v___x_357_ = ((lean_object*)(l_Lean_isLitKind___closed__7));
v___x_358_ = lean_name_eq(v_k_350_, v___x_357_);
if (v___x_358_ == 0)
{
lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_359_ = ((lean_object*)(l_Lean_isLitKind___closed__9));
v___x_360_ = lean_name_eq(v_k_350_, v___x_359_);
if (v___x_360_ == 0)
{
lean_object* v___x_361_; uint8_t v___x_362_; 
v___x_361_ = ((lean_object*)(l_Lean_isLitKind___closed__11));
v___x_362_ = lean_name_eq(v_k_350_, v___x_361_);
return v___x_362_;
}
else
{
return v___x_360_;
}
}
else
{
return v___x_358_;
}
}
else
{
return v___x_356_;
}
}
else
{
return v___x_354_;
}
}
else
{
return v___x_352_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLitKind___boxed(lean_object* v_k_363_){
_start:
{
uint8_t v_res_364_; lean_object* v_r_365_; 
v_res_364_ = l_Lean_isLitKind(v_k_363_);
lean_dec(v_k_363_);
v_r_365_ = lean_box(v_res_364_);
return v_r_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getKind(lean_object* v_n_366_){
_start:
{
lean_object* v_kind_367_; 
v_kind_367_ = lean_ctor_get(v_n_366_, 1);
lean_inc(v_kind_367_);
return v_kind_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getKind___boxed(lean_object* v_n_368_){
_start:
{
lean_object* v_res_369_; 
v_res_369_ = l_Lean_SyntaxNode_getKind(v_n_368_);
lean_dec(v_n_368_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_withArgs___redArg(lean_object* v_n_370_, lean_object* v_fn_371_){
_start:
{
lean_object* v_args_372_; lean_object* v___x_373_; 
v_args_372_ = lean_ctor_get(v_n_370_, 2);
lean_inc_ref(v_args_372_);
lean_dec(v_n_370_);
v___x_373_ = lean_apply_1(v_fn_371_, v_args_372_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_withArgs(lean_object* v_00_u03b2_374_, lean_object* v_n_375_, lean_object* v_fn_376_){
_start:
{
lean_object* v_args_377_; lean_object* v___x_378_; 
v_args_377_ = lean_ctor_get(v_n_375_, 2);
lean_inc_ref(v_args_377_);
lean_dec(v_n_375_);
v___x_378_ = lean_apply_1(v_fn_376_, v_args_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getNumArgs(lean_object* v_n_379_){
_start:
{
lean_object* v_args_380_; lean_object* v___x_381_; 
v_args_380_ = lean_ctor_get(v_n_379_, 2);
v___x_381_ = lean_array_get_size(v_args_380_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getNumArgs___boxed(lean_object* v_n_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_Lean_SyntaxNode_getNumArgs(v_n_382_);
lean_dec(v_n_382_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArg(lean_object* v_n_384_, lean_object* v_i_385_){
_start:
{
lean_object* v_args_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v_args_386_ = lean_ctor_get(v_n_384_, 2);
v___x_387_ = lean_box(0);
v___x_388_ = lean_array_get_borrowed(v___x_387_, v_args_386_, v_i_385_);
lean_inc(v___x_388_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArg___boxed(lean_object* v_n_389_, lean_object* v_i_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l_Lean_SyntaxNode_getArg(v_n_389_, v_i_390_);
lean_dec(v_i_390_);
lean_dec(v_n_389_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArgs(lean_object* v_n_392_){
_start:
{
lean_object* v_args_393_; 
v_args_393_ = lean_ctor_get(v_n_392_, 2);
lean_inc_ref(v_args_393_);
return v_args_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArgs___boxed(lean_object* v_n_394_){
_start:
{
lean_object* v_res_395_; 
v_res_395_ = l_Lean_SyntaxNode_getArgs(v_n_394_);
lean_dec(v_n_394_);
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_modifyArgs(lean_object* v_n_396_, lean_object* v_fn_397_){
_start:
{
lean_object* v_info_398_; lean_object* v_kind_399_; lean_object* v_args_400_; lean_object* v___x_402_; uint8_t v_isShared_403_; uint8_t v_isSharedCheck_408_; 
v_info_398_ = lean_ctor_get(v_n_396_, 0);
v_kind_399_ = lean_ctor_get(v_n_396_, 1);
v_args_400_ = lean_ctor_get(v_n_396_, 2);
v_isSharedCheck_408_ = !lean_is_exclusive(v_n_396_);
if (v_isSharedCheck_408_ == 0)
{
v___x_402_ = v_n_396_;
v_isShared_403_ = v_isSharedCheck_408_;
goto v_resetjp_401_;
}
else
{
lean_inc(v_args_400_);
lean_inc(v_kind_399_);
lean_inc(v_info_398_);
lean_dec(v_n_396_);
v___x_402_ = lean_box(0);
v_isShared_403_ = v_isSharedCheck_408_;
goto v_resetjp_401_;
}
v_resetjp_401_:
{
lean_object* v___x_404_; lean_object* v___x_406_; 
v___x_404_ = lean_apply_1(v_fn_397_, v_args_400_);
if (v_isShared_403_ == 0)
{
lean_ctor_set(v___x_402_, 2, v___x_404_);
v___x_406_ = v___x_402_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v_info_398_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v_kind_399_);
lean_ctor_set(v_reuseFailAlloc_407_, 2, v___x_404_);
v___x_406_ = v_reuseFailAlloc_407_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
return v___x_406_;
}
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(lean_object* v_x_409_, lean_object* v_x_410_){
_start:
{
if (lean_obj_tag(v_x_409_) == 0)
{
if (lean_obj_tag(v_x_410_) == 0)
{
uint8_t v___x_411_; 
v___x_411_ = 1;
return v___x_411_;
}
else
{
uint8_t v___x_412_; 
v___x_412_ = 0;
return v___x_412_;
}
}
else
{
if (lean_obj_tag(v_x_410_) == 0)
{
uint8_t v___x_413_; 
v___x_413_ = 0;
return v___x_413_;
}
else
{
lean_object* v_val_414_; lean_object* v_val_415_; uint8_t v___x_416_; 
v_val_414_ = lean_ctor_get(v_x_409_, 0);
v_val_415_ = lean_ctor_get(v_x_410_, 0);
v___x_416_ = l_Lean_Syntax_instBEqRange_beq(v_val_414_, v_val_415_);
return v___x_416_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0___boxed(lean_object* v_x_417_, lean_object* v_x_418_){
_start:
{
uint8_t v_res_419_; lean_object* v_r_420_; 
v_res_419_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v_x_417_, v_x_418_);
lean_dec(v_x_418_);
lean_dec(v_x_417_);
v_r_420_ = lean_box(v_res_419_);
return v_r_420_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(lean_object* v_x_421_, lean_object* v_x_422_){
_start:
{
if (lean_obj_tag(v_x_421_) == 0)
{
if (lean_obj_tag(v_x_422_) == 0)
{
uint8_t v___x_423_; 
v___x_423_ = 1;
return v___x_423_;
}
else
{
uint8_t v___x_424_; 
v___x_424_ = 0;
return v___x_424_;
}
}
else
{
if (lean_obj_tag(v_x_422_) == 0)
{
uint8_t v___x_425_; 
v___x_425_ = 0;
return v___x_425_;
}
else
{
lean_object* v_head_426_; lean_object* v_tail_427_; lean_object* v_head_428_; lean_object* v_tail_429_; uint8_t v___x_430_; 
v_head_426_ = lean_ctor_get(v_x_421_, 0);
v_tail_427_ = lean_ctor_get(v_x_421_, 1);
v_head_428_ = lean_ctor_get(v_x_422_, 0);
v_tail_429_ = lean_ctor_get(v_x_422_, 1);
v___x_430_ = l_Lean_Syntax_instBEqPreresolved_beq(v_head_426_, v_head_428_);
if (v___x_430_ == 0)
{
return v___x_430_;
}
else
{
v_x_421_ = v_tail_427_;
v_x_422_ = v_tail_429_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2___boxed(lean_object* v_x_432_, lean_object* v_x_433_){
_start:
{
uint8_t v_res_434_; lean_object* v_r_435_; 
v_res_434_ = l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(v_x_432_, v_x_433_);
lean_dec(v_x_433_);
lean_dec(v_x_432_);
v_r_435_ = lean_box(v_res_434_);
return v_r_435_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEq(lean_object* v_x_436_, lean_object* v_x_437_){
_start:
{
switch(lean_obj_tag(v_x_436_))
{
case 0:
{
if (lean_obj_tag(v_x_437_) == 0)
{
uint8_t v___x_438_; 
v___x_438_ = 1;
return v___x_438_;
}
else
{
uint8_t v___x_439_; 
lean_dec(v_x_437_);
v___x_439_ = 0;
return v___x_439_;
}
}
case 1:
{
if (lean_obj_tag(v_x_437_) == 1)
{
lean_object* v_info_440_; lean_object* v_kind_441_; lean_object* v_args_442_; lean_object* v_info_443_; lean_object* v_kind_444_; lean_object* v_args_445_; uint8_t v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; uint8_t v___x_449_; 
v_info_440_ = lean_ctor_get(v_x_436_, 0);
lean_inc(v_info_440_);
v_kind_441_ = lean_ctor_get(v_x_436_, 1);
lean_inc(v_kind_441_);
v_args_442_ = lean_ctor_get(v_x_436_, 2);
lean_inc_ref(v_args_442_);
lean_dec_ref_known(v_x_436_, 3);
v_info_443_ = lean_ctor_get(v_x_437_, 0);
lean_inc(v_info_443_);
v_kind_444_ = lean_ctor_get(v_x_437_, 1);
lean_inc(v_kind_444_);
v_args_445_ = lean_ctor_get(v_x_437_, 2);
lean_inc_ref(v_args_445_);
lean_dec_ref_known(v_x_437_, 3);
v___x_446_ = 0;
v___x_447_ = l_Lean_SourceInfo_getRange_x3f(v___x_446_, v_info_440_);
lean_dec(v_info_440_);
v___x_448_ = l_Lean_SourceInfo_getRange_x3f(v___x_446_, v_info_443_);
lean_dec(v_info_443_);
v___x_449_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v___x_447_, v___x_448_);
lean_dec(v___x_448_);
lean_dec(v___x_447_);
if (v___x_449_ == 0)
{
lean_dec_ref(v_args_445_);
lean_dec(v_kind_444_);
lean_dec_ref(v_args_442_);
lean_dec(v_kind_441_);
return v___x_449_;
}
else
{
uint8_t v___x_450_; 
v___x_450_ = lean_name_eq(v_kind_441_, v_kind_444_);
lean_dec(v_kind_444_);
lean_dec(v_kind_441_);
if (v___x_450_ == 0)
{
lean_dec_ref(v_args_445_);
lean_dec_ref(v_args_442_);
return v___x_450_;
}
else
{
lean_object* v___x_451_; lean_object* v___x_452_; uint8_t v___x_453_; 
v___x_451_ = lean_array_get_size(v_args_442_);
v___x_452_ = lean_array_get_size(v_args_445_);
v___x_453_ = lean_nat_dec_eq(v___x_451_, v___x_452_);
if (v___x_453_ == 0)
{
lean_dec_ref(v_args_445_);
lean_dec_ref(v_args_442_);
return v___x_453_;
}
else
{
uint8_t v___x_454_; 
v___x_454_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(v_args_442_, v_args_445_, v___x_451_);
lean_dec_ref(v_args_445_);
lean_dec_ref(v_args_442_);
return v___x_454_;
}
}
}
}
else
{
uint8_t v___x_455_; 
lean_dec_ref_known(v_x_436_, 3);
lean_dec(v_x_437_);
v___x_455_ = 0;
return v___x_455_;
}
}
case 2:
{
if (lean_obj_tag(v_x_437_) == 2)
{
lean_object* v_info_456_; lean_object* v_val_457_; lean_object* v_info_458_; lean_object* v_val_459_; uint8_t v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; uint8_t v___x_463_; 
v_info_456_ = lean_ctor_get(v_x_436_, 0);
lean_inc(v_info_456_);
v_val_457_ = lean_ctor_get(v_x_436_, 1);
lean_inc_ref(v_val_457_);
lean_dec_ref_known(v_x_436_, 2);
v_info_458_ = lean_ctor_get(v_x_437_, 0);
lean_inc(v_info_458_);
v_val_459_ = lean_ctor_get(v_x_437_, 1);
lean_inc_ref(v_val_459_);
lean_dec_ref_known(v_x_437_, 2);
v___x_460_ = 0;
v___x_461_ = l_Lean_SourceInfo_getRange_x3f(v___x_460_, v_info_456_);
lean_dec(v_info_456_);
v___x_462_ = l_Lean_SourceInfo_getRange_x3f(v___x_460_, v_info_458_);
lean_dec(v_info_458_);
v___x_463_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v___x_461_, v___x_462_);
lean_dec(v___x_462_);
lean_dec(v___x_461_);
if (v___x_463_ == 0)
{
lean_dec_ref(v_val_459_);
lean_dec_ref(v_val_457_);
return v___x_463_;
}
else
{
uint8_t v___x_464_; 
v___x_464_ = lean_string_dec_eq(v_val_457_, v_val_459_);
lean_dec_ref(v_val_459_);
lean_dec_ref(v_val_457_);
return v___x_464_;
}
}
else
{
uint8_t v___x_465_; 
lean_dec_ref_known(v_x_436_, 2);
lean_dec(v_x_437_);
v___x_465_ = 0;
return v___x_465_;
}
}
default: 
{
if (lean_obj_tag(v_x_437_) == 3)
{
lean_object* v_info_466_; lean_object* v_rawVal_467_; lean_object* v_val_468_; lean_object* v_preresolved_469_; lean_object* v_info_470_; lean_object* v_rawVal_471_; lean_object* v_val_472_; lean_object* v_preresolved_473_; uint8_t v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; uint8_t v___x_477_; 
v_info_466_ = lean_ctor_get(v_x_436_, 0);
lean_inc(v_info_466_);
v_rawVal_467_ = lean_ctor_get(v_x_436_, 1);
lean_inc_ref(v_rawVal_467_);
v_val_468_ = lean_ctor_get(v_x_436_, 2);
lean_inc(v_val_468_);
v_preresolved_469_ = lean_ctor_get(v_x_436_, 3);
lean_inc(v_preresolved_469_);
lean_dec_ref_known(v_x_436_, 4);
v_info_470_ = lean_ctor_get(v_x_437_, 0);
lean_inc(v_info_470_);
v_rawVal_471_ = lean_ctor_get(v_x_437_, 1);
lean_inc_ref(v_rawVal_471_);
v_val_472_ = lean_ctor_get(v_x_437_, 2);
lean_inc(v_val_472_);
v_preresolved_473_ = lean_ctor_get(v_x_437_, 3);
lean_inc(v_preresolved_473_);
lean_dec_ref_known(v_x_437_, 4);
v___x_474_ = 0;
v___x_475_ = l_Lean_SourceInfo_getRange_x3f(v___x_474_, v_info_466_);
lean_dec(v_info_466_);
v___x_476_ = l_Lean_SourceInfo_getRange_x3f(v___x_474_, v_info_470_);
lean_dec(v_info_470_);
v___x_477_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v___x_475_, v___x_476_);
lean_dec(v___x_476_);
lean_dec(v___x_475_);
if (v___x_477_ == 0)
{
lean_dec(v_preresolved_473_);
lean_dec(v_val_472_);
lean_dec_ref(v_rawVal_471_);
lean_dec(v_preresolved_469_);
lean_dec(v_val_468_);
lean_dec_ref(v_rawVal_467_);
return v___x_477_;
}
else
{
uint8_t v___x_478_; 
v___x_478_ = l_Substring_Raw_beq(v_rawVal_467_, v_rawVal_471_);
if (v___x_478_ == 0)
{
lean_dec(v_preresolved_473_);
lean_dec(v_val_472_);
lean_dec(v_preresolved_469_);
lean_dec(v_val_468_);
return v___x_478_;
}
else
{
uint8_t v___x_479_; 
v___x_479_ = lean_name_eq(v_val_468_, v_val_472_);
lean_dec(v_val_472_);
lean_dec(v_val_468_);
if (v___x_479_ == 0)
{
lean_dec(v_preresolved_473_);
lean_dec(v_preresolved_469_);
return v___x_479_;
}
else
{
uint8_t v___x_480_; 
v___x_480_ = l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(v_preresolved_469_, v_preresolved_473_);
lean_dec(v_preresolved_473_);
lean_dec(v_preresolved_469_);
return v___x_480_;
}
}
}
}
else
{
uint8_t v___x_481_; 
lean_dec_ref_known(v_x_436_, 4);
lean_dec(v_x_437_);
v___x_481_ = 0;
return v___x_481_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(lean_object* v_xs_482_, lean_object* v_ys_483_, lean_object* v_x_484_){
_start:
{
lean_object* v_zero_485_; uint8_t v_isZero_486_; 
v_zero_485_ = lean_unsigned_to_nat(0u);
v_isZero_486_ = lean_nat_dec_eq(v_x_484_, v_zero_485_);
if (v_isZero_486_ == 1)
{
lean_dec(v_x_484_);
return v_isZero_486_;
}
else
{
lean_object* v_one_487_; lean_object* v_n_488_; lean_object* v___x_489_; lean_object* v___x_490_; uint8_t v___x_491_; 
v_one_487_ = lean_unsigned_to_nat(1u);
v_n_488_ = lean_nat_sub(v_x_484_, v_one_487_);
lean_dec(v_x_484_);
v___x_489_ = lean_array_fget_borrowed(v_xs_482_, v_n_488_);
v___x_490_ = lean_array_fget_borrowed(v_ys_483_, v_n_488_);
lean_inc(v___x_490_);
lean_inc(v___x_489_);
v___x_491_ = l_Lean_Syntax_structRangeEq(v___x_489_, v___x_490_);
if (v___x_491_ == 0)
{
lean_dec(v_n_488_);
return v___x_491_;
}
else
{
v_x_484_ = v_n_488_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg___boxed(lean_object* v_xs_493_, lean_object* v_ys_494_, lean_object* v_x_495_){
_start:
{
uint8_t v_res_496_; lean_object* v_r_497_; 
v_res_496_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(v_xs_493_, v_ys_494_, v_x_495_);
lean_dec_ref(v_ys_494_);
lean_dec_ref(v_xs_493_);
v_r_497_ = lean_box(v_res_496_);
return v_r_497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEq___boxed(lean_object* v_x_498_, lean_object* v_x_499_){
_start:
{
uint8_t v_res_500_; lean_object* v_r_501_; 
v_res_500_ = l_Lean_Syntax_structRangeEq(v_x_498_, v_x_499_);
v_r_501_ = lean_box(v_res_500_);
return v_r_501_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1(lean_object* v_xs_502_, lean_object* v_ys_503_, lean_object* v_hsz_504_, lean_object* v_x_505_, lean_object* v_x_506_){
_start:
{
uint8_t v___x_507_; 
v___x_507_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(v_xs_502_, v_ys_503_, v_x_505_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___boxed(lean_object* v_xs_508_, lean_object* v_ys_509_, lean_object* v_hsz_510_, lean_object* v_x_511_, lean_object* v_x_512_){
_start:
{
uint8_t v_res_513_; lean_object* v_r_514_; 
v_res_513_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1(v_xs_508_, v_ys_509_, v_hsz_510_, v_x_511_, v_x_512_);
lean_dec_ref(v_ys_509_);
lean_dec_ref(v_xs_508_);
v_r_514_ = lean_box(v_res_513_);
return v_r_514_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0(uint8_t v___x_515_, lean_object* v_x_516_){
_start:
{
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0___boxed(lean_object* v___x_517_, lean_object* v_x_518_){
_start:
{
uint8_t v___x_113__boxed_519_; uint8_t v_res_520_; lean_object* v_r_521_; 
v___x_113__boxed_519_ = lean_unbox(v___x_517_);
v_res_520_ = l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0(v___x_113__boxed_519_, v_x_518_);
v_r_521_ = lean_box(v_res_520_);
return v_r_521_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEqWithTraceReuse(lean_object* v_opts_531_, lean_object* v_stx1_532_, lean_object* v_stx2_533_){
_start:
{
uint8_t v___x_534_; uint8_t v___x_535_; 
lean_inc(v_stx2_533_);
lean_inc(v_stx1_532_);
v___x_534_ = l_Lean_Syntax_structRangeEq(v_stx1_532_, v_stx2_533_);
v___x_535_ = 1;
if (v___x_534_ == 0)
{
lean_object* v_map_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
v_map_536_ = lean_ctor_get(v_opts_531_, 0);
v___x_537_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3));
v___x_538_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_536_, v___x_537_);
if (lean_obj_tag(v___x_538_) == 0)
{
lean_dec(v_stx2_533_);
lean_dec(v_stx1_532_);
return v___x_534_;
}
else
{
lean_object* v_val_539_; 
v_val_539_ = lean_ctor_get(v___x_538_, 0);
lean_inc(v_val_539_);
lean_dec_ref_known(v___x_538_, 1);
if (lean_obj_tag(v_val_539_) == 1)
{
uint8_t v_v_540_; 
v_v_540_ = lean_ctor_get_uint8(v_val_539_, 0);
lean_dec_ref_known(v_val_539_, 0);
if (v_v_540_ == 0)
{
lean_dec(v_stx2_533_);
lean_dec(v_stx1_532_);
return v___x_534_;
}
else
{
lean_object* v___x_541_; lean_object* v___f_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; uint8_t v___x_556_; 
v___x_541_ = lean_box(v___x_534_);
v___f_542_ = lean_alloc_closure((void*)(l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0___boxed), 2, 1);
lean_closure_set(v___f_542_, 0, v___x_541_);
v___x_543_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__4));
v___x_544_ = lean_box(0);
v___x_545_ = l_Lean_Syntax_formatStx(v_stx1_532_, v___x_544_, v___x_535_);
v___x_546_ = l_Std_Format_defWidth;
v___x_547_ = lean_unsigned_to_nat(0u);
v___x_548_ = l_Std_Format_pretty(v___x_545_, v___x_546_, v___x_547_, v___x_547_);
v___x_549_ = lean_string_append(v___x_543_, v___x_548_);
lean_dec_ref(v___x_548_);
v___x_550_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__5));
v___x_551_ = lean_string_append(v___x_549_, v___x_550_);
v___x_552_ = l_Lean_Syntax_formatStx(v_stx2_533_, v___x_544_, v___x_535_);
v___x_553_ = l_Std_Format_pretty(v___x_552_, v___x_546_, v___x_547_, v___x_547_);
v___x_554_ = lean_string_append(v___x_551_, v___x_553_);
lean_dec_ref(v___x_553_);
v___x_555_ = lean_dbg_trace(v___x_554_, v___f_542_);
v___x_556_ = lean_unbox(v___x_555_);
lean_dec(v___x_555_);
return v___x_556_;
}
}
else
{
lean_dec(v_val_539_);
lean_dec(v_stx2_533_);
lean_dec(v_stx1_532_);
return v___x_534_;
}
}
}
else
{
lean_dec(v_stx2_533_);
lean_dec(v_stx1_532_);
return v___x_535_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___boxed(lean_object* v_opts_557_, lean_object* v_stx1_558_, lean_object* v_stx2_559_){
_start:
{
uint8_t v_res_560_; lean_object* v_r_561_; 
v_res_560_ = l_Lean_Syntax_structRangeEqWithTraceReuse(v_opts_557_, v_stx1_558_, v_stx2_559_);
lean_dec_ref(v_opts_557_);
v_r_561_ = lean_box(v_res_560_);
return v_r_561_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_eqWithInfo(lean_object* v_x_562_, lean_object* v_x_563_){
_start:
{
switch(lean_obj_tag(v_x_562_))
{
case 0:
{
if (lean_obj_tag(v_x_563_) == 0)
{
uint8_t v___x_564_; 
v___x_564_ = 1;
return v___x_564_;
}
else
{
uint8_t v___x_565_; 
lean_dec(v_x_563_);
v___x_565_ = 0;
return v___x_565_;
}
}
case 1:
{
if (lean_obj_tag(v_x_563_) == 1)
{
lean_object* v_info_566_; lean_object* v_kind_567_; lean_object* v_args_568_; lean_object* v_info_569_; lean_object* v_kind_570_; lean_object* v_args_571_; uint8_t v___x_572_; 
v_info_566_ = lean_ctor_get(v_x_562_, 0);
lean_inc(v_info_566_);
v_kind_567_ = lean_ctor_get(v_x_562_, 1);
lean_inc(v_kind_567_);
v_args_568_ = lean_ctor_get(v_x_562_, 2);
lean_inc_ref(v_args_568_);
lean_dec_ref_known(v_x_562_, 3);
v_info_569_ = lean_ctor_get(v_x_563_, 0);
lean_inc(v_info_569_);
v_kind_570_ = lean_ctor_get(v_x_563_, 1);
lean_inc(v_kind_570_);
v_args_571_ = lean_ctor_get(v_x_563_, 2);
lean_inc_ref(v_args_571_);
lean_dec_ref_known(v_x_563_, 3);
v___x_572_ = l_Lean_instBEqSourceInfo__lean_beq(v_info_566_, v_info_569_);
if (v___x_572_ == 0)
{
lean_dec_ref(v_args_571_);
lean_dec(v_kind_570_);
lean_dec_ref(v_args_568_);
lean_dec(v_kind_567_);
return v___x_572_;
}
else
{
uint8_t v___x_573_; 
v___x_573_ = lean_name_eq(v_kind_567_, v_kind_570_);
lean_dec(v_kind_570_);
lean_dec(v_kind_567_);
if (v___x_573_ == 0)
{
lean_dec_ref(v_args_571_);
lean_dec_ref(v_args_568_);
return v___x_573_;
}
else
{
lean_object* v___x_574_; lean_object* v___x_575_; uint8_t v___x_576_; 
v___x_574_ = lean_array_get_size(v_args_568_);
v___x_575_ = lean_array_get_size(v_args_571_);
v___x_576_ = lean_nat_dec_eq(v___x_574_, v___x_575_);
if (v___x_576_ == 0)
{
lean_dec_ref(v_args_571_);
lean_dec_ref(v_args_568_);
return v___x_576_;
}
else
{
uint8_t v___x_577_; 
v___x_577_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(v_args_568_, v_args_571_, v___x_574_);
lean_dec_ref(v_args_571_);
lean_dec_ref(v_args_568_);
return v___x_577_;
}
}
}
}
else
{
uint8_t v___x_578_; 
lean_dec_ref_known(v_x_562_, 3);
lean_dec(v_x_563_);
v___x_578_ = 0;
return v___x_578_;
}
}
case 2:
{
if (lean_obj_tag(v_x_563_) == 2)
{
lean_object* v_info_579_; lean_object* v_val_580_; lean_object* v_info_581_; lean_object* v_val_582_; uint8_t v___x_583_; 
v_info_579_ = lean_ctor_get(v_x_562_, 0);
lean_inc(v_info_579_);
v_val_580_ = lean_ctor_get(v_x_562_, 1);
lean_inc_ref(v_val_580_);
lean_dec_ref_known(v_x_562_, 2);
v_info_581_ = lean_ctor_get(v_x_563_, 0);
lean_inc(v_info_581_);
v_val_582_ = lean_ctor_get(v_x_563_, 1);
lean_inc_ref(v_val_582_);
lean_dec_ref_known(v_x_563_, 2);
v___x_583_ = l_Lean_instBEqSourceInfo__lean_beq(v_info_579_, v_info_581_);
if (v___x_583_ == 0)
{
lean_dec_ref(v_val_582_);
lean_dec_ref(v_val_580_);
return v___x_583_;
}
else
{
uint8_t v___x_584_; 
v___x_584_ = lean_string_dec_eq(v_val_580_, v_val_582_);
lean_dec_ref(v_val_582_);
lean_dec_ref(v_val_580_);
return v___x_584_;
}
}
else
{
uint8_t v___x_585_; 
lean_dec_ref_known(v_x_562_, 2);
lean_dec(v_x_563_);
v___x_585_ = 0;
return v___x_585_;
}
}
default: 
{
if (lean_obj_tag(v_x_563_) == 3)
{
lean_object* v_info_586_; lean_object* v_rawVal_587_; lean_object* v_val_588_; lean_object* v_preresolved_589_; lean_object* v_info_590_; lean_object* v_rawVal_591_; lean_object* v_val_592_; lean_object* v_preresolved_593_; uint8_t v___x_594_; 
v_info_586_ = lean_ctor_get(v_x_562_, 0);
lean_inc(v_info_586_);
v_rawVal_587_ = lean_ctor_get(v_x_562_, 1);
lean_inc_ref(v_rawVal_587_);
v_val_588_ = lean_ctor_get(v_x_562_, 2);
lean_inc(v_val_588_);
v_preresolved_589_ = lean_ctor_get(v_x_562_, 3);
lean_inc(v_preresolved_589_);
lean_dec_ref_known(v_x_562_, 4);
v_info_590_ = lean_ctor_get(v_x_563_, 0);
lean_inc(v_info_590_);
v_rawVal_591_ = lean_ctor_get(v_x_563_, 1);
lean_inc_ref(v_rawVal_591_);
v_val_592_ = lean_ctor_get(v_x_563_, 2);
lean_inc(v_val_592_);
v_preresolved_593_ = lean_ctor_get(v_x_563_, 3);
lean_inc(v_preresolved_593_);
lean_dec_ref_known(v_x_563_, 4);
v___x_594_ = l_Lean_instBEqSourceInfo__lean_beq(v_info_586_, v_info_590_);
if (v___x_594_ == 0)
{
lean_dec(v_preresolved_593_);
lean_dec(v_val_592_);
lean_dec_ref(v_rawVal_591_);
lean_dec(v_preresolved_589_);
lean_dec(v_val_588_);
lean_dec_ref(v_rawVal_587_);
return v___x_594_;
}
else
{
uint8_t v___x_595_; 
v___x_595_ = l_Substring_Raw_beq(v_rawVal_587_, v_rawVal_591_);
if (v___x_595_ == 0)
{
lean_dec(v_preresolved_593_);
lean_dec(v_val_592_);
lean_dec(v_preresolved_589_);
lean_dec(v_val_588_);
return v___x_595_;
}
else
{
uint8_t v___x_596_; 
v___x_596_ = lean_name_eq(v_val_588_, v_val_592_);
lean_dec(v_val_592_);
lean_dec(v_val_588_);
if (v___x_596_ == 0)
{
lean_dec(v_preresolved_593_);
lean_dec(v_preresolved_589_);
return v___x_596_;
}
else
{
uint8_t v___x_597_; 
v___x_597_ = l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(v_preresolved_589_, v_preresolved_593_);
lean_dec(v_preresolved_593_);
lean_dec(v_preresolved_589_);
return v___x_597_;
}
}
}
}
else
{
uint8_t v___x_598_; 
lean_dec_ref_known(v_x_562_, 4);
lean_dec(v_x_563_);
v___x_598_ = 0;
return v___x_598_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(lean_object* v_xs_599_, lean_object* v_ys_600_, lean_object* v_x_601_){
_start:
{
lean_object* v_zero_602_; uint8_t v_isZero_603_; 
v_zero_602_ = lean_unsigned_to_nat(0u);
v_isZero_603_ = lean_nat_dec_eq(v_x_601_, v_zero_602_);
if (v_isZero_603_ == 1)
{
lean_dec(v_x_601_);
return v_isZero_603_;
}
else
{
lean_object* v_one_604_; lean_object* v_n_605_; lean_object* v___x_606_; lean_object* v___x_607_; uint8_t v___x_608_; 
v_one_604_ = lean_unsigned_to_nat(1u);
v_n_605_ = lean_nat_sub(v_x_601_, v_one_604_);
lean_dec(v_x_601_);
v___x_606_ = lean_array_fget_borrowed(v_xs_599_, v_n_605_);
v___x_607_ = lean_array_fget_borrowed(v_ys_600_, v_n_605_);
lean_inc(v___x_607_);
lean_inc(v___x_606_);
v___x_608_ = l_Lean_Syntax_eqWithInfo(v___x_606_, v___x_607_);
if (v___x_608_ == 0)
{
lean_dec(v_n_605_);
return v___x_608_;
}
else
{
v_x_601_ = v_n_605_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg___boxed(lean_object* v_xs_610_, lean_object* v_ys_611_, lean_object* v_x_612_){
_start:
{
uint8_t v_res_613_; lean_object* v_r_614_; 
v_res_613_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(v_xs_610_, v_ys_611_, v_x_612_);
lean_dec_ref(v_ys_611_);
lean_dec_ref(v_xs_610_);
v_r_614_ = lean_box(v_res_613_);
return v_r_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_eqWithInfo___boxed(lean_object* v_x_615_, lean_object* v_x_616_){
_start:
{
uint8_t v_res_617_; lean_object* v_r_618_; 
v_res_617_ = l_Lean_Syntax_eqWithInfo(v_x_615_, v_x_616_);
v_r_618_ = lean_box(v_res_617_);
return v_r_618_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0(lean_object* v_xs_619_, lean_object* v_ys_620_, lean_object* v_hsz_621_, lean_object* v_x_622_, lean_object* v_x_623_){
_start:
{
uint8_t v___x_624_; 
v___x_624_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(v_xs_619_, v_ys_620_, v_x_622_);
return v___x_624_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___boxed(lean_object* v_xs_625_, lean_object* v_ys_626_, lean_object* v_hsz_627_, lean_object* v_x_628_, lean_object* v_x_629_){
_start:
{
uint8_t v_res_630_; lean_object* v_r_631_; 
v_res_630_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0(v_xs_625_, v_ys_626_, v_hsz_627_, v_x_628_, v_x_629_);
lean_dec_ref(v_ys_626_);
lean_dec_ref(v_xs_625_);
v_r_631_ = lean_box(v_res_630_);
return v_r_631_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_eqWithInfoAndTraceReuse(lean_object* v_opts_632_, lean_object* v_stx1_633_, lean_object* v_stx2_634_){
_start:
{
uint8_t v___x_635_; uint8_t v___x_636_; 
lean_inc(v_stx2_634_);
lean_inc(v_stx1_633_);
v___x_635_ = l_Lean_Syntax_eqWithInfo(v_stx1_633_, v_stx2_634_);
v___x_636_ = 1;
if (v___x_635_ == 0)
{
lean_object* v_map_637_; lean_object* v___x_638_; lean_object* v___x_639_; 
v_map_637_ = lean_ctor_get(v_opts_632_, 0);
v___x_638_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3));
v___x_639_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_637_, v___x_638_);
if (lean_obj_tag(v___x_639_) == 0)
{
lean_dec(v_stx2_634_);
lean_dec(v_stx1_633_);
return v___x_635_;
}
else
{
lean_object* v_val_640_; 
v_val_640_ = lean_ctor_get(v___x_639_, 0);
lean_inc(v_val_640_);
lean_dec_ref_known(v___x_639_, 1);
if (lean_obj_tag(v_val_640_) == 1)
{
uint8_t v_v_641_; 
v_v_641_ = lean_ctor_get_uint8(v_val_640_, 0);
lean_dec_ref_known(v_val_640_, 0);
if (v_v_641_ == 0)
{
lean_dec(v_stx2_634_);
lean_dec(v_stx1_633_);
return v___x_635_;
}
else
{
lean_object* v___x_642_; lean_object* v___f_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; uint8_t v___x_657_; 
v___x_642_ = lean_box(v___x_635_);
v___f_643_ = lean_alloc_closure((void*)(l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0___boxed), 2, 1);
lean_closure_set(v___f_643_, 0, v___x_642_);
v___x_644_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__4));
v___x_645_ = lean_box(0);
v___x_646_ = l_Lean_Syntax_formatStx(v_stx1_633_, v___x_645_, v___x_636_);
v___x_647_ = l_Std_Format_defWidth;
v___x_648_ = lean_unsigned_to_nat(0u);
v___x_649_ = l_Std_Format_pretty(v___x_646_, v___x_647_, v___x_648_, v___x_648_);
v___x_650_ = lean_string_append(v___x_644_, v___x_649_);
lean_dec_ref(v___x_649_);
v___x_651_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__5));
v___x_652_ = lean_string_append(v___x_650_, v___x_651_);
v___x_653_ = l_Lean_Syntax_formatStx(v_stx2_634_, v___x_645_, v___x_636_);
v___x_654_ = l_Std_Format_pretty(v___x_653_, v___x_647_, v___x_648_, v___x_648_);
v___x_655_ = lean_string_append(v___x_652_, v___x_654_);
lean_dec_ref(v___x_654_);
v___x_656_ = lean_dbg_trace(v___x_655_, v___f_643_);
v___x_657_ = lean_unbox(v___x_656_);
lean_dec(v___x_656_);
return v___x_657_;
}
}
else
{
lean_dec(v_val_640_);
lean_dec(v_stx2_634_);
lean_dec(v_stx1_633_);
return v___x_635_;
}
}
}
else
{
lean_dec(v_stx2_634_);
lean_dec(v_stx1_633_);
return v___x_636_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_eqWithInfoAndTraceReuse___boxed(lean_object* v_opts_658_, lean_object* v_stx1_659_, lean_object* v_stx2_660_){
_start:
{
uint8_t v_res_661_; lean_object* v_r_662_; 
v_res_661_ = l_Lean_Syntax_eqWithInfoAndTraceReuse(v_opts_658_, v_stx1_659_, v_stx2_660_);
lean_dec_ref(v_opts_658_);
v_r_662_ = lean_box(v_res_661_);
return v_r_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAtomVal(lean_object* v_x_664_){
_start:
{
if (lean_obj_tag(v_x_664_) == 2)
{
lean_object* v_val_665_; 
v_val_665_ = lean_ctor_get(v_x_664_, 1);
lean_inc_ref(v_val_665_);
return v_val_665_;
}
else
{
lean_object* v___x_666_; 
v___x_666_ = ((lean_object*)(l_Lean_Syntax_getAtomVal___closed__0));
return v___x_666_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAtomVal___boxed(lean_object* v_x_667_){
_start:
{
lean_object* v_res_668_; 
v_res_668_ = l_Lean_Syntax_getAtomVal(v_x_667_);
lean_dec(v_x_667_);
return v_res_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setAtomVal(lean_object* v_x_669_, lean_object* v_x_670_){
_start:
{
if (lean_obj_tag(v_x_669_) == 2)
{
lean_object* v_info_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_678_; 
v_info_671_ = lean_ctor_get(v_x_669_, 0);
v_isSharedCheck_678_ = !lean_is_exclusive(v_x_669_);
if (v_isSharedCheck_678_ == 0)
{
lean_object* v_unused_679_; 
v_unused_679_ = lean_ctor_get(v_x_669_, 1);
lean_dec(v_unused_679_);
v___x_673_ = v_x_669_;
v_isShared_674_ = v_isSharedCheck_678_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_info_671_);
lean_dec(v_x_669_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_678_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
lean_object* v___x_676_; 
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 1, v_x_670_);
v___x_676_ = v___x_673_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v_info_671_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v_x_670_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
}
else
{
lean_dec_ref(v_x_670_);
return v_x_669_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNode___redArg(lean_object* v_stx_680_, lean_object* v_hyes_681_, lean_object* v_hno_682_){
_start:
{
if (lean_obj_tag(v_stx_680_) == 1)
{
lean_object* v___x_683_; 
lean_dec(v_hno_682_);
v___x_683_ = lean_apply_1(v_hyes_681_, v_stx_680_);
return v___x_683_;
}
else
{
lean_object* v___x_684_; lean_object* v___x_685_; 
lean_dec(v_hyes_681_);
lean_dec(v_stx_680_);
v___x_684_ = lean_box(0);
v___x_685_ = lean_apply_1(v_hno_682_, v___x_684_);
return v___x_685_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNode(lean_object* v_00_u03b2_686_, lean_object* v_stx_687_, lean_object* v_hyes_688_, lean_object* v_hno_689_){
_start:
{
if (lean_obj_tag(v_stx_687_) == 1)
{
lean_object* v___x_690_; 
lean_dec(v_hno_689_);
v___x_690_ = lean_apply_1(v_hyes_688_, v_stx_687_);
return v___x_690_;
}
else
{
lean_object* v___x_691_; lean_object* v___x_692_; 
lean_dec(v_hyes_688_);
lean_dec(v_stx_687_);
v___x_691_ = lean_box(0);
v___x_692_ = lean_apply_1(v_hno_689_, v___x_691_);
return v___x_692_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___redArg(lean_object* v_stx_693_, lean_object* v_kind_694_, lean_object* v_hyes_695_, lean_object* v_hno_696_){
_start:
{
if (lean_obj_tag(v_stx_693_) == 1)
{
lean_object* v_kind_697_; uint8_t v___x_698_; 
v_kind_697_ = lean_ctor_get(v_stx_693_, 1);
v___x_698_ = lean_name_eq(v_kind_697_, v_kind_694_);
if (v___x_698_ == 0)
{
lean_object* v___x_699_; lean_object* v___x_700_; 
lean_dec_ref_known(v_stx_693_, 3);
lean_dec(v_hyes_695_);
v___x_699_ = lean_box(0);
v___x_700_ = lean_apply_1(v_hno_696_, v___x_699_);
return v___x_700_;
}
else
{
lean_object* v___x_701_; 
lean_dec(v_hno_696_);
v___x_701_ = lean_apply_1(v_hyes_695_, v_stx_693_);
return v___x_701_;
}
}
else
{
lean_object* v___x_702_; lean_object* v___x_703_; 
lean_dec(v_hyes_695_);
lean_dec(v_stx_693_);
v___x_702_ = lean_box(0);
v___x_703_ = lean_apply_1(v_hno_696_, v___x_702_);
return v___x_703_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___redArg___boxed(lean_object* v_stx_704_, lean_object* v_kind_705_, lean_object* v_hyes_706_, lean_object* v_hno_707_){
_start:
{
lean_object* v_res_708_; 
v_res_708_ = l_Lean_Syntax_ifNodeKind___redArg(v_stx_704_, v_kind_705_, v_hyes_706_, v_hno_707_);
lean_dec(v_kind_705_);
return v_res_708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind(lean_object* v_00_u03b2_709_, lean_object* v_stx_710_, lean_object* v_kind_711_, lean_object* v_hyes_712_, lean_object* v_hno_713_){
_start:
{
if (lean_obj_tag(v_stx_710_) == 1)
{
lean_object* v_kind_714_; uint8_t v___x_715_; 
v_kind_714_ = lean_ctor_get(v_stx_710_, 1);
v___x_715_ = lean_name_eq(v_kind_714_, v_kind_711_);
if (v___x_715_ == 0)
{
lean_object* v___x_716_; lean_object* v___x_717_; 
lean_dec_ref_known(v_stx_710_, 3);
lean_dec(v_hyes_712_);
v___x_716_ = lean_box(0);
v___x_717_ = lean_apply_1(v_hno_713_, v___x_716_);
return v___x_717_;
}
else
{
lean_object* v___x_718_; 
lean_dec(v_hno_713_);
v___x_718_ = lean_apply_1(v_hyes_712_, v_stx_710_);
return v___x_718_;
}
}
else
{
lean_object* v___x_719_; lean_object* v___x_720_; 
lean_dec(v_hyes_712_);
lean_dec(v_stx_710_);
v___x_719_ = lean_box(0);
v___x_720_ = lean_apply_1(v_hno_713_, v___x_719_);
return v___x_720_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___boxed(lean_object* v_00_u03b2_721_, lean_object* v_stx_722_, lean_object* v_kind_723_, lean_object* v_hyes_724_, lean_object* v_hno_725_){
_start:
{
lean_object* v_res_726_; 
v_res_726_ = l_Lean_Syntax_ifNodeKind(v_00_u03b2_721_, v_stx_722_, v_kind_723_, v_hyes_724_, v_hno_725_);
lean_dec(v_kind_723_);
return v_res_726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_asNode(lean_object* v_x_736_){
_start:
{
if (lean_obj_tag(v_x_736_) == 1)
{
lean_inc_ref(v_x_736_);
return v_x_736_;
}
else
{
lean_object* v___x_737_; 
v___x_737_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__3));
return v___x_737_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_asNode___boxed(lean_object* v_x_738_){
_start:
{
lean_object* v_res_739_; 
v_res_739_ = l_Lean_Syntax_asNode(v_x_738_);
lean_dec(v_x_738_);
return v_res_739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getIdAt(lean_object* v_stx_740_, lean_object* v_i_741_){
_start:
{
lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_742_ = l_Lean_Syntax_getArg(v_stx_740_, v_i_741_);
v___x_743_ = l_Lean_Syntax_getId(v___x_742_);
lean_dec(v___x_742_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getIdAt___boxed(lean_object* v_stx_744_, lean_object* v_i_745_){
_start:
{
lean_object* v_res_746_; 
v_res_746_ = l_Lean_Syntax_getIdAt(v_stx_744_, v_i_745_);
lean_dec(v_i_745_);
lean_dec(v_stx_744_);
return v_res_746_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_hasIdent(lean_object* v_id_747_, lean_object* v_x_748_){
_start:
{
switch(lean_obj_tag(v_x_748_))
{
case 3:
{
lean_object* v_val_749_; uint8_t v___x_750_; 
v_val_749_ = lean_ctor_get(v_x_748_, 2);
v___x_750_ = lean_name_eq(v_id_747_, v_val_749_);
return v___x_750_;
}
case 1:
{
lean_object* v_args_751_; lean_object* v___x_752_; lean_object* v___x_753_; uint8_t v___x_754_; 
v_args_751_ = lean_ctor_get(v_x_748_, 2);
v___x_752_ = lean_unsigned_to_nat(0u);
v___x_753_ = lean_array_get_size(v_args_751_);
v___x_754_ = lean_nat_dec_lt(v___x_752_, v___x_753_);
if (v___x_754_ == 0)
{
return v___x_754_;
}
else
{
if (v___x_754_ == 0)
{
return v___x_754_;
}
else
{
size_t v___x_755_; size_t v___x_756_; uint8_t v___x_757_; 
v___x_755_ = ((size_t)0ULL);
v___x_756_ = lean_usize_of_nat(v___x_753_);
v___x_757_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0(v_id_747_, v_args_751_, v___x_755_, v___x_756_);
return v___x_757_;
}
}
}
default: 
{
uint8_t v___x_758_; 
v___x_758_ = 0;
return v___x_758_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0(lean_object* v_id_759_, lean_object* v_as_760_, size_t v_i_761_, size_t v_stop_762_){
_start:
{
uint8_t v___x_763_; 
v___x_763_ = lean_usize_dec_eq(v_i_761_, v_stop_762_);
if (v___x_763_ == 0)
{
lean_object* v___x_764_; uint8_t v___x_765_; 
v___x_764_ = lean_array_uget_borrowed(v_as_760_, v_i_761_);
v___x_765_ = l_Lean_Syntax_hasIdent(v_id_759_, v___x_764_);
if (v___x_765_ == 0)
{
size_t v___x_766_; size_t v___x_767_; 
v___x_766_ = ((size_t)1ULL);
v___x_767_ = lean_usize_add(v_i_761_, v___x_766_);
v_i_761_ = v___x_767_;
goto _start;
}
else
{
return v___x_765_;
}
}
else
{
uint8_t v___x_769_; 
v___x_769_ = 0;
return v___x_769_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0___boxed(lean_object* v_id_770_, lean_object* v_as_771_, lean_object* v_i_772_, lean_object* v_stop_773_){
_start:
{
size_t v_i_boxed_774_; size_t v_stop_boxed_775_; uint8_t v_res_776_; lean_object* v_r_777_; 
v_i_boxed_774_ = lean_unbox_usize(v_i_772_);
lean_dec(v_i_772_);
v_stop_boxed_775_ = lean_unbox_usize(v_stop_773_);
lean_dec(v_stop_773_);
v_res_776_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0(v_id_770_, v_as_771_, v_i_boxed_774_, v_stop_boxed_775_);
lean_dec_ref(v_as_771_);
lean_dec(v_id_770_);
v_r_777_ = lean_box(v_res_776_);
return v_r_777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_hasIdent___boxed(lean_object* v_id_778_, lean_object* v_x_779_){
_start:
{
uint8_t v_res_780_; lean_object* v_r_781_; 
v_res_780_ = l_Lean_Syntax_hasIdent(v_id_778_, v_x_779_);
lean_dec(v_x_779_);
lean_dec(v_id_778_);
v_r_781_ = lean_box(v_res_780_);
return v_r_781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArgs(lean_object* v_stx_782_, lean_object* v_fn_783_){
_start:
{
if (lean_obj_tag(v_stx_782_) == 1)
{
lean_object* v_info_784_; lean_object* v_kind_785_; lean_object* v_args_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_794_; 
v_info_784_ = lean_ctor_get(v_stx_782_, 0);
v_kind_785_ = lean_ctor_get(v_stx_782_, 1);
v_args_786_ = lean_ctor_get(v_stx_782_, 2);
v_isSharedCheck_794_ = !lean_is_exclusive(v_stx_782_);
if (v_isSharedCheck_794_ == 0)
{
v___x_788_ = v_stx_782_;
v_isShared_789_ = v_isSharedCheck_794_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_args_786_);
lean_inc(v_kind_785_);
lean_inc(v_info_784_);
lean_dec(v_stx_782_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_794_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
lean_object* v___x_790_; lean_object* v___x_792_; 
v___x_790_ = lean_apply_1(v_fn_783_, v_args_786_);
if (v_isShared_789_ == 0)
{
lean_ctor_set(v___x_788_, 2, v___x_790_);
v___x_792_ = v___x_788_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_info_784_);
lean_ctor_set(v_reuseFailAlloc_793_, 1, v_kind_785_);
lean_ctor_set(v_reuseFailAlloc_793_, 2, v___x_790_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
else
{
lean_dec_ref(v_fn_783_);
return v_stx_782_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArg(lean_object* v_stx_795_, lean_object* v_i_796_, lean_object* v_fn_797_){
_start:
{
if (lean_obj_tag(v_stx_795_) == 1)
{
lean_object* v_info_798_; lean_object* v_kind_799_; lean_object* v_args_800_; lean_object* v___x_801_; uint8_t v___x_802_; 
v_info_798_ = lean_ctor_get(v_stx_795_, 0);
v_kind_799_ = lean_ctor_get(v_stx_795_, 1);
v_args_800_ = lean_ctor_get(v_stx_795_, 2);
v___x_801_ = lean_array_get_size(v_args_800_);
v___x_802_ = lean_nat_dec_lt(v_i_796_, v___x_801_);
if (v___x_802_ == 0)
{
lean_dec_ref(v_fn_797_);
return v_stx_795_;
}
else
{
lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_814_; 
lean_inc_ref(v_args_800_);
lean_inc(v_kind_799_);
lean_inc(v_info_798_);
v_isSharedCheck_814_ = !lean_is_exclusive(v_stx_795_);
if (v_isSharedCheck_814_ == 0)
{
lean_object* v_unused_815_; lean_object* v_unused_816_; lean_object* v_unused_817_; 
v_unused_815_ = lean_ctor_get(v_stx_795_, 2);
lean_dec(v_unused_815_);
v_unused_816_ = lean_ctor_get(v_stx_795_, 1);
lean_dec(v_unused_816_);
v_unused_817_ = lean_ctor_get(v_stx_795_, 0);
lean_dec(v_unused_817_);
v___x_804_ = v_stx_795_;
v_isShared_805_ = v_isSharedCheck_814_;
goto v_resetjp_803_;
}
else
{
lean_dec(v_stx_795_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_814_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v_v_806_; lean_object* v___x_807_; lean_object* v_xs_x27_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_812_; 
v_v_806_ = lean_array_fget(v_args_800_, v_i_796_);
v___x_807_ = lean_box(0);
v_xs_x27_808_ = lean_array_fset(v_args_800_, v_i_796_, v___x_807_);
v___x_809_ = lean_apply_1(v_fn_797_, v_v_806_);
v___x_810_ = lean_array_fset(v_xs_x27_808_, v_i_796_, v___x_809_);
if (v_isShared_805_ == 0)
{
lean_ctor_set(v___x_804_, 2, v___x_810_);
v___x_812_ = v___x_804_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v_info_798_);
lean_ctor_set(v_reuseFailAlloc_813_, 1, v_kind_799_);
lean_ctor_set(v_reuseFailAlloc_813_, 2, v___x_810_);
v___x_812_ = v_reuseFailAlloc_813_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
return v___x_812_;
}
}
}
}
else
{
lean_dec_ref(v_fn_797_);
return v_stx_795_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArg___boxed(lean_object* v_stx_818_, lean_object* v_i_819_, lean_object* v_fn_820_){
_start:
{
lean_object* v_res_821_; 
v_res_821_ = l_Lean_Syntax_modifyArg(v_stx_818_, v_i_819_, v_fn_820_);
lean_dec(v_i_819_);
return v_res_821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__0(lean_object* v_info_822_, lean_object* v_kind_823_, lean_object* v_toPure_824_, lean_object* v_____do__lift_825_){
_start:
{
lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_826_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_826_, 0, v_info_822_);
lean_ctor_set(v___x_826_, 1, v_kind_823_);
lean_ctor_set(v___x_826_, 2, v_____do__lift_825_);
v___x_827_ = lean_apply_2(v_toPure_824_, lean_box(0), v___x_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__2(lean_object* v_toPure_828_, lean_object* v_x_829_, lean_object* v_o_830_){
_start:
{
if (lean_obj_tag(v_o_830_) == 0)
{
lean_object* v___x_831_; 
v___x_831_ = lean_apply_2(v_toPure_828_, lean_box(0), v_x_829_);
return v___x_831_;
}
else
{
lean_object* v_val_832_; lean_object* v___x_833_; 
lean_dec(v_x_829_);
v_val_832_ = lean_ctor_get(v_o_830_, 0);
lean_inc(v_val_832_);
lean_dec_ref_known(v_o_830_, 1);
v___x_833_ = lean_apply_2(v_toPure_828_, lean_box(0), v_val_832_);
return v___x_833_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg(lean_object* v_inst_834_, lean_object* v_fn_835_, lean_object* v_x_836_){
_start:
{
if (lean_obj_tag(v_x_836_) == 1)
{
lean_object* v_toApplicative_837_; lean_object* v_toBind_838_; lean_object* v_toPure_839_; lean_object* v_info_840_; lean_object* v_kind_841_; lean_object* v_args_842_; lean_object* v___f_843_; lean_object* v___f_844_; lean_object* v___x_845_; lean_object* v___x_846_; 
v_toApplicative_837_ = lean_ctor_get(v_inst_834_, 0);
v_toBind_838_ = lean_ctor_get(v_inst_834_, 1);
lean_inc_n(v_toBind_838_, 2);
v_toPure_839_ = lean_ctor_get(v_toApplicative_837_, 1);
lean_inc_n(v_toPure_839_, 2);
v_info_840_ = lean_ctor_get(v_x_836_, 0);
v_kind_841_ = lean_ctor_get(v_x_836_, 1);
v_args_842_ = lean_ctor_get(v_x_836_, 2);
lean_inc(v_kind_841_);
lean_inc(v_info_840_);
v___f_843_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_843_, 0, v_info_840_);
lean_closure_set(v___f_843_, 1, v_kind_841_);
lean_closure_set(v___f_843_, 2, v_toPure_839_);
lean_inc_ref(v_args_842_);
lean_inc(v_fn_835_);
v___f_844_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg___lam__1), 7, 6);
lean_closure_set(v___f_844_, 0, v_inst_834_);
lean_closure_set(v___f_844_, 1, v_fn_835_);
lean_closure_set(v___f_844_, 2, v_args_842_);
lean_closure_set(v___f_844_, 3, v_toBind_838_);
lean_closure_set(v___f_844_, 4, v___f_843_);
lean_closure_set(v___f_844_, 5, v_toPure_839_);
v___x_845_ = lean_apply_1(v_fn_835_, v_x_836_);
v___x_846_ = lean_apply_4(v_toBind_838_, lean_box(0), lean_box(0), v___x_845_, v___f_844_);
return v___x_846_;
}
else
{
lean_object* v_toApplicative_847_; lean_object* v_toBind_848_; lean_object* v_toPure_849_; lean_object* v___f_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v_toApplicative_847_ = lean_ctor_get(v_inst_834_, 0);
lean_inc_ref(v_toApplicative_847_);
v_toBind_848_ = lean_ctor_get(v_inst_834_, 1);
lean_inc(v_toBind_848_);
lean_dec_ref(v_inst_834_);
v_toPure_849_ = lean_ctor_get(v_toApplicative_847_, 1);
lean_inc(v_toPure_849_);
lean_dec_ref(v_toApplicative_847_);
lean_inc(v_x_836_);
v___f_850_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_850_, 0, v_toPure_849_);
lean_closure_set(v___f_850_, 1, v_x_836_);
v___x_851_ = lean_apply_1(v_fn_835_, v_x_836_);
v___x_852_ = lean_apply_4(v_toBind_848_, lean_box(0), lean_box(0), v___x_851_, v___f_850_);
return v___x_852_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__1(lean_object* v_inst_853_, lean_object* v_fn_854_, lean_object* v_args_855_, lean_object* v_toBind_856_, lean_object* v___f_857_, lean_object* v_toPure_858_, lean_object* v_____do__lift_859_){
_start:
{
if (lean_obj_tag(v_____do__lift_859_) == 0)
{
lean_object* v___x_860_; size_t v_sz_861_; size_t v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
lean_dec(v_toPure_858_);
lean_inc_ref(v_inst_853_);
v___x_860_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg), 3, 2);
lean_closure_set(v___x_860_, 0, v_inst_853_);
lean_closure_set(v___x_860_, 1, v_fn_854_);
v_sz_861_ = lean_array_size(v_args_855_);
v___x_862_ = ((size_t)0ULL);
v___x_863_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_853_, v___x_860_, v_sz_861_, v___x_862_, v_args_855_);
v___x_864_ = lean_apply_4(v_toBind_856_, lean_box(0), lean_box(0), v___x_863_, v___f_857_);
return v___x_864_;
}
else
{
lean_object* v_val_865_; lean_object* v___x_866_; 
lean_dec(v___f_857_);
lean_dec(v_toBind_856_);
lean_dec_ref(v_args_855_);
lean_dec(v_fn_854_);
lean_dec_ref(v_inst_853_);
v_val_865_ = lean_ctor_get(v_____do__lift_859_, 0);
lean_inc(v_val_865_);
lean_dec_ref_known(v_____do__lift_859_, 1);
v___x_866_ = lean_apply_2(v_toPure_858_, lean_box(0), v_val_865_);
return v___x_866_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM(lean_object* v_m_867_, lean_object* v_inst_868_, lean_object* v_fn_869_, lean_object* v_x_870_){
_start:
{
lean_object* v___x_871_; 
v___x_871_ = l_Lean_Syntax_replaceM___redArg(v_inst_868_, v_fn_869_, v_x_870_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___redArg___lam__0(lean_object* v_info_872_, lean_object* v_kind_873_, lean_object* v_fn_874_, lean_object* v_args_875_){
_start:
{
lean_object* v___x_876_; lean_object* v___x_877_; 
v___x_876_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_876_, 0, v_info_872_);
lean_ctor_set(v___x_876_, 1, v_kind_873_);
lean_ctor_set(v___x_876_, 2, v_args_875_);
v___x_877_ = lean_apply_1(v_fn_874_, v___x_876_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___redArg(lean_object* v_inst_878_, lean_object* v_fn_879_, lean_object* v_x_880_){
_start:
{
if (lean_obj_tag(v_x_880_) == 1)
{
lean_object* v_toBind_881_; lean_object* v_info_882_; lean_object* v_kind_883_; lean_object* v_args_884_; lean_object* v___f_885_; lean_object* v___x_886_; size_t v_sz_887_; size_t v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
v_toBind_881_ = lean_ctor_get(v_inst_878_, 1);
lean_inc(v_toBind_881_);
v_info_882_ = lean_ctor_get(v_x_880_, 0);
lean_inc(v_info_882_);
v_kind_883_ = lean_ctor_get(v_x_880_, 1);
lean_inc(v_kind_883_);
v_args_884_ = lean_ctor_get(v_x_880_, 2);
lean_inc_ref(v_args_884_);
lean_dec_ref_known(v_x_880_, 3);
lean_inc(v_fn_879_);
v___f_885_ = lean_alloc_closure((void*)(l_Lean_Syntax_rewriteBottomUpM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_885_, 0, v_info_882_);
lean_closure_set(v___f_885_, 1, v_kind_883_);
lean_closure_set(v___f_885_, 2, v_fn_879_);
lean_inc_ref(v_inst_878_);
v___x_886_ = lean_alloc_closure((void*)(l_Lean_Syntax_rewriteBottomUpM___redArg), 3, 2);
lean_closure_set(v___x_886_, 0, v_inst_878_);
lean_closure_set(v___x_886_, 1, v_fn_879_);
v_sz_887_ = lean_array_size(v_args_884_);
v___x_888_ = ((size_t)0ULL);
v___x_889_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_878_, v___x_886_, v_sz_887_, v___x_888_, v_args_884_);
v___x_890_ = lean_apply_4(v_toBind_881_, lean_box(0), lean_box(0), v___x_889_, v___f_885_);
return v___x_890_;
}
else
{
lean_object* v___x_891_; 
lean_dec_ref(v_inst_878_);
v___x_891_ = lean_apply_1(v_fn_879_, v_x_880_);
return v___x_891_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM(lean_object* v_m_892_, lean_object* v_inst_893_, lean_object* v_fn_894_, lean_object* v_x_895_){
_start:
{
lean_object* v___x_896_; 
v___x_896_ = l_Lean_Syntax_rewriteBottomUpM___redArg(v_inst_893_, v_fn_894_, v_x_895_);
return v___x_896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUp___lam__0(lean_object* v_fn_897_, lean_object* v_x_898_){
_start:
{
lean_object* v___x_899_; 
v___x_899_ = lean_apply_1(v_fn_897_, v_x_898_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUp(lean_object* v_fn_919_, lean_object* v_stx_920_){
_start:
{
lean_object* v___f_921_; lean_object* v___x_922_; lean_object* v___x_923_; 
v___f_921_ = lean_alloc_closure((void*)(l_Lean_Syntax_rewriteBottomUp___lam__0), 2, 1);
lean_closure_set(v___f_921_, 0, v_fn_919_);
v___x_922_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUp___closed__9));
v___x_923_ = l_Lean_Syntax_rewriteBottomUpM___redArg(v___x_922_, v___f_921_, v_stx_920_);
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__0(lean_object* v_msg_924_){
_start:
{
lean_object* v___x_925_; lean_object* v___x_926_; 
v___x_925_ = l_String_instInhabitedSlice;
v___x_926_ = lean_panic_fn_borrowed(v___x_925_, v_msg_924_);
return v___x_926_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(lean_object* v_s_927_, lean_object* v_a_928_, uint8_t v_b_929_){
_start:
{
lean_object* v_str_930_; lean_object* v_startInclusive_931_; lean_object* v_endExclusive_932_; lean_object* v___x_933_; uint8_t v_decide_934_; 
v_str_930_ = lean_ctor_get(v_s_927_, 0);
v_startInclusive_931_ = lean_ctor_get(v_s_927_, 1);
v_endExclusive_932_ = lean_ctor_get(v_s_927_, 2);
v___x_933_ = lean_nat_sub(v_endExclusive_932_, v_startInclusive_931_);
v_decide_934_ = lean_nat_dec_eq(v_a_928_, v___x_933_);
lean_dec(v___x_933_);
if (v_decide_934_ == 0)
{
uint32_t v___x_935_; lean_object* v___x_936_; uint32_t v___x_937_; uint8_t v___x_938_; 
v___x_935_ = 64;
v___x_936_ = lean_nat_add(v_startInclusive_931_, v_a_928_);
lean_dec(v_a_928_);
v___x_937_ = lean_string_utf8_get_fast(v_str_930_, v___x_936_);
v___x_938_ = lean_uint32_dec_eq(v___x_937_, v___x_935_);
if (v___x_938_ == 0)
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = lean_string_utf8_next_fast(v_str_930_, v___x_936_);
lean_dec(v___x_936_);
v___x_940_ = lean_nat_sub(v___x_939_, v_startInclusive_931_);
v_a_928_ = v___x_940_;
v_b_929_ = v___x_938_;
goto _start;
}
else
{
lean_dec(v___x_936_);
return v___x_938_;
}
}
else
{
lean_dec(v_a_928_);
return v_b_929_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg___boxed(lean_object* v_s_942_, lean_object* v_a_943_, lean_object* v_b_944_){
_start:
{
uint8_t v_b_boxed_945_; uint8_t v_res_946_; lean_object* v_r_947_; 
v_b_boxed_945_ = lean_unbox(v_b_944_);
v_res_946_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(v_s_942_, v_a_943_, v_b_boxed_945_);
lean_dec_ref(v_s_942_);
v_r_947_ = lean_box(v_res_946_);
return v_r_947_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(lean_object* v_s_948_){
_start:
{
lean_object* v_searcher_949_; uint8_t v___x_950_; uint8_t v___x_951_; 
v_searcher_949_ = lean_unsigned_to_nat(0u);
v___x_950_ = 0;
v___x_951_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(v_s_948_, v_searcher_949_, v___x_950_);
return v___x_951_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1___boxed(lean_object* v_s_952_){
_start:
{
uint8_t v_res_953_; lean_object* v_r_954_; 
v_res_953_ = l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(v_s_952_);
lean_dec_ref(v_s_952_);
v_r_954_ = lean_box(v_res_953_);
return v_r_954_;
}
}
static lean_object* _init_l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3(void){
_start:
{
lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_958_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__2));
v___x_959_ = lean_unsigned_to_nat(14u);
v___x_960_ = lean_unsigned_to_nat(22u);
v___x_961_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__1));
v___x_962_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__0));
v___x_963_ = l_mkPanicMessageWithDecl(v___x_962_, v___x_961_, v___x_960_, v___x_959_, v___x_958_);
return v___x_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2(lean_object* v_x_964_){
_start:
{
if (lean_obj_tag(v_x_964_) == 1)
{
lean_object* v_info_965_; lean_object* v_kind_966_; lean_object* v_args_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_977_; 
v_info_965_ = lean_ctor_get(v_x_964_, 0);
v_kind_966_ = lean_ctor_get(v_x_964_, 1);
v_args_967_ = lean_ctor_get(v_x_964_, 2);
v_isSharedCheck_977_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_977_ == 0)
{
v___x_969_ = v_x_964_;
v_isShared_970_ = v_isSharedCheck_977_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_args_967_);
lean_inc(v_kind_966_);
lean_inc(v_info_965_);
lean_dec(v_x_964_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_977_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
size_t v_sz_971_; size_t v___x_972_; lean_object* v___x_973_; lean_object* v___x_975_; 
v_sz_971_ = lean_array_size(v_args_967_);
v___x_972_ = ((size_t)0ULL);
v___x_973_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3(v_sz_971_, v___x_972_, v_args_967_);
if (v_isShared_970_ == 0)
{
lean_ctor_set(v___x_969_, 2, v___x_973_);
v___x_975_ = v___x_969_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v_info_965_);
lean_ctor_set(v_reuseFailAlloc_976_, 1, v_kind_966_);
lean_ctor_set(v_reuseFailAlloc_976_, 2, v___x_973_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return v___x_975_;
}
}
}
else
{
if (lean_obj_tag(v_x_964_) == 3)
{
lean_object* v_info_978_; lean_object* v_rawVal_979_; lean_object* v_val_980_; lean_object* v_preresolved_981_; uint8_t v___y_983_; lean_object* v_str_990_; lean_object* v_startPos_991_; lean_object* v_stopPos_992_; uint8_t v___x_993_; 
v_info_978_ = lean_ctor_get(v_x_964_, 0);
v_rawVal_979_ = lean_ctor_get(v_x_964_, 1);
v_val_980_ = lean_ctor_get(v_x_964_, 2);
v_preresolved_981_ = lean_ctor_get(v_x_964_, 3);
v_str_990_ = lean_ctor_get(v_rawVal_979_, 0);
v_startPos_991_ = lean_ctor_get(v_rawVal_979_, 1);
v_stopPos_992_ = lean_ctor_get(v_rawVal_979_, 2);
v___x_993_ = lean_string_is_valid_pos(v_str_990_, v_startPos_991_);
if (v___x_993_ == 0)
{
goto v___jp_986_;
}
else
{
uint8_t v___x_994_; 
v___x_994_ = lean_string_is_valid_pos(v_str_990_, v_stopPos_992_);
if (v___x_994_ == 0)
{
goto v___jp_986_;
}
else
{
uint8_t v___x_995_; 
v___x_995_ = lean_nat_dec_le(v_startPos_991_, v_stopPos_992_);
if (v___x_995_ == 0)
{
goto v___jp_986_;
}
else
{
lean_object* v___x_996_; uint8_t v___x_997_; 
lean_inc(v_stopPos_992_);
lean_inc(v_startPos_991_);
lean_inc_ref(v_str_990_);
v___x_996_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_996_, 0, v_str_990_);
lean_ctor_set(v___x_996_, 1, v_startPos_991_);
lean_ctor_set(v___x_996_, 2, v_stopPos_992_);
v___x_997_ = l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(v___x_996_);
lean_dec_ref_known(v___x_996_, 3);
v___y_983_ = v___x_997_;
goto v___jp_982_;
}
}
}
v___jp_982_:
{
if (v___y_983_ == 0)
{
lean_object* v___x_984_; lean_object* v___x_985_; 
lean_inc(v_preresolved_981_);
lean_inc(v_val_980_);
lean_inc_ref(v_rawVal_979_);
lean_inc(v_info_978_);
lean_dec_ref_known(v_x_964_, 4);
v___x_984_ = l_Lean_Name_eraseMacroScopes(v_val_980_);
lean_dec(v_val_980_);
v___x_985_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_985_, 0, v_info_978_);
lean_ctor_set(v___x_985_, 1, v_rawVal_979_);
lean_ctor_set(v___x_985_, 2, v___x_984_);
lean_ctor_set(v___x_985_, 3, v_preresolved_981_);
return v___x_985_;
}
else
{
return v_x_964_;
}
}
v___jp_986_:
{
lean_object* v___x_987_; lean_object* v___x_988_; uint8_t v___x_989_; 
v___x_987_ = lean_obj_once(&l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3, &l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3_once, _init_l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3);
v___x_988_ = l_panic___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__0(v___x_987_);
v___x_989_ = l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(v___x_988_);
lean_dec_ref(v___x_988_);
v___y_983_ = v___x_989_;
goto v___jp_982_;
}
}
else
{
return v_x_964_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3(size_t v_sz_998_, size_t v_i_999_, lean_object* v_bs_1000_){
_start:
{
uint8_t v___x_1001_; 
v___x_1001_ = lean_usize_dec_lt(v_i_999_, v_sz_998_);
if (v___x_1001_ == 0)
{
return v_bs_1000_;
}
else
{
lean_object* v_v_1002_; lean_object* v___x_1003_; lean_object* v_bs_x27_1004_; lean_object* v___x_1005_; size_t v___x_1006_; size_t v___x_1007_; lean_object* v___x_1008_; 
v_v_1002_ = lean_array_uget(v_bs_1000_, v_i_999_);
v___x_1003_ = lean_unsigned_to_nat(0u);
v_bs_x27_1004_ = lean_array_uset(v_bs_1000_, v_i_999_, v___x_1003_);
v___x_1005_ = l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2(v_v_1002_);
v___x_1006_ = ((size_t)1ULL);
v___x_1007_ = lean_usize_add(v_i_999_, v___x_1006_);
v___x_1008_ = lean_array_uset(v_bs_x27_1004_, v_i_999_, v___x_1005_);
v_i_999_ = v___x_1007_;
v_bs_1000_ = v___x_1008_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3___boxed(lean_object* v_sz_1010_, lean_object* v_i_1011_, lean_object* v_bs_1012_){
_start:
{
size_t v_sz_boxed_1013_; size_t v_i_boxed_1014_; lean_object* v_res_1015_; 
v_sz_boxed_1013_ = lean_unbox_usize(v_sz_1010_);
lean_dec(v_sz_1010_);
v_i_boxed_1014_ = lean_unbox_usize(v_i_1011_);
lean_dec(v_i_1011_);
v_res_1015_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3(v_sz_boxed_1013_, v_i_boxed_1014_, v_bs_1012_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_eraseQuoteMacroScopes(lean_object* v_stx_1016_){
_start:
{
lean_object* v___x_1017_; 
v___x_1017_ = l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2(v_stx_1016_);
return v___x_1017_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1(lean_object* v_s_1018_, lean_object* v_inst_1019_, lean_object* v_R_1020_, lean_object* v_a_1021_, uint8_t v_b_1022_, lean_object* v_c_1023_){
_start:
{
uint8_t v___x_1024_; 
v___x_1024_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(v_s_1018_, v_a_1021_, v_b_1022_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___boxed(lean_object* v_s_1025_, lean_object* v_inst_1026_, lean_object* v_R_1027_, lean_object* v_a_1028_, lean_object* v_b_1029_, lean_object* v_c_1030_){
_start:
{
uint8_t v_b_boxed_1031_; uint8_t v_res_1032_; lean_object* v_r_1033_; 
v_b_boxed_1031_ = lean_unbox(v_b_1029_);
v_res_1032_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1(v_s_1025_, v_inst_1026_, v_R_1027_, v_a_1028_, v_b_boxed_1031_, v_c_1030_);
lean_dec_ref(v_s_1025_);
v_r_1033_ = lean_box(v_res_1032_);
return v_r_1033_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(lean_object* v_x_1034_, lean_object* v_x_1035_, lean_object* v_x_1036_){
_start:
{
if (lean_obj_tag(v_x_1034_) == 0)
{
lean_object* v_leading_1037_; lean_object* v_trailing_1038_; lean_object* v_pos_1039_; lean_object* v_endPos_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1067_; 
v_leading_1037_ = lean_ctor_get(v_x_1034_, 0);
v_trailing_1038_ = lean_ctor_get(v_x_1034_, 2);
v_pos_1039_ = lean_ctor_get(v_x_1034_, 1);
v_endPos_1040_ = lean_ctor_get(v_x_1034_, 3);
v_isSharedCheck_1067_ = !lean_is_exclusive(v_x_1034_);
if (v_isSharedCheck_1067_ == 0)
{
v___x_1042_ = v_x_1034_;
v_isShared_1043_ = v_isSharedCheck_1067_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_endPos_1040_);
lean_inc(v_trailing_1038_);
lean_inc(v_pos_1039_);
lean_inc(v_leading_1037_);
lean_dec(v_x_1034_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1067_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v_str_1044_; lean_object* v_stopPos_1045_; lean_object* v___x_1047_; uint8_t v_isShared_1048_; uint8_t v_isSharedCheck_1065_; 
v_str_1044_ = lean_ctor_get(v_leading_1037_, 0);
v_stopPos_1045_ = lean_ctor_get(v_leading_1037_, 2);
v_isSharedCheck_1065_ = !lean_is_exclusive(v_leading_1037_);
if (v_isSharedCheck_1065_ == 0)
{
lean_object* v_unused_1066_; 
v_unused_1066_ = lean_ctor_get(v_leading_1037_, 1);
lean_dec(v_unused_1066_);
v___x_1047_ = v_leading_1037_;
v_isShared_1048_ = v_isSharedCheck_1065_;
goto v_resetjp_1046_;
}
else
{
lean_inc(v_stopPos_1045_);
lean_inc(v_str_1044_);
lean_dec(v_leading_1037_);
v___x_1047_ = lean_box(0);
v_isShared_1048_ = v_isSharedCheck_1065_;
goto v_resetjp_1046_;
}
v_resetjp_1046_:
{
lean_object* v_str_1049_; lean_object* v_startPos_1050_; lean_object* v___x_1052_; uint8_t v_isShared_1053_; uint8_t v_isSharedCheck_1063_; 
v_str_1049_ = lean_ctor_get(v_trailing_1038_, 0);
v_startPos_1050_ = lean_ctor_get(v_trailing_1038_, 1);
v_isSharedCheck_1063_ = !lean_is_exclusive(v_trailing_1038_);
if (v_isSharedCheck_1063_ == 0)
{
lean_object* v_unused_1064_; 
v_unused_1064_ = lean_ctor_get(v_trailing_1038_, 2);
lean_dec(v_unused_1064_);
v___x_1052_ = v_trailing_1038_;
v_isShared_1053_ = v_isSharedCheck_1063_;
goto v_resetjp_1051_;
}
else
{
lean_inc(v_startPos_1050_);
lean_inc(v_str_1049_);
lean_dec(v_trailing_1038_);
v___x_1052_ = lean_box(0);
v_isShared_1053_ = v_isSharedCheck_1063_;
goto v_resetjp_1051_;
}
v_resetjp_1051_:
{
lean_object* v___x_1055_; 
if (v_isShared_1053_ == 0)
{
lean_ctor_set(v___x_1052_, 2, v_stopPos_1045_);
lean_ctor_set(v___x_1052_, 1, v_x_1035_);
lean_ctor_set(v___x_1052_, 0, v_str_1044_);
v___x_1055_ = v___x_1052_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v_str_1044_);
lean_ctor_set(v_reuseFailAlloc_1062_, 1, v_x_1035_);
lean_ctor_set(v_reuseFailAlloc_1062_, 2, v_stopPos_1045_);
v___x_1055_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
lean_object* v___x_1057_; 
if (v_isShared_1048_ == 0)
{
lean_ctor_set(v___x_1047_, 2, v_x_1036_);
lean_ctor_set(v___x_1047_, 1, v_startPos_1050_);
lean_ctor_set(v___x_1047_, 0, v_str_1049_);
v___x_1057_ = v___x_1047_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_str_1049_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v_startPos_1050_);
lean_ctor_set(v_reuseFailAlloc_1061_, 2, v_x_1036_);
v___x_1057_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
lean_object* v___x_1059_; 
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 2, v___x_1057_);
lean_ctor_set(v___x_1042_, 0, v___x_1055_);
v___x_1059_ = v___x_1042_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1055_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v_pos_1039_);
lean_ctor_set(v_reuseFailAlloc_1060_, 2, v___x_1057_);
lean_ctor_set(v_reuseFailAlloc_1060_, 3, v_endPos_1040_);
v___x_1059_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
return v___x_1059_;
}
}
}
}
}
}
}
else
{
lean_dec(v_x_1036_);
lean_dec(v_x_1035_);
return v_x_1034_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(lean_object* v___x_1068_, lean_object* v___x_1069_, lean_object* v___x_1070_, lean_object* v_a_1071_, lean_object* v_b_1072_){
_start:
{
lean_object* v___x_1073_; uint8_t v_decide_1074_; 
v___x_1073_ = lean_nat_sub(v___x_1068_, v___x_1069_);
v_decide_1074_ = lean_nat_dec_eq(v_a_1071_, v___x_1073_);
lean_dec(v___x_1073_);
if (v_decide_1074_ == 0)
{
uint32_t v___x_1075_; lean_object* v___x_1076_; uint32_t v___x_1077_; uint8_t v___x_1078_; 
v___x_1075_ = 10;
v___x_1076_ = lean_nat_add(v___x_1069_, v_a_1071_);
v___x_1077_ = lean_string_utf8_get_fast(v___x_1070_, v___x_1076_);
v___x_1078_ = lean_uint32_dec_eq(v___x_1077_, v___x_1075_);
if (v___x_1078_ == 0)
{
lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
lean_dec(v_a_1071_);
v___x_1079_ = lean_box(0);
v___x_1080_ = lean_string_utf8_next_fast(v___x_1070_, v___x_1076_);
lean_dec(v___x_1076_);
v___x_1081_ = lean_nat_sub(v___x_1080_, v___x_1069_);
v_a_1071_ = v___x_1081_;
v_b_1072_ = v___x_1079_;
goto _start;
}
else
{
lean_object* v___x_1083_; 
lean_dec(v___x_1076_);
v___x_1083_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1083_, 0, v_a_1071_);
return v___x_1083_;
}
}
else
{
lean_dec(v_a_1071_);
lean_inc(v_b_1072_);
return v_b_1072_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg___boxed(lean_object* v___x_1084_, lean_object* v___x_1085_, lean_object* v___x_1086_, lean_object* v_a_1087_, lean_object* v_b_1088_){
_start:
{
lean_object* v_res_1089_; 
v_res_1089_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(v___x_1084_, v___x_1085_, v___x_1086_, v_a_1087_, v_b_1088_);
lean_dec(v_b_1088_);
lean_dec_ref(v___x_1086_);
lean_dec(v___x_1085_);
lean_dec(v___x_1084_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(lean_object* v_trail_1090_){
_start:
{
lean_object* v_str_1091_; lean_object* v_startPos_1092_; lean_object* v_stopPos_1093_; uint8_t v___x_1097_; 
v_str_1091_ = lean_ctor_get(v_trail_1090_, 0);
v_startPos_1092_ = lean_ctor_get(v_trail_1090_, 1);
v_stopPos_1093_ = lean_ctor_get(v_trail_1090_, 2);
v___x_1097_ = lean_string_is_valid_pos(v_str_1091_, v_startPos_1092_);
if (v___x_1097_ == 0)
{
goto v___jp_1094_;
}
else
{
uint8_t v___x_1098_; 
v___x_1098_ = lean_string_is_valid_pos(v_str_1091_, v_stopPos_1093_);
if (v___x_1098_ == 0)
{
goto v___jp_1094_;
}
else
{
uint8_t v___x_1099_; 
v___x_1099_ = lean_nat_dec_le(v_startPos_1092_, v_stopPos_1093_);
if (v___x_1099_ == 0)
{
goto v___jp_1094_;
}
else
{
lean_object* v_searcher_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; 
v_searcher_1100_ = lean_unsigned_to_nat(0u);
v___x_1101_ = lean_box(0);
v___x_1102_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(v_stopPos_1093_, v_startPos_1092_, v_str_1091_, v_searcher_1100_, v___x_1101_);
if (lean_obj_tag(v___x_1102_) == 0)
{
lean_object* v___x_1103_; lean_object* v___x_1104_; 
v___x_1103_ = lean_nat_sub(v_stopPos_1093_, v_startPos_1092_);
v___x_1104_ = lean_nat_add(v_startPos_1092_, v___x_1103_);
lean_dec(v___x_1103_);
return v___x_1104_;
}
else
{
lean_object* v_val_1105_; lean_object* v___x_1106_; 
v_val_1105_ = lean_ctor_get(v___x_1102_, 0);
lean_inc(v_val_1105_);
lean_dec_ref_known(v___x_1102_, 1);
v___x_1106_ = lean_nat_add(v_startPos_1092_, v_val_1105_);
lean_dec(v_val_1105_);
return v___x_1106_;
}
}
}
}
v___jp_1094_:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1095_ = lean_nat_sub(v_stopPos_1093_, v_startPos_1092_);
v___x_1096_ = lean_nat_add(v_startPos_1092_, v___x_1095_);
lean_dec(v___x_1095_);
return v___x_1096_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop___boxed(lean_object* v_trail_1107_){
_start:
{
lean_object* v_res_1108_; 
v_res_1108_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trail_1107_);
lean_dec_ref(v_trail_1107_);
return v_res_1108_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0(lean_object* v___x_1109_, lean_object* v___x_1110_, lean_object* v___x_1111_, lean_object* v___x_1112_, lean_object* v_inst_1113_, lean_object* v_R_1114_, lean_object* v_a_1115_, lean_object* v_b_1116_, lean_object* v_c_1117_){
_start:
{
lean_object* v___x_1118_; 
v___x_1118_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(v___x_1109_, v___x_1110_, v___x_1112_, v_a_1115_, v_b_1116_);
return v___x_1118_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___boxed(lean_object* v___x_1119_, lean_object* v___x_1120_, lean_object* v___x_1121_, lean_object* v___x_1122_, lean_object* v_inst_1123_, lean_object* v_R_1124_, lean_object* v_a_1125_, lean_object* v_b_1126_, lean_object* v_c_1127_){
_start:
{
lean_object* v_res_1128_; 
v_res_1128_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0(v___x_1119_, v___x_1120_, v___x_1121_, v___x_1122_, v_inst_1123_, v_R_1124_, v_a_1125_, v_b_1126_, v_c_1127_);
lean_dec(v_b_1126_);
lean_dec_ref(v___x_1122_);
lean_dec_ref(v___x_1121_);
lean_dec(v___x_1120_);
lean_dec(v___x_1119_);
return v_res_1128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_updateLeadingAux(lean_object* v_x_1129_, lean_object* v_a_1130_){
_start:
{
lean_object* v___y_1132_; 
switch(lean_obj_tag(v_x_1129_))
{
case 2:
{
lean_object* v_info_1135_; 
v_info_1135_ = lean_ctor_get(v_x_1129_, 0);
lean_inc(v_info_1135_);
if (lean_obj_tag(v_info_1135_) == 0)
{
lean_object* v_val_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1148_; 
v_val_1136_ = lean_ctor_get(v_x_1129_, 1);
v_isSharedCheck_1148_ = !lean_is_exclusive(v_x_1129_);
if (v_isSharedCheck_1148_ == 0)
{
lean_object* v_unused_1149_; 
v_unused_1149_ = lean_ctor_get(v_x_1129_, 0);
lean_dec(v_unused_1149_);
v___x_1138_ = v_x_1129_;
v_isShared_1139_ = v_isSharedCheck_1148_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_val_1136_);
lean_dec(v_x_1129_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1148_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v_trailing_1140_; lean_object* v_trailStop_1141_; lean_object* v___x_1142_; lean_object* v___x_1144_; 
v_trailing_1140_ = lean_ctor_get(v_info_1135_, 2);
v_trailStop_1141_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1140_);
lean_inc(v_trailStop_1141_);
v___x_1142_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1135_, v_a_1130_, v_trailStop_1141_);
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 0, v___x_1142_);
v___x_1144_ = v___x_1138_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1147_; 
v_reuseFailAlloc_1147_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1147_, 0, v___x_1142_);
lean_ctor_set(v_reuseFailAlloc_1147_, 1, v_val_1136_);
v___x_1144_ = v_reuseFailAlloc_1147_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; 
v___x_1145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1144_);
v___x_1146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1145_);
lean_ctor_set(v___x_1146_, 1, v_trailStop_1141_);
return v___x_1146_;
}
}
}
else
{
lean_dec(v_info_1135_);
lean_dec_ref_known(v_x_1129_, 2);
v___y_1132_ = v_a_1130_;
goto v___jp_1131_;
}
}
case 3:
{
lean_object* v_info_1150_; 
v_info_1150_ = lean_ctor_get(v_x_1129_, 0);
lean_inc(v_info_1150_);
if (lean_obj_tag(v_info_1150_) == 0)
{
lean_object* v_rawVal_1151_; lean_object* v_val_1152_; lean_object* v_preresolved_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1165_; 
v_rawVal_1151_ = lean_ctor_get(v_x_1129_, 1);
v_val_1152_ = lean_ctor_get(v_x_1129_, 2);
v_preresolved_1153_ = lean_ctor_get(v_x_1129_, 3);
v_isSharedCheck_1165_ = !lean_is_exclusive(v_x_1129_);
if (v_isSharedCheck_1165_ == 0)
{
lean_object* v_unused_1166_; 
v_unused_1166_ = lean_ctor_get(v_x_1129_, 0);
lean_dec(v_unused_1166_);
v___x_1155_ = v_x_1129_;
v_isShared_1156_ = v_isSharedCheck_1165_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_preresolved_1153_);
lean_inc(v_val_1152_);
lean_inc(v_rawVal_1151_);
lean_dec(v_x_1129_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1165_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v_trailing_1157_; lean_object* v_trailStop_1158_; lean_object* v___x_1159_; lean_object* v___x_1161_; 
v_trailing_1157_ = lean_ctor_get(v_info_1150_, 2);
v_trailStop_1158_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1157_);
lean_inc(v_trailStop_1158_);
v___x_1159_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1150_, v_a_1130_, v_trailStop_1158_);
if (v_isShared_1156_ == 0)
{
lean_ctor_set(v___x_1155_, 0, v___x_1159_);
v___x_1161_ = v___x_1155_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1164_; 
v_reuseFailAlloc_1164_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1164_, 0, v___x_1159_);
lean_ctor_set(v_reuseFailAlloc_1164_, 1, v_rawVal_1151_);
lean_ctor_set(v_reuseFailAlloc_1164_, 2, v_val_1152_);
lean_ctor_set(v_reuseFailAlloc_1164_, 3, v_preresolved_1153_);
v___x_1161_ = v_reuseFailAlloc_1164_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1162_, 0, v___x_1161_);
v___x_1163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1163_, 0, v___x_1162_);
lean_ctor_set(v___x_1163_, 1, v_trailStop_1158_);
return v___x_1163_;
}
}
}
else
{
lean_dec(v_info_1150_);
lean_dec_ref_known(v_x_1129_, 4);
v___y_1132_ = v_a_1130_;
goto v___jp_1131_;
}
}
default: 
{
lean_dec(v_x_1129_);
v___y_1132_ = v_a_1130_;
goto v___jp_1131_;
}
}
v___jp_1131_:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1133_ = lean_box(0);
v___x_1134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1134_, 0, v___x_1133_);
lean_ctor_set(v___x_1134_, 1, v___y_1132_);
return v___x_1134_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0___lam__0(lean_object* v___y_1167_, lean_object* v___y_1168_){
_start:
{
switch(lean_obj_tag(v___y_1167_))
{
case 2:
{
lean_object* v_info_1172_; 
v_info_1172_ = lean_ctor_get(v___y_1167_, 0);
lean_inc(v_info_1172_);
if (lean_obj_tag(v_info_1172_) == 0)
{
lean_object* v_val_1173_; lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1185_; 
v_val_1173_ = lean_ctor_get(v___y_1167_, 1);
v_isSharedCheck_1185_ = !lean_is_exclusive(v___y_1167_);
if (v_isSharedCheck_1185_ == 0)
{
lean_object* v_unused_1186_; 
v_unused_1186_ = lean_ctor_get(v___y_1167_, 0);
lean_dec(v_unused_1186_);
v___x_1175_ = v___y_1167_;
v_isShared_1176_ = v_isSharedCheck_1185_;
goto v_resetjp_1174_;
}
else
{
lean_inc(v_val_1173_);
lean_dec(v___y_1167_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1185_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v_trailing_1177_; lean_object* v_trailStop_1178_; lean_object* v___x_1179_; lean_object* v___x_1181_; 
v_trailing_1177_ = lean_ctor_get(v_info_1172_, 2);
v_trailStop_1178_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1177_);
lean_inc(v_trailStop_1178_);
v___x_1179_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1172_, v___y_1168_, v_trailStop_1178_);
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 0, v___x_1179_);
v___x_1181_ = v___x_1175_;
goto v_reusejp_1180_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v___x_1179_);
lean_ctor_set(v_reuseFailAlloc_1184_, 1, v_val_1173_);
v___x_1181_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1180_;
}
v_reusejp_1180_:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1182_, 0, v___x_1181_);
v___x_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1182_);
lean_ctor_set(v___x_1183_, 1, v_trailStop_1178_);
return v___x_1183_;
}
}
}
else
{
lean_dec(v_info_1172_);
lean_dec_ref_known(v___y_1167_, 2);
goto v___jp_1169_;
}
}
case 3:
{
lean_object* v_info_1187_; 
v_info_1187_ = lean_ctor_get(v___y_1167_, 0);
lean_inc(v_info_1187_);
if (lean_obj_tag(v_info_1187_) == 0)
{
lean_object* v_rawVal_1188_; lean_object* v_val_1189_; lean_object* v_preresolved_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1202_; 
v_rawVal_1188_ = lean_ctor_get(v___y_1167_, 1);
v_val_1189_ = lean_ctor_get(v___y_1167_, 2);
v_preresolved_1190_ = lean_ctor_get(v___y_1167_, 3);
v_isSharedCheck_1202_ = !lean_is_exclusive(v___y_1167_);
if (v_isSharedCheck_1202_ == 0)
{
lean_object* v_unused_1203_; 
v_unused_1203_ = lean_ctor_get(v___y_1167_, 0);
lean_dec(v_unused_1203_);
v___x_1192_ = v___y_1167_;
v_isShared_1193_ = v_isSharedCheck_1202_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_preresolved_1190_);
lean_inc(v_val_1189_);
lean_inc(v_rawVal_1188_);
lean_dec(v___y_1167_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1202_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v_trailing_1194_; lean_object* v_trailStop_1195_; lean_object* v___x_1196_; lean_object* v___x_1198_; 
v_trailing_1194_ = lean_ctor_get(v_info_1187_, 2);
v_trailStop_1195_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1194_);
lean_inc(v_trailStop_1195_);
v___x_1196_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1187_, v___y_1168_, v_trailStop_1195_);
if (v_isShared_1193_ == 0)
{
lean_ctor_set(v___x_1192_, 0, v___x_1196_);
v___x_1198_ = v___x_1192_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v___x_1196_);
lean_ctor_set(v_reuseFailAlloc_1201_, 1, v_rawVal_1188_);
lean_ctor_set(v_reuseFailAlloc_1201_, 2, v_val_1189_);
lean_ctor_set(v_reuseFailAlloc_1201_, 3, v_preresolved_1190_);
v___x_1198_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___x_1199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1198_);
v___x_1200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1199_);
lean_ctor_set(v___x_1200_, 1, v_trailStop_1195_);
return v___x_1200_;
}
}
}
else
{
lean_dec(v_info_1187_);
lean_dec_ref_known(v___y_1167_, 4);
goto v___jp_1169_;
}
}
default: 
{
lean_dec(v___y_1167_);
goto v___jp_1169_;
}
}
v___jp_1169_:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1170_ = lean_box(0);
v___x_1171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
lean_ctor_set(v___x_1171_, 1, v___y_1168_);
return v___x_1171_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0(lean_object* v_x_1204_, lean_object* v___y_1205_){
_start:
{
if (lean_obj_tag(v_x_1204_) == 1)
{
lean_object* v_info_1206_; lean_object* v_kind_1207_; lean_object* v_args_1208_; lean_object* v___x_1209_; lean_object* v_fst_1210_; 
v_info_1206_ = lean_ctor_get(v_x_1204_, 0);
lean_inc(v_info_1206_);
v_kind_1207_ = lean_ctor_get(v_x_1204_, 1);
lean_inc(v_kind_1207_);
v_args_1208_ = lean_ctor_get(v_x_1204_, 2);
lean_inc_ref(v_args_1208_);
v___x_1209_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0___lam__0(v_x_1204_, v___y_1205_);
v_fst_1210_ = lean_ctor_get(v___x_1209_, 0);
if (lean_obj_tag(v_fst_1210_) == 0)
{
lean_object* v_snd_1211_; size_t v_sz_1212_; size_t v___x_1213_; lean_object* v___x_1214_; lean_object* v_fst_1215_; lean_object* v_snd_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1224_; 
v_snd_1211_ = lean_ctor_get(v___x_1209_, 1);
lean_inc(v_snd_1211_);
lean_dec_ref(v___x_1209_);
v_sz_1212_ = lean_array_size(v_args_1208_);
v___x_1213_ = ((size_t)0ULL);
v___x_1214_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0(v_sz_1212_, v___x_1213_, v_args_1208_, v_snd_1211_);
v_fst_1215_ = lean_ctor_get(v___x_1214_, 0);
v_snd_1216_ = lean_ctor_get(v___x_1214_, 1);
v_isSharedCheck_1224_ = !lean_is_exclusive(v___x_1214_);
if (v_isSharedCheck_1224_ == 0)
{
v___x_1218_ = v___x_1214_;
v_isShared_1219_ = v_isSharedCheck_1224_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_snd_1216_);
lean_inc(v_fst_1215_);
lean_dec(v___x_1214_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1224_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1220_; lean_object* v___x_1222_; 
v___x_1220_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1220_, 0, v_info_1206_);
lean_ctor_set(v___x_1220_, 1, v_kind_1207_);
lean_ctor_set(v___x_1220_, 2, v_fst_1215_);
if (v_isShared_1219_ == 0)
{
lean_ctor_set(v___x_1218_, 0, v___x_1220_);
v___x_1222_ = v___x_1218_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v___x_1220_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v_snd_1216_);
v___x_1222_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
return v___x_1222_;
}
}
}
else
{
lean_object* v_snd_1225_; lean_object* v___x_1227_; uint8_t v_isShared_1228_; uint8_t v_isSharedCheck_1233_; 
lean_inc_ref(v_fst_1210_);
lean_dec_ref(v_args_1208_);
lean_dec(v_kind_1207_);
lean_dec(v_info_1206_);
v_snd_1225_ = lean_ctor_get(v___x_1209_, 1);
v_isSharedCheck_1233_ = !lean_is_exclusive(v___x_1209_);
if (v_isSharedCheck_1233_ == 0)
{
lean_object* v_unused_1234_; 
v_unused_1234_ = lean_ctor_get(v___x_1209_, 0);
lean_dec(v_unused_1234_);
v___x_1227_ = v___x_1209_;
v_isShared_1228_ = v_isSharedCheck_1233_;
goto v_resetjp_1226_;
}
else
{
lean_inc(v_snd_1225_);
lean_dec(v___x_1209_);
v___x_1227_ = lean_box(0);
v_isShared_1228_ = v_isSharedCheck_1233_;
goto v_resetjp_1226_;
}
v_resetjp_1226_:
{
lean_object* v_val_1229_; lean_object* v___x_1231_; 
v_val_1229_ = lean_ctor_get(v_fst_1210_, 0);
lean_inc(v_val_1229_);
lean_dec_ref_known(v_fst_1210_, 1);
if (v_isShared_1228_ == 0)
{
lean_ctor_set(v___x_1227_, 0, v_val_1229_);
v___x_1231_ = v___x_1227_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v_val_1229_);
lean_ctor_set(v_reuseFailAlloc_1232_, 1, v_snd_1225_);
v___x_1231_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
return v___x_1231_;
}
}
}
}
else
{
lean_object* v___x_1235_; lean_object* v_fst_1236_; 
lean_inc(v_x_1204_);
v___x_1235_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0___lam__0(v_x_1204_, v___y_1205_);
v_fst_1236_ = lean_ctor_get(v___x_1235_, 0);
if (lean_obj_tag(v_fst_1236_) == 0)
{
lean_object* v_snd_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1244_; 
v_snd_1237_ = lean_ctor_get(v___x_1235_, 1);
v_isSharedCheck_1244_ = !lean_is_exclusive(v___x_1235_);
if (v_isSharedCheck_1244_ == 0)
{
lean_object* v_unused_1245_; 
v_unused_1245_ = lean_ctor_get(v___x_1235_, 0);
lean_dec(v_unused_1245_);
v___x_1239_ = v___x_1235_;
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_snd_1237_);
lean_dec(v___x_1235_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v___x_1242_; 
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 0, v_x_1204_);
v___x_1242_ = v___x_1239_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v_x_1204_);
lean_ctor_set(v_reuseFailAlloc_1243_, 1, v_snd_1237_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
else
{
lean_object* v_snd_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1254_; 
lean_inc_ref(v_fst_1236_);
lean_dec(v_x_1204_);
v_snd_1246_ = lean_ctor_get(v___x_1235_, 1);
v_isSharedCheck_1254_ = !lean_is_exclusive(v___x_1235_);
if (v_isSharedCheck_1254_ == 0)
{
lean_object* v_unused_1255_; 
v_unused_1255_ = lean_ctor_get(v___x_1235_, 0);
lean_dec(v_unused_1255_);
v___x_1248_ = v___x_1235_;
v_isShared_1249_ = v_isSharedCheck_1254_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_snd_1246_);
lean_dec(v___x_1235_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1254_;
goto v_resetjp_1247_;
}
v_resetjp_1247_:
{
lean_object* v_val_1250_; lean_object* v___x_1252_; 
v_val_1250_ = lean_ctor_get(v_fst_1236_, 0);
lean_inc(v_val_1250_);
lean_dec_ref_known(v_fst_1236_, 1);
if (v_isShared_1249_ == 0)
{
lean_ctor_set(v___x_1248_, 0, v_val_1250_);
v___x_1252_ = v___x_1248_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_val_1250_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v_snd_1246_);
v___x_1252_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
return v___x_1252_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0(size_t v_sz_1256_, size_t v_i_1257_, lean_object* v_bs_1258_, lean_object* v___y_1259_){
_start:
{
uint8_t v___x_1260_; 
v___x_1260_ = lean_usize_dec_lt(v_i_1257_, v_sz_1256_);
if (v___x_1260_ == 0)
{
lean_object* v___x_1261_; 
v___x_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1261_, 0, v_bs_1258_);
lean_ctor_set(v___x_1261_, 1, v___y_1259_);
return v___x_1261_;
}
else
{
lean_object* v_v_1262_; lean_object* v___x_1263_; lean_object* v_fst_1264_; lean_object* v_snd_1265_; lean_object* v___x_1266_; lean_object* v_bs_x27_1267_; size_t v___x_1268_; size_t v___x_1269_; lean_object* v___x_1270_; 
v_v_1262_ = lean_array_uget_borrowed(v_bs_1258_, v_i_1257_);
lean_inc(v_v_1262_);
v___x_1263_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0(v_v_1262_, v___y_1259_);
v_fst_1264_ = lean_ctor_get(v___x_1263_, 0);
lean_inc(v_fst_1264_);
v_snd_1265_ = lean_ctor_get(v___x_1263_, 1);
lean_inc(v_snd_1265_);
lean_dec_ref(v___x_1263_);
v___x_1266_ = lean_unsigned_to_nat(0u);
v_bs_x27_1267_ = lean_array_uset(v_bs_1258_, v_i_1257_, v___x_1266_);
v___x_1268_ = ((size_t)1ULL);
v___x_1269_ = lean_usize_add(v_i_1257_, v___x_1268_);
v___x_1270_ = lean_array_uset(v_bs_x27_1267_, v_i_1257_, v_fst_1264_);
v_i_1257_ = v___x_1269_;
v_bs_1258_ = v___x_1270_;
v___y_1259_ = v_snd_1265_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0___boxed(lean_object* v_sz_1272_, lean_object* v_i_1273_, lean_object* v_bs_1274_, lean_object* v___y_1275_){
_start:
{
size_t v_sz_boxed_1276_; size_t v_i_boxed_1277_; lean_object* v_res_1278_; 
v_sz_boxed_1276_ = lean_unbox_usize(v_sz_1272_);
lean_dec(v_sz_1272_);
v_i_boxed_1277_ = lean_unbox_usize(v_i_1273_);
lean_dec(v_i_1273_);
v_res_1278_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0(v_sz_boxed_1276_, v_i_boxed_1277_, v_bs_1274_, v___y_1275_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_updateLeading(lean_object* v_stx_1279_){
_start:
{
lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v_fst_1282_; 
v___x_1280_ = lean_unsigned_to_nat(0u);
v___x_1281_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0(v_stx_1279_, v___x_1280_);
v_fst_1282_ = lean_ctor_get(v___x_1281_, 0);
lean_inc(v_fst_1282_);
lean_dec_ref(v___x_1281_);
return v_fst_1282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_updateTrailing(lean_object* v_trailing_1283_, lean_object* v_x_1284_){
_start:
{
switch(lean_obj_tag(v_x_1284_))
{
case 2:
{
lean_object* v_info_1285_; lean_object* v_val_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1294_; 
v_info_1285_ = lean_ctor_get(v_x_1284_, 0);
v_val_1286_ = lean_ctor_get(v_x_1284_, 1);
v_isSharedCheck_1294_ = !lean_is_exclusive(v_x_1284_);
if (v_isSharedCheck_1294_ == 0)
{
v___x_1288_ = v_x_1284_;
v_isShared_1289_ = v_isSharedCheck_1294_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_val_1286_);
lean_inc(v_info_1285_);
lean_dec(v_x_1284_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1294_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
lean_object* v___x_1290_; lean_object* v___x_1292_; 
v___x_1290_ = l_Lean_SourceInfo_updateTrailing(v_trailing_1283_, v_info_1285_);
if (v_isShared_1289_ == 0)
{
lean_ctor_set(v___x_1288_, 0, v___x_1290_);
v___x_1292_ = v___x_1288_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v___x_1290_);
lean_ctor_set(v_reuseFailAlloc_1293_, 1, v_val_1286_);
v___x_1292_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
return v___x_1292_;
}
}
}
case 3:
{
lean_object* v_info_1295_; lean_object* v_rawVal_1296_; lean_object* v_val_1297_; lean_object* v_preresolved_1298_; lean_object* v___x_1300_; uint8_t v_isShared_1301_; uint8_t v_isSharedCheck_1306_; 
v_info_1295_ = lean_ctor_get(v_x_1284_, 0);
v_rawVal_1296_ = lean_ctor_get(v_x_1284_, 1);
v_val_1297_ = lean_ctor_get(v_x_1284_, 2);
v_preresolved_1298_ = lean_ctor_get(v_x_1284_, 3);
v_isSharedCheck_1306_ = !lean_is_exclusive(v_x_1284_);
if (v_isSharedCheck_1306_ == 0)
{
v___x_1300_ = v_x_1284_;
v_isShared_1301_ = v_isSharedCheck_1306_;
goto v_resetjp_1299_;
}
else
{
lean_inc(v_preresolved_1298_);
lean_inc(v_val_1297_);
lean_inc(v_rawVal_1296_);
lean_inc(v_info_1295_);
lean_dec(v_x_1284_);
v___x_1300_ = lean_box(0);
v_isShared_1301_ = v_isSharedCheck_1306_;
goto v_resetjp_1299_;
}
v_resetjp_1299_:
{
lean_object* v___x_1302_; lean_object* v___x_1304_; 
v___x_1302_ = l_Lean_SourceInfo_updateTrailing(v_trailing_1283_, v_info_1295_);
if (v_isShared_1301_ == 0)
{
lean_ctor_set(v___x_1300_, 0, v___x_1302_);
v___x_1304_ = v___x_1300_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v___x_1302_);
lean_ctor_set(v_reuseFailAlloc_1305_, 1, v_rawVal_1296_);
lean_ctor_set(v_reuseFailAlloc_1305_, 2, v_val_1297_);
lean_ctor_set(v_reuseFailAlloc_1305_, 3, v_preresolved_1298_);
v___x_1304_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
return v___x_1304_;
}
}
}
case 1:
{
lean_object* v_info_1307_; lean_object* v_kind_1308_; lean_object* v_args_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; uint8_t v___x_1312_; 
v_info_1307_ = lean_ctor_get(v_x_1284_, 0);
v_kind_1308_ = lean_ctor_get(v_x_1284_, 1);
v_args_1309_ = lean_ctor_get(v_x_1284_, 2);
v___x_1310_ = lean_array_get_size(v_args_1309_);
v___x_1311_ = lean_unsigned_to_nat(0u);
v___x_1312_ = lean_nat_dec_eq(v___x_1310_, v___x_1311_);
if (v___x_1312_ == 0)
{
lean_object* v___x_1314_; uint8_t v_isShared_1315_; uint8_t v_isSharedCheck_1324_; 
lean_inc_ref(v_args_1309_);
lean_inc(v_kind_1308_);
lean_inc(v_info_1307_);
v_isSharedCheck_1324_ = !lean_is_exclusive(v_x_1284_);
if (v_isSharedCheck_1324_ == 0)
{
lean_object* v_unused_1325_; lean_object* v_unused_1326_; lean_object* v_unused_1327_; 
v_unused_1325_ = lean_ctor_get(v_x_1284_, 2);
lean_dec(v_unused_1325_);
v_unused_1326_ = lean_ctor_get(v_x_1284_, 1);
lean_dec(v_unused_1326_);
v_unused_1327_ = lean_ctor_get(v_x_1284_, 0);
lean_dec(v_unused_1327_);
v___x_1314_ = v_x_1284_;
v_isShared_1315_ = v_isSharedCheck_1324_;
goto v_resetjp_1313_;
}
else
{
lean_dec(v_x_1284_);
v___x_1314_ = lean_box(0);
v_isShared_1315_ = v_isSharedCheck_1324_;
goto v_resetjp_1313_;
}
v_resetjp_1313_:
{
lean_object* v___x_1316_; lean_object* v_i_1317_; lean_object* v___x_1318_; lean_object* v_last_1319_; lean_object* v_args_1320_; lean_object* v___x_1322_; 
v___x_1316_ = lean_unsigned_to_nat(1u);
v_i_1317_ = lean_nat_sub(v___x_1310_, v___x_1316_);
v___x_1318_ = lean_array_fget_borrowed(v_args_1309_, v_i_1317_);
lean_inc(v___x_1318_);
v_last_1319_ = l_Lean_Syntax_updateTrailing(v_trailing_1283_, v___x_1318_);
v_args_1320_ = lean_array_fset(v_args_1309_, v_i_1317_, v_last_1319_);
lean_dec(v_i_1317_);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 2, v_args_1320_);
v___x_1322_ = v___x_1314_;
goto v_reusejp_1321_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v_info_1307_);
lean_ctor_set(v_reuseFailAlloc_1323_, 1, v_kind_1308_);
lean_ctor_set(v_reuseFailAlloc_1323_, 2, v_args_1320_);
v___x_1322_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1321_;
}
v_reusejp_1321_:
{
return v___x_1322_;
}
}
}
else
{
lean_dec_ref(v_trailing_1283_);
return v_x_1284_;
}
}
default: 
{
lean_dec_ref(v_trailing_1283_);
return v_x_1284_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(lean_object* v_a_1328_, lean_object* v_b_1329_){
_start:
{
lean_object* v_countdown_1330_; lean_object* v_inner_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1354_; 
v_countdown_1330_ = lean_ctor_get(v_a_1328_, 0);
v_inner_1331_ = lean_ctor_get(v_a_1328_, 1);
v_isSharedCheck_1354_ = !lean_is_exclusive(v_a_1328_);
if (v_isSharedCheck_1354_ == 0)
{
v___x_1333_ = v_a_1328_;
v_isShared_1334_ = v_isSharedCheck_1354_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_inner_1331_);
lean_inc(v_countdown_1330_);
lean_dec(v_a_1328_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1354_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v___x_1335_; lean_object* v_it_1337_; lean_object* v_out_1338_; uint8_t v___x_1345_; 
v___x_1335_ = lean_unsigned_to_nat(1u);
v___x_1345_ = lean_nat_dec_eq(v_countdown_1330_, v___x_1335_);
if (v___x_1345_ == 0)
{
switch(lean_obj_tag(v_inner_1331_))
{
case 0:
{
lean_del_object(v___x_1333_);
lean_dec(v_countdown_1330_);
return v_b_1329_;
}
case 1:
{
lean_object* v_pre_1346_; lean_object* v_str_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; 
v_pre_1346_ = lean_ctor_get(v_inner_1331_, 0);
lean_inc(v_pre_1346_);
v_str_1347_ = lean_ctor_get(v_inner_1331_, 1);
lean_inc_ref(v_str_1347_);
lean_dec_ref_known(v_inner_1331_, 2);
v___x_1348_ = lean_box(0);
v___x_1349_ = l_Lean_Name_str___override(v___x_1348_, v_str_1347_);
v_it_1337_ = v_pre_1346_;
v_out_1338_ = v___x_1349_;
goto v___jp_1336_;
}
default: 
{
lean_object* v_pre_1350_; lean_object* v_i_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v_pre_1350_ = lean_ctor_get(v_inner_1331_, 0);
lean_inc(v_pre_1350_);
v_i_1351_ = lean_ctor_get(v_inner_1331_, 1);
lean_inc(v_i_1351_);
lean_dec_ref_known(v_inner_1331_, 2);
v___x_1352_ = lean_box(0);
v___x_1353_ = l_Lean_Name_num___override(v___x_1352_, v_i_1351_);
v_it_1337_ = v_pre_1350_;
v_out_1338_ = v___x_1353_;
goto v___jp_1336_;
}
}
}
else
{
lean_del_object(v___x_1333_);
lean_dec(v_inner_1331_);
lean_dec(v_countdown_1330_);
return v_b_1329_;
}
v___jp_1336_:
{
lean_object* v___x_1339_; lean_object* v___x_1341_; 
v___x_1339_ = lean_nat_sub(v_countdown_1330_, v___x_1335_);
lean_dec(v_countdown_1330_);
if (v_isShared_1334_ == 0)
{
lean_ctor_set(v___x_1333_, 1, v_it_1337_);
lean_ctor_set(v___x_1333_, 0, v___x_1339_);
v___x_1341_ = v___x_1333_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v___x_1339_);
lean_ctor_set(v_reuseFailAlloc_1344_, 1, v_it_1337_);
v___x_1341_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
lean_object* v___x_1342_; 
v___x_1342_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1342_, 0, v_out_1338_);
lean_ctor_set(v___x_1342_, 1, v_b_1329_);
v_a_1328_ = v___x_1341_;
v_b_1329_ = v___x_1342_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps(lean_object* v_n_1355_, lean_object* v_nFields_x3f_1356_){
_start:
{
if (lean_obj_tag(v_nFields_x3f_1356_) == 1)
{
lean_object* v_val_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; 
v_val_1357_ = lean_ctor_get(v_nFields_x3f_1356_, 0);
lean_inc_n(v_val_1357_, 2);
lean_dec_ref_known(v_nFields_x3f_1356_, 1);
v___x_1358_ = l_Lean_Name_dropLastComponents(v_n_1355_, v_val_1357_);
v___x_1359_ = l_Lean_Name_revIter(v_n_1355_);
lean_dec(v_n_1355_);
v___x_1360_ = lean_unsigned_to_nat(1u);
v___x_1361_ = lean_nat_add(v_val_1357_, v___x_1360_);
lean_dec(v_val_1357_);
v___x_1362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1362_, 0, v___x_1361_);
lean_ctor_set(v___x_1362_, 1, v___x_1359_);
v___x_1363_ = lean_box(0);
v___x_1364_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(v___x_1362_, v___x_1363_);
v___x_1365_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1365_, 0, v___x_1358_);
lean_ctor_set(v___x_1365_, 1, v___x_1364_);
return v___x_1365_;
}
else
{
lean_object* v___x_1366_; 
lean_dec(v_nFields_x3f_1356_);
v___x_1366_ = l_Lean_Name_components(v_n_1355_);
return v___x_1366_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0(lean_object* v_inst_1367_, lean_object* v_R_1368_, lean_object* v_a_1369_, lean_object* v_b_1370_){
_start:
{
lean_object* v___x_1371_; 
v___x_1371_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(v_a_1369_, v_b_1370_);
return v___x_1371_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_identComponents_x3f_spec__3(lean_object* v_msg_1372_){
_start:
{
lean_object* v___x_1373_; lean_object* v___x_1374_; 
v___x_1373_ = lean_box(0);
v___x_1374_ = lean_panic_fn_borrowed(v___x_1373_, v_msg_1372_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents_x3f___lam__0(lean_object* v_fst_1375_, lean_object* v_snd_1376_){
_start:
{
lean_object* v___x_1377_; 
v___x_1377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1377_, 0, v_fst_1375_);
lean_ctor_set(v___x_1377_, 1, v_snd_1376_);
return v___x_1377_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2(lean_object* v_x_1378_, lean_object* v_x_1379_){
_start:
{
if (lean_obj_tag(v_x_1379_) == 0)
{
return v_x_1378_;
}
else
{
lean_object* v_head_1380_; lean_object* v_tail_1381_; lean_object* v_startPos_1382_; lean_object* v_stopPos_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v_head_1380_ = lean_ctor_get(v_x_1379_, 0);
v_tail_1381_ = lean_ctor_get(v_x_1379_, 1);
v_startPos_1382_ = lean_ctor_get(v_head_1380_, 1);
v_stopPos_1383_ = lean_ctor_get(v_head_1380_, 2);
v___x_1384_ = lean_nat_sub(v_stopPos_1383_, v_startPos_1382_);
v___x_1385_ = lean_nat_add(v_x_1378_, v___x_1384_);
lean_dec(v___x_1384_);
lean_dec(v_x_1378_);
v___x_1386_ = lean_unsigned_to_nat(1u);
v___x_1387_ = lean_nat_add(v___x_1385_, v___x_1386_);
lean_dec(v___x_1385_);
v_x_1378_ = v___x_1387_;
v_x_1379_ = v_tail_1381_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2___boxed(lean_object* v_x_1389_, lean_object* v_x_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2(v_x_1389_, v_x_1390_);
lean_dec(v_x_1390_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1(lean_object* v_rawVal_1396_, lean_object* v_pos_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_){
_start:
{
if (lean_obj_tag(v_a_1398_) == 0)
{
lean_object* v___x_1400_; 
v___x_1400_ = l_List_reverse___redArg(v_a_1399_);
return v___x_1400_;
}
else
{
lean_object* v_head_1401_; lean_object* v_tail_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1420_; 
v_head_1401_ = lean_ctor_get(v_a_1398_, 0);
v_tail_1402_ = lean_ctor_get(v_a_1398_, 1);
v_isSharedCheck_1420_ = !lean_is_exclusive(v_a_1398_);
if (v_isSharedCheck_1420_ == 0)
{
v___x_1404_ = v_a_1398_;
v_isShared_1405_ = v_isSharedCheck_1420_;
goto v_resetjp_1403_;
}
else
{
lean_inc(v_tail_1402_);
lean_inc(v_head_1401_);
lean_dec(v_a_1398_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1420_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
lean_object* v_stopPos_1406_; lean_object* v_startPos_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v_info_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1417_; 
v_stopPos_1406_ = lean_ctor_get(v_head_1401_, 2);
lean_inc(v_stopPos_1406_);
lean_dec(v_head_1401_);
v_startPos_1407_ = lean_ctor_get(v_rawVal_1396_, 1);
v___x_1408_ = lean_nat_sub(v_stopPos_1406_, v_startPos_1407_);
lean_dec(v_stopPos_1406_);
v___x_1409_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___x_1410_ = lean_nat_add(v___x_1408_, v_pos_1397_);
lean_dec(v___x_1408_);
v___x_1411_ = lean_unsigned_to_nat(1u);
v___x_1412_ = lean_nat_add(v___x_1411_, v___x_1410_);
v_info_1413_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_1413_, 0, v___x_1409_);
lean_ctor_set(v_info_1413_, 1, v___x_1410_);
lean_ctor_set(v_info_1413_, 2, v___x_1409_);
lean_ctor_set(v_info_1413_, 3, v___x_1412_);
v___x_1414_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__1));
v___x_1415_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1415_, 0, v_info_1413_);
lean_ctor_set(v___x_1415_, 1, v___x_1414_);
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 1, v_a_1399_);
lean_ctor_set(v___x_1404_, 0, v___x_1415_);
v___x_1417_ = v___x_1404_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v___x_1415_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v_a_1399_);
v___x_1417_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
v_a_1398_ = v_tail_1402_;
v_a_1399_ = v___x_1417_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___boxed(lean_object* v_rawVal_1421_, lean_object* v_pos_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_){
_start:
{
lean_object* v_res_1425_; 
v_res_1425_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1(v_rawVal_1421_, v_pos_1422_, v_a_1423_, v_a_1424_);
lean_dec(v_pos_1422_);
lean_dec_ref(v_rawVal_1421_);
return v_res_1425_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0(lean_object* v_rawVal_1426_, lean_object* v_pos_1427_, lean_object* v_trailing_1428_, lean_object* v_leading_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_){
_start:
{
if (lean_obj_tag(v_a_1430_) == 0)
{
lean_object* v___x_1432_; 
lean_dec_ref(v_leading_1429_);
lean_dec_ref(v_trailing_1428_);
v___x_1432_ = l_List_reverse___redArg(v_a_1431_);
return v___x_1432_;
}
else
{
lean_object* v_head_1433_; lean_object* v_snd_1434_; lean_object* v_tail_1435_; lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1465_; 
v_head_1433_ = lean_ctor_get(v_a_1430_, 0);
lean_inc(v_head_1433_);
v_snd_1434_ = lean_ctor_get(v_head_1433_, 1);
lean_inc(v_snd_1434_);
v_tail_1435_ = lean_ctor_get(v_a_1430_, 1);
v_isSharedCheck_1465_ = !lean_is_exclusive(v_a_1430_);
if (v_isSharedCheck_1465_ == 0)
{
lean_object* v_unused_1466_; 
v_unused_1466_ = lean_ctor_get(v_a_1430_, 0);
lean_dec(v_unused_1466_);
v___x_1437_ = v_a_1430_;
v_isShared_1438_ = v_isSharedCheck_1465_;
goto v_resetjp_1436_;
}
else
{
lean_inc(v_tail_1435_);
lean_dec(v_a_1430_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1465_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
lean_object* v_fst_1439_; lean_object* v_startPos_1440_; lean_object* v_stopPos_1441_; lean_object* v_startPos_1442_; lean_object* v_stopPos_1443_; lean_object* v_off_1444_; lean_object* v___y_1446_; lean_object* v___y_1447_; lean_object* v___y_1459_; lean_object* v___x_1462_; uint8_t v_decide_1463_; 
v_fst_1439_ = lean_ctor_get(v_head_1433_, 0);
lean_inc(v_fst_1439_);
lean_dec(v_head_1433_);
v_startPos_1440_ = lean_ctor_get(v_snd_1434_, 1);
v_stopPos_1441_ = lean_ctor_get(v_snd_1434_, 2);
v_startPos_1442_ = lean_ctor_get(v_rawVal_1426_, 1);
v_stopPos_1443_ = lean_ctor_get(v_rawVal_1426_, 2);
v_off_1444_ = lean_nat_sub(v_startPos_1440_, v_startPos_1442_);
v___x_1462_ = lean_unsigned_to_nat(0u);
v_decide_1463_ = lean_nat_dec_eq(v_off_1444_, v___x_1462_);
if (v_decide_1463_ == 0)
{
lean_object* v___x_1464_; 
v___x_1464_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___y_1459_ = v___x_1464_;
goto v___jp_1458_;
}
else
{
lean_inc_ref(v_leading_1429_);
v___y_1459_ = v_leading_1429_;
goto v___jp_1458_;
}
v___jp_1445_:
{
lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v_info_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1455_; 
v___x_1448_ = lean_nat_add(v_off_1444_, v_pos_1427_);
lean_dec(v_off_1444_);
v___x_1449_ = lean_nat_sub(v_stopPos_1441_, v_startPos_1440_);
v___x_1450_ = lean_nat_add(v___x_1449_, v___x_1448_);
lean_dec(v___x_1449_);
v_info_1451_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_1451_, 0, v___y_1446_);
lean_ctor_set(v_info_1451_, 1, v___x_1448_);
lean_ctor_set(v_info_1451_, 2, v___y_1447_);
lean_ctor_set(v_info_1451_, 3, v___x_1450_);
v___x_1452_ = lean_box(0);
v___x_1453_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1453_, 0, v_info_1451_);
lean_ctor_set(v___x_1453_, 1, v_snd_1434_);
lean_ctor_set(v___x_1453_, 2, v_fst_1439_);
lean_ctor_set(v___x_1453_, 3, v___x_1452_);
if (v_isShared_1438_ == 0)
{
lean_ctor_set(v___x_1437_, 1, v_a_1431_);
lean_ctor_set(v___x_1437_, 0, v___x_1453_);
v___x_1455_ = v___x_1437_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v___x_1453_);
lean_ctor_set(v_reuseFailAlloc_1457_, 1, v_a_1431_);
v___x_1455_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
v_a_1430_ = v_tail_1435_;
v_a_1431_ = v___x_1455_;
goto _start;
}
}
v___jp_1458_:
{
uint8_t v_decide_1460_; 
v_decide_1460_ = lean_nat_dec_eq(v_stopPos_1441_, v_stopPos_1443_);
if (v_decide_1460_ == 0)
{
lean_object* v___x_1461_; 
v___x_1461_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___y_1446_ = v___y_1459_;
v___y_1447_ = v___x_1461_;
goto v___jp_1445_;
}
else
{
lean_inc_ref(v_trailing_1428_);
v___y_1446_ = v___y_1459_;
v___y_1447_ = v_trailing_1428_;
goto v___jp_1445_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0___boxed(lean_object* v_rawVal_1467_, lean_object* v_pos_1468_, lean_object* v_trailing_1469_, lean_object* v_leading_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_){
_start:
{
lean_object* v_res_1473_; 
v_res_1473_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0(v_rawVal_1467_, v_pos_1468_, v_trailing_1469_, v_leading_1470_, v_a_1471_, v_a_1472_);
lean_dec(v_pos_1468_);
lean_dec_ref(v_rawVal_1467_);
return v_res_1473_;
}
}
static lean_object* _init_l_Lean_Syntax_identComponents_x3f___closed__6(void){
_start:
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___x_1482_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__5));
v___x_1483_ = lean_unsigned_to_nat(9u);
v___x_1484_ = lean_unsigned_to_nat(359u);
v___x_1485_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__4));
v___x_1486_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__3));
v___x_1487_ = l_mkPanicMessageWithDecl(v___x_1486_, v___x_1485_, v___x_1484_, v___x_1483_, v___x_1482_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents_x3f(lean_object* v_stx_1488_, lean_object* v_nFields_x3f_1489_){
_start:
{
if (lean_obj_tag(v_stx_1488_) == 3)
{
lean_object* v_info_1490_; 
v_info_1490_ = lean_ctor_get(v_stx_1488_, 0);
lean_inc(v_info_1490_);
if (lean_obj_tag(v_info_1490_) == 0)
{
lean_object* v_rawVal_1491_; lean_object* v_val_1492_; lean_object* v_leading_1493_; lean_object* v_pos_1494_; lean_object* v_trailing_1495_; lean_object* v_rawComps_1496_; uint8_t v___x_1497_; 
v_rawVal_1491_ = lean_ctor_get(v_stx_1488_, 1);
lean_inc_ref_n(v_rawVal_1491_, 2);
v_val_1492_ = lean_ctor_get(v_stx_1488_, 2);
lean_inc(v_val_1492_);
lean_dec_ref_known(v_stx_1488_, 4);
v_leading_1493_ = lean_ctor_get(v_info_1490_, 0);
lean_inc_ref(v_leading_1493_);
v_pos_1494_ = lean_ctor_get(v_info_1490_, 1);
lean_inc(v_pos_1494_);
v_trailing_1495_ = lean_ctor_get(v_info_1490_, 2);
lean_inc_ref(v_trailing_1495_);
lean_dec_ref_known(v_info_1490_, 4);
v_rawComps_1496_ = l_Lean_Syntax_splitNameLit(v_rawVal_1491_);
v___x_1497_ = l_List_isEmpty___redArg(v_rawComps_1496_);
if (v___x_1497_ == 0)
{
lean_object* v___f_1498_; lean_object* v_val_1499_; lean_object* v_nameComps_1500_; lean_object* v___y_1502_; 
v___f_1498_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__0));
v_val_1499_ = l_Lean_Name_eraseMacroScopes(v_val_1492_);
lean_dec(v_val_1492_);
lean_inc(v_nFields_x3f_1489_);
v_nameComps_1500_ = l___private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps(v_val_1499_, v_nFields_x3f_1489_);
if (lean_obj_tag(v_nFields_x3f_1489_) == 1)
{
lean_object* v_val_1517_; lean_object* v_str_1518_; lean_object* v_startPos_1519_; lean_object* v_stopPos_1520_; lean_object* v___x_1521_; lean_object* v_nPrefix_1522_; lean_object* v___y_1524_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v_prefixSz_1530_; lean_object* v___x_1531_; lean_object* v_prefixSz_1532_; lean_object* v___y_1534_; uint8_t v___x_1539_; 
v_val_1517_ = lean_ctor_get(v_nFields_x3f_1489_, 0);
lean_inc(v_val_1517_);
lean_dec_ref_known(v_nFields_x3f_1489_, 1);
v_str_1518_ = lean_ctor_get(v_rawVal_1491_, 0);
v_startPos_1519_ = lean_ctor_get(v_rawVal_1491_, 1);
v_stopPos_1520_ = lean_ctor_get(v_rawVal_1491_, 2);
v___x_1521_ = l_List_lengthTR___redArg(v_rawComps_1496_);
v_nPrefix_1522_ = lean_nat_sub(v___x_1521_, v_val_1517_);
lean_dec(v_val_1517_);
lean_dec(v___x_1521_);
v___x_1527_ = lean_unsigned_to_nat(0u);
v___x_1528_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__2));
lean_inc(v_nPrefix_1522_);
lean_inc(v_rawComps_1496_);
v___x_1529_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_rawComps_1496_, v_rawComps_1496_, v_nPrefix_1522_, v___x_1528_);
v_prefixSz_1530_ = l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2(v___x_1527_, v___x_1529_);
lean_dec(v___x_1529_);
v___x_1531_ = lean_unsigned_to_nat(1u);
v_prefixSz_1532_ = lean_nat_sub(v_prefixSz_1530_, v___x_1531_);
lean_dec(v_prefixSz_1530_);
v___x_1539_ = lean_nat_dec_le(v_prefixSz_1532_, v___x_1527_);
if (v___x_1539_ == 0)
{
uint8_t v___x_1540_; 
v___x_1540_ = lean_nat_dec_le(v_stopPos_1520_, v_startPos_1519_);
if (v___x_1540_ == 0)
{
lean_inc(v_startPos_1519_);
v___y_1534_ = v_startPos_1519_;
goto v___jp_1533_;
}
else
{
lean_inc(v_stopPos_1520_);
v___y_1534_ = v_stopPos_1520_;
goto v___jp_1533_;
}
}
else
{
lean_object* v___x_1541_; 
lean_dec(v_prefixSz_1532_);
v___x_1541_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___y_1524_ = v___x_1541_;
goto v___jp_1523_;
}
v___jp_1523_:
{
lean_object* v___x_1525_; lean_object* v___x_1526_; 
v___x_1525_ = l_List_drop___redArg(v_nPrefix_1522_, v_rawComps_1496_);
lean_dec(v_rawComps_1496_);
v___x_1526_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___y_1524_);
lean_ctor_set(v___x_1526_, 1, v___x_1525_);
v___y_1502_ = v___x_1526_;
goto v___jp_1501_;
}
v___jp_1533_:
{
lean_object* v___x_1535_; uint8_t v___x_1536_; 
v___x_1535_ = lean_nat_add(v_startPos_1519_, v_prefixSz_1532_);
lean_dec(v_prefixSz_1532_);
v___x_1536_ = lean_nat_dec_le(v_stopPos_1520_, v___x_1535_);
if (v___x_1536_ == 0)
{
lean_object* v___x_1537_; 
lean_inc_ref(v_str_1518_);
v___x_1537_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1537_, 0, v_str_1518_);
lean_ctor_set(v___x_1537_, 1, v___y_1534_);
lean_ctor_set(v___x_1537_, 2, v___x_1535_);
v___y_1524_ = v___x_1537_;
goto v___jp_1523_;
}
else
{
lean_object* v___x_1538_; 
lean_dec(v___x_1535_);
lean_inc(v_stopPos_1520_);
lean_inc_ref(v_str_1518_);
v___x_1538_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1538_, 0, v_str_1518_);
lean_ctor_set(v___x_1538_, 1, v___y_1534_);
lean_ctor_set(v___x_1538_, 2, v_stopPos_1520_);
v___y_1524_ = v___x_1538_;
goto v___jp_1523_;
}
}
}
else
{
lean_dec(v_nFields_x3f_1489_);
v___y_1502_ = v_rawComps_1496_;
goto v___jp_1501_;
}
v___jp_1501_:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; uint8_t v___x_1505_; 
v___x_1503_ = l_List_lengthTR___redArg(v_nameComps_1500_);
v___x_1504_ = l_List_lengthTR___redArg(v___y_1502_);
v___x_1505_ = lean_nat_dec_eq(v___x_1503_, v___x_1504_);
lean_dec(v___x_1504_);
lean_dec(v___x_1503_);
if (v___x_1505_ == 0)
{
lean_object* v___x_1506_; 
lean_dec(v___y_1502_);
lean_dec(v_nameComps_1500_);
lean_dec_ref(v_trailing_1495_);
lean_dec(v_pos_1494_);
lean_dec_ref(v_leading_1493_);
lean_dec_ref(v_rawVal_1491_);
v___x_1506_ = lean_box(0);
return v___x_1506_;
}
else
{
lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v_comps_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v_seps_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1507_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__1));
lean_inc(v___y_1502_);
v___x_1508_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_box(0), lean_box(0), lean_box(0), v___f_1498_, v_nameComps_1500_, v___y_1502_, v___x_1507_);
v___x_1509_ = lean_box(0);
v_comps_1510_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0(v_rawVal_1491_, v_pos_1494_, v_trailing_1495_, v_leading_1493_, v___x_1508_, v___x_1509_);
v___x_1511_ = lean_array_mk(v___y_1502_);
v___x_1512_ = lean_array_pop(v___x_1511_);
v___x_1513_ = lean_array_to_list(v___x_1512_);
v_seps_1514_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1(v_rawVal_1491_, v_pos_1494_, v___x_1513_, v___x_1509_);
lean_dec(v_pos_1494_);
lean_dec_ref(v_rawVal_1491_);
v___x_1515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1515_, 0, v_comps_1510_);
lean_ctor_set(v___x_1515_, 1, v_seps_1514_);
v___x_1516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1515_);
return v___x_1516_;
}
}
}
else
{
lean_object* v___x_1542_; 
lean_dec(v_rawComps_1496_);
lean_dec_ref(v_trailing_1495_);
lean_dec(v_pos_1494_);
lean_dec_ref(v_leading_1493_);
lean_dec(v_val_1492_);
lean_dec_ref(v_rawVal_1491_);
lean_dec(v_nFields_x3f_1489_);
v___x_1542_ = lean_box(0);
return v___x_1542_;
}
}
else
{
lean_object* v___x_1543_; 
lean_dec(v_info_1490_);
lean_dec_ref_known(v_stx_1488_, 4);
lean_dec(v_nFields_x3f_1489_);
v___x_1543_ = lean_box(0);
return v___x_1543_;
}
}
else
{
lean_object* v___x_1544_; lean_object* v___x_1545_; 
lean_dec(v_nFields_x3f_1489_);
lean_dec(v_stx_1488_);
v___x_1544_ = lean_obj_once(&l_Lean_Syntax_identComponents_x3f___closed__6, &l_Lean_Syntax_identComponents_x3f___closed__6_once, _init_l_Lean_Syntax_identComponents_x3f___closed__6);
v___x_1545_ = l_panic___at___00Lean_Syntax_identComponents_x3f_spec__3(v___x_1544_);
return v___x_1545_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_identComponents_nameComps(lean_object* v_n_1546_, lean_object* v_nFields_x3f_1547_){
_start:
{
if (lean_obj_tag(v_nFields_x3f_1547_) == 1)
{
lean_object* v_val_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; 
v_val_1548_ = lean_ctor_get(v_nFields_x3f_1547_, 0);
lean_inc_n(v_val_1548_, 2);
lean_dec_ref_known(v_nFields_x3f_1547_, 1);
v___x_1549_ = l_Lean_Name_dropLastComponents(v_n_1546_, v_val_1548_);
v___x_1550_ = l_Lean_Name_revIter(v_n_1546_);
lean_dec(v_n_1546_);
v___x_1551_ = lean_unsigned_to_nat(1u);
v___x_1552_ = lean_nat_add(v_val_1548_, v___x_1551_);
lean_dec(v_val_1548_);
v___x_1553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1552_);
lean_ctor_set(v___x_1553_, 1, v___x_1550_);
v___x_1554_ = lean_box(0);
v___x_1555_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(v___x_1553_, v___x_1554_);
v___x_1556_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1549_);
lean_ctor_set(v___x_1556_, 1, v___x_1555_);
return v___x_1556_;
}
else
{
lean_object* v___x_1557_; 
lean_dec(v_nFields_x3f_1547_);
v___x_1557_ = l_Lean_Name_components(v_n_1546_);
return v___x_1557_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_identComponents_spec__1(lean_object* v_msg_1558_){
_start:
{
lean_object* v___x_1559_; lean_object* v___x_1560_; 
v___x_1559_ = lean_box(0);
v___x_1560_ = lean_panic_fn_borrowed(v___x_1559_, v_msg_1558_);
return v___x_1560_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_spec__0(lean_object* v_info_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_){
_start:
{
if (lean_obj_tag(v_a_1562_) == 0)
{
lean_object* v___x_1564_; 
lean_dec(v_info_1561_);
v___x_1564_ = l_List_reverse___redArg(v_a_1563_);
return v___x_1564_;
}
else
{
lean_object* v_head_1565_; lean_object* v_tail_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1581_; 
v_head_1565_ = lean_ctor_get(v_a_1562_, 0);
v_tail_1566_ = lean_ctor_get(v_a_1562_, 1);
v_isSharedCheck_1581_ = !lean_is_exclusive(v_a_1562_);
if (v_isSharedCheck_1581_ == 0)
{
v___x_1568_ = v_a_1562_;
v_isShared_1569_ = v_isSharedCheck_1581_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_tail_1566_);
lean_inc(v_head_1565_);
lean_dec(v_a_1562_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1581_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
uint8_t v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1578_; 
v___x_1570_ = 1;
lean_inc(v_head_1565_);
v___x_1571_ = l_Lean_Name_toString(v_head_1565_, v___x_1570_);
v___x_1572_ = lean_unsigned_to_nat(0u);
v___x_1573_ = lean_string_utf8_byte_size(v___x_1571_);
v___x_1574_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1571_);
lean_ctor_set(v___x_1574_, 1, v___x_1572_);
lean_ctor_set(v___x_1574_, 2, v___x_1573_);
v___x_1575_ = lean_box(0);
lean_inc(v_info_1561_);
v___x_1576_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1576_, 0, v_info_1561_);
lean_ctor_set(v___x_1576_, 1, v___x_1574_);
lean_ctor_set(v___x_1576_, 2, v_head_1565_);
lean_ctor_set(v___x_1576_, 3, v___x_1575_);
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 1, v_a_1563_);
lean_ctor_set(v___x_1568_, 0, v___x_1576_);
v___x_1578_ = v___x_1568_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v___x_1576_);
lean_ctor_set(v_reuseFailAlloc_1580_, 1, v_a_1563_);
v___x_1578_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
v_a_1562_ = v_tail_1566_;
v_a_1563_ = v___x_1578_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_Lean_Syntax_identComponents___closed__1(void){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1583_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__5));
v___x_1584_ = lean_unsigned_to_nat(9u);
v___x_1585_ = lean_unsigned_to_nat(391u);
v___x_1586_ = ((lean_object*)(l_Lean_Syntax_identComponents___closed__0));
v___x_1587_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__3));
v___x_1588_ = l_mkPanicMessageWithDecl(v___x_1587_, v___x_1586_, v___x_1585_, v___x_1584_, v___x_1583_);
return v___x_1588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents(lean_object* v_stx_1589_, lean_object* v_nFields_x3f_1590_){
_start:
{
if (lean_obj_tag(v_stx_1589_) == 3)
{
lean_object* v_info_1591_; lean_object* v_rawVal_1592_; lean_object* v_val_1593_; lean_object* v_val_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; uint8_t v___x_1597_; 
v_info_1591_ = lean_ctor_get(v_stx_1589_, 0);
lean_inc(v_info_1591_);
v_rawVal_1592_ = lean_ctor_get(v_stx_1589_, 1);
v_val_1593_ = lean_ctor_get(v_stx_1589_, 2);
v_val_1594_ = l_Lean_Name_eraseMacroScopes(v_val_1593_);
v___x_1595_ = l_Lean_Name_getNumParts(v_val_1594_);
v___x_1596_ = lean_unsigned_to_nat(1u);
v___x_1597_ = lean_nat_dec_le(v___x_1595_, v___x_1596_);
lean_dec(v___x_1595_);
if (v___x_1597_ == 0)
{
if (lean_obj_tag(v_info_1591_) == 0)
{
lean_object* v___x_1598_; 
lean_inc(v_nFields_x3f_1590_);
v___x_1598_ = l_Lean_Syntax_identComponents_x3f(v_stx_1589_, v_nFields_x3f_1590_);
if (lean_obj_tag(v___x_1598_) == 1)
{
lean_object* v_val_1599_; lean_object* v_fst_1600_; 
lean_dec_ref_known(v_info_1591_, 4);
lean_dec(v_val_1594_);
lean_dec(v_nFields_x3f_1590_);
v_val_1599_ = lean_ctor_get(v___x_1598_, 0);
lean_inc(v_val_1599_);
lean_dec_ref_known(v___x_1598_, 1);
v_fst_1600_ = lean_ctor_get(v_val_1599_, 0);
lean_inc(v_fst_1600_);
lean_dec(v_val_1599_);
return v_fst_1600_;
}
else
{
lean_object* v_nameComps_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; 
lean_dec(v___x_1598_);
v_nameComps_1601_ = l___private_Lean_Syntax_0__Lean_Syntax_identComponents_nameComps(v_val_1594_, v_nFields_x3f_1590_);
v___x_1602_ = lean_box(0);
v___x_1603_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_spec__0(v_info_1591_, v_nameComps_1601_, v___x_1602_);
return v___x_1603_;
}
}
else
{
lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; 
lean_dec_ref_known(v_stx_1589_, 4);
v___x_1604_ = l___private_Lean_Syntax_0__Lean_Syntax_identComponents_nameComps(v_val_1594_, v_nFields_x3f_1590_);
v___x_1605_ = lean_box(0);
v___x_1606_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_spec__0(v_info_1591_, v___x_1604_, v___x_1605_);
return v___x_1606_;
}
}
else
{
lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1615_; 
lean_inc_ref(v_rawVal_1592_);
lean_dec(v_nFields_x3f_1590_);
v_isSharedCheck_1615_ = !lean_is_exclusive(v_stx_1589_);
if (v_isSharedCheck_1615_ == 0)
{
lean_object* v_unused_1616_; lean_object* v_unused_1617_; lean_object* v_unused_1618_; lean_object* v_unused_1619_; 
v_unused_1616_ = lean_ctor_get(v_stx_1589_, 3);
lean_dec(v_unused_1616_);
v_unused_1617_ = lean_ctor_get(v_stx_1589_, 2);
lean_dec(v_unused_1617_);
v_unused_1618_ = lean_ctor_get(v_stx_1589_, 1);
lean_dec(v_unused_1618_);
v_unused_1619_ = lean_ctor_get(v_stx_1589_, 0);
lean_dec(v_unused_1619_);
v___x_1608_ = v_stx_1589_;
v_isShared_1609_ = v_isSharedCheck_1615_;
goto v_resetjp_1607_;
}
else
{
lean_dec(v_stx_1589_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1615_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1610_; lean_object* v___x_1612_; 
v___x_1610_ = lean_box(0);
if (v_isShared_1609_ == 0)
{
lean_ctor_set(v___x_1608_, 3, v___x_1610_);
lean_ctor_set(v___x_1608_, 2, v_val_1594_);
v___x_1612_ = v___x_1608_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v_info_1591_);
lean_ctor_set(v_reuseFailAlloc_1614_, 1, v_rawVal_1592_);
lean_ctor_set(v_reuseFailAlloc_1614_, 2, v_val_1594_);
lean_ctor_set(v_reuseFailAlloc_1614_, 3, v___x_1610_);
v___x_1612_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
lean_object* v___x_1613_; 
v___x_1613_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1613_, 0, v___x_1612_);
lean_ctor_set(v___x_1613_, 1, v___x_1610_);
return v___x_1613_;
}
}
}
}
else
{
lean_object* v___x_1620_; lean_object* v___x_1621_; 
lean_dec(v_nFields_x3f_1590_);
lean_dec(v_stx_1589_);
v___x_1620_ = lean_obj_once(&l_Lean_Syntax_identComponents___closed__1, &l_Lean_Syntax_identComponents___closed__1_once, _init_l_Lean_Syntax_identComponents___closed__1);
v___x_1621_ = l_panic___at___00Lean_Syntax_identComponents_spec__1(v___x_1620_);
return v___x_1621_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_topDown(lean_object* v_stx_1622_, uint8_t v_firstChoiceOnly_1623_){
_start:
{
lean_object* v___x_1624_; 
v___x_1624_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1624_, 0, v_stx_1622_);
lean_ctor_set_uint8(v___x_1624_, sizeof(void*)*1, v_firstChoiceOnly_1623_);
return v___x_1624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_topDown___boxed(lean_object* v_stx_1625_, lean_object* v_firstChoiceOnly_1626_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1627_; lean_object* v_res_1628_; 
v_firstChoiceOnly_boxed_1627_ = lean_unbox(v_firstChoiceOnly_1626_);
v_res_1628_ = l_Lean_Syntax_topDown(v_stx_1625_, v_firstChoiceOnly_boxed_1627_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__0(lean_object* v_toPure_1629_, lean_object* v_____r_1630_, lean_object* v_b_1631_){
_start:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; 
v___x_1632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1632_, 0, v_b_1631_);
v___x_1633_ = lean_apply_2(v_toPure_1629_, lean_box(0), v___x_1632_);
return v___x_1633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__1(lean_object* v___f_1634_, lean_object* v_toPure_1635_, lean_object* v_____s_1636_){
_start:
{
lean_object* v_fst_1637_; 
v_fst_1637_ = lean_ctor_get(v_____s_1636_, 0);
if (lean_obj_tag(v_fst_1637_) == 0)
{
lean_object* v_snd_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; 
lean_dec(v_toPure_1635_);
v_snd_1638_ = lean_ctor_get(v_____s_1636_, 1);
lean_inc(v_snd_1638_);
lean_dec_ref(v_____s_1636_);
v___x_1639_ = lean_box(0);
v___x_1640_ = lean_apply_2(v___f_1634_, v___x_1639_, v_snd_1638_);
return v___x_1640_;
}
else
{
lean_object* v_val_1641_; lean_object* v___x_1642_; 
lean_inc_ref(v_fst_1637_);
lean_dec_ref(v_____s_1636_);
lean_dec(v___f_1634_);
v_val_1641_ = lean_ctor_get(v_fst_1637_, 0);
lean_inc(v_val_1641_);
lean_dec_ref_known(v_fst_1637_, 1);
v___x_1642_ = lean_apply_2(v_toPure_1635_, lean_box(0), v_val_1641_);
return v___x_1642_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__2(lean_object* v_snd_1643_, lean_object* v_toPure_1644_, lean_object* v___x_1645_, lean_object* v_____do__lift_1646_){
_start:
{
if (lean_obj_tag(v_____do__lift_1646_) == 0)
{
lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
lean_dec(v___x_1645_);
v___x_1647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1647_, 0, v_____do__lift_1646_);
v___x_1648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1648_, 0, v___x_1647_);
lean_ctor_set(v___x_1648_, 1, v_snd_1643_);
v___x_1649_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1648_);
v___x_1650_ = lean_apply_2(v_toPure_1644_, lean_box(0), v___x_1649_);
return v___x_1650_;
}
else
{
lean_object* v_a_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1660_; 
lean_dec(v_snd_1643_);
v_a_1651_ = lean_ctor_get(v_____do__lift_1646_, 0);
v_isSharedCheck_1660_ = !lean_is_exclusive(v_____do__lift_1646_);
if (v_isSharedCheck_1660_ == 0)
{
v___x_1653_ = v_____do__lift_1646_;
v_isShared_1654_ = v_isSharedCheck_1660_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_a_1651_);
lean_dec(v_____do__lift_1646_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1660_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1655_; lean_object* v___x_1657_; 
v___x_1655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1645_);
lean_ctor_set(v___x_1655_, 1, v_a_1651_);
if (v_isShared_1654_ == 0)
{
lean_ctor_set(v___x_1653_, 0, v___x_1655_);
v___x_1657_ = v___x_1653_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v___x_1655_);
v___x_1657_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
lean_object* v___x_1658_; 
v___x_1658_ = lean_apply_2(v_toPure_1644_, lean_box(0), v___x_1657_);
return v___x_1658_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3___boxed(lean_object* v_toPure_1661_, lean_object* v___x_1662_, lean_object* v_inst_1663_, lean_object* v_f_1664_, lean_object* v_firstChoiceOnly_1665_, lean_object* v_toBind_1666_, lean_object* v_a_1667_, lean_object* v_x_1668_, lean_object* v___y_1669_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1670_; lean_object* v_res_1671_; 
v_firstChoiceOnly_boxed_1670_ = lean_unbox(v_firstChoiceOnly_1665_);
v_res_1671_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3(v_toPure_1661_, v___x_1662_, v_inst_1663_, v_f_1664_, v_firstChoiceOnly_boxed_1670_, v_toBind_1666_, v_a_1667_, v_x_1668_, v___y_1669_);
return v_res_1671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4(lean_object* v_toPure_1675_, lean_object* v_stx_1676_, lean_object* v_inst_1677_, lean_object* v_f_1678_, uint8_t v_firstChoiceOnly_1679_, lean_object* v_toBind_1680_, lean_object* v___f_1681_, lean_object* v___x_1682_, lean_object* v___f_1683_, lean_object* v_____do__lift_1684_){
_start:
{
if (lean_obj_tag(v_____do__lift_1684_) == 0)
{
lean_object* v___x_1685_; 
lean_dec(v___f_1683_);
lean_dec(v___f_1681_);
lean_dec(v_toBind_1680_);
lean_dec(v_f_1678_);
lean_dec_ref(v_inst_1677_);
lean_dec(v_stx_1676_);
v___x_1685_ = lean_apply_2(v_toPure_1675_, lean_box(0), v_____do__lift_1684_);
return v___x_1685_;
}
else
{
if (lean_obj_tag(v_stx_1676_) == 1)
{
lean_object* v_a_1686_; lean_object* v_kind_1687_; lean_object* v_args_1688_; 
lean_dec(v___f_1683_);
v_a_1686_ = lean_ctor_get(v_____do__lift_1684_, 0);
lean_inc(v_a_1686_);
lean_dec_ref_known(v_____do__lift_1684_, 1);
v_kind_1687_ = lean_ctor_get(v_stx_1676_, 1);
lean_inc(v_kind_1687_);
v_args_1688_ = lean_ctor_get(v_stx_1676_, 2);
lean_inc_ref(v_args_1688_);
lean_dec_ref_known(v_stx_1676_, 3);
if (v_firstChoiceOnly_1679_ == 0)
{
lean_dec(v_kind_1687_);
goto v___jp_1689_;
}
else
{
lean_object* v___x_1698_; uint8_t v___x_1699_; 
v___x_1698_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1699_ = lean_name_eq(v_kind_1687_, v___x_1698_);
lean_dec(v_kind_1687_);
if (v___x_1699_ == 0)
{
goto v___jp_1689_;
}
else
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; 
lean_dec(v___f_1681_);
lean_dec(v_toBind_1680_);
lean_dec(v_toPure_1675_);
v___x_1700_ = lean_unsigned_to_nat(0u);
v___x_1701_ = lean_array_get(v___x_1682_, v_args_1688_, v___x_1700_);
lean_dec_ref(v_args_1688_);
v___x_1702_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1677_, v_f_1678_, v_firstChoiceOnly_1679_, v___x_1701_, v_a_1686_);
return v___x_1702_;
}
}
v___jp_1689_:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___f_1692_; lean_object* v___x_1693_; size_t v_sz_1694_; size_t v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
v___x_1690_ = lean_box(0);
v___x_1691_ = lean_box(v_firstChoiceOnly_1679_);
lean_inc(v_toBind_1680_);
lean_inc_ref(v_inst_1677_);
v___f_1692_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3___boxed), 9, 6);
lean_closure_set(v___f_1692_, 0, v_toPure_1675_);
lean_closure_set(v___f_1692_, 1, v___x_1690_);
lean_closure_set(v___f_1692_, 2, v_inst_1677_);
lean_closure_set(v___f_1692_, 3, v_f_1678_);
lean_closure_set(v___f_1692_, 4, v___x_1691_);
lean_closure_set(v___f_1692_, 5, v_toBind_1680_);
v___x_1693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1690_);
lean_ctor_set(v___x_1693_, 1, v_a_1686_);
v_sz_1694_ = lean_array_size(v_args_1688_);
v___x_1695_ = ((size_t)0ULL);
v___x_1696_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1677_, v_args_1688_, v___f_1692_, v_sz_1694_, v___x_1695_, v___x_1693_);
v___x_1697_ = lean_apply_4(v_toBind_1680_, lean_box(0), lean_box(0), v___x_1696_, v___f_1681_);
return v___x_1697_;
}
}
else
{
lean_object* v_a_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
lean_dec(v___f_1681_);
lean_dec(v_toBind_1680_);
lean_dec(v_f_1678_);
lean_dec_ref(v_inst_1677_);
lean_dec(v_stx_1676_);
lean_dec(v_toPure_1675_);
v_a_1703_ = lean_ctor_get(v_____do__lift_1684_, 0);
lean_inc(v_a_1703_);
lean_dec_ref_known(v_____do__lift_1684_, 1);
v___x_1704_ = lean_box(0);
v___x_1705_ = lean_apply_2(v___f_1683_, v___x_1704_, v_a_1703_);
return v___x_1705_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___boxed(lean_object* v_toPure_1706_, lean_object* v_stx_1707_, lean_object* v_inst_1708_, lean_object* v_f_1709_, lean_object* v_firstChoiceOnly_1710_, lean_object* v_toBind_1711_, lean_object* v___f_1712_, lean_object* v___x_1713_, lean_object* v___f_1714_, lean_object* v_____do__lift_1715_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1716_; lean_object* v_res_1717_; 
v_firstChoiceOnly_boxed_1716_ = lean_unbox(v_firstChoiceOnly_1710_);
v_res_1717_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4(v_toPure_1706_, v_stx_1707_, v_inst_1708_, v_f_1709_, v_firstChoiceOnly_boxed_1716_, v_toBind_1711_, v___f_1712_, v___x_1713_, v___f_1714_, v_____do__lift_1715_);
lean_dec(v___x_1713_);
return v_res_1717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(lean_object* v_inst_1718_, lean_object* v_f_1719_, uint8_t v_firstChoiceOnly_1720_, lean_object* v_stx_1721_, lean_object* v_b_1722_){
_start:
{
lean_object* v_toApplicative_1723_; lean_object* v_toBind_1724_; lean_object* v_toPure_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___f_1728_; lean_object* v___f_1729_; lean_object* v___x_1730_; lean_object* v___f_1731_; lean_object* v___x_1732_; 
v_toApplicative_1723_ = lean_ctor_get(v_inst_1718_, 0);
v_toBind_1724_ = lean_ctor_get(v_inst_1718_, 1);
lean_inc_n(v_toBind_1724_, 2);
v_toPure_1725_ = lean_ctor_get(v_toApplicative_1723_, 1);
lean_inc_n(v_toPure_1725_, 3);
v___x_1726_ = lean_box(0);
lean_inc(v_f_1719_);
lean_inc(v_stx_1721_);
v___x_1727_ = lean_apply_2(v_f_1719_, v_stx_1721_, v_b_1722_);
v___f_1728_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1728_, 0, v_toPure_1725_);
lean_inc_ref(v___f_1728_);
v___f_1729_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1729_, 0, v___f_1728_);
lean_closure_set(v___f_1729_, 1, v_toPure_1725_);
v___x_1730_ = lean_box(v_firstChoiceOnly_1720_);
v___f_1731_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___boxed), 10, 9);
lean_closure_set(v___f_1731_, 0, v_toPure_1725_);
lean_closure_set(v___f_1731_, 1, v_stx_1721_);
lean_closure_set(v___f_1731_, 2, v_inst_1718_);
lean_closure_set(v___f_1731_, 3, v_f_1719_);
lean_closure_set(v___f_1731_, 4, v___x_1730_);
lean_closure_set(v___f_1731_, 5, v_toBind_1724_);
lean_closure_set(v___f_1731_, 6, v___f_1729_);
lean_closure_set(v___f_1731_, 7, v___x_1726_);
lean_closure_set(v___f_1731_, 8, v___f_1728_);
v___x_1732_ = lean_apply_4(v_toBind_1724_, lean_box(0), lean_box(0), v___x_1727_, v___f_1731_);
return v___x_1732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3(lean_object* v_toPure_1733_, lean_object* v___x_1734_, lean_object* v_inst_1735_, lean_object* v_f_1736_, uint8_t v_firstChoiceOnly_1737_, lean_object* v_toBind_1738_, lean_object* v_a_1739_, lean_object* v_x_1740_, lean_object* v___y_1741_){
_start:
{
lean_object* v_snd_1742_; lean_object* v___f_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
v_snd_1742_ = lean_ctor_get(v___y_1741_, 1);
lean_inc_n(v_snd_1742_, 2);
lean_dec_ref(v___y_1741_);
v___f_1743_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1743_, 0, v_snd_1742_);
lean_closure_set(v___f_1743_, 1, v_toPure_1733_);
lean_closure_set(v___f_1743_, 2, v___x_1734_);
v___x_1744_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1735_, v_f_1736_, v_firstChoiceOnly_1737_, v_a_1739_, v_snd_1742_);
v___x_1745_ = lean_apply_4(v_toBind_1738_, lean_box(0), lean_box(0), v___x_1744_, v___f_1743_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___boxed(lean_object* v_inst_1746_, lean_object* v_f_1747_, lean_object* v_firstChoiceOnly_1748_, lean_object* v_stx_1749_, lean_object* v_b_1750_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1751_; lean_object* v_res_1752_; 
v_firstChoiceOnly_boxed_1751_ = lean_unbox(v_firstChoiceOnly_1748_);
v_res_1752_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1746_, v_f_1747_, v_firstChoiceOnly_boxed_1751_, v_stx_1749_, v_b_1750_);
return v_res_1752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop(lean_object* v_m_1753_, lean_object* v_inst_1754_, lean_object* v_00_u03b2_1755_, lean_object* v_f_1756_, uint8_t v_firstChoiceOnly_1757_, lean_object* v_stx_1758_, lean_object* v_b_1759_, lean_object* v_inst_1760_){
_start:
{
lean_object* v___x_1761_; 
v___x_1761_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1754_, v_f_1756_, v_firstChoiceOnly_1757_, v_stx_1758_, v_b_1759_);
return v___x_1761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___boxed(lean_object* v_m_1762_, lean_object* v_inst_1763_, lean_object* v_00_u03b2_1764_, lean_object* v_f_1765_, lean_object* v_firstChoiceOnly_1766_, lean_object* v_stx_1767_, lean_object* v_b_1768_, lean_object* v_inst_1769_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1770_; lean_object* v_res_1771_; 
v_firstChoiceOnly_boxed_1770_ = lean_unbox(v_firstChoiceOnly_1766_);
v_res_1771_ = l_Lean_Syntax_instForInTopDownOfMonad_loop(v_m_1762_, v_inst_1763_, v_00_u03b2_1764_, v_f_1765_, v_firstChoiceOnly_boxed_1770_, v_stx_1767_, v_b_1768_, v_inst_1769_);
lean_dec(v_inst_1769_);
return v_res_1771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__0(lean_object* v_toPure_1772_, lean_object* v_____do__lift_1773_){
_start:
{
lean_object* v_a_1774_; lean_object* v___x_1775_; 
v_a_1774_ = lean_ctor_get(v_____do__lift_1773_, 0);
lean_inc(v_a_1774_);
lean_dec_ref(v_____do__lift_1773_);
v___x_1775_ = lean_apply_2(v_toPure_1772_, lean_box(0), v_a_1774_);
return v___x_1775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__1(lean_object* v_inst_1776_, lean_object* v_toBind_1777_, lean_object* v___f_1778_, lean_object* v_00_u03b2_1779_, lean_object* v_x_1780_, lean_object* v_init_1781_, lean_object* v_f_1782_){
_start:
{
uint8_t v_firstChoiceOnly_1783_; lean_object* v_stx_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; 
v_firstChoiceOnly_1783_ = lean_ctor_get_uint8(v_x_1780_, sizeof(void*)*1);
v_stx_1784_ = lean_ctor_get(v_x_1780_, 0);
lean_inc(v_stx_1784_);
lean_dec_ref(v_x_1780_);
v___x_1785_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1776_, v_f_1782_, v_firstChoiceOnly_1783_, v_stx_1784_, v_init_1781_);
v___x_1786_ = lean_apply_4(v_toBind_1777_, lean_box(0), lean_box(0), v___x_1785_, v___f_1778_);
return v___x_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg(lean_object* v_inst_1787_){
_start:
{
lean_object* v_toApplicative_1788_; lean_object* v_toBind_1789_; lean_object* v_toPure_1790_; lean_object* v___f_1791_; lean_object* v___f_1792_; 
v_toApplicative_1788_ = lean_ctor_get(v_inst_1787_, 0);
v_toBind_1789_ = lean_ctor_get(v_inst_1787_, 1);
lean_inc(v_toBind_1789_);
v_toPure_1790_ = lean_ctor_get(v_toApplicative_1788_, 1);
lean_inc(v_toPure_1790_);
v___f_1791_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1791_, 0, v_toPure_1790_);
v___f_1792_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__1), 7, 3);
lean_closure_set(v___f_1792_, 0, v_inst_1787_);
lean_closure_set(v___f_1792_, 1, v_toBind_1789_);
lean_closure_set(v___f_1792_, 2, v___f_1791_);
return v___f_1792_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad(lean_object* v_m_1793_, lean_object* v_inst_1794_){
_start:
{
lean_object* v___x_1795_; 
v___x_1795_ = l_Lean_Syntax_instForInTopDownOfMonad___redArg(v_inst_1794_);
return v___x_1795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(lean_object* v_info_1797_, lean_object* v_val_1798_){
_start:
{
if (lean_obj_tag(v_info_1797_) == 0)
{
lean_object* v_leading_1799_; lean_object* v_trailing_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; 
v_leading_1799_ = lean_ctor_get(v_info_1797_, 0);
lean_inc_ref(v_leading_1799_);
v_trailing_1800_ = lean_ctor_get(v_info_1797_, 2);
lean_inc_ref(v_trailing_1800_);
lean_dec_ref_known(v_info_1797_, 4);
v___x_1801_ = lean_substring_tostring(v_leading_1799_);
v___x_1802_ = lean_string_append(v___x_1801_, v_val_1798_);
v___x_1803_ = lean_substring_tostring(v_trailing_1800_);
v___x_1804_ = lean_string_append(v___x_1802_, v___x_1803_);
lean_dec_ref(v___x_1803_);
return v___x_1804_;
}
else
{
lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; 
lean_dec(v_info_1797_);
v___x_1805_ = ((lean_object*)(l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf___closed__0));
v___x_1806_ = lean_string_append(v___x_1805_, v_val_1798_);
v___x_1807_ = lean_string_append(v___x_1806_, v___x_1805_);
return v___x_1807_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf___boxed(lean_object* v_info_1808_, lean_object* v_val_1809_){
_start:
{
lean_object* v_res_1810_; 
v_res_1810_ = l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(v_info_1808_, v_val_1809_);
lean_dec_ref(v_val_1809_);
return v_res_1810_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1(uint8_t v_firstChoiceOnly_1811_, lean_object* v_as_1812_, size_t v_sz_1813_, size_t v_i_1814_, lean_object* v_b_1815_){
_start:
{
uint8_t v___x_1816_; 
v___x_1816_ = lean_usize_dec_lt(v_i_1814_, v_sz_1813_);
if (v___x_1816_ == 0)
{
lean_object* v___x_1817_; 
v___x_1817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1817_, 0, v_b_1815_);
return v___x_1817_;
}
else
{
lean_object* v_snd_1818_; lean_object* v___x_1820_; uint8_t v_isShared_1821_; uint8_t v_isSharedCheck_1845_; 
v_snd_1818_ = lean_ctor_get(v_b_1815_, 1);
v_isSharedCheck_1845_ = !lean_is_exclusive(v_b_1815_);
if (v_isSharedCheck_1845_ == 0)
{
lean_object* v_unused_1846_; 
v_unused_1846_ = lean_ctor_get(v_b_1815_, 0);
lean_dec(v_unused_1846_);
v___x_1820_ = v_b_1815_;
v_isShared_1821_ = v_isSharedCheck_1845_;
goto v_resetjp_1819_;
}
else
{
lean_inc(v_snd_1818_);
lean_dec(v_b_1815_);
v___x_1820_ = lean_box(0);
v_isShared_1821_ = v_isSharedCheck_1845_;
goto v_resetjp_1819_;
}
v_resetjp_1819_:
{
lean_object* v_a_1822_; lean_object* v___x_1823_; 
v_a_1822_ = lean_array_uget_borrowed(v_as_1812_, v_i_1814_);
lean_inc(v_snd_1818_);
lean_inc(v_a_1822_);
v___x_1823_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(v_firstChoiceOnly_1811_, v_a_1822_, v_snd_1818_);
if (lean_obj_tag(v___x_1823_) == 0)
{
lean_object* v___x_1824_; 
lean_del_object(v___x_1820_);
lean_dec(v_snd_1818_);
v___x_1824_ = lean_box(0);
return v___x_1824_;
}
else
{
lean_object* v_val_1825_; 
v_val_1825_ = lean_ctor_get(v___x_1823_, 0);
lean_inc(v_val_1825_);
if (lean_obj_tag(v_val_1825_) == 0)
{
lean_object* v___x_1827_; uint8_t v_isShared_1828_; uint8_t v_isSharedCheck_1835_; 
v_isSharedCheck_1835_ = !lean_is_exclusive(v_val_1825_);
if (v_isSharedCheck_1835_ == 0)
{
lean_object* v_unused_1836_; 
v_unused_1836_ = lean_ctor_get(v_val_1825_, 0);
lean_dec(v_unused_1836_);
v___x_1827_ = v_val_1825_;
v_isShared_1828_ = v_isSharedCheck_1835_;
goto v_resetjp_1826_;
}
else
{
lean_dec(v_val_1825_);
v___x_1827_ = lean_box(0);
v_isShared_1828_ = v_isSharedCheck_1835_;
goto v_resetjp_1826_;
}
v_resetjp_1826_:
{
lean_object* v___x_1830_; 
if (v_isShared_1821_ == 0)
{
lean_ctor_set(v___x_1820_, 0, v___x_1823_);
v___x_1830_ = v___x_1820_;
goto v_reusejp_1829_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v___x_1823_);
lean_ctor_set(v_reuseFailAlloc_1834_, 1, v_snd_1818_);
v___x_1830_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1829_;
}
v_reusejp_1829_:
{
lean_object* v___x_1832_; 
if (v_isShared_1828_ == 0)
{
lean_ctor_set_tag(v___x_1827_, 1);
lean_ctor_set(v___x_1827_, 0, v___x_1830_);
v___x_1832_ = v___x_1827_;
goto v_reusejp_1831_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v___x_1830_);
v___x_1832_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1831_;
}
v_reusejp_1831_:
{
return v___x_1832_;
}
}
}
}
else
{
lean_object* v_a_1837_; lean_object* v___x_1838_; lean_object* v___x_1840_; 
lean_dec_ref_known(v___x_1823_, 1);
lean_dec(v_snd_1818_);
v_a_1837_ = lean_ctor_get(v_val_1825_, 0);
lean_inc(v_a_1837_);
lean_dec_ref_known(v_val_1825_, 1);
v___x_1838_ = lean_box(0);
if (v_isShared_1821_ == 0)
{
lean_ctor_set(v___x_1820_, 1, v_a_1837_);
lean_ctor_set(v___x_1820_, 0, v___x_1838_);
v___x_1840_ = v___x_1820_;
goto v_reusejp_1839_;
}
else
{
lean_object* v_reuseFailAlloc_1844_; 
v_reuseFailAlloc_1844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1844_, 0, v___x_1838_);
lean_ctor_set(v_reuseFailAlloc_1844_, 1, v_a_1837_);
v___x_1840_ = v_reuseFailAlloc_1844_;
goto v_reusejp_1839_;
}
v_reusejp_1839_:
{
size_t v___x_1841_; size_t v___x_1842_; 
v___x_1841_ = ((size_t)1ULL);
v___x_1842_ = lean_usize_add(v_i_1814_, v___x_1841_);
v_i_1814_ = v___x_1842_;
v_b_1815_ = v___x_1840_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(lean_object* v_val_1847_, lean_object* v_a_1848_, lean_object* v_b_1849_){
_start:
{
lean_object* v_array_1850_; lean_object* v_start_1851_; lean_object* v_stop_1852_; lean_object* v___x_1854_; uint8_t v_isShared_1855_; uint8_t v_isSharedCheck_1871_; 
v_array_1850_ = lean_ctor_get(v_a_1848_, 0);
v_start_1851_ = lean_ctor_get(v_a_1848_, 1);
v_stop_1852_ = lean_ctor_get(v_a_1848_, 2);
v_isSharedCheck_1871_ = !lean_is_exclusive(v_a_1848_);
if (v_isSharedCheck_1871_ == 0)
{
v___x_1854_ = v_a_1848_;
v_isShared_1855_ = v_isSharedCheck_1871_;
goto v_resetjp_1853_;
}
else
{
lean_inc(v_stop_1852_);
lean_inc(v_start_1851_);
lean_inc(v_array_1850_);
lean_dec(v_a_1848_);
v___x_1854_ = lean_box(0);
v_isShared_1855_ = v_isSharedCheck_1871_;
goto v_resetjp_1853_;
}
v_resetjp_1853_:
{
uint8_t v___x_1856_; 
v___x_1856_ = lean_nat_dec_lt(v_start_1851_, v_stop_1852_);
if (v___x_1856_ == 0)
{
lean_object* v___x_1857_; 
lean_del_object(v___x_1854_);
lean_dec(v_stop_1852_);
lean_dec(v_start_1851_);
lean_dec_ref(v_array_1850_);
v___x_1857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1857_, 0, v_b_1849_);
return v___x_1857_;
}
else
{
lean_object* v___x_1858_; lean_object* v___x_1859_; 
v___x_1858_ = lean_array_fget_borrowed(v_array_1850_, v_start_1851_);
lean_inc(v___x_1858_);
v___x_1859_ = l_Lean_Syntax_reprint(v___x_1858_);
if (lean_obj_tag(v___x_1859_) == 0)
{
lean_object* v___x_1860_; 
lean_del_object(v___x_1854_);
lean_dec(v_stop_1852_);
lean_dec(v_start_1851_);
lean_dec_ref(v_array_1850_);
v___x_1860_ = lean_box(0);
return v___x_1860_;
}
else
{
lean_object* v_val_1861_; uint8_t v___x_1862_; 
v_val_1861_ = lean_ctor_get(v___x_1859_, 0);
lean_inc(v_val_1861_);
lean_dec_ref_known(v___x_1859_, 1);
v___x_1862_ = lean_string_dec_eq(v_val_1847_, v_val_1861_);
lean_dec(v_val_1861_);
if (v___x_1862_ == 0)
{
lean_object* v___x_1863_; 
lean_del_object(v___x_1854_);
lean_dec(v_stop_1852_);
lean_dec(v_start_1851_);
lean_dec_ref(v_array_1850_);
v___x_1863_ = lean_box(0);
return v___x_1863_;
}
else
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1868_; 
v___x_1864_ = lean_box(0);
v___x_1865_ = lean_unsigned_to_nat(1u);
v___x_1866_ = lean_nat_add(v_start_1851_, v___x_1865_);
lean_dec(v_start_1851_);
if (v_isShared_1855_ == 0)
{
lean_ctor_set(v___x_1854_, 1, v___x_1866_);
v___x_1868_ = v___x_1854_;
goto v_reusejp_1867_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v_array_1850_);
lean_ctor_set(v_reuseFailAlloc_1870_, 1, v___x_1866_);
lean_ctor_set(v_reuseFailAlloc_1870_, 2, v_stop_1852_);
v___x_1868_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1867_;
}
v_reusejp_1867_:
{
v_a_1848_ = v___x_1868_;
v_b_1849_ = v___x_1864_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(uint8_t v_firstChoiceOnly_1872_, lean_object* v_stx_1873_, lean_object* v_b_1874_){
_start:
{
lean_object* v_b_1876_; lean_object* v___y_1880_; lean_object* v___y_1881_; lean_object* v___x_1890_; lean_object* v_a_1892_; 
v___x_1890_ = lean_box(0);
switch(lean_obj_tag(v_stx_1873_))
{
case 2:
{
lean_object* v_info_1901_; lean_object* v_val_1902_; lean_object* v___x_1903_; lean_object* v_s_1904_; 
v_info_1901_ = lean_ctor_get(v_stx_1873_, 0);
v_val_1902_ = lean_ctor_get(v_stx_1873_, 1);
lean_inc(v_info_1901_);
v___x_1903_ = l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(v_info_1901_, v_val_1902_);
v_s_1904_ = lean_string_append(v_b_1874_, v___x_1903_);
lean_dec_ref(v___x_1903_);
v_a_1892_ = v_s_1904_;
goto v___jp_1891_;
}
case 3:
{
lean_object* v_rawVal_1905_; lean_object* v_info_1906_; lean_object* v_str_1907_; lean_object* v_startPos_1908_; lean_object* v_stopPos_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v_s_1912_; 
v_rawVal_1905_ = lean_ctor_get(v_stx_1873_, 1);
v_info_1906_ = lean_ctor_get(v_stx_1873_, 0);
v_str_1907_ = lean_ctor_get(v_rawVal_1905_, 0);
v_startPos_1908_ = lean_ctor_get(v_rawVal_1905_, 1);
v_stopPos_1909_ = lean_ctor_get(v_rawVal_1905_, 2);
v___x_1910_ = lean_string_utf8_extract(v_str_1907_, v_startPos_1908_, v_stopPos_1909_);
lean_inc(v_info_1906_);
v___x_1911_ = l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(v_info_1906_, v___x_1910_);
lean_dec_ref(v___x_1910_);
v_s_1912_ = lean_string_append(v_b_1874_, v___x_1911_);
lean_dec_ref(v___x_1911_);
v_a_1892_ = v_s_1912_;
goto v___jp_1891_;
}
case 1:
{
lean_object* v_kind_1913_; lean_object* v_args_1914_; lean_object* v___x_1915_; uint8_t v___x_1916_; 
v_kind_1913_ = lean_ctor_get(v_stx_1873_, 1);
v_args_1914_ = lean_ctor_get(v_stx_1873_, 2);
v___x_1915_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1916_ = lean_name_eq(v_kind_1913_, v___x_1915_);
if (v___x_1916_ == 0)
{
v_a_1892_ = v_b_1874_;
goto v___jp_1891_;
}
else
{
lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
v___x_1917_ = lean_unsigned_to_nat(0u);
v___x_1918_ = lean_array_get_borrowed(v___x_1890_, v_args_1914_, v___x_1917_);
lean_inc(v___x_1918_);
v___x_1919_ = l_Lean_Syntax_reprint(v___x_1918_);
if (lean_obj_tag(v___x_1919_) == 0)
{
lean_object* v___x_1920_; 
lean_dec_ref_known(v_stx_1873_, 3);
lean_dec_ref(v_b_1874_);
v___x_1920_ = lean_box(0);
return v___x_1920_;
}
else
{
lean_object* v_val_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; 
v_val_1921_ = lean_ctor_get(v___x_1919_, 0);
lean_inc(v_val_1921_);
lean_dec_ref_known(v___x_1919_, 1);
v___x_1922_ = lean_unsigned_to_nat(1u);
v___x_1923_ = lean_array_get_size(v_args_1914_);
lean_inc_ref(v_args_1914_);
v___x_1924_ = l_Array_toSubarray___redArg(v_args_1914_, v___x_1922_, v___x_1923_);
v___x_1925_ = lean_box(0);
v___x_1926_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(v_val_1921_, v___x_1924_, v___x_1925_);
lean_dec(v_val_1921_);
if (lean_obj_tag(v___x_1926_) == 0)
{
lean_object* v___x_1927_; 
lean_dec_ref_known(v_stx_1873_, 3);
lean_dec_ref(v_b_1874_);
v___x_1927_ = lean_box(0);
return v___x_1927_;
}
else
{
lean_dec_ref_known(v___x_1926_, 1);
v_a_1892_ = v_b_1874_;
goto v___jp_1891_;
}
}
}
}
default: 
{
v_a_1892_ = v_b_1874_;
goto v___jp_1891_;
}
}
v___jp_1875_:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1877_, 0, v_b_1876_);
v___x_1878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1877_);
return v___x_1878_;
}
v___jp_1879_:
{
lean_object* v___x_1882_; lean_object* v___x_1883_; size_t v_sz_1884_; size_t v___x_1885_; lean_object* v___x_1886_; 
v___x_1882_ = lean_box(0);
v___x_1883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1882_);
lean_ctor_set(v___x_1883_, 1, v___y_1880_);
v_sz_1884_ = lean_array_size(v___y_1881_);
v___x_1885_ = ((size_t)0ULL);
v___x_1886_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1(v_firstChoiceOnly_1872_, v___y_1881_, v_sz_1884_, v___x_1885_, v___x_1883_);
lean_dec_ref(v___y_1881_);
if (lean_obj_tag(v___x_1886_) == 0)
{
return v___x_1882_;
}
else
{
lean_object* v_val_1887_; lean_object* v_fst_1888_; 
v_val_1887_ = lean_ctor_get(v___x_1886_, 0);
lean_inc(v_val_1887_);
lean_dec_ref_known(v___x_1886_, 1);
v_fst_1888_ = lean_ctor_get(v_val_1887_, 0);
if (lean_obj_tag(v_fst_1888_) == 0)
{
lean_object* v_snd_1889_; 
v_snd_1889_ = lean_ctor_get(v_val_1887_, 1);
lean_inc(v_snd_1889_);
lean_dec(v_val_1887_);
v_b_1876_ = v_snd_1889_;
goto v___jp_1875_;
}
else
{
lean_inc_ref(v_fst_1888_);
lean_dec(v_val_1887_);
return v_fst_1888_;
}
}
}
v___jp_1891_:
{
if (lean_obj_tag(v_stx_1873_) == 1)
{
if (v_firstChoiceOnly_1872_ == 0)
{
lean_object* v_args_1893_; 
v_args_1893_ = lean_ctor_get(v_stx_1873_, 2);
lean_inc_ref(v_args_1893_);
lean_dec_ref_known(v_stx_1873_, 3);
v___y_1880_ = v_a_1892_;
v___y_1881_ = v_args_1893_;
goto v___jp_1879_;
}
else
{
lean_object* v_kind_1894_; lean_object* v_args_1895_; lean_object* v___x_1896_; uint8_t v___x_1897_; 
v_kind_1894_ = lean_ctor_get(v_stx_1873_, 1);
lean_inc(v_kind_1894_);
v_args_1895_ = lean_ctor_get(v_stx_1873_, 2);
lean_inc_ref(v_args_1895_);
lean_dec_ref_known(v_stx_1873_, 3);
v___x_1896_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1897_ = lean_name_eq(v_kind_1894_, v___x_1896_);
lean_dec(v_kind_1894_);
if (v___x_1897_ == 0)
{
v___y_1880_ = v_a_1892_;
v___y_1881_ = v_args_1895_;
goto v___jp_1879_;
}
else
{
lean_object* v___x_1898_; lean_object* v___x_1899_; 
v___x_1898_ = lean_unsigned_to_nat(0u);
v___x_1899_ = lean_array_get(v___x_1890_, v_args_1895_, v___x_1898_);
lean_dec_ref(v_args_1895_);
v_stx_1873_ = v___x_1899_;
v_b_1874_ = v_a_1892_;
goto _start;
}
}
}
else
{
lean_dec(v_stx_1873_);
v_b_1876_ = v_a_1892_;
goto v___jp_1875_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_reprint(lean_object* v_stx_1928_){
_start:
{
lean_object* v_s_1929_; uint8_t v___x_1930_; lean_object* v___x_1931_; 
v_s_1929_ = ((lean_object*)(l_Lean_Syntax_getAtomVal___closed__0));
v___x_1930_ = 1;
v___x_1931_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(v___x_1930_, v_stx_1928_, v_s_1929_);
if (lean_obj_tag(v___x_1931_) == 0)
{
lean_object* v___x_1932_; 
v___x_1932_ = lean_box(0);
return v___x_1932_;
}
else
{
lean_object* v_val_1933_; lean_object* v___x_1935_; uint8_t v_isShared_1936_; uint8_t v_isSharedCheck_1941_; 
v_val_1933_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1941_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1935_ = v___x_1931_;
v_isShared_1936_ = v_isSharedCheck_1941_;
goto v_resetjp_1934_;
}
else
{
lean_inc(v_val_1933_);
lean_dec(v___x_1931_);
v___x_1935_ = lean_box(0);
v_isShared_1936_ = v_isSharedCheck_1941_;
goto v_resetjp_1934_;
}
v_resetjp_1934_:
{
lean_object* v_a_1937_; lean_object* v___x_1939_; 
v_a_1937_ = lean_ctor_get(v_val_1933_, 0);
lean_inc(v_a_1937_);
lean_dec(v_val_1933_);
if (v_isShared_1936_ == 0)
{
lean_ctor_set(v___x_1935_, 0, v_a_1937_);
v___x_1939_ = v___x_1935_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v_a_1937_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
return v___x_1939_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg___boxed(lean_object* v_val_1942_, lean_object* v_a_1943_, lean_object* v_b_1944_){
_start:
{
lean_object* v_res_1945_; 
v_res_1945_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(v_val_1942_, v_a_1943_, v_b_1944_);
lean_dec_ref(v_val_1942_);
return v_res_1945_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1___boxed(lean_object* v_firstChoiceOnly_1946_, lean_object* v_as_1947_, lean_object* v_sz_1948_, lean_object* v_i_1949_, lean_object* v_b_1950_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1951_; size_t v_sz_boxed_1952_; size_t v_i_boxed_1953_; lean_object* v_res_1954_; 
v_firstChoiceOnly_boxed_1951_ = lean_unbox(v_firstChoiceOnly_1946_);
v_sz_boxed_1952_ = lean_unbox_usize(v_sz_1948_);
lean_dec(v_sz_1948_);
v_i_boxed_1953_ = lean_unbox_usize(v_i_1949_);
lean_dec(v_i_1949_);
v_res_1954_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1(v_firstChoiceOnly_boxed_1951_, v_as_1947_, v_sz_boxed_1952_, v_i_boxed_1953_, v_b_1950_);
lean_dec_ref(v_as_1947_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1___boxed(lean_object* v_firstChoiceOnly_1955_, lean_object* v_stx_1956_, lean_object* v_b_1957_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1958_; lean_object* v_res_1959_; 
v_firstChoiceOnly_boxed_1958_ = lean_unbox(v_firstChoiceOnly_1955_);
v_res_1959_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(v_firstChoiceOnly_boxed_1958_, v_stx_1956_, v_b_1957_);
return v_res_1959_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0(lean_object* v_val_1960_, lean_object* v_inst_1961_, lean_object* v_R_1962_, lean_object* v_a_1963_, lean_object* v_b_1964_, lean_object* v_c_1965_){
_start:
{
lean_object* v___x_1966_; 
v___x_1966_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(v_val_1960_, v_a_1963_, v_b_1964_);
return v___x_1966_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___boxed(lean_object* v_val_1967_, lean_object* v_inst_1968_, lean_object* v_R_1969_, lean_object* v_a_1970_, lean_object* v_b_1971_, lean_object* v_c_1972_){
_start:
{
lean_object* v_res_1973_; 
v_res_1973_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0(v_val_1967_, v_inst_1968_, v_R_1969_, v_a_1970_, v_b_1971_, v_c_1972_);
lean_dec_ref(v_val_1967_);
return v_res_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(uint8_t v_firstChoiceOnly_1982_, lean_object* v_stx_1983_){
_start:
{
lean_object* v___x_1984_; uint8_t v___x_1985_; 
v___x_1984_ = lean_box(0);
v___x_1985_ = l_Lean_Syntax_isMissing(v_stx_1983_);
if (v___x_1985_ == 0)
{
if (lean_obj_tag(v_stx_1983_) == 1)
{
lean_object* v_kind_1986_; lean_object* v_args_1987_; 
v_kind_1986_ = lean_ctor_get(v_stx_1983_, 1);
v_args_1987_ = lean_ctor_get(v_stx_1983_, 2);
if (v_firstChoiceOnly_1982_ == 0)
{
goto v___jp_1988_;
}
else
{
lean_object* v___x_1997_; uint8_t v___x_1998_; 
v___x_1997_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1998_ = lean_name_eq(v_kind_1986_, v___x_1997_);
if (v___x_1998_ == 0)
{
goto v___jp_1988_;
}
else
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_1999_ = lean_box(0);
v___x_2000_ = lean_unsigned_to_nat(0u);
v___x_2001_ = lean_array_get_borrowed(v___x_1999_, v_args_1987_, v___x_2000_);
v_stx_1983_ = v___x_2001_;
goto _start;
}
}
v___jp_1988_:
{
lean_object* v___x_1989_; size_t v_sz_1990_; size_t v___x_1991_; lean_object* v___x_1992_; lean_object* v_fst_1993_; 
v___x_1989_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__1));
v_sz_1990_ = lean_array_size(v_args_1987_);
v___x_1991_ = ((size_t)0ULL);
v___x_1992_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0(v_firstChoiceOnly_1982_, v_args_1987_, v_sz_1990_, v___x_1991_, v___x_1989_);
v_fst_1993_ = lean_ctor_get(v___x_1992_, 0);
if (lean_obj_tag(v_fst_1993_) == 0)
{
lean_object* v_snd_1994_; lean_object* v___x_1995_; 
v_snd_1994_ = lean_ctor_get(v___x_1992_, 1);
lean_inc(v_snd_1994_);
lean_dec_ref(v___x_1992_);
v___x_1995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1995_, 0, v_snd_1994_);
return v___x_1995_;
}
else
{
lean_object* v_val_1996_; 
lean_inc_ref(v_fst_1993_);
lean_dec_ref(v___x_1992_);
v_val_1996_ = lean_ctor_get(v_fst_1993_, 0);
lean_inc(v_val_1996_);
lean_dec_ref_known(v_fst_1993_, 1);
return v_val_1996_;
}
}
}
else
{
lean_object* v___x_2003_; 
v___x_2003_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__2));
return v___x_2003_;
}
}
else
{
lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; 
v___x_2004_ = lean_box(v___x_1985_);
v___x_2005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2005_, 0, v___x_2004_);
v___x_2006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2006_, 0, v___x_2005_);
lean_ctor_set(v___x_2006_, 1, v___x_1984_);
v___x_2007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2007_, 0, v___x_2006_);
return v___x_2007_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0(uint8_t v_firstChoiceOnly_2008_, lean_object* v_as_2009_, size_t v_sz_2010_, size_t v_i_2011_, lean_object* v_b_2012_){
_start:
{
uint8_t v___x_2013_; 
v___x_2013_ = lean_usize_dec_lt(v_i_2011_, v_sz_2010_);
if (v___x_2013_ == 0)
{
return v_b_2012_;
}
else
{
lean_object* v_snd_2014_; lean_object* v___x_2016_; uint8_t v_isShared_2017_; uint8_t v_isSharedCheck_2032_; 
v_snd_2014_ = lean_ctor_get(v_b_2012_, 1);
v_isSharedCheck_2032_ = !lean_is_exclusive(v_b_2012_);
if (v_isSharedCheck_2032_ == 0)
{
lean_object* v_unused_2033_; 
v_unused_2033_ = lean_ctor_get(v_b_2012_, 0);
lean_dec(v_unused_2033_);
v___x_2016_ = v_b_2012_;
v_isShared_2017_ = v_isSharedCheck_2032_;
goto v_resetjp_2015_;
}
else
{
lean_inc(v_snd_2014_);
lean_dec(v_b_2012_);
v___x_2016_ = lean_box(0);
v_isShared_2017_ = v_isSharedCheck_2032_;
goto v_resetjp_2015_;
}
v_resetjp_2015_:
{
lean_object* v_a_2018_; lean_object* v___x_2019_; 
v_a_2018_ = lean_array_uget_borrowed(v_as_2009_, v_i_2011_);
v___x_2019_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v_firstChoiceOnly_2008_, v_a_2018_);
if (lean_obj_tag(v___x_2019_) == 0)
{
lean_object* v___x_2020_; lean_object* v___x_2022_; 
v___x_2020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2020_, 0, v___x_2019_);
if (v_isShared_2017_ == 0)
{
lean_ctor_set(v___x_2016_, 0, v___x_2020_);
v___x_2022_ = v___x_2016_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v___x_2020_);
lean_ctor_set(v_reuseFailAlloc_2023_, 1, v_snd_2014_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
else
{
lean_object* v_a_2024_; lean_object* v___x_2025_; lean_object* v___x_2027_; 
lean_dec(v_snd_2014_);
v_a_2024_ = lean_ctor_get(v___x_2019_, 0);
lean_inc(v_a_2024_);
lean_dec_ref_known(v___x_2019_, 1);
v___x_2025_ = lean_box(0);
if (v_isShared_2017_ == 0)
{
lean_ctor_set(v___x_2016_, 1, v_a_2024_);
lean_ctor_set(v___x_2016_, 0, v___x_2025_);
v___x_2027_ = v___x_2016_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2031_; 
v_reuseFailAlloc_2031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v___x_2025_);
lean_ctor_set(v_reuseFailAlloc_2031_, 1, v_a_2024_);
v___x_2027_ = v_reuseFailAlloc_2031_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
size_t v___x_2028_; size_t v___x_2029_; 
v___x_2028_ = ((size_t)1ULL);
v___x_2029_ = lean_usize_add(v_i_2011_, v___x_2028_);
v_i_2011_ = v___x_2029_;
v_b_2012_ = v___x_2027_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0___boxed(lean_object* v_firstChoiceOnly_2034_, lean_object* v_as_2035_, lean_object* v_sz_2036_, lean_object* v_i_2037_, lean_object* v_b_2038_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_2039_; size_t v_sz_boxed_2040_; size_t v_i_boxed_2041_; lean_object* v_res_2042_; 
v_firstChoiceOnly_boxed_2039_ = lean_unbox(v_firstChoiceOnly_2034_);
v_sz_boxed_2040_ = lean_unbox_usize(v_sz_2036_);
lean_dec(v_sz_2036_);
v_i_boxed_2041_ = lean_unbox_usize(v_i_2037_);
lean_dec(v_i_2037_);
v_res_2042_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0(v_firstChoiceOnly_boxed_2039_, v_as_2035_, v_sz_boxed_2040_, v_i_boxed_2041_, v_b_2038_);
lean_dec_ref(v_as_2035_);
return v_res_2042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___boxed(lean_object* v_firstChoiceOnly_2043_, lean_object* v_stx_2044_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_2045_; lean_object* v_res_2046_; 
v_firstChoiceOnly_boxed_2045_ = lean_unbox(v_firstChoiceOnly_2043_);
v_res_2046_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v_firstChoiceOnly_boxed_2045_, v_stx_2044_);
lean_dec(v_stx_2044_);
return v_res_2046_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_hasMissing(lean_object* v_stx_2047_){
_start:
{
uint8_t v___x_2048_; lean_object* v___y_2050_; lean_object* v___x_2054_; lean_object* v_a_2055_; 
v___x_2048_ = 0;
v___x_2054_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v___x_2048_, v_stx_2047_);
v_a_2055_ = lean_ctor_get(v___x_2054_, 0);
lean_inc(v_a_2055_);
lean_dec_ref(v___x_2054_);
v___y_2050_ = v_a_2055_;
goto v___jp_2049_;
v___jp_2049_:
{
lean_object* v_fst_2051_; 
v_fst_2051_ = lean_ctor_get(v___y_2050_, 0);
lean_inc(v_fst_2051_);
lean_dec_ref(v___y_2050_);
if (lean_obj_tag(v_fst_2051_) == 0)
{
return v___x_2048_;
}
else
{
lean_object* v_val_2052_; uint8_t v___x_2053_; 
v_val_2052_ = lean_ctor_get(v_fst_2051_, 0);
lean_inc(v_val_2052_);
lean_dec_ref_known(v_fst_2051_, 1);
v___x_2053_ = lean_unbox(v_val_2052_);
lean_dec(v_val_2052_);
return v___x_2053_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_hasMissing___boxed(lean_object* v_stx_2056_){
_start:
{
uint8_t v_res_2057_; lean_object* v_r_2058_; 
v_res_2057_ = l_Lean_Syntax_hasMissing(v_stx_2056_);
lean_dec(v_stx_2056_);
v_r_2058_ = lean_box(v_res_2057_);
return v_r_2058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0(uint8_t v_firstChoiceOnly_2059_, lean_object* v_stx_2060_, lean_object* v_b_2061_){
_start:
{
lean_object* v___x_2062_; 
v___x_2062_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v_firstChoiceOnly_2059_, v_stx_2060_);
return v___x_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___boxed(lean_object* v_firstChoiceOnly_2063_, lean_object* v_stx_2064_, lean_object* v_b_2065_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_2066_; lean_object* v_res_2067_; 
v_firstChoiceOnly_boxed_2066_ = lean_unbox(v_firstChoiceOnly_2063_);
v_res_2067_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0(v_firstChoiceOnly_boxed_2066_, v_stx_2064_, v_b_2065_);
lean_dec_ref(v_b_2065_);
lean_dec(v_stx_2064_);
return v_res_2067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRange_x3f(lean_object* v_stx_2068_, uint8_t v_canonicalOnly_2069_){
_start:
{
lean_object* v___x_2070_; 
v___x_2070_ = l_Lean_Syntax_getPos_x3f(v_stx_2068_, v_canonicalOnly_2069_);
if (lean_obj_tag(v___x_2070_) == 1)
{
lean_object* v_val_2071_; lean_object* v___x_2072_; 
v_val_2071_ = lean_ctor_get(v___x_2070_, 0);
lean_inc(v_val_2071_);
lean_dec_ref_known(v___x_2070_, 1);
v___x_2072_ = l_Lean_Syntax_getTailPos_x3f(v_stx_2068_, v_canonicalOnly_2069_);
if (lean_obj_tag(v___x_2072_) == 1)
{
lean_object* v_val_2073_; lean_object* v___x_2075_; uint8_t v_isShared_2076_; uint8_t v_isSharedCheck_2081_; 
v_val_2073_ = lean_ctor_get(v___x_2072_, 0);
v_isSharedCheck_2081_ = !lean_is_exclusive(v___x_2072_);
if (v_isSharedCheck_2081_ == 0)
{
v___x_2075_ = v___x_2072_;
v_isShared_2076_ = v_isSharedCheck_2081_;
goto v_resetjp_2074_;
}
else
{
lean_inc(v_val_2073_);
lean_dec(v___x_2072_);
v___x_2075_ = lean_box(0);
v_isShared_2076_ = v_isSharedCheck_2081_;
goto v_resetjp_2074_;
}
v_resetjp_2074_:
{
lean_object* v___x_2077_; lean_object* v___x_2079_; 
v___x_2077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2077_, 0, v_val_2071_);
lean_ctor_set(v___x_2077_, 1, v_val_2073_);
if (v_isShared_2076_ == 0)
{
lean_ctor_set(v___x_2075_, 0, v___x_2077_);
v___x_2079_ = v___x_2075_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v___x_2077_);
v___x_2079_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
return v___x_2079_;
}
}
}
else
{
lean_object* v___x_2082_; 
lean_dec(v___x_2072_);
lean_dec(v_val_2071_);
v___x_2082_ = lean_box(0);
return v___x_2082_;
}
}
else
{
lean_object* v___x_2083_; 
lean_dec(v___x_2070_);
v___x_2083_ = lean_box(0);
return v___x_2083_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRange_x3f___boxed(lean_object* v_stx_2084_, lean_object* v_canonicalOnly_2085_){
_start:
{
uint8_t v_canonicalOnly_boxed_2086_; lean_object* v_res_2087_; 
v_canonicalOnly_boxed_2086_ = lean_unbox(v_canonicalOnly_2085_);
v_res_2087_ = l_Lean_Syntax_getRange_x3f(v_stx_2084_, v_canonicalOnly_boxed_2086_);
lean_dec(v_stx_2084_);
return v_res_2087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRangeWithTrailing_x3f(lean_object* v_stx_2088_, uint8_t v_canonicalOnly_2089_){
_start:
{
lean_object* v___x_2090_; 
v___x_2090_ = l_Lean_Syntax_getPos_x3f(v_stx_2088_, v_canonicalOnly_2089_);
if (lean_obj_tag(v___x_2090_) == 0)
{
lean_object* v___x_2091_; 
v___x_2091_ = lean_box(0);
return v___x_2091_;
}
else
{
lean_object* v_val_2092_; lean_object* v___x_2093_; 
v_val_2092_ = lean_ctor_get(v___x_2090_, 0);
lean_inc(v_val_2092_);
lean_dec_ref_known(v___x_2090_, 1);
v___x_2093_ = l_Lean_Syntax_getTrailingTailPos_x3f(v_stx_2088_, v_canonicalOnly_2089_);
if (lean_obj_tag(v___x_2093_) == 0)
{
lean_object* v___x_2094_; 
lean_dec(v_val_2092_);
v___x_2094_ = lean_box(0);
return v___x_2094_;
}
else
{
lean_object* v_val_2095_; lean_object* v___x_2097_; uint8_t v_isShared_2098_; uint8_t v_isSharedCheck_2103_; 
v_val_2095_ = lean_ctor_get(v___x_2093_, 0);
v_isSharedCheck_2103_ = !lean_is_exclusive(v___x_2093_);
if (v_isSharedCheck_2103_ == 0)
{
v___x_2097_ = v___x_2093_;
v_isShared_2098_ = v_isSharedCheck_2103_;
goto v_resetjp_2096_;
}
else
{
lean_inc(v_val_2095_);
lean_dec(v___x_2093_);
v___x_2097_ = lean_box(0);
v_isShared_2098_ = v_isSharedCheck_2103_;
goto v_resetjp_2096_;
}
v_resetjp_2096_:
{
lean_object* v___x_2099_; lean_object* v___x_2101_; 
v___x_2099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2099_, 0, v_val_2092_);
lean_ctor_set(v___x_2099_, 1, v_val_2095_);
if (v_isShared_2098_ == 0)
{
lean_ctor_set(v___x_2097_, 0, v___x_2099_);
v___x_2101_ = v___x_2097_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2102_; 
v_reuseFailAlloc_2102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2102_, 0, v___x_2099_);
v___x_2101_ = v_reuseFailAlloc_2102_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
return v___x_2101_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRangeWithTrailing_x3f___boxed(lean_object* v_stx_2104_, lean_object* v_canonicalOnly_2105_){
_start:
{
uint8_t v_canonicalOnly_boxed_2106_; lean_object* v_res_2107_; 
v_canonicalOnly_boxed_2106_ = lean_unbox(v_canonicalOnly_2105_);
v_res_2107_ = l_Lean_Syntax_getRangeWithTrailing_x3f(v_stx_2104_, v_canonicalOnly_boxed_2106_);
lean_dec(v_stx_2104_);
return v_res_2107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ofRange(lean_object* v_range_2108_, uint8_t v_canonical_2109_){
_start:
{
lean_object* v_start_2110_; lean_object* v_stop_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2120_; 
v_start_2110_ = lean_ctor_get(v_range_2108_, 0);
v_stop_2111_ = lean_ctor_get(v_range_2108_, 1);
v_isSharedCheck_2120_ = !lean_is_exclusive(v_range_2108_);
if (v_isSharedCheck_2120_ == 0)
{
v___x_2113_ = v_range_2108_;
v_isShared_2114_ = v_isSharedCheck_2120_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_stop_2111_);
lean_inc(v_start_2110_);
lean_dec(v_range_2108_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2120_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2118_; 
v___x_2115_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_2115_, 0, v_start_2110_);
lean_ctor_set(v___x_2115_, 1, v_stop_2111_);
lean_ctor_set_uint8(v___x_2115_, sizeof(void*)*2, v_canonical_2109_);
v___x_2116_ = ((lean_object*)(l_Lean_Syntax_getAtomVal___closed__0));
if (v_isShared_2114_ == 0)
{
lean_ctor_set_tag(v___x_2113_, 2);
lean_ctor_set(v___x_2113_, 1, v___x_2116_);
lean_ctor_set(v___x_2113_, 0, v___x_2115_);
v___x_2118_ = v___x_2113_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2119_; 
v_reuseFailAlloc_2119_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2119_, 0, v___x_2115_);
lean_ctor_set(v_reuseFailAlloc_2119_, 1, v___x_2116_);
v___x_2118_ = v_reuseFailAlloc_2119_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
return v___x_2118_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ofRange___boxed(lean_object* v_range_2121_, lean_object* v_canonical_2122_){
_start:
{
uint8_t v_canonical_boxed_2123_; lean_object* v_res_2124_; 
v_canonical_boxed_2123_ = lean_unbox(v_canonical_2122_);
v_res_2124_ = l_Lean_Syntax_ofRange(v_range_2121_, v_canonical_boxed_2123_);
return v_res_2124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_fromSyntax(lean_object* v_stx_2127_){
_start:
{
lean_object* v___x_2128_; lean_object* v___x_2129_; 
v___x_2128_ = ((lean_object*)(l_Lean_Syntax_Traverser_fromSyntax___closed__0));
v___x_2129_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2129_, 0, v_stx_2127_);
lean_ctor_set(v___x_2129_, 1, v___x_2128_);
lean_ctor_set(v___x_2129_, 2, v___x_2128_);
return v___x_2129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_setCur(lean_object* v_t_2130_, lean_object* v_stx_2131_){
_start:
{
lean_object* v_parents_2132_; lean_object* v_idxs_2133_; lean_object* v___x_2135_; uint8_t v_isShared_2136_; uint8_t v_isSharedCheck_2140_; 
v_parents_2132_ = lean_ctor_get(v_t_2130_, 1);
v_idxs_2133_ = lean_ctor_get(v_t_2130_, 2);
v_isSharedCheck_2140_ = !lean_is_exclusive(v_t_2130_);
if (v_isSharedCheck_2140_ == 0)
{
lean_object* v_unused_2141_; 
v_unused_2141_ = lean_ctor_get(v_t_2130_, 0);
lean_dec(v_unused_2141_);
v___x_2135_ = v_t_2130_;
v_isShared_2136_ = v_isSharedCheck_2140_;
goto v_resetjp_2134_;
}
else
{
lean_inc(v_idxs_2133_);
lean_inc(v_parents_2132_);
lean_dec(v_t_2130_);
v___x_2135_ = lean_box(0);
v_isShared_2136_ = v_isSharedCheck_2140_;
goto v_resetjp_2134_;
}
v_resetjp_2134_:
{
lean_object* v___x_2138_; 
if (v_isShared_2136_ == 0)
{
lean_ctor_set(v___x_2135_, 0, v_stx_2131_);
v___x_2138_ = v___x_2135_;
goto v_reusejp_2137_;
}
else
{
lean_object* v_reuseFailAlloc_2139_; 
v_reuseFailAlloc_2139_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2139_, 0, v_stx_2131_);
lean_ctor_set(v_reuseFailAlloc_2139_, 1, v_parents_2132_);
lean_ctor_set(v_reuseFailAlloc_2139_, 2, v_idxs_2133_);
v___x_2138_ = v_reuseFailAlloc_2139_;
goto v_reusejp_2137_;
}
v_reusejp_2137_:
{
return v___x_2138_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_down(lean_object* v_t_2142_, lean_object* v_idx_2143_){
_start:
{
lean_object* v_cur_2144_; lean_object* v_parents_2145_; lean_object* v_idxs_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2166_; 
v_cur_2144_ = lean_ctor_get(v_t_2142_, 0);
v_parents_2145_ = lean_ctor_get(v_t_2142_, 1);
v_idxs_2146_ = lean_ctor_get(v_t_2142_, 2);
v_isSharedCheck_2166_ = !lean_is_exclusive(v_t_2142_);
if (v_isSharedCheck_2166_ == 0)
{
v___x_2148_ = v_t_2142_;
v_isShared_2149_ = v_isSharedCheck_2166_;
goto v_resetjp_2147_;
}
else
{
lean_inc(v_idxs_2146_);
lean_inc(v_parents_2145_);
lean_inc(v_cur_2144_);
lean_dec(v_t_2142_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2166_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v___x_2150_; uint8_t v___x_2151_; 
v___x_2150_ = l_Lean_Syntax_getNumArgs(v_cur_2144_);
v___x_2151_ = lean_nat_dec_lt(v_idx_2143_, v___x_2150_);
lean_dec(v___x_2150_);
if (v___x_2151_ == 0)
{
lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2156_; 
v___x_2152_ = lean_box(0);
v___x_2153_ = lean_array_push(v_parents_2145_, v_cur_2144_);
v___x_2154_ = lean_array_push(v_idxs_2146_, v_idx_2143_);
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 2, v___x_2154_);
lean_ctor_set(v___x_2148_, 1, v___x_2153_);
lean_ctor_set(v___x_2148_, 0, v___x_2152_);
v___x_2156_ = v___x_2148_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v___x_2152_);
lean_ctor_set(v_reuseFailAlloc_2157_, 1, v___x_2153_);
lean_ctor_set(v_reuseFailAlloc_2157_, 2, v___x_2154_);
v___x_2156_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
return v___x_2156_;
}
}
else
{
lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2164_; 
v___x_2158_ = l_Lean_Syntax_getArg(v_cur_2144_, v_idx_2143_);
v___x_2159_ = lean_box(0);
v___x_2160_ = l_Lean_Syntax_setArg(v_cur_2144_, v_idx_2143_, v___x_2159_);
v___x_2161_ = lean_array_push(v_parents_2145_, v___x_2160_);
v___x_2162_ = lean_array_push(v_idxs_2146_, v_idx_2143_);
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 2, v___x_2162_);
lean_ctor_set(v___x_2148_, 1, v___x_2161_);
lean_ctor_set(v___x_2148_, 0, v___x_2158_);
v___x_2164_ = v___x_2148_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v___x_2158_);
lean_ctor_set(v_reuseFailAlloc_2165_, 1, v___x_2161_);
lean_ctor_set(v_reuseFailAlloc_2165_, 2, v___x_2162_);
v___x_2164_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
return v___x_2164_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_up(lean_object* v_t_2167_){
_start:
{
lean_object* v_cur_2168_; lean_object* v_parents_2169_; lean_object* v_idxs_2170_; lean_object* v___y_2172_; lean_object* v___x_2176_; lean_object* v___x_2177_; uint8_t v___x_2178_; 
v_cur_2168_ = lean_ctor_get(v_t_2167_, 0);
v_parents_2169_ = lean_ctor_get(v_t_2167_, 1);
v_idxs_2170_ = lean_ctor_get(v_t_2167_, 2);
v___x_2176_ = lean_unsigned_to_nat(0u);
v___x_2177_ = lean_array_get_size(v_parents_2169_);
v___x_2178_ = lean_nat_dec_lt(v___x_2176_, v___x_2177_);
if (v___x_2178_ == 0)
{
return v_t_2167_;
}
else
{
lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; uint8_t v___x_2187_; 
lean_inc_ref(v_idxs_2170_);
lean_inc_ref(v_parents_2169_);
lean_inc(v_cur_2168_);
lean_dec_ref(v_t_2167_);
v___x_2179_ = lean_box(0);
v___x_2180_ = lean_array_get_size(v_idxs_2170_);
v___x_2181_ = lean_unsigned_to_nat(1u);
v___x_2182_ = lean_nat_sub(v___x_2180_, v___x_2181_);
v___x_2183_ = lean_array_get_borrowed(v___x_2176_, v_idxs_2170_, v___x_2182_);
lean_dec(v___x_2182_);
v___x_2184_ = lean_nat_sub(v___x_2177_, v___x_2181_);
v___x_2185_ = lean_array_get_borrowed(v___x_2179_, v_parents_2169_, v___x_2184_);
lean_dec(v___x_2184_);
v___x_2186_ = l_Lean_Syntax_getNumArgs(v___x_2185_);
v___x_2187_ = lean_nat_dec_lt(v___x_2183_, v___x_2186_);
lean_dec(v___x_2186_);
if (v___x_2187_ == 0)
{
lean_dec(v_cur_2168_);
lean_inc(v___x_2185_);
v___y_2172_ = v___x_2185_;
goto v___jp_2171_;
}
else
{
lean_object* v___x_2188_; 
lean_inc(v___x_2185_);
v___x_2188_ = l_Lean_Syntax_setArg(v___x_2185_, v___x_2183_, v_cur_2168_);
v___y_2172_ = v___x_2188_;
goto v___jp_2171_;
}
}
v___jp_2171_:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; 
v___x_2173_ = lean_array_pop(v_parents_2169_);
v___x_2174_ = lean_array_pop(v_idxs_2170_);
v___x_2175_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2175_, 0, v___y_2172_);
lean_ctor_set(v___x_2175_, 1, v___x_2173_);
lean_ctor_set(v___x_2175_, 2, v___x_2174_);
return v___x_2175_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_left(lean_object* v_t_2189_){
_start:
{
lean_object* v_parents_2190_; lean_object* v_idxs_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; uint8_t v___x_2194_; 
v_parents_2190_ = lean_ctor_get(v_t_2189_, 1);
v_idxs_2191_ = lean_ctor_get(v_t_2189_, 2);
v___x_2192_ = lean_unsigned_to_nat(0u);
v___x_2193_ = lean_array_get_size(v_parents_2190_);
v___x_2194_ = lean_nat_dec_lt(v___x_2192_, v___x_2193_);
if (v___x_2194_ == 0)
{
return v_t_2189_;
}
else
{
lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; 
lean_inc_ref(v_idxs_2191_);
v___x_2195_ = l_Lean_Syntax_Traverser_up(v_t_2189_);
v___x_2196_ = lean_array_get_size(v_idxs_2191_);
v___x_2197_ = lean_unsigned_to_nat(1u);
v___x_2198_ = lean_nat_sub(v___x_2196_, v___x_2197_);
v___x_2199_ = lean_array_get(v___x_2192_, v_idxs_2191_, v___x_2198_);
lean_dec(v___x_2198_);
lean_dec_ref(v_idxs_2191_);
v___x_2200_ = lean_nat_sub(v___x_2199_, v___x_2197_);
lean_dec(v___x_2199_);
v___x_2201_ = l_Lean_Syntax_Traverser_down(v___x_2195_, v___x_2200_);
return v___x_2201_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_right(lean_object* v_t_2202_){
_start:
{
lean_object* v_parents_2203_; lean_object* v_idxs_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; uint8_t v___x_2207_; 
v_parents_2203_ = lean_ctor_get(v_t_2202_, 1);
v_idxs_2204_ = lean_ctor_get(v_t_2202_, 2);
v___x_2205_ = lean_unsigned_to_nat(0u);
v___x_2206_ = lean_array_get_size(v_parents_2203_);
v___x_2207_ = lean_nat_dec_lt(v___x_2205_, v___x_2206_);
if (v___x_2207_ == 0)
{
return v_t_2202_;
}
else
{
lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
lean_inc_ref(v_idxs_2204_);
v___x_2208_ = l_Lean_Syntax_Traverser_up(v_t_2202_);
v___x_2209_ = lean_array_get_size(v_idxs_2204_);
v___x_2210_ = lean_unsigned_to_nat(1u);
v___x_2211_ = lean_nat_sub(v___x_2209_, v___x_2210_);
v___x_2212_ = lean_array_get(v___x_2205_, v_idxs_2204_, v___x_2211_);
lean_dec(v___x_2211_);
lean_dec_ref(v_idxs_2204_);
v___x_2213_ = lean_nat_add(v___x_2212_, v___x_2210_);
lean_dec(v___x_2212_);
v___x_2214_ = l_Lean_Syntax_Traverser_down(v___x_2208_, v___x_2213_);
return v___x_2214_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0(lean_object* v_self_2215_){
_start:
{
lean_object* v_cur_2216_; 
v_cur_2216_ = lean_ctor_get(v_self_2215_, 0);
lean_inc(v_cur_2216_);
return v_cur_2216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0___boxed(lean_object* v_self_2217_){
_start:
{
lean_object* v_res_2218_; 
v_res_2218_ = l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0(v_self_2217_);
lean_dec_ref(v_self_2217_);
return v_res_2218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg(lean_object* v_inst_2220_, lean_object* v_t_2221_){
_start:
{
lean_object* v_toApplicative_2222_; lean_object* v_toFunctor_2223_; lean_object* v_map_2224_; lean_object* v_get_2225_; lean_object* v___f_2226_; lean_object* v___x_2227_; 
v_toApplicative_2222_ = lean_ctor_get(v_inst_2220_, 0);
lean_inc_ref(v_toApplicative_2222_);
lean_dec_ref(v_inst_2220_);
v_toFunctor_2223_ = lean_ctor_get(v_toApplicative_2222_, 0);
lean_inc_ref(v_toFunctor_2223_);
lean_dec_ref(v_toApplicative_2222_);
v_map_2224_ = lean_ctor_get(v_toFunctor_2223_, 0);
lean_inc(v_map_2224_);
lean_dec_ref(v_toFunctor_2223_);
v_get_2225_ = lean_ctor_get(v_t_2221_, 0);
lean_inc(v_get_2225_);
lean_dec_ref(v_t_2221_);
v___f_2226_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_getCur___redArg___closed__0));
v___x_2227_ = lean_apply_4(v_map_2224_, lean_box(0), lean_box(0), v___f_2226_, v_get_2225_);
return v___x_2227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur(lean_object* v_m_2228_, lean_object* v_inst_2229_, lean_object* v_t_2230_){
_start:
{
lean_object* v___x_2231_; 
v___x_2231_ = l_Lean_Syntax_MonadTraverser_getCur___redArg(v_inst_2229_, v_t_2230_);
return v___x_2231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur___redArg___lam__0(lean_object* v_stx_2232_, lean_object* v_s_2233_){
_start:
{
lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2234_ = lean_box(0);
v___x_2235_ = l_Lean_Syntax_Traverser_setCur(v_s_2233_, v_stx_2232_);
v___x_2236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2234_);
lean_ctor_set(v___x_2236_, 1, v___x_2235_);
return v___x_2236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur___redArg(lean_object* v_t_2237_, lean_object* v_stx_2238_){
_start:
{
lean_object* v_modifyGet_2239_; lean_object* v___f_2240_; lean_object* v___x_2241_; 
v_modifyGet_2239_ = lean_ctor_get(v_t_2237_, 2);
lean_inc(v_modifyGet_2239_);
lean_dec_ref(v_t_2237_);
v___f_2240_ = lean_alloc_closure((void*)(l_Lean_Syntax_MonadTraverser_setCur___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2240_, 0, v_stx_2238_);
v___x_2241_ = lean_apply_2(v_modifyGet_2239_, lean_box(0), v___f_2240_);
return v___x_2241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur(lean_object* v_m_2242_, lean_object* v_t_2243_, lean_object* v_stx_2244_){
_start:
{
lean_object* v___x_2245_; 
v___x_2245_ = l_Lean_Syntax_MonadTraverser_setCur___redArg(v_t_2243_, v_stx_2244_);
return v___x_2245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown___redArg___lam__0(lean_object* v_idx_2246_, lean_object* v_s_2247_){
_start:
{
lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; 
v___x_2248_ = lean_box(0);
v___x_2249_ = l_Lean_Syntax_Traverser_down(v_s_2247_, v_idx_2246_);
v___x_2250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2250_, 0, v___x_2248_);
lean_ctor_set(v___x_2250_, 1, v___x_2249_);
return v___x_2250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown___redArg(lean_object* v_t_2251_, lean_object* v_idx_2252_){
_start:
{
lean_object* v_modifyGet_2253_; lean_object* v___f_2254_; lean_object* v___x_2255_; 
v_modifyGet_2253_ = lean_ctor_get(v_t_2251_, 2);
lean_inc(v_modifyGet_2253_);
lean_dec_ref(v_t_2251_);
v___f_2254_ = lean_alloc_closure((void*)(l_Lean_Syntax_MonadTraverser_goDown___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2254_, 0, v_idx_2252_);
v___x_2255_ = lean_apply_2(v_modifyGet_2253_, lean_box(0), v___f_2254_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown(lean_object* v_m_2256_, lean_object* v_t_2257_, lean_object* v_idx_2258_){
_start:
{
lean_object* v___x_2259_; 
v___x_2259_ = l_Lean_Syntax_MonadTraverser_goDown___redArg(v_t_2257_, v_idx_2258_);
return v___x_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp___redArg___lam__0(lean_object* v_s_2260_){
_start:
{
lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; 
v___x_2261_ = lean_box(0);
v___x_2262_ = l_Lean_Syntax_Traverser_up(v_s_2260_);
v___x_2263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2263_, 0, v___x_2261_);
lean_ctor_set(v___x_2263_, 1, v___x_2262_);
return v___x_2263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp___redArg(lean_object* v_t_2265_){
_start:
{
lean_object* v_modifyGet_2266_; lean_object* v___f_2267_; lean_object* v___x_2268_; 
v_modifyGet_2266_ = lean_ctor_get(v_t_2265_, 2);
lean_inc(v_modifyGet_2266_);
lean_dec_ref(v_t_2265_);
v___f_2267_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_goUp___redArg___closed__0));
v___x_2268_ = lean_apply_2(v_modifyGet_2266_, lean_box(0), v___f_2267_);
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp(lean_object* v_m_2269_, lean_object* v_t_2270_){
_start:
{
lean_object* v___x_2271_; 
v___x_2271_ = l_Lean_Syntax_MonadTraverser_goUp___redArg(v_t_2270_);
return v___x_2271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___redArg___lam__0(lean_object* v_s_2272_){
_start:
{
lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
v___x_2273_ = lean_box(0);
v___x_2274_ = l_Lean_Syntax_Traverser_left(v_s_2272_);
v___x_2275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2275_, 0, v___x_2273_);
lean_ctor_set(v___x_2275_, 1, v___x_2274_);
return v___x_2275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___redArg(lean_object* v_t_2277_){
_start:
{
lean_object* v_modifyGet_2278_; lean_object* v___f_2279_; lean_object* v___x_2280_; 
v_modifyGet_2278_ = lean_ctor_get(v_t_2277_, 2);
lean_inc(v_modifyGet_2278_);
lean_dec_ref(v_t_2277_);
v___f_2279_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_goLeft___redArg___closed__0));
v___x_2280_ = lean_apply_2(v_modifyGet_2278_, lean_box(0), v___f_2279_);
return v___x_2280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft(lean_object* v_m_2281_, lean_object* v_t_2282_){
_start:
{
lean_object* v___x_2283_; 
v___x_2283_ = l_Lean_Syntax_MonadTraverser_goLeft___redArg(v_t_2282_);
return v___x_2283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight___redArg___lam__0(lean_object* v_s_2284_){
_start:
{
lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; 
v___x_2285_ = lean_box(0);
v___x_2286_ = l_Lean_Syntax_Traverser_right(v_s_2284_);
v___x_2287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2287_, 0, v___x_2285_);
lean_ctor_set(v___x_2287_, 1, v___x_2286_);
return v___x_2287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight___redArg(lean_object* v_t_2289_){
_start:
{
lean_object* v_modifyGet_2290_; lean_object* v___f_2291_; lean_object* v___x_2292_; 
v_modifyGet_2290_ = lean_ctor_get(v_t_2289_, 2);
lean_inc(v_modifyGet_2290_);
lean_dec_ref(v_t_2289_);
v___f_2291_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_goRight___redArg___closed__0));
v___x_2292_ = lean_apply_2(v_modifyGet_2290_, lean_box(0), v___f_2291_);
return v___x_2292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight(lean_object* v_m_2293_, lean_object* v_t_2294_){
_start:
{
lean_object* v___x_2295_; 
v___x_2295_ = l_Lean_Syntax_MonadTraverser_goRight___redArg(v_t_2294_);
return v___x_2295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0(lean_object* v_toPure_2296_, lean_object* v_st_2297_){
_start:
{
lean_object* v_idxs_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; uint8_t v___x_2302_; 
v_idxs_2298_ = lean_ctor_get(v_st_2297_, 2);
v___x_2299_ = lean_array_get_size(v_idxs_2298_);
v___x_2300_ = lean_unsigned_to_nat(1u);
v___x_2301_ = lean_nat_sub(v___x_2299_, v___x_2300_);
v___x_2302_ = lean_nat_dec_lt(v___x_2301_, v___x_2299_);
if (v___x_2302_ == 0)
{
lean_object* v___x_2303_; lean_object* v___x_2304_; 
lean_dec(v___x_2301_);
v___x_2303_ = lean_unsigned_to_nat(0u);
v___x_2304_ = lean_apply_2(v_toPure_2296_, lean_box(0), v___x_2303_);
return v___x_2304_;
}
else
{
lean_object* v___x_2305_; lean_object* v___x_2306_; 
v___x_2305_ = lean_array_fget_borrowed(v_idxs_2298_, v___x_2301_);
lean_dec(v___x_2301_);
lean_inc(v___x_2305_);
v___x_2306_ = lean_apply_2(v_toPure_2296_, lean_box(0), v___x_2305_);
return v___x_2306_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0___boxed(lean_object* v_toPure_2307_, lean_object* v_st_2308_){
_start:
{
lean_object* v_res_2309_; 
v_res_2309_ = l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0(v_toPure_2307_, v_st_2308_);
lean_dec_ref(v_st_2308_);
return v_res_2309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg(lean_object* v_inst_2310_, lean_object* v_t_2311_){
_start:
{
lean_object* v_toApplicative_2312_; lean_object* v_toBind_2313_; lean_object* v_get_2314_; lean_object* v_toPure_2315_; lean_object* v___f_2316_; lean_object* v___x_2317_; 
v_toApplicative_2312_ = lean_ctor_get(v_inst_2310_, 0);
lean_inc_ref(v_toApplicative_2312_);
v_toBind_2313_ = lean_ctor_get(v_inst_2310_, 1);
lean_inc(v_toBind_2313_);
lean_dec_ref(v_inst_2310_);
v_get_2314_ = lean_ctor_get(v_t_2311_, 0);
lean_inc(v_get_2314_);
lean_dec_ref(v_t_2311_);
v_toPure_2315_ = lean_ctor_get(v_toApplicative_2312_, 1);
lean_inc(v_toPure_2315_);
lean_dec_ref(v_toApplicative_2312_);
v___f_2316_ = lean_alloc_closure((void*)(l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2316_, 0, v_toPure_2315_);
v___x_2317_ = lean_apply_4(v_toBind_2313_, lean_box(0), lean_box(0), v_get_2314_, v___f_2316_);
return v___x_2317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx(lean_object* v_m_2318_, lean_object* v_inst_2319_, lean_object* v_t_2320_){
_start:
{
lean_object* v___x_2321_; 
v___x_2321_ = l_Lean_Syntax_MonadTraverser_getIdx___redArg(v_inst_2319_, v_t_2320_);
return v___x_2321_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getIdAt(lean_object* v_n_2322_, lean_object* v_i_2323_){
_start:
{
lean_object* v_args_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; 
v_args_2324_ = lean_ctor_get(v_n_2322_, 2);
v___x_2325_ = lean_box(0);
v___x_2326_ = lean_array_get_borrowed(v___x_2325_, v_args_2324_, v_i_2323_);
v___x_2327_ = l_Lean_Syntax_getId(v___x_2326_);
return v___x_2327_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getIdAt___boxed(lean_object* v_n_2328_, lean_object* v_i_2329_){
_start:
{
lean_object* v_res_2330_; 
v_res_2330_ = l_Lean_SyntaxNode_getIdAt(v_n_2328_, v_i_2329_);
lean_dec(v_i_2329_);
lean_dec(v_n_2328_);
return v_res_2330_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkListNode(lean_object* v_args_2331_){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; 
v___x_2332_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2333_ = lean_box(2);
v___x_2334_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2334_, 0, v___x_2333_);
lean_ctor_set(v___x_2334_, 1, v___x_2332_);
lean_ctor_set(v___x_2334_, 2, v_args_2331_);
return v___x_2334_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isQuot(lean_object* v_x_2340_){
_start:
{
if (lean_obj_tag(v_x_2340_) == 1)
{
lean_object* v_kind_2341_; 
v_kind_2341_ = lean_ctor_get(v_x_2340_, 1);
if (lean_obj_tag(v_kind_2341_) == 1)
{
lean_object* v_pre_2342_; lean_object* v_str_2343_; lean_object* v___x_2344_; uint8_t v___x_2345_; 
v_pre_2342_ = lean_ctor_get(v_kind_2341_, 0);
v_str_2343_ = lean_ctor_get(v_kind_2341_, 1);
v___x_2344_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__0));
v___x_2345_ = lean_string_dec_eq(v_str_2343_, v___x_2344_);
if (v___x_2345_ == 0)
{
lean_object* v___x_2346_; uint8_t v___x_2347_; 
v___x_2346_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__1));
v___x_2347_ = lean_string_dec_eq(v_str_2343_, v___x_2346_);
if (v___x_2347_ == 0)
{
return v___x_2347_;
}
else
{
if (lean_obj_tag(v_pre_2342_) == 1)
{
lean_object* v_pre_2348_; 
v_pre_2348_ = lean_ctor_get(v_pre_2342_, 0);
if (lean_obj_tag(v_pre_2348_) == 1)
{
lean_object* v_pre_2349_; 
v_pre_2349_ = lean_ctor_get(v_pre_2348_, 0);
if (lean_obj_tag(v_pre_2349_) == 1)
{
lean_object* v_pre_2350_; 
v_pre_2350_ = lean_ctor_get(v_pre_2349_, 0);
if (lean_obj_tag(v_pre_2350_) == 0)
{
lean_object* v_str_2351_; lean_object* v_str_2352_; lean_object* v_str_2353_; lean_object* v___x_2354_; uint8_t v___x_2355_; 
v_str_2351_ = lean_ctor_get(v_pre_2342_, 1);
v_str_2352_ = lean_ctor_get(v_pre_2348_, 1);
v_str_2353_ = lean_ctor_get(v_pre_2349_, 1);
v___x_2354_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__2));
v___x_2355_ = lean_string_dec_eq(v_str_2353_, v___x_2354_);
if (v___x_2355_ == 0)
{
return v___x_2345_;
}
else
{
lean_object* v___x_2356_; uint8_t v___x_2357_; 
v___x_2356_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__3));
v___x_2357_ = lean_string_dec_eq(v_str_2352_, v___x_2356_);
if (v___x_2357_ == 0)
{
return v___x_2357_;
}
else
{
lean_object* v___x_2358_; uint8_t v___x_2359_; 
v___x_2358_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__4));
v___x_2359_ = lean_string_dec_eq(v_str_2351_, v___x_2358_);
return v___x_2359_;
}
}
}
else
{
return v___x_2345_;
}
}
else
{
return v___x_2345_;
}
}
else
{
return v___x_2345_;
}
}
else
{
return v___x_2345_;
}
}
}
else
{
return v___x_2345_;
}
}
else
{
uint8_t v___x_2360_; 
v___x_2360_ = 0;
return v___x_2360_;
}
}
else
{
uint8_t v___x_2361_; 
v___x_2361_ = 0;
return v___x_2361_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isQuot___boxed(lean_object* v_x_2362_){
_start:
{
uint8_t v_res_2363_; lean_object* v_r_2364_; 
v_res_2363_ = l_Lean_Syntax_isQuot(v_x_2362_);
lean_dec(v_x_2362_);
v_r_2364_ = lean_box(v_res_2363_);
return v_r_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getQuotContent(lean_object* v_stx_2370_){
_start:
{
lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___y_2374_; uint8_t v___x_2380_; 
v___x_2371_ = l_Lean_Syntax_getNumArgs(v_stx_2370_);
v___x_2372_ = lean_unsigned_to_nat(1u);
v___x_2380_ = lean_nat_dec_eq(v___x_2371_, v___x_2372_);
lean_dec(v___x_2371_);
if (v___x_2380_ == 0)
{
v___y_2374_ = v_stx_2370_;
goto v___jp_2373_;
}
else
{
lean_object* v___x_2381_; lean_object* v___x_2382_; 
v___x_2381_ = lean_unsigned_to_nat(0u);
v___x_2382_ = l_Lean_Syntax_getArg(v_stx_2370_, v___x_2381_);
lean_dec(v_stx_2370_);
v___y_2374_ = v___x_2382_;
goto v___jp_2373_;
}
v___jp_2373_:
{
lean_object* v___x_2375_; uint8_t v___x_2376_; 
v___x_2375_ = ((lean_object*)(l_Lean_Syntax_getQuotContent___closed__0));
lean_inc(v___y_2374_);
v___x_2376_ = l_Lean_Syntax_isOfKind(v___y_2374_, v___x_2375_);
if (v___x_2376_ == 0)
{
lean_object* v___x_2377_; 
v___x_2377_ = l_Lean_Syntax_getArg(v___y_2374_, v___x_2372_);
lean_dec(v___y_2374_);
return v___x_2377_;
}
else
{
lean_object* v___x_2378_; lean_object* v___x_2379_; 
v___x_2378_ = lean_unsigned_to_nat(3u);
v___x_2379_ = l_Lean_Syntax_getArg(v___y_2374_, v___x_2378_);
lean_dec(v___y_2374_);
return v___x_2379_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquot(lean_object* v_x_2384_){
_start:
{
if (lean_obj_tag(v_x_2384_) == 1)
{
lean_object* v_kind_2385_; 
v_kind_2385_ = lean_ctor_get(v_x_2384_, 1);
if (lean_obj_tag(v_kind_2385_) == 1)
{
lean_object* v_str_2386_; lean_object* v___x_2387_; uint8_t v___x_2388_; 
v_str_2386_ = lean_ctor_get(v_kind_2385_, 1);
v___x_2387_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2388_ = lean_string_dec_eq(v_str_2386_, v___x_2387_);
return v___x_2388_;
}
else
{
uint8_t v___x_2389_; 
v___x_2389_ = 0;
return v___x_2389_;
}
}
else
{
uint8_t v___x_2390_; 
v___x_2390_ = 0;
return v___x_2390_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquot___boxed(lean_object* v_x_2391_){
_start:
{
uint8_t v_res_2392_; lean_object* v_r_2393_; 
v_res_2392_ = l_Lean_Syntax_isAntiquot(v_x_2391_);
lean_dec(v_x_2391_);
v_r_2393_ = lean_box(v_res_2392_);
return v_r_2393_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0(lean_object* v___x_2394_, uint8_t v___x_2395_, lean_object* v_as_2396_, size_t v_i_2397_, size_t v_stop_2398_){
_start:
{
uint8_t v___x_2399_; 
v___x_2399_ = lean_usize_dec_eq(v_i_2397_, v_stop_2398_);
if (v___x_2399_ == 0)
{
uint8_t v___x_2400_; uint8_t v___y_2402_; lean_object* v___x_2406_; uint8_t v___x_2407_; 
v___x_2400_ = 1;
v___x_2406_ = lean_array_uget_borrowed(v_as_2396_, v_i_2397_);
v___x_2407_ = l_Lean_Syntax_isAntiquot(v___x_2406_);
if (v___x_2407_ == 0)
{
lean_object* v___x_2408_; uint8_t v___x_2409_; 
v___x_2408_ = lean_unsigned_to_nat(0u);
v___x_2409_ = lean_nat_dec_lt(v___x_2408_, v___x_2394_);
v___y_2402_ = v___x_2409_;
goto v___jp_2401_;
}
else
{
v___y_2402_ = v___x_2395_;
goto v___jp_2401_;
}
v___jp_2401_:
{
if (v___y_2402_ == 0)
{
size_t v___x_2403_; size_t v___x_2404_; 
v___x_2403_ = ((size_t)1ULL);
v___x_2404_ = lean_usize_add(v_i_2397_, v___x_2403_);
v_i_2397_ = v___x_2404_;
goto _start;
}
else
{
return v___x_2400_;
}
}
}
else
{
uint8_t v___x_2410_; 
v___x_2410_ = 0;
return v___x_2410_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0___boxed(lean_object* v___x_2411_, lean_object* v___x_2412_, lean_object* v_as_2413_, lean_object* v_i_2414_, lean_object* v_stop_2415_){
_start:
{
uint8_t v___x_341__boxed_2416_; size_t v_i_boxed_2417_; size_t v_stop_boxed_2418_; uint8_t v_res_2419_; lean_object* v_r_2420_; 
v___x_341__boxed_2416_ = lean_unbox(v___x_2412_);
v_i_boxed_2417_ = lean_unbox_usize(v_i_2414_);
lean_dec(v_i_2414_);
v_stop_boxed_2418_ = lean_unbox_usize(v_stop_2415_);
lean_dec(v_stop_2415_);
v_res_2419_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0(v___x_2411_, v___x_341__boxed_2416_, v_as_2413_, v_i_boxed_2417_, v_stop_boxed_2418_);
lean_dec_ref(v_as_2413_);
lean_dec(v___x_2411_);
v_r_2420_ = lean_box(v_res_2419_);
return v_r_2420_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquots(lean_object* v_stx_2421_){
_start:
{
uint8_t v___x_2422_; 
v___x_2422_ = l_Lean_Syntax_isAntiquot(v_stx_2421_);
if (v___x_2422_ == 0)
{
lean_object* v___x_2423_; uint8_t v___x_2424_; 
v___x_2423_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
lean_inc(v_stx_2421_);
v___x_2424_ = l_Lean_Syntax_isOfKind(v_stx_2421_, v___x_2423_);
if (v___x_2424_ == 0)
{
lean_dec(v_stx_2421_);
return v___x_2424_;
}
else
{
lean_object* v___x_2425_; lean_object* v___x_2426_; uint8_t v___x_2427_; 
v___x_2425_ = lean_unsigned_to_nat(0u);
v___x_2426_ = l_Lean_Syntax_getNumArgs(v_stx_2421_);
v___x_2427_ = lean_nat_dec_lt(v___x_2425_, v___x_2426_);
if (v___x_2427_ == 0)
{
lean_dec(v___x_2426_);
lean_dec(v_stx_2421_);
return v___x_2427_;
}
else
{
lean_object* v___x_2428_; lean_object* v___x_2429_; uint8_t v___x_2430_; 
v___x_2428_ = l_Lean_Syntax_getArgs(v_stx_2421_);
lean_dec(v_stx_2421_);
v___x_2429_ = lean_array_get_size(v___x_2428_);
v___x_2430_ = lean_nat_dec_lt(v___x_2425_, v___x_2429_);
if (v___x_2430_ == 0)
{
lean_dec_ref(v___x_2428_);
lean_dec(v___x_2426_);
return v___x_2427_;
}
else
{
if (v___x_2430_ == 0)
{
lean_dec_ref(v___x_2428_);
lean_dec(v___x_2426_);
return v___x_2427_;
}
else
{
size_t v___x_2431_; size_t v___x_2432_; uint8_t v___x_2433_; 
v___x_2431_ = ((size_t)0ULL);
v___x_2432_ = lean_usize_of_nat(v___x_2429_);
v___x_2433_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0(v___x_2426_, v___x_2422_, v___x_2428_, v___x_2431_, v___x_2432_);
lean_dec_ref(v___x_2428_);
lean_dec(v___x_2426_);
if (v___x_2433_ == 0)
{
return v___x_2430_;
}
else
{
return v___x_2422_;
}
}
}
}
}
}
else
{
lean_dec(v_stx_2421_);
return v___x_2422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquots___boxed(lean_object* v_stx_2434_){
_start:
{
uint8_t v_res_2435_; lean_object* v_r_2436_; 
v_res_2435_ = l_Lean_Syntax_isAntiquots(v_stx_2434_);
v_r_2436_ = lean_box(v_res_2435_);
return v_r_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getCanonicalAntiquot(lean_object* v_stx_2437_){
_start:
{
lean_object* v___x_2438_; uint8_t v___x_2439_; 
v___x_2438_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
lean_inc(v_stx_2437_);
v___x_2439_ = l_Lean_Syntax_isOfKind(v_stx_2437_, v___x_2438_);
if (v___x_2439_ == 0)
{
return v_stx_2437_;
}
else
{
lean_object* v___x_2440_; lean_object* v___x_2441_; 
v___x_2440_ = lean_unsigned_to_nat(0u);
v___x_2441_ = l_Lean_Syntax_getArg(v_stx_2437_, v___x_2440_);
lean_dec(v_stx_2437_);
return v___x_2441_;
}
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__1(void){
_start:
{
lean_object* v___x_2443_; lean_object* v___x_2444_; 
v___x_2443_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__0));
v___x_2444_ = l_Lean_mkAtom(v___x_2443_);
return v___x_2444_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__3(void){
_start:
{
lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; 
v___x_2447_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2448_ = lean_unsigned_to_nat(4u);
v___x_2449_ = lean_mk_empty_array_with_capacity(v___x_2448_);
v___x_2450_ = lean_array_push(v___x_2449_, v___x_2447_);
return v___x_2450_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__9(void){
_start:
{
lean_object* v___x_2458_; lean_object* v___x_2459_; 
v___x_2458_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__8));
v___x_2459_ = l_Lean_mkAtom(v___x_2458_);
return v___x_2459_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__10(void){
_start:
{
lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; 
v___x_2460_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__9, &l_Lean_Syntax_mkAntiquotNode___closed__9_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__9);
v___x_2461_ = lean_unsigned_to_nat(2u);
v___x_2462_ = lean_mk_empty_array_with_capacity(v___x_2461_);
v___x_2463_ = lean_array_push(v___x_2462_, v___x_2460_);
return v___x_2463_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__16(void){
_start:
{
lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___x_2474_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__15));
v___x_2475_ = l_Lean_mkAtom(v___x_2474_);
return v___x_2475_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__18(void){
_start:
{
lean_object* v___x_2477_; lean_object* v___x_2478_; 
v___x_2477_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__17));
v___x_2478_ = l_Lean_mkAtom(v___x_2477_);
return v___x_2478_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__19(void){
_start:
{
lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; 
v___x_2479_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__16, &l_Lean_Syntax_mkAntiquotNode___closed__16_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__16);
v___x_2480_ = lean_unsigned_to_nat(3u);
v___x_2481_ = lean_mk_empty_array_with_capacity(v___x_2480_);
v___x_2482_ = lean_array_push(v___x_2481_, v___x_2479_);
return v___x_2482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotNode(lean_object* v_kind_2483_, lean_object* v_term_2484_, lean_object* v_nesting_2485_, lean_object* v_name_2486_, uint8_t v_isPseudoKind_2487_){
_start:
{
lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v_nesting_2492_; lean_object* v___y_2494_; lean_object* v___y_2495_; lean_object* v___y_2496_; lean_object* v___y_2506_; lean_object* v___y_2507_; lean_object* v___y_2511_; uint8_t v___x_2519_; 
v___x_2488_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2489_ = lean_mk_array(v_nesting_2485_, v___x_2488_);
v___x_2490_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2491_ = lean_box(2);
v_nesting_2492_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_nesting_2492_, 0, v___x_2491_);
lean_ctor_set(v_nesting_2492_, 1, v___x_2490_);
lean_ctor_set(v_nesting_2492_, 2, v___x_2489_);
v___x_2519_ = l_Lean_Syntax_isIdent(v_term_2484_);
if (v___x_2519_ == 0)
{
lean_object* v___x_2520_; uint8_t v___x_2521_; 
v___x_2520_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__12));
lean_inc(v_term_2484_);
v___x_2521_ = l_Lean_Syntax_isOfKind(v_term_2484_, v___x_2520_);
if (v___x_2521_ == 0)
{
lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; 
v___x_2522_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__14));
v___x_2523_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__18, &l_Lean_Syntax_mkAntiquotNode___closed__18_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__18);
v___x_2524_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__19, &l_Lean_Syntax_mkAntiquotNode___closed__19_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__19);
v___x_2525_ = lean_array_push(v___x_2524_, v_term_2484_);
v___x_2526_ = lean_array_push(v___x_2525_, v___x_2523_);
v___x_2527_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2527_, 0, v___x_2491_);
lean_ctor_set(v___x_2527_, 1, v___x_2522_);
lean_ctor_set(v___x_2527_, 2, v___x_2526_);
v___y_2511_ = v___x_2527_;
goto v___jp_2510_;
}
else
{
lean_object* v___x_2528_; lean_object* v___x_2529_; 
v___x_2528_ = lean_unsigned_to_nat(0u);
v___x_2529_ = l_Lean_Syntax_getArg(v_term_2484_, v___x_2528_);
lean_dec(v_term_2484_);
v___y_2511_ = v___x_2529_;
goto v___jp_2510_;
}
}
else
{
v___y_2511_ = v_term_2484_;
goto v___jp_2510_;
}
v___jp_2493_:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; 
lean_inc(v___y_2496_);
v___x_2497_ = l_Lean_Name_append(v_kind_2483_, v___y_2496_);
v___x_2498_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__2));
v___x_2499_ = l_Lean_Name_append(v___x_2497_, v___x_2498_);
v___x_2500_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__3, &l_Lean_Syntax_mkAntiquotNode___closed__3_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__3);
v___x_2501_ = lean_array_push(v___x_2500_, v_nesting_2492_);
v___x_2502_ = lean_array_push(v___x_2501_, v___y_2494_);
v___x_2503_ = lean_array_push(v___x_2502_, v___y_2495_);
v___x_2504_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2504_, 0, v___x_2491_);
lean_ctor_set(v___x_2504_, 1, v___x_2499_);
lean_ctor_set(v___x_2504_, 2, v___x_2503_);
return v___x_2504_;
}
v___jp_2505_:
{
if (v_isPseudoKind_2487_ == 0)
{
lean_object* v___x_2508_; 
v___x_2508_ = lean_box(0);
v___y_2494_ = v___y_2506_;
v___y_2495_ = v___y_2507_;
v___y_2496_ = v___x_2508_;
goto v___jp_2493_;
}
else
{
lean_object* v___x_2509_; 
v___x_2509_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__5));
v___y_2494_ = v___y_2506_;
v___y_2495_ = v___y_2507_;
v___y_2496_ = v___x_2509_;
goto v___jp_2493_;
}
}
v___jp_2510_:
{
if (lean_obj_tag(v_name_2486_) == 0)
{
lean_object* v___x_2512_; 
v___x_2512_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__3));
v___y_2506_ = v___y_2511_;
v___y_2507_ = v___x_2512_;
goto v___jp_2505_;
}
else
{
lean_object* v_val_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; 
v_val_2513_ = lean_ctor_get(v_name_2486_, 0);
lean_inc(v_val_2513_);
lean_dec_ref_known(v_name_2486_, 1);
v___x_2514_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__7));
v___x_2515_ = l_Lean_mkAtom(v_val_2513_);
v___x_2516_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__10, &l_Lean_Syntax_mkAntiquotNode___closed__10_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__10);
v___x_2517_ = lean_array_push(v___x_2516_, v___x_2515_);
v___x_2518_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2491_);
lean_ctor_set(v___x_2518_, 1, v___x_2514_);
lean_ctor_set(v___x_2518_, 2, v___x_2517_);
v___y_2506_ = v___y_2511_;
v___y_2507_ = v___x_2518_;
goto v___jp_2505_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotNode___boxed(lean_object* v_kind_2530_, lean_object* v_term_2531_, lean_object* v_nesting_2532_, lean_object* v_name_2533_, lean_object* v_isPseudoKind_2534_){
_start:
{
uint8_t v_isPseudoKind_boxed_2535_; lean_object* v_res_2536_; 
v_isPseudoKind_boxed_2535_ = lean_unbox(v_isPseudoKind_2534_);
v_res_2536_ = l_Lean_Syntax_mkAntiquotNode(v_kind_2530_, v_term_2531_, v_nesting_2532_, v_name_2533_, v_isPseudoKind_boxed_2535_);
return v_res_2536_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isEscapedAntiquot(lean_object* v_stx_2537_){
_start:
{
lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; uint8_t v___x_2543_; 
v___x_2538_ = lean_unsigned_to_nat(1u);
v___x_2539_ = l_Lean_Syntax_getArg(v_stx_2537_, v___x_2538_);
v___x_2540_ = l_Lean_Syntax_getArgs(v___x_2539_);
lean_dec(v___x_2539_);
v___x_2541_ = lean_array_get_size(v___x_2540_);
lean_dec_ref(v___x_2540_);
v___x_2542_ = lean_unsigned_to_nat(0u);
v___x_2543_ = lean_nat_dec_eq(v___x_2541_, v___x_2542_);
if (v___x_2543_ == 0)
{
uint8_t v___x_2544_; 
v___x_2544_ = 1;
return v___x_2544_;
}
else
{
uint8_t v___x_2545_; 
v___x_2545_ = 0;
return v___x_2545_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isEscapedAntiquot___boxed(lean_object* v_stx_2546_){
_start:
{
uint8_t v_res_2547_; lean_object* v_r_2548_; 
v_res_2547_ = l_Lean_Syntax_isEscapedAntiquot(v_stx_2546_);
lean_dec(v_stx_2546_);
v_r_2548_ = lean_box(v_res_2547_);
return v_r_2548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_unescapeAntiquot(lean_object* v_stx_2549_){
_start:
{
uint8_t v___x_2550_; 
v___x_2550_ = l_Lean_Syntax_isAntiquot(v_stx_2549_);
if (v___x_2550_ == 0)
{
return v_stx_2549_;
}
else
{
lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; 
v___x_2551_ = lean_unsigned_to_nat(1u);
v___x_2552_ = l_Lean_Syntax_getArg(v_stx_2549_, v___x_2551_);
v___x_2553_ = l_Lean_Syntax_getArgs(v___x_2552_);
lean_dec(v___x_2552_);
v___x_2554_ = lean_array_pop(v___x_2553_);
v___x_2555_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2556_ = lean_box(2);
v___x_2557_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2557_, 0, v___x_2556_);
lean_ctor_set(v___x_2557_, 1, v___x_2555_);
lean_ctor_set(v___x_2557_, 2, v___x_2554_);
v___x_2558_ = l_Lean_Syntax_setArg(v_stx_2549_, v___x_2551_, v___x_2557_);
return v___x_2558_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotTerm(lean_object* v_stx_2559_){
_start:
{
lean_object* v___y_2561_; uint8_t v___x_2572_; 
v___x_2572_ = l_Lean_Syntax_isAntiquot(v_stx_2559_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2573_; lean_object* v___x_2574_; 
v___x_2573_ = lean_unsigned_to_nat(3u);
v___x_2574_ = l_Lean_Syntax_getArg(v_stx_2559_, v___x_2573_);
v___y_2561_ = v___x_2574_;
goto v___jp_2560_;
}
else
{
lean_object* v___x_2575_; lean_object* v___x_2576_; 
v___x_2575_ = lean_unsigned_to_nat(2u);
v___x_2576_ = l_Lean_Syntax_getArg(v_stx_2559_, v___x_2575_);
v___y_2561_ = v___x_2576_;
goto v___jp_2560_;
}
v___jp_2560_:
{
uint8_t v___x_2562_; 
v___x_2562_ = l_Lean_Syntax_isIdent(v___y_2561_);
if (v___x_2562_ == 0)
{
uint8_t v___x_2563_; 
v___x_2563_ = l_Lean_Syntax_isAtom(v___y_2561_);
if (v___x_2563_ == 0)
{
lean_object* v___x_2564_; lean_object* v___x_2565_; 
v___x_2564_ = lean_unsigned_to_nat(1u);
v___x_2565_ = l_Lean_Syntax_getArg(v___y_2561_, v___x_2564_);
lean_dec(v___y_2561_);
return v___x_2565_;
}
else
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; 
v___x_2566_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__12));
v___x_2567_ = lean_unsigned_to_nat(1u);
v___x_2568_ = lean_mk_empty_array_with_capacity(v___x_2567_);
v___x_2569_ = lean_array_push(v___x_2568_, v___y_2561_);
v___x_2570_ = lean_box(2);
v___x_2571_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2571_, 0, v___x_2570_);
lean_ctor_set(v___x_2571_, 1, v___x_2566_);
lean_ctor_set(v___x_2571_, 2, v___x_2569_);
return v___x_2571_;
}
}
else
{
return v___y_2561_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotTerm___boxed(lean_object* v_stx_2577_){
_start:
{
lean_object* v_res_2578_; 
v_res_2578_ = l_Lean_Syntax_getAntiquotTerm(v_stx_2577_);
lean_dec(v_stx_2577_);
return v_res_2578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKind_x3f(lean_object* v_x_2579_){
_start:
{
if (lean_obj_tag(v_x_2579_) == 1)
{
lean_object* v_kind_2580_; 
v_kind_2580_ = lean_ctor_get(v_x_2579_, 1);
if (lean_obj_tag(v_kind_2580_) == 1)
{
lean_object* v_pre_2581_; lean_object* v_str_2582_; 
v_pre_2581_ = lean_ctor_get(v_kind_2580_, 0);
v_str_2582_ = lean_ctor_get(v_kind_2580_, 1);
if (lean_obj_tag(v_pre_2581_) == 1)
{
lean_object* v_pre_2588_; lean_object* v_str_2589_; lean_object* v___x_2590_; uint8_t v___x_2591_; 
v_pre_2588_ = lean_ctor_get(v_pre_2581_, 0);
v_str_2589_ = lean_ctor_get(v_pre_2581_, 1);
v___x_2590_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__4));
v___x_2591_ = lean_string_dec_eq(v_str_2589_, v___x_2590_);
if (v___x_2591_ == 0)
{
lean_object* v___x_2592_; uint8_t v___x_2593_; 
v___x_2592_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2593_ = lean_string_dec_eq(v_str_2582_, v___x_2592_);
if (v___x_2593_ == 0)
{
lean_object* v___x_2594_; 
v___x_2594_ = lean_box(0);
return v___x_2594_;
}
else
{
goto v___jp_2583_;
}
}
else
{
lean_object* v___x_2595_; uint8_t v___x_2596_; 
v___x_2595_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2596_ = lean_string_dec_eq(v_str_2582_, v___x_2595_);
if (v___x_2596_ == 0)
{
lean_object* v___x_2597_; 
v___x_2597_ = lean_box(0);
return v___x_2597_;
}
else
{
lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; 
v___x_2598_ = lean_box(v___x_2596_);
lean_inc(v_pre_2588_);
v___x_2599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2599_, 0, v_pre_2588_);
lean_ctor_set(v___x_2599_, 1, v___x_2598_);
v___x_2600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2600_, 0, v___x_2599_);
return v___x_2600_;
}
}
}
else
{
lean_object* v___x_2601_; uint8_t v___x_2602_; 
v___x_2601_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2602_ = lean_string_dec_eq(v_str_2582_, v___x_2601_);
if (v___x_2602_ == 0)
{
lean_object* v___x_2603_; 
v___x_2603_ = lean_box(0);
return v___x_2603_;
}
else
{
goto v___jp_2583_;
}
}
v___jp_2583_:
{
uint8_t v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; 
v___x_2584_ = 0;
v___x_2585_ = lean_box(v___x_2584_);
lean_inc(v_pre_2581_);
v___x_2586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2586_, 0, v_pre_2581_);
lean_ctor_set(v___x_2586_, 1, v___x_2585_);
v___x_2587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2586_);
return v___x_2587_;
}
}
else
{
lean_object* v___x_2604_; 
v___x_2604_ = lean_box(0);
return v___x_2604_;
}
}
else
{
lean_object* v___x_2605_; 
v___x_2605_ = lean_box(0);
return v___x_2605_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKind_x3f___boxed(lean_object* v_x_2606_){
_start:
{
lean_object* v_res_2607_; 
v_res_2607_ = l_Lean_Syntax_antiquotKind_x3f(v_x_2606_);
lean_dec(v_x_2606_);
return v_res_2607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(lean_object* v_as_2608_, size_t v_i_2609_, size_t v_stop_2610_, lean_object* v_b_2611_){
_start:
{
lean_object* v___y_2613_; uint8_t v___x_2617_; 
v___x_2617_ = lean_usize_dec_eq(v_i_2609_, v_stop_2610_);
if (v___x_2617_ == 0)
{
lean_object* v___x_2618_; lean_object* v___x_2619_; 
v___x_2618_ = lean_array_uget_borrowed(v_as_2608_, v_i_2609_);
v___x_2619_ = l_Lean_Syntax_antiquotKind_x3f(v___x_2618_);
if (lean_obj_tag(v___x_2619_) == 0)
{
v___y_2613_ = v_b_2611_;
goto v___jp_2612_;
}
else
{
lean_object* v_val_2620_; lean_object* v___x_2621_; 
v_val_2620_ = lean_ctor_get(v___x_2619_, 0);
lean_inc(v_val_2620_);
lean_dec_ref_known(v___x_2619_, 1);
v___x_2621_ = lean_array_push(v_b_2611_, v_val_2620_);
v___y_2613_ = v___x_2621_;
goto v___jp_2612_;
}
}
else
{
return v_b_2611_;
}
v___jp_2612_:
{
size_t v___x_2614_; size_t v___x_2615_; 
v___x_2614_ = ((size_t)1ULL);
v___x_2615_ = lean_usize_add(v_i_2609_, v___x_2614_);
v_i_2609_ = v___x_2615_;
v_b_2611_ = v___y_2613_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0___boxed(lean_object* v_as_2622_, lean_object* v_i_2623_, lean_object* v_stop_2624_, lean_object* v_b_2625_){
_start:
{
size_t v_i_boxed_2626_; size_t v_stop_boxed_2627_; lean_object* v_res_2628_; 
v_i_boxed_2626_ = lean_unbox_usize(v_i_2623_);
lean_dec(v_i_2623_);
v_stop_boxed_2627_ = lean_unbox_usize(v_stop_2624_);
lean_dec(v_stop_2624_);
v_res_2628_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(v_as_2622_, v_i_boxed_2626_, v_stop_boxed_2627_, v_b_2625_);
lean_dec_ref(v_as_2622_);
return v_res_2628_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0(lean_object* v_as_2631_, lean_object* v_start_2632_, lean_object* v_stop_2633_){
_start:
{
lean_object* v___x_2634_; uint8_t v___x_2635_; 
v___x_2634_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0___closed__0));
v___x_2635_ = lean_nat_dec_lt(v_start_2632_, v_stop_2633_);
if (v___x_2635_ == 0)
{
return v___x_2634_;
}
else
{
lean_object* v___x_2636_; uint8_t v___x_2637_; 
v___x_2636_ = lean_array_get_size(v_as_2631_);
v___x_2637_ = lean_nat_dec_le(v_stop_2633_, v___x_2636_);
if (v___x_2637_ == 0)
{
uint8_t v___x_2638_; 
v___x_2638_ = lean_nat_dec_lt(v_start_2632_, v___x_2636_);
if (v___x_2638_ == 0)
{
return v___x_2634_;
}
else
{
size_t v___x_2639_; size_t v___x_2640_; lean_object* v___x_2641_; 
v___x_2639_ = lean_usize_of_nat(v_start_2632_);
v___x_2640_ = lean_usize_of_nat(v___x_2636_);
v___x_2641_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(v_as_2631_, v___x_2639_, v___x_2640_, v___x_2634_);
return v___x_2641_;
}
}
else
{
size_t v___x_2642_; size_t v___x_2643_; lean_object* v___x_2644_; 
v___x_2642_ = lean_usize_of_nat(v_start_2632_);
v___x_2643_ = lean_usize_of_nat(v_stop_2633_);
v___x_2644_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(v_as_2631_, v___x_2642_, v___x_2643_, v___x_2634_);
return v___x_2644_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0___boxed(lean_object* v_as_2645_, lean_object* v_start_2646_, lean_object* v_stop_2647_){
_start:
{
lean_object* v_res_2648_; 
v_res_2648_ = l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0(v_as_2645_, v_start_2646_, v_stop_2647_);
lean_dec(v_stop_2647_);
lean_dec(v_start_2646_);
lean_dec_ref(v_as_2645_);
return v_res_2648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKinds(lean_object* v_stx_2649_){
_start:
{
lean_object* v___x_2650_; uint8_t v___x_2651_; 
v___x_2650_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
lean_inc(v_stx_2649_);
v___x_2651_ = l_Lean_Syntax_isOfKind(v_stx_2649_, v___x_2650_);
if (v___x_2651_ == 0)
{
lean_object* v___x_2652_; 
v___x_2652_ = l_Lean_Syntax_antiquotKind_x3f(v_stx_2649_);
lean_dec(v_stx_2649_);
if (lean_obj_tag(v___x_2652_) == 0)
{
lean_object* v___x_2653_; 
v___x_2653_ = lean_box(0);
return v___x_2653_;
}
else
{
lean_object* v_val_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; 
v_val_2654_ = lean_ctor_get(v___x_2652_, 0);
lean_inc(v_val_2654_);
lean_dec_ref_known(v___x_2652_, 1);
v___x_2655_ = lean_box(0);
v___x_2656_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2656_, 0, v_val_2654_);
lean_ctor_set(v___x_2656_, 1, v___x_2655_);
return v___x_2656_;
}
}
else
{
lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; 
v___x_2657_ = l_Lean_Syntax_getArgs(v_stx_2649_);
lean_dec(v_stx_2649_);
v___x_2658_ = lean_unsigned_to_nat(0u);
v___x_2659_ = lean_array_get_size(v___x_2657_);
v___x_2660_ = l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0(v___x_2657_, v___x_2658_, v___x_2659_);
lean_dec_ref(v___x_2657_);
v___x_2661_ = lean_array_to_list(v___x_2660_);
return v___x_2661_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSpliceKind_x3f(lean_object* v_x_2663_){
_start:
{
if (lean_obj_tag(v_x_2663_) == 1)
{
lean_object* v_kind_2664_; 
v_kind_2664_ = lean_ctor_get(v_x_2663_, 1);
if (lean_obj_tag(v_kind_2664_) == 1)
{
lean_object* v_pre_2665_; lean_object* v_str_2666_; lean_object* v___x_2667_; uint8_t v___x_2668_; 
v_pre_2665_ = lean_ctor_get(v_kind_2664_, 0);
v_str_2666_ = lean_ctor_get(v_kind_2664_, 1);
v___x_2667_ = ((lean_object*)(l_Lean_Syntax_antiquotSpliceKind_x3f___closed__0));
v___x_2668_ = lean_string_dec_eq(v_str_2666_, v___x_2667_);
if (v___x_2668_ == 0)
{
lean_object* v___x_2669_; 
v___x_2669_ = lean_box(0);
return v___x_2669_;
}
else
{
lean_object* v___x_2670_; 
lean_inc(v_pre_2665_);
v___x_2670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2670_, 0, v_pre_2665_);
return v___x_2670_;
}
}
else
{
lean_object* v___x_2671_; 
v___x_2671_ = lean_box(0);
return v___x_2671_;
}
}
else
{
lean_object* v___x_2672_; 
v___x_2672_ = lean_box(0);
return v___x_2672_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSpliceKind_x3f___boxed(lean_object* v_x_2673_){
_start:
{
lean_object* v_res_2674_; 
v_res_2674_ = l_Lean_Syntax_antiquotSpliceKind_x3f(v_x_2673_);
lean_dec(v_x_2673_);
return v_res_2674_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquotSplice(lean_object* v_stx_2675_){
_start:
{
lean_object* v___x_2676_; 
v___x_2676_ = l_Lean_Syntax_antiquotSpliceKind_x3f(v_stx_2675_);
if (lean_obj_tag(v___x_2676_) == 0)
{
uint8_t v___x_2677_; 
v___x_2677_ = 0;
return v___x_2677_;
}
else
{
uint8_t v___x_2678_; 
lean_dec_ref_known(v___x_2676_, 1);
v___x_2678_ = 1;
return v___x_2678_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquotSplice___boxed(lean_object* v_stx_2679_){
_start:
{
uint8_t v_res_2680_; lean_object* v_r_2681_; 
v_res_2680_ = l_Lean_Syntax_isAntiquotSplice(v_stx_2679_);
lean_dec(v_stx_2679_);
v_r_2681_ = lean_box(v_res_2680_);
return v_r_2681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceContents(lean_object* v_stx_2682_){
_start:
{
lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; 
v___x_2683_ = lean_unsigned_to_nat(3u);
v___x_2684_ = l_Lean_Syntax_getArg(v_stx_2682_, v___x_2683_);
v___x_2685_ = l_Lean_Syntax_getArgs(v___x_2684_);
lean_dec(v___x_2684_);
return v___x_2685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceContents___boxed(lean_object* v_stx_2686_){
_start:
{
lean_object* v_res_2687_; 
v_res_2687_ = l_Lean_Syntax_getAntiquotSpliceContents(v_stx_2686_);
lean_dec(v_stx_2686_);
return v_res_2687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceSuffix(lean_object* v_stx_2688_){
_start:
{
uint8_t v___x_2689_; 
v___x_2689_ = l_Lean_Syntax_isAntiquotSplice(v_stx_2688_);
if (v___x_2689_ == 0)
{
lean_object* v___x_2690_; lean_object* v___x_2691_; 
v___x_2690_ = lean_unsigned_to_nat(1u);
v___x_2691_ = l_Lean_Syntax_getArg(v_stx_2688_, v___x_2690_);
return v___x_2691_;
}
else
{
lean_object* v___x_2692_; lean_object* v___x_2693_; 
v___x_2692_ = lean_unsigned_to_nat(5u);
v___x_2693_ = l_Lean_Syntax_getArg(v_stx_2688_, v___x_2692_);
return v___x_2693_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceSuffix___boxed(lean_object* v_stx_2694_){
_start:
{
lean_object* v_res_2695_; 
v_res_2695_ = l_Lean_Syntax_getAntiquotSpliceSuffix(v_stx_2694_);
lean_dec(v_stx_2694_);
return v_res_2695_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__3(void){
_start:
{
lean_object* v___x_2700_; lean_object* v___x_2701_; 
v___x_2700_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSpliceNode___closed__2));
v___x_2701_ = l_Lean_mkAtom(v___x_2700_);
return v___x_2701_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__5(void){
_start:
{
lean_object* v___x_2703_; lean_object* v___x_2704_; 
v___x_2703_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSpliceNode___closed__4));
v___x_2704_ = l_Lean_mkAtom(v___x_2703_);
return v___x_2704_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__6(void){
_start:
{
lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; 
v___x_2705_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2706_ = lean_unsigned_to_nat(6u);
v___x_2707_ = lean_mk_empty_array_with_capacity(v___x_2706_);
v___x_2708_ = lean_array_push(v___x_2707_, v___x_2705_);
return v___x_2708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotSpliceNode(lean_object* v_kind_2709_, lean_object* v_contents_2710_, lean_object* v_suffix_2711_, lean_object* v_nesting_2712_){
_start:
{
lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v_nesting_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; 
v___x_2713_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2714_ = lean_mk_array(v_nesting_2712_, v___x_2713_);
v___x_2715_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2716_ = lean_box(2);
v_nesting_2717_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_nesting_2717_, 0, v___x_2716_);
lean_ctor_set(v_nesting_2717_, 1, v___x_2715_);
lean_ctor_set(v_nesting_2717_, 2, v___x_2714_);
v___x_2718_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSpliceNode___closed__1));
v___x_2719_ = l_Lean_Name_append(v_kind_2709_, v___x_2718_);
v___x_2720_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotSpliceNode___closed__3, &l_Lean_Syntax_mkAntiquotSpliceNode___closed__3_once, _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__3);
v___x_2721_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2721_, 0, v___x_2716_);
lean_ctor_set(v___x_2721_, 1, v___x_2715_);
lean_ctor_set(v___x_2721_, 2, v_contents_2710_);
v___x_2722_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotSpliceNode___closed__5, &l_Lean_Syntax_mkAntiquotSpliceNode___closed__5_once, _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__5);
v___x_2723_ = l_Lean_mkAtom(v_suffix_2711_);
v___x_2724_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotSpliceNode___closed__6, &l_Lean_Syntax_mkAntiquotSpliceNode___closed__6_once, _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__6);
v___x_2725_ = lean_array_push(v___x_2724_, v_nesting_2717_);
v___x_2726_ = lean_array_push(v___x_2725_, v___x_2720_);
v___x_2727_ = lean_array_push(v___x_2726_, v___x_2721_);
v___x_2728_ = lean_array_push(v___x_2727_, v___x_2722_);
v___x_2729_ = lean_array_push(v___x_2728_, v___x_2723_);
v___x_2730_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2730_, 0, v___x_2716_);
lean_ctor_set(v___x_2730_, 1, v___x_2719_);
lean_ctor_set(v___x_2730_, 2, v___x_2729_);
return v___x_2730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSuffixSplice_x3f(lean_object* v_x_2732_){
_start:
{
if (lean_obj_tag(v_x_2732_) == 1)
{
lean_object* v_kind_2733_; 
v_kind_2733_ = lean_ctor_get(v_x_2732_, 1);
if (lean_obj_tag(v_kind_2733_) == 1)
{
lean_object* v_pre_2734_; lean_object* v_str_2735_; lean_object* v___x_2736_; uint8_t v___x_2737_; 
v_pre_2734_ = lean_ctor_get(v_kind_2733_, 0);
v_str_2735_ = lean_ctor_get(v_kind_2733_, 1);
v___x_2736_ = ((lean_object*)(l_Lean_Syntax_antiquotSuffixSplice_x3f___closed__0));
v___x_2737_ = lean_string_dec_eq(v_str_2735_, v___x_2736_);
if (v___x_2737_ == 0)
{
lean_object* v___x_2738_; 
v___x_2738_ = lean_box(0);
return v___x_2738_;
}
else
{
lean_object* v___x_2739_; 
lean_inc(v_pre_2734_);
v___x_2739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2739_, 0, v_pre_2734_);
return v___x_2739_;
}
}
else
{
lean_object* v___x_2740_; 
v___x_2740_ = lean_box(0);
return v___x_2740_;
}
}
else
{
lean_object* v___x_2741_; 
v___x_2741_ = lean_box(0);
return v___x_2741_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSuffixSplice_x3f___boxed(lean_object* v_x_2742_){
_start:
{
lean_object* v_res_2743_; 
v_res_2743_ = l_Lean_Syntax_antiquotSuffixSplice_x3f(v_x_2742_);
lean_dec(v_x_2742_);
return v_res_2743_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquotSuffixSplice(lean_object* v_stx_2744_){
_start:
{
lean_object* v___x_2745_; 
v___x_2745_ = l_Lean_Syntax_antiquotSuffixSplice_x3f(v_stx_2744_);
if (lean_obj_tag(v___x_2745_) == 0)
{
uint8_t v___x_2746_; 
v___x_2746_ = 0;
return v___x_2746_;
}
else
{
uint8_t v___x_2747_; 
lean_dec_ref_known(v___x_2745_, 1);
v___x_2747_ = 1;
return v___x_2747_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquotSuffixSplice___boxed(lean_object* v_stx_2748_){
_start:
{
uint8_t v_res_2749_; lean_object* v_r_2750_; 
v_res_2749_ = l_Lean_Syntax_isAntiquotSuffixSplice(v_stx_2748_);
lean_dec(v_stx_2748_);
v_r_2750_ = lean_box(v_res_2749_);
return v_r_2750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSuffixSpliceInner(lean_object* v_stx_2751_){
_start:
{
lean_object* v___x_2752_; lean_object* v___x_2753_; 
v___x_2752_ = lean_unsigned_to_nat(0u);
v___x_2753_ = l_Lean_Syntax_getArg(v_stx_2751_, v___x_2752_);
return v___x_2753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSuffixSpliceInner___boxed(lean_object* v_stx_2754_){
_start:
{
lean_object* v_res_2755_; 
v_res_2755_ = l_Lean_Syntax_getAntiquotSuffixSpliceInner(v_stx_2754_);
lean_dec(v_stx_2754_);
return v_res_2755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotSuffixSpliceNode(lean_object* v_kind_2758_, lean_object* v_inner_2759_, lean_object* v_suffix_2760_){
_start:
{
lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; 
v___x_2761_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSuffixSpliceNode___closed__0));
v___x_2762_ = l_Lean_Name_append(v_kind_2758_, v___x_2761_);
v___x_2763_ = l_Lean_mkAtom(v_suffix_2760_);
v___x_2764_ = lean_unsigned_to_nat(2u);
v___x_2765_ = lean_mk_empty_array_with_capacity(v___x_2764_);
v___x_2766_ = lean_array_push(v___x_2765_, v_inner_2759_);
v___x_2767_ = lean_array_push(v___x_2766_, v___x_2763_);
v___x_2768_ = lean_box(2);
v___x_2769_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2769_, 0, v___x_2768_);
lean_ctor_set(v___x_2769_, 1, v___x_2762_);
lean_ctor_set(v___x_2769_, 2, v___x_2767_);
return v___x_2769_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isTokenAntiquot(lean_object* v_stx_2773_){
_start:
{
lean_object* v___x_2774_; uint8_t v___x_2775_; 
v___x_2774_ = ((lean_object*)(l_Lean_Syntax_isTokenAntiquot___closed__1));
v___x_2775_ = l_Lean_Syntax_isOfKind(v_stx_2773_, v___x_2774_);
return v___x_2775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isTokenAntiquot___boxed(lean_object* v_stx_2776_){
_start:
{
uint8_t v_res_2777_; lean_object* v_r_2778_; 
v_res_2777_ = l_Lean_Syntax_isTokenAntiquot(v_stx_2776_);
v_r_2778_ = lean_box(v_res_2777_);
return v_r_2778_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAnyAntiquot(lean_object* v_stx_2779_){
_start:
{
uint8_t v___x_2780_; 
v___x_2780_ = l_Lean_Syntax_isAntiquot(v_stx_2779_);
if (v___x_2780_ == 0)
{
uint8_t v___x_2781_; 
v___x_2781_ = l_Lean_Syntax_isAntiquotSplice(v_stx_2779_);
if (v___x_2781_ == 0)
{
uint8_t v___x_2782_; 
v___x_2782_ = l_Lean_Syntax_isAntiquotSuffixSplice(v_stx_2779_);
if (v___x_2782_ == 0)
{
uint8_t v___x_2783_; 
v___x_2783_ = l_Lean_Syntax_isTokenAntiquot(v_stx_2779_);
return v___x_2783_;
}
else
{
lean_dec(v_stx_2779_);
return v___x_2782_;
}
}
else
{
lean_dec(v_stx_2779_);
return v___x_2781_;
}
}
else
{
lean_dec(v_stx_2779_);
return v___x_2780_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAnyAntiquot___boxed(lean_object* v_stx_2784_){
_start:
{
uint8_t v_res_2785_; lean_object* v_r_2786_; 
v_res_2785_ = l_Lean_Syntax_isAnyAntiquot(v_stx_2784_);
v_r_2786_ = lean_box(v_res_2785_);
return v_r_2786_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(lean_object* v_upperBound_2790_, lean_object* v_stx_2791_, lean_object* v_visit_2792_, lean_object* v_stack_2793_, lean_object* v_accept_2794_, lean_object* v_a_2795_, lean_object* v_b_2796_){
_start:
{
lean_object* v_a_2798_; uint8_t v___x_2802_; 
v___x_2802_ = lean_nat_dec_lt(v_a_2795_, v_upperBound_2790_);
if (v___x_2802_ == 0)
{
lean_dec(v_a_2795_);
lean_dec_ref(v_accept_2794_);
lean_dec(v_stack_2793_);
lean_dec_ref(v_visit_2792_);
lean_dec(v_stx_2791_);
lean_inc_ref(v_b_2796_);
return v_b_2796_;
}
else
{
lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; uint8_t v___x_2807_; 
v___x_2803_ = lean_box(0);
v___x_2804_ = ((lean_object*)(l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go___closed__0));
v___x_2805_ = l_Lean_Syntax_getArg(v_stx_2791_, v_a_2795_);
lean_inc_ref(v_visit_2792_);
lean_inc(v___x_2805_);
v___x_2806_ = lean_apply_1(v_visit_2792_, v___x_2805_);
v___x_2807_ = lean_unbox(v___x_2806_);
if (v___x_2807_ == 0)
{
lean_dec(v___x_2805_);
v_a_2798_ = v___x_2804_;
goto v___jp_2797_;
}
else
{
lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; 
lean_inc(v_a_2795_);
lean_inc(v_stx_2791_);
v___x_2808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2808_, 0, v_stx_2791_);
lean_ctor_set(v___x_2808_, 1, v_a_2795_);
lean_inc(v_stack_2793_);
v___x_2809_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2809_, 0, v___x_2808_);
lean_ctor_set(v___x_2809_, 1, v_stack_2793_);
lean_inc_ref(v_accept_2794_);
lean_inc_ref(v_visit_2792_);
v___x_2810_ = l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go(v_visit_2792_, v_accept_2794_, v___x_2809_, v___x_2805_);
if (lean_obj_tag(v___x_2810_) == 1)
{
lean_object* v___x_2811_; lean_object* v___x_2812_; 
lean_dec(v_a_2795_);
lean_dec_ref(v_accept_2794_);
lean_dec(v_stack_2793_);
lean_dec_ref(v_visit_2792_);
lean_dec(v_stx_2791_);
v___x_2811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2811_, 0, v___x_2810_);
v___x_2812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2812_, 0, v___x_2811_);
lean_ctor_set(v___x_2812_, 1, v___x_2803_);
return v___x_2812_;
}
else
{
lean_dec(v___x_2810_);
v_a_2798_ = v___x_2804_;
goto v___jp_2797_;
}
}
}
v___jp_2797_:
{
lean_object* v___x_2799_; lean_object* v___x_2800_; 
v___x_2799_ = lean_unsigned_to_nat(1u);
v___x_2800_ = lean_nat_add(v_a_2795_, v___x_2799_);
lean_dec(v_a_2795_);
v_a_2795_ = v___x_2800_;
v_b_2796_ = v_a_2798_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go(lean_object* v_visit_2813_, lean_object* v_accept_2814_, lean_object* v_stack_2815_, lean_object* v_stx_2816_){
_start:
{
lean_object* v___x_2817_; uint8_t v___x_2818_; 
lean_inc_ref(v_accept_2814_);
lean_inc(v_stx_2816_);
v___x_2817_ = lean_apply_1(v_accept_2814_, v_stx_2816_);
v___x_2818_ = lean_unbox(v___x_2817_);
if (v___x_2818_ == 0)
{
lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v_fst_2824_; 
v___x_2819_ = l_Lean_Syntax_getNumArgs(v_stx_2816_);
v___x_2820_ = lean_unsigned_to_nat(0u);
v___x_2821_ = lean_box(0);
v___x_2822_ = ((lean_object*)(l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go___closed__0));
v___x_2823_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(v___x_2819_, v_stx_2816_, v_visit_2813_, v_stack_2815_, v_accept_2814_, v___x_2820_, v___x_2822_);
lean_dec(v___x_2819_);
v_fst_2824_ = lean_ctor_get(v___x_2823_, 0);
lean_inc(v_fst_2824_);
lean_dec_ref(v___x_2823_);
if (lean_obj_tag(v_fst_2824_) == 0)
{
return v___x_2821_;
}
else
{
lean_object* v_val_2825_; 
v_val_2825_ = lean_ctor_get(v_fst_2824_, 0);
lean_inc(v_val_2825_);
lean_dec_ref_known(v_fst_2824_, 1);
return v_val_2825_;
}
}
else
{
lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; 
lean_dec_ref(v_accept_2814_);
lean_dec_ref(v_visit_2813_);
v___x_2826_ = lean_unsigned_to_nat(0u);
v___x_2827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2827_, 0, v_stx_2816_);
lean_ctor_set(v___x_2827_, 1, v___x_2826_);
v___x_2828_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2828_, 0, v___x_2827_);
lean_ctor_set(v___x_2828_, 1, v_stack_2815_);
v___x_2829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2829_, 0, v___x_2828_);
return v___x_2829_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg___boxed(lean_object* v_upperBound_2830_, lean_object* v_stx_2831_, lean_object* v_visit_2832_, lean_object* v_stack_2833_, lean_object* v_accept_2834_, lean_object* v_a_2835_, lean_object* v_b_2836_){
_start:
{
lean_object* v_res_2837_; 
v_res_2837_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(v_upperBound_2830_, v_stx_2831_, v_visit_2832_, v_stack_2833_, v_accept_2834_, v_a_2835_, v_b_2836_);
lean_dec_ref(v_b_2836_);
lean_dec(v_upperBound_2830_);
return v_res_2837_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0(lean_object* v_upperBound_2838_, lean_object* v_stx_2839_, lean_object* v_visit_2840_, lean_object* v_stack_2841_, lean_object* v_accept_2842_, lean_object* v_inst_2843_, lean_object* v_R_2844_, lean_object* v_a_2845_, lean_object* v_b_2846_, lean_object* v_c_2847_){
_start:
{
lean_object* v___x_2848_; 
v___x_2848_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(v_upperBound_2838_, v_stx_2839_, v_visit_2840_, v_stack_2841_, v_accept_2842_, v_a_2845_, v_b_2846_);
return v___x_2848_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___boxed(lean_object* v_upperBound_2849_, lean_object* v_stx_2850_, lean_object* v_visit_2851_, lean_object* v_stack_2852_, lean_object* v_accept_2853_, lean_object* v_inst_2854_, lean_object* v_R_2855_, lean_object* v_a_2856_, lean_object* v_b_2857_, lean_object* v_c_2858_){
_start:
{
lean_object* v_res_2859_; 
v_res_2859_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0(v_upperBound_2849_, v_stx_2850_, v_visit_2851_, v_stack_2852_, v_accept_2853_, v_inst_2854_, v_R_2855_, v_a_2856_, v_b_2857_, v_c_2858_);
lean_dec_ref(v_b_2857_);
lean_dec(v_upperBound_2849_);
return v_res_2859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_findStack_x3f(lean_object* v_root_2860_, lean_object* v_visit_2861_, lean_object* v_accept_2862_){
_start:
{
lean_object* v___x_2863_; uint8_t v___x_2864_; 
lean_inc_ref(v_visit_2861_);
lean_inc(v_root_2860_);
v___x_2863_ = lean_apply_1(v_visit_2861_, v_root_2860_);
v___x_2864_ = lean_unbox(v___x_2863_);
if (v___x_2864_ == 0)
{
lean_object* v___x_2865_; 
lean_dec_ref(v_accept_2862_);
lean_dec_ref(v_visit_2861_);
lean_dec(v_root_2860_);
v___x_2865_ = lean_box(0);
return v___x_2865_;
}
else
{
lean_object* v___x_2866_; lean_object* v___x_2867_; 
v___x_2866_ = lean_box(0);
v___x_2867_ = l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go(v_visit_2861_, v_accept_2862_, v___x_2866_, v_root_2860_);
return v___x_2867_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_Stack_matches___lam__0(uint8_t v___x_2868_, lean_object* v_x_2869_, lean_object* v_p_2870_){
_start:
{
if (lean_obj_tag(v_p_2870_) == 0)
{
lean_dec_ref(v_x_2869_);
return v___x_2868_;
}
else
{
lean_object* v_fst_2871_; lean_object* v_val_2872_; uint8_t v___x_2873_; 
v_fst_2871_ = lean_ctor_get(v_x_2869_, 0);
lean_inc(v_fst_2871_);
lean_dec_ref(v_x_2869_);
v_val_2872_ = lean_ctor_get(v_p_2870_, 0);
v___x_2873_ = l_Lean_Syntax_isOfKind(v_fst_2871_, v_val_2872_);
return v___x_2873_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Stack_matches___lam__0___boxed(lean_object* v___x_2874_, lean_object* v_x_2875_, lean_object* v_p_2876_){
_start:
{
uint8_t v___x_123__boxed_2877_; uint8_t v_res_2878_; lean_object* v_r_2879_; 
v___x_123__boxed_2877_ = lean_unbox(v___x_2874_);
v_res_2878_ = l_Lean_Syntax_Stack_matches___lam__0(v___x_123__boxed_2877_, v_x_2875_, v_p_2876_);
lean_dec(v_p_2876_);
v_r_2879_ = lean_box(v_res_2878_);
return v_r_2879_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Lean_Syntax_Stack_matches_spec__0(lean_object* v_x_2880_){
_start:
{
if (lean_obj_tag(v_x_2880_) == 0)
{
uint8_t v___x_2881_; 
v___x_2881_ = 1;
return v___x_2881_;
}
else
{
lean_object* v_head_2882_; uint8_t v___x_2883_; 
v_head_2882_ = lean_ctor_get(v_x_2880_, 0);
v___x_2883_ = lean_unbox(v_head_2882_);
if (v___x_2883_ == 0)
{
uint8_t v___x_2884_; 
v___x_2884_ = lean_unbox(v_head_2882_);
return v___x_2884_;
}
else
{
lean_object* v_tail_2885_; 
v_tail_2885_ = lean_ctor_get(v_x_2880_, 1);
v_x_2880_ = v_tail_2885_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Lean_Syntax_Stack_matches_spec__0___boxed(lean_object* v_x_2887_){
_start:
{
uint8_t v_res_2888_; lean_object* v_r_2889_; 
v_res_2888_ = l_List_all___at___00Lean_Syntax_Stack_matches_spec__0(v_x_2887_);
lean_dec(v_x_2887_);
v_r_2889_ = lean_box(v_res_2888_);
return v_r_2889_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_Stack_matches(lean_object* v_stack_2892_, lean_object* v_pattern_2893_){
_start:
{
lean_object* v___x_2894_; lean_object* v___x_2895_; uint8_t v___x_2896_; 
v___x_2894_ = l_List_lengthTR___redArg(v_pattern_2893_);
v___x_2895_ = l_List_lengthTR___redArg(v_stack_2892_);
v___x_2896_ = lean_nat_dec_le(v___x_2894_, v___x_2895_);
lean_dec(v___x_2895_);
lean_dec(v___x_2894_);
if (v___x_2896_ == 0)
{
lean_dec(v_pattern_2893_);
lean_dec(v_stack_2892_);
return v___x_2896_;
}
else
{
lean_object* v___x_2897_; lean_object* v___f_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; uint8_t v___x_2901_; 
v___x_2897_ = lean_box(v___x_2896_);
v___f_2898_ = lean_alloc_closure((void*)(l_Lean_Syntax_Stack_matches___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2898_, 0, v___x_2897_);
v___x_2899_ = ((lean_object*)(l_Lean_Syntax_Stack_matches___closed__0));
v___x_2900_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_box(0), lean_box(0), lean_box(0), v___f_2898_, v_stack_2892_, v_pattern_2893_, v___x_2899_);
v___x_2901_ = l_List_all___at___00Lean_Syntax_Stack_matches_spec__0(v___x_2900_);
lean_dec(v___x_2900_);
return v___x_2901_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Stack_matches___boxed(lean_object* v_stack_2902_, lean_object* v_pattern_2903_){
_start:
{
uint8_t v_res_2904_; lean_object* v_r_2905_; 
v_res_2904_ = l_Lean_Syntax_Stack_matches(v_stack_2902_, v_pattern_2903_);
v_r_2905_ = lean_box(v_res_2904_);
return v_r_2905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_addTrailing_x3f(lean_object* v_stx_2906_, lean_object* v_trailing_2907_){
_start:
{
lean_object* v___x_2908_; 
v___x_2908_ = l_Lean_Syntax_getTailInfo_x3f(v_stx_2906_);
if (lean_obj_tag(v___x_2908_) == 1)
{
lean_object* v_val_2909_; lean_object* v___x_2911_; uint8_t v_isShared_2912_; uint8_t v_isSharedCheck_2944_; 
v_val_2909_ = lean_ctor_get(v___x_2908_, 0);
v_isSharedCheck_2944_ = !lean_is_exclusive(v___x_2908_);
if (v_isSharedCheck_2944_ == 0)
{
v___x_2911_ = v___x_2908_;
v_isShared_2912_ = v_isSharedCheck_2944_;
goto v_resetjp_2910_;
}
else
{
lean_inc(v_val_2909_);
lean_dec(v___x_2908_);
v___x_2911_ = lean_box(0);
v_isShared_2912_ = v_isSharedCheck_2944_;
goto v_resetjp_2910_;
}
v_resetjp_2910_:
{
if (lean_obj_tag(v_val_2909_) == 0)
{
lean_object* v_trailing_2913_; lean_object* v_leading_2914_; lean_object* v_pos_2915_; lean_object* v_endPos_2916_; lean_object* v___x_2918_; uint8_t v_isShared_2919_; uint8_t v_isSharedCheck_2942_; 
v_trailing_2913_ = lean_ctor_get(v_val_2909_, 2);
v_leading_2914_ = lean_ctor_get(v_val_2909_, 0);
v_pos_2915_ = lean_ctor_get(v_val_2909_, 1);
v_endPos_2916_ = lean_ctor_get(v_val_2909_, 3);
v_isSharedCheck_2942_ = !lean_is_exclusive(v_val_2909_);
if (v_isSharedCheck_2942_ == 0)
{
v___x_2918_ = v_val_2909_;
v_isShared_2919_ = v_isSharedCheck_2942_;
goto v_resetjp_2917_;
}
else
{
lean_inc(v_endPos_2916_);
lean_inc(v_trailing_2913_);
lean_inc(v_pos_2915_);
lean_inc(v_leading_2914_);
lean_dec(v_val_2909_);
v___x_2918_ = lean_box(0);
v_isShared_2919_ = v_isSharedCheck_2942_;
goto v_resetjp_2917_;
}
v_resetjp_2917_:
{
lean_object* v_str_2920_; lean_object* v_startPos_2921_; lean_object* v_stopPos_2922_; lean_object* v_startPos_2923_; lean_object* v_stopPos_2924_; lean_object* v___x_2926_; uint8_t v_isShared_2927_; uint8_t v_isSharedCheck_2940_; 
v_str_2920_ = lean_ctor_get(v_trailing_2913_, 0);
lean_inc_ref(v_str_2920_);
v_startPos_2921_ = lean_ctor_get(v_trailing_2913_, 1);
lean_inc(v_startPos_2921_);
v_stopPos_2922_ = lean_ctor_get(v_trailing_2913_, 2);
lean_inc(v_stopPos_2922_);
lean_dec_ref(v_trailing_2913_);
v_startPos_2923_ = lean_ctor_get(v_trailing_2907_, 1);
v_stopPos_2924_ = lean_ctor_get(v_trailing_2907_, 2);
v_isSharedCheck_2940_ = !lean_is_exclusive(v_trailing_2907_);
if (v_isSharedCheck_2940_ == 0)
{
lean_object* v_unused_2941_; 
v_unused_2941_ = lean_ctor_get(v_trailing_2907_, 0);
lean_dec(v_unused_2941_);
v___x_2926_ = v_trailing_2907_;
v_isShared_2927_ = v_isSharedCheck_2940_;
goto v_resetjp_2925_;
}
else
{
lean_inc(v_stopPos_2924_);
lean_inc(v_startPos_2923_);
lean_dec(v_trailing_2907_);
v___x_2926_ = lean_box(0);
v_isShared_2927_ = v_isSharedCheck_2940_;
goto v_resetjp_2925_;
}
v_resetjp_2925_:
{
uint8_t v_decide_2928_; 
v_decide_2928_ = lean_nat_dec_eq(v_stopPos_2922_, v_startPos_2923_);
lean_dec(v_startPos_2923_);
lean_dec(v_stopPos_2922_);
if (v_decide_2928_ == 0)
{
lean_object* v___x_2929_; 
lean_del_object(v___x_2926_);
lean_dec(v_stopPos_2924_);
lean_dec(v_startPos_2921_);
lean_dec_ref(v_str_2920_);
lean_del_object(v___x_2918_);
lean_dec(v_endPos_2916_);
lean_dec(v_pos_2915_);
lean_dec_ref(v_leading_2914_);
lean_del_object(v___x_2911_);
lean_dec(v_stx_2906_);
v___x_2929_ = lean_box(0);
return v___x_2929_;
}
else
{
lean_object* v_trailing_2931_; 
if (v_isShared_2927_ == 0)
{
lean_ctor_set(v___x_2926_, 1, v_startPos_2921_);
lean_ctor_set(v___x_2926_, 0, v_str_2920_);
v_trailing_2931_ = v___x_2926_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2939_; 
v_reuseFailAlloc_2939_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2939_, 0, v_str_2920_);
lean_ctor_set(v_reuseFailAlloc_2939_, 1, v_startPos_2921_);
lean_ctor_set(v_reuseFailAlloc_2939_, 2, v_stopPos_2924_);
v_trailing_2931_ = v_reuseFailAlloc_2939_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
lean_object* v___x_2933_; 
if (v_isShared_2919_ == 0)
{
lean_ctor_set(v___x_2918_, 2, v_trailing_2931_);
v___x_2933_ = v___x_2918_;
goto v_reusejp_2932_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v_leading_2914_);
lean_ctor_set(v_reuseFailAlloc_2938_, 1, v_pos_2915_);
lean_ctor_set(v_reuseFailAlloc_2938_, 2, v_trailing_2931_);
lean_ctor_set(v_reuseFailAlloc_2938_, 3, v_endPos_2916_);
v___x_2933_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2932_;
}
v_reusejp_2932_:
{
lean_object* v___x_2934_; lean_object* v___x_2936_; 
v___x_2934_ = l_Lean_Syntax_setTailInfo(v_stx_2906_, v___x_2933_);
if (v_isShared_2912_ == 0)
{
lean_ctor_set(v___x_2911_, 0, v___x_2934_);
v___x_2936_ = v___x_2911_;
goto v_reusejp_2935_;
}
else
{
lean_object* v_reuseFailAlloc_2937_; 
v_reuseFailAlloc_2937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2937_, 0, v___x_2934_);
v___x_2936_ = v_reuseFailAlloc_2937_;
goto v_reusejp_2935_;
}
v_reusejp_2935_:
{
return v___x_2936_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2943_; 
lean_del_object(v___x_2911_);
lean_dec(v_val_2909_);
lean_dec_ref(v_trailing_2907_);
lean_dec(v_stx_2906_);
v___x_2943_ = lean_box(0);
return v___x_2943_;
}
}
}
else
{
lean_object* v___x_2945_; 
lean_dec(v___x_2908_);
lean_dec_ref(v_trailing_2907_);
lean_dec(v_stx_2906_);
v___x_2945_ = lean_box(0);
return v___x_2945_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_addTrailing(lean_object* v_stx_2946_, lean_object* v_trailing_2947_){
_start:
{
lean_object* v___x_2948_; 
lean_inc(v_stx_2946_);
v___x_2948_ = l_Lean_Syntax_addTrailing_x3f(v_stx_2946_, v_trailing_2947_);
if (lean_obj_tag(v___x_2948_) == 0)
{
return v_stx_2946_;
}
else
{
lean_object* v_val_2949_; 
lean_dec(v_stx_2946_);
v_val_2949_ = lean_ctor_get(v___x_2948_, 0);
lean_inc(v_val_2949_);
lean_dec_ref_known(v___x_2948_, 1);
return v_val_2949_;
}
}
}
lean_object* runtime_initialize_Init_Data_Slice(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Format(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Coe(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_Syntax(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Slice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Format(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Slice(uint8_t builtin);
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Lean_Data_Format(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Coe(uint8_t builtin);
lean_object* initialize_Init_Data_String_Hashable(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_Syntax(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Slice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Format(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Syntax(builtin);
}
#ifdef __cplusplus
}
#endif
