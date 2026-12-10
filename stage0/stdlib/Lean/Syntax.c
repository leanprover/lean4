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
LEAN_EXPORT uint8_t l_Lean_isLitKind(lean_object* v_k_347_){
_start:
{
lean_object* v___x_348_; uint8_t v___x_349_; 
v___x_348_ = ((lean_object*)(l_Lean_isLitKind___closed__1));
v___x_349_ = lean_name_eq(v_k_347_, v___x_348_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; uint8_t v___x_351_; 
v___x_350_ = ((lean_object*)(l_Lean_isLitKind___closed__3));
v___x_351_ = lean_name_eq(v_k_347_, v___x_350_);
if (v___x_351_ == 0)
{
lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_352_ = ((lean_object*)(l_Lean_isLitKind___closed__5));
v___x_353_ = lean_name_eq(v_k_347_, v___x_352_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; uint8_t v___x_355_; 
v___x_354_ = ((lean_object*)(l_Lean_isLitKind___closed__7));
v___x_355_ = lean_name_eq(v_k_347_, v___x_354_);
if (v___x_355_ == 0)
{
lean_object* v___x_356_; uint8_t v___x_357_; 
v___x_356_ = ((lean_object*)(l_Lean_isLitKind___closed__9));
v___x_357_ = lean_name_eq(v_k_347_, v___x_356_);
return v___x_357_;
}
else
{
return v___x_355_;
}
}
else
{
return v___x_353_;
}
}
else
{
return v___x_351_;
}
}
else
{
return v___x_349_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLitKind___boxed(lean_object* v_k_358_){
_start:
{
uint8_t v_res_359_; lean_object* v_r_360_; 
v_res_359_ = l_Lean_isLitKind(v_k_358_);
lean_dec(v_k_358_);
v_r_360_ = lean_box(v_res_359_);
return v_r_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getKind(lean_object* v_n_361_){
_start:
{
lean_object* v_kind_362_; 
v_kind_362_ = lean_ctor_get(v_n_361_, 1);
lean_inc(v_kind_362_);
return v_kind_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getKind___boxed(lean_object* v_n_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l_Lean_SyntaxNode_getKind(v_n_363_);
lean_dec(v_n_363_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_withArgs___redArg(lean_object* v_n_365_, lean_object* v_fn_366_){
_start:
{
lean_object* v_args_367_; lean_object* v___x_368_; 
v_args_367_ = lean_ctor_get(v_n_365_, 2);
lean_inc_ref(v_args_367_);
lean_dec(v_n_365_);
v___x_368_ = lean_apply_1(v_fn_366_, v_args_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_withArgs(lean_object* v_00_u03b2_369_, lean_object* v_n_370_, lean_object* v_fn_371_){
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
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getNumArgs(lean_object* v_n_374_){
_start:
{
lean_object* v_args_375_; lean_object* v___x_376_; 
v_args_375_ = lean_ctor_get(v_n_374_, 2);
v___x_376_ = lean_array_get_size(v_args_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getNumArgs___boxed(lean_object* v_n_377_){
_start:
{
lean_object* v_res_378_; 
v_res_378_ = l_Lean_SyntaxNode_getNumArgs(v_n_377_);
lean_dec(v_n_377_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArg(lean_object* v_n_379_, lean_object* v_i_380_){
_start:
{
lean_object* v_args_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v_args_381_ = lean_ctor_get(v_n_379_, 2);
v___x_382_ = lean_box(0);
v___x_383_ = lean_array_get_borrowed(v___x_382_, v_args_381_, v_i_380_);
lean_inc(v___x_383_);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArg___boxed(lean_object* v_n_384_, lean_object* v_i_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_Lean_SyntaxNode_getArg(v_n_384_, v_i_385_);
lean_dec(v_i_385_);
lean_dec(v_n_384_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArgs(lean_object* v_n_387_){
_start:
{
lean_object* v_args_388_; 
v_args_388_ = lean_ctor_get(v_n_387_, 2);
lean_inc_ref(v_args_388_);
return v_args_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArgs___boxed(lean_object* v_n_389_){
_start:
{
lean_object* v_res_390_; 
v_res_390_ = l_Lean_SyntaxNode_getArgs(v_n_389_);
lean_dec(v_n_389_);
return v_res_390_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_modifyArgs(lean_object* v_n_391_, lean_object* v_fn_392_){
_start:
{
lean_object* v_info_393_; lean_object* v_kind_394_; lean_object* v_args_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_403_; 
v_info_393_ = lean_ctor_get(v_n_391_, 0);
v_kind_394_ = lean_ctor_get(v_n_391_, 1);
v_args_395_ = lean_ctor_get(v_n_391_, 2);
v_isSharedCheck_403_ = !lean_is_exclusive(v_n_391_);
if (v_isSharedCheck_403_ == 0)
{
v___x_397_ = v_n_391_;
v_isShared_398_ = v_isSharedCheck_403_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_args_395_);
lean_inc(v_kind_394_);
lean_inc(v_info_393_);
lean_dec(v_n_391_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_403_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___x_399_; lean_object* v___x_401_; 
v___x_399_ = lean_apply_1(v_fn_392_, v_args_395_);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 2, v___x_399_);
v___x_401_ = v___x_397_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v_info_393_);
lean_ctor_set(v_reuseFailAlloc_402_, 1, v_kind_394_);
lean_ctor_set(v_reuseFailAlloc_402_, 2, v___x_399_);
v___x_401_ = v_reuseFailAlloc_402_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
return v___x_401_;
}
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(lean_object* v_x_404_, lean_object* v_x_405_){
_start:
{
if (lean_obj_tag(v_x_404_) == 0)
{
if (lean_obj_tag(v_x_405_) == 0)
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
if (lean_obj_tag(v_x_405_) == 0)
{
uint8_t v___x_408_; 
v___x_408_ = 0;
return v___x_408_;
}
else
{
lean_object* v_val_409_; lean_object* v_val_410_; uint8_t v___x_411_; 
v_val_409_ = lean_ctor_get(v_x_404_, 0);
v_val_410_ = lean_ctor_get(v_x_405_, 0);
v___x_411_ = l_Lean_Syntax_instBEqRange_beq(v_val_409_, v_val_410_);
return v___x_411_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0___boxed(lean_object* v_x_412_, lean_object* v_x_413_){
_start:
{
uint8_t v_res_414_; lean_object* v_r_415_; 
v_res_414_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v_x_412_, v_x_413_);
lean_dec(v_x_413_);
lean_dec(v_x_412_);
v_r_415_ = lean_box(v_res_414_);
return v_r_415_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(lean_object* v_x_416_, lean_object* v_x_417_){
_start:
{
if (lean_obj_tag(v_x_416_) == 0)
{
if (lean_obj_tag(v_x_417_) == 0)
{
uint8_t v___x_418_; 
v___x_418_ = 1;
return v___x_418_;
}
else
{
uint8_t v___x_419_; 
v___x_419_ = 0;
return v___x_419_;
}
}
else
{
if (lean_obj_tag(v_x_417_) == 0)
{
uint8_t v___x_420_; 
v___x_420_ = 0;
return v___x_420_;
}
else
{
lean_object* v_head_421_; lean_object* v_tail_422_; lean_object* v_head_423_; lean_object* v_tail_424_; uint8_t v___x_425_; 
v_head_421_ = lean_ctor_get(v_x_416_, 0);
v_tail_422_ = lean_ctor_get(v_x_416_, 1);
v_head_423_ = lean_ctor_get(v_x_417_, 0);
v_tail_424_ = lean_ctor_get(v_x_417_, 1);
v___x_425_ = l_Lean_Syntax_instBEqPreresolved_beq(v_head_421_, v_head_423_);
if (v___x_425_ == 0)
{
return v___x_425_;
}
else
{
v_x_416_ = v_tail_422_;
v_x_417_ = v_tail_424_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2___boxed(lean_object* v_x_427_, lean_object* v_x_428_){
_start:
{
uint8_t v_res_429_; lean_object* v_r_430_; 
v_res_429_ = l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(v_x_427_, v_x_428_);
lean_dec(v_x_428_);
lean_dec(v_x_427_);
v_r_430_ = lean_box(v_res_429_);
return v_r_430_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEq(lean_object* v_x_431_, lean_object* v_x_432_){
_start:
{
switch(lean_obj_tag(v_x_431_))
{
case 0:
{
if (lean_obj_tag(v_x_432_) == 0)
{
uint8_t v___x_433_; 
v___x_433_ = 1;
return v___x_433_;
}
else
{
uint8_t v___x_434_; 
lean_dec(v_x_432_);
v___x_434_ = 0;
return v___x_434_;
}
}
case 1:
{
if (lean_obj_tag(v_x_432_) == 1)
{
lean_object* v_info_435_; lean_object* v_kind_436_; lean_object* v_args_437_; lean_object* v_info_438_; lean_object* v_kind_439_; lean_object* v_args_440_; uint8_t v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; uint8_t v___x_444_; 
v_info_435_ = lean_ctor_get(v_x_431_, 0);
lean_inc(v_info_435_);
v_kind_436_ = lean_ctor_get(v_x_431_, 1);
lean_inc(v_kind_436_);
v_args_437_ = lean_ctor_get(v_x_431_, 2);
lean_inc_ref(v_args_437_);
lean_dec_ref_known(v_x_431_, 3);
v_info_438_ = lean_ctor_get(v_x_432_, 0);
lean_inc(v_info_438_);
v_kind_439_ = lean_ctor_get(v_x_432_, 1);
lean_inc(v_kind_439_);
v_args_440_ = lean_ctor_get(v_x_432_, 2);
lean_inc_ref(v_args_440_);
lean_dec_ref_known(v_x_432_, 3);
v___x_441_ = 0;
v___x_442_ = l_Lean_SourceInfo_getRange_x3f(v___x_441_, v_info_435_);
lean_dec(v_info_435_);
v___x_443_ = l_Lean_SourceInfo_getRange_x3f(v___x_441_, v_info_438_);
lean_dec(v_info_438_);
v___x_444_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v___x_442_, v___x_443_);
lean_dec(v___x_443_);
lean_dec(v___x_442_);
if (v___x_444_ == 0)
{
lean_dec_ref(v_args_440_);
lean_dec(v_kind_439_);
lean_dec_ref(v_args_437_);
lean_dec(v_kind_436_);
return v___x_444_;
}
else
{
uint8_t v___x_445_; 
v___x_445_ = lean_name_eq(v_kind_436_, v_kind_439_);
lean_dec(v_kind_439_);
lean_dec(v_kind_436_);
if (v___x_445_ == 0)
{
lean_dec_ref(v_args_440_);
lean_dec_ref(v_args_437_);
return v___x_445_;
}
else
{
lean_object* v___x_446_; lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_446_ = lean_array_get_size(v_args_437_);
v___x_447_ = lean_array_get_size(v_args_440_);
v___x_448_ = lean_nat_dec_eq(v___x_446_, v___x_447_);
if (v___x_448_ == 0)
{
lean_dec_ref(v_args_440_);
lean_dec_ref(v_args_437_);
return v___x_448_;
}
else
{
uint8_t v___x_449_; 
v___x_449_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(v_args_437_, v_args_440_, v___x_446_);
lean_dec_ref(v_args_440_);
lean_dec_ref(v_args_437_);
return v___x_449_;
}
}
}
}
else
{
uint8_t v___x_450_; 
lean_dec_ref_known(v_x_431_, 3);
lean_dec(v_x_432_);
v___x_450_ = 0;
return v___x_450_;
}
}
case 2:
{
if (lean_obj_tag(v_x_432_) == 2)
{
lean_object* v_info_451_; lean_object* v_val_452_; lean_object* v_info_453_; lean_object* v_val_454_; uint8_t v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; uint8_t v___x_458_; 
v_info_451_ = lean_ctor_get(v_x_431_, 0);
lean_inc(v_info_451_);
v_val_452_ = lean_ctor_get(v_x_431_, 1);
lean_inc_ref(v_val_452_);
lean_dec_ref_known(v_x_431_, 2);
v_info_453_ = lean_ctor_get(v_x_432_, 0);
lean_inc(v_info_453_);
v_val_454_ = lean_ctor_get(v_x_432_, 1);
lean_inc_ref(v_val_454_);
lean_dec_ref_known(v_x_432_, 2);
v___x_455_ = 0;
v___x_456_ = l_Lean_SourceInfo_getRange_x3f(v___x_455_, v_info_451_);
lean_dec(v_info_451_);
v___x_457_ = l_Lean_SourceInfo_getRange_x3f(v___x_455_, v_info_453_);
lean_dec(v_info_453_);
v___x_458_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v___x_456_, v___x_457_);
lean_dec(v___x_457_);
lean_dec(v___x_456_);
if (v___x_458_ == 0)
{
lean_dec_ref(v_val_454_);
lean_dec_ref(v_val_452_);
return v___x_458_;
}
else
{
uint8_t v___x_459_; 
v___x_459_ = lean_string_dec_eq(v_val_452_, v_val_454_);
lean_dec_ref(v_val_454_);
lean_dec_ref(v_val_452_);
return v___x_459_;
}
}
else
{
uint8_t v___x_460_; 
lean_dec_ref_known(v_x_431_, 2);
lean_dec(v_x_432_);
v___x_460_ = 0;
return v___x_460_;
}
}
default: 
{
if (lean_obj_tag(v_x_432_) == 3)
{
lean_object* v_info_461_; lean_object* v_rawVal_462_; lean_object* v_val_463_; lean_object* v_preresolved_464_; lean_object* v_info_465_; lean_object* v_rawVal_466_; lean_object* v_val_467_; lean_object* v_preresolved_468_; uint8_t v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; uint8_t v___x_472_; 
v_info_461_ = lean_ctor_get(v_x_431_, 0);
lean_inc(v_info_461_);
v_rawVal_462_ = lean_ctor_get(v_x_431_, 1);
lean_inc_ref(v_rawVal_462_);
v_val_463_ = lean_ctor_get(v_x_431_, 2);
lean_inc(v_val_463_);
v_preresolved_464_ = lean_ctor_get(v_x_431_, 3);
lean_inc(v_preresolved_464_);
lean_dec_ref_known(v_x_431_, 4);
v_info_465_ = lean_ctor_get(v_x_432_, 0);
lean_inc(v_info_465_);
v_rawVal_466_ = lean_ctor_get(v_x_432_, 1);
lean_inc_ref(v_rawVal_466_);
v_val_467_ = lean_ctor_get(v_x_432_, 2);
lean_inc(v_val_467_);
v_preresolved_468_ = lean_ctor_get(v_x_432_, 3);
lean_inc(v_preresolved_468_);
lean_dec_ref_known(v_x_432_, 4);
v___x_469_ = 0;
v___x_470_ = l_Lean_SourceInfo_getRange_x3f(v___x_469_, v_info_461_);
lean_dec(v_info_461_);
v___x_471_ = l_Lean_SourceInfo_getRange_x3f(v___x_469_, v_info_465_);
lean_dec(v_info_465_);
v___x_472_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v___x_470_, v___x_471_);
lean_dec(v___x_471_);
lean_dec(v___x_470_);
if (v___x_472_ == 0)
{
lean_dec(v_preresolved_468_);
lean_dec(v_val_467_);
lean_dec_ref(v_rawVal_466_);
lean_dec(v_preresolved_464_);
lean_dec(v_val_463_);
lean_dec_ref(v_rawVal_462_);
return v___x_472_;
}
else
{
uint8_t v___x_473_; 
v___x_473_ = l_Substring_Raw_beq(v_rawVal_462_, v_rawVal_466_);
if (v___x_473_ == 0)
{
lean_dec(v_preresolved_468_);
lean_dec(v_val_467_);
lean_dec(v_preresolved_464_);
lean_dec(v_val_463_);
return v___x_473_;
}
else
{
uint8_t v___x_474_; 
v___x_474_ = lean_name_eq(v_val_463_, v_val_467_);
lean_dec(v_val_467_);
lean_dec(v_val_463_);
if (v___x_474_ == 0)
{
lean_dec(v_preresolved_468_);
lean_dec(v_preresolved_464_);
return v___x_474_;
}
else
{
uint8_t v___x_475_; 
v___x_475_ = l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(v_preresolved_464_, v_preresolved_468_);
lean_dec(v_preresolved_468_);
lean_dec(v_preresolved_464_);
return v___x_475_;
}
}
}
}
else
{
uint8_t v___x_476_; 
lean_dec_ref_known(v_x_431_, 4);
lean_dec(v_x_432_);
v___x_476_ = 0;
return v___x_476_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(lean_object* v_xs_477_, lean_object* v_ys_478_, lean_object* v_x_479_){
_start:
{
lean_object* v_zero_480_; uint8_t v_isZero_481_; 
v_zero_480_ = lean_unsigned_to_nat(0u);
v_isZero_481_ = lean_nat_dec_eq(v_x_479_, v_zero_480_);
if (v_isZero_481_ == 1)
{
lean_dec(v_x_479_);
return v_isZero_481_;
}
else
{
lean_object* v_one_482_; lean_object* v_n_483_; lean_object* v___x_484_; lean_object* v___x_485_; uint8_t v___x_486_; 
v_one_482_ = lean_unsigned_to_nat(1u);
v_n_483_ = lean_nat_sub(v_x_479_, v_one_482_);
lean_dec(v_x_479_);
v___x_484_ = lean_array_fget_borrowed(v_xs_477_, v_n_483_);
v___x_485_ = lean_array_fget_borrowed(v_ys_478_, v_n_483_);
lean_inc(v___x_485_);
lean_inc(v___x_484_);
v___x_486_ = l_Lean_Syntax_structRangeEq(v___x_484_, v___x_485_);
if (v___x_486_ == 0)
{
lean_dec(v_n_483_);
return v___x_486_;
}
else
{
v_x_479_ = v_n_483_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg___boxed(lean_object* v_xs_488_, lean_object* v_ys_489_, lean_object* v_x_490_){
_start:
{
uint8_t v_res_491_; lean_object* v_r_492_; 
v_res_491_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(v_xs_488_, v_ys_489_, v_x_490_);
lean_dec_ref(v_ys_489_);
lean_dec_ref(v_xs_488_);
v_r_492_ = lean_box(v_res_491_);
return v_r_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEq___boxed(lean_object* v_x_493_, lean_object* v_x_494_){
_start:
{
uint8_t v_res_495_; lean_object* v_r_496_; 
v_res_495_ = l_Lean_Syntax_structRangeEq(v_x_493_, v_x_494_);
v_r_496_ = lean_box(v_res_495_);
return v_r_496_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1(lean_object* v_xs_497_, lean_object* v_ys_498_, lean_object* v_hsz_499_, lean_object* v_x_500_, lean_object* v_x_501_){
_start:
{
uint8_t v___x_502_; 
v___x_502_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(v_xs_497_, v_ys_498_, v_x_500_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___boxed(lean_object* v_xs_503_, lean_object* v_ys_504_, lean_object* v_hsz_505_, lean_object* v_x_506_, lean_object* v_x_507_){
_start:
{
uint8_t v_res_508_; lean_object* v_r_509_; 
v_res_508_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1(v_xs_503_, v_ys_504_, v_hsz_505_, v_x_506_, v_x_507_);
lean_dec_ref(v_ys_504_);
lean_dec_ref(v_xs_503_);
v_r_509_ = lean_box(v_res_508_);
return v_r_509_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0(uint8_t v___x_510_, lean_object* v_x_511_){
_start:
{
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0___boxed(lean_object* v___x_512_, lean_object* v_x_513_){
_start:
{
uint8_t v___x_113__boxed_514_; uint8_t v_res_515_; lean_object* v_r_516_; 
v___x_113__boxed_514_ = lean_unbox(v___x_512_);
v_res_515_ = l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0(v___x_113__boxed_514_, v_x_513_);
v_r_516_ = lean_box(v_res_515_);
return v_r_516_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEqWithTraceReuse(lean_object* v_opts_526_, lean_object* v_stx1_527_, lean_object* v_stx2_528_){
_start:
{
uint8_t v___x_529_; uint8_t v___x_530_; 
lean_inc(v_stx2_528_);
lean_inc(v_stx1_527_);
v___x_529_ = l_Lean_Syntax_structRangeEq(v_stx1_527_, v_stx2_528_);
v___x_530_ = 1;
if (v___x_529_ == 0)
{
lean_object* v_map_531_; lean_object* v___x_532_; lean_object* v___x_533_; 
v_map_531_ = lean_ctor_get(v_opts_526_, 0);
v___x_532_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3));
v___x_533_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_531_, v___x_532_);
if (lean_obj_tag(v___x_533_) == 0)
{
lean_dec(v_stx2_528_);
lean_dec(v_stx1_527_);
return v___x_529_;
}
else
{
lean_object* v_val_534_; 
v_val_534_ = lean_ctor_get(v___x_533_, 0);
lean_inc(v_val_534_);
lean_dec_ref_known(v___x_533_, 1);
if (lean_obj_tag(v_val_534_) == 1)
{
uint8_t v_v_535_; 
v_v_535_ = lean_ctor_get_uint8(v_val_534_, 0);
lean_dec_ref_known(v_val_534_, 0);
if (v_v_535_ == 0)
{
lean_dec(v_stx2_528_);
lean_dec(v_stx1_527_);
return v___x_529_;
}
else
{
lean_object* v___x_536_; lean_object* v___f_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; uint8_t v___x_551_; 
v___x_536_ = lean_box(v___x_529_);
v___f_537_ = lean_alloc_closure((void*)(l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0___boxed), 2, 1);
lean_closure_set(v___f_537_, 0, v___x_536_);
v___x_538_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__4));
v___x_539_ = lean_box(0);
v___x_540_ = l_Lean_Syntax_formatStx(v_stx1_527_, v___x_539_, v___x_530_);
v___x_541_ = l_Std_Format_defWidth;
v___x_542_ = lean_unsigned_to_nat(0u);
v___x_543_ = l_Std_Format_pretty(v___x_540_, v___x_541_, v___x_542_, v___x_542_);
v___x_544_ = lean_string_append(v___x_538_, v___x_543_);
lean_dec_ref(v___x_543_);
v___x_545_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__5));
v___x_546_ = lean_string_append(v___x_544_, v___x_545_);
v___x_547_ = l_Lean_Syntax_formatStx(v_stx2_528_, v___x_539_, v___x_530_);
v___x_548_ = l_Std_Format_pretty(v___x_547_, v___x_541_, v___x_542_, v___x_542_);
v___x_549_ = lean_string_append(v___x_546_, v___x_548_);
lean_dec_ref(v___x_548_);
v___x_550_ = lean_dbg_trace(v___x_549_, v___f_537_);
v___x_551_ = lean_unbox(v___x_550_);
lean_dec(v___x_550_);
return v___x_551_;
}
}
else
{
lean_dec(v_val_534_);
lean_dec(v_stx2_528_);
lean_dec(v_stx1_527_);
return v___x_529_;
}
}
}
else
{
lean_dec(v_stx2_528_);
lean_dec(v_stx1_527_);
return v___x_530_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___boxed(lean_object* v_opts_552_, lean_object* v_stx1_553_, lean_object* v_stx2_554_){
_start:
{
uint8_t v_res_555_; lean_object* v_r_556_; 
v_res_555_ = l_Lean_Syntax_structRangeEqWithTraceReuse(v_opts_552_, v_stx1_553_, v_stx2_554_);
lean_dec_ref(v_opts_552_);
v_r_556_ = lean_box(v_res_555_);
return v_r_556_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_eqWithInfo(lean_object* v_x_557_, lean_object* v_x_558_){
_start:
{
switch(lean_obj_tag(v_x_557_))
{
case 0:
{
if (lean_obj_tag(v_x_558_) == 0)
{
uint8_t v___x_559_; 
v___x_559_ = 1;
return v___x_559_;
}
else
{
uint8_t v___x_560_; 
lean_dec(v_x_558_);
v___x_560_ = 0;
return v___x_560_;
}
}
case 1:
{
if (lean_obj_tag(v_x_558_) == 1)
{
lean_object* v_info_561_; lean_object* v_kind_562_; lean_object* v_args_563_; lean_object* v_info_564_; lean_object* v_kind_565_; lean_object* v_args_566_; uint8_t v___x_567_; 
v_info_561_ = lean_ctor_get(v_x_557_, 0);
lean_inc(v_info_561_);
v_kind_562_ = lean_ctor_get(v_x_557_, 1);
lean_inc(v_kind_562_);
v_args_563_ = lean_ctor_get(v_x_557_, 2);
lean_inc_ref(v_args_563_);
lean_dec_ref_known(v_x_557_, 3);
v_info_564_ = lean_ctor_get(v_x_558_, 0);
lean_inc(v_info_564_);
v_kind_565_ = lean_ctor_get(v_x_558_, 1);
lean_inc(v_kind_565_);
v_args_566_ = lean_ctor_get(v_x_558_, 2);
lean_inc_ref(v_args_566_);
lean_dec_ref_known(v_x_558_, 3);
v___x_567_ = l_Lean_instBEqSourceInfo__lean_beq(v_info_561_, v_info_564_);
if (v___x_567_ == 0)
{
lean_dec_ref(v_args_566_);
lean_dec(v_kind_565_);
lean_dec_ref(v_args_563_);
lean_dec(v_kind_562_);
return v___x_567_;
}
else
{
uint8_t v___x_568_; 
v___x_568_ = lean_name_eq(v_kind_562_, v_kind_565_);
lean_dec(v_kind_565_);
lean_dec(v_kind_562_);
if (v___x_568_ == 0)
{
lean_dec_ref(v_args_566_);
lean_dec_ref(v_args_563_);
return v___x_568_;
}
else
{
lean_object* v___x_569_; lean_object* v___x_570_; uint8_t v___x_571_; 
v___x_569_ = lean_array_get_size(v_args_563_);
v___x_570_ = lean_array_get_size(v_args_566_);
v___x_571_ = lean_nat_dec_eq(v___x_569_, v___x_570_);
if (v___x_571_ == 0)
{
lean_dec_ref(v_args_566_);
lean_dec_ref(v_args_563_);
return v___x_571_;
}
else
{
uint8_t v___x_572_; 
v___x_572_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(v_args_563_, v_args_566_, v___x_569_);
lean_dec_ref(v_args_566_);
lean_dec_ref(v_args_563_);
return v___x_572_;
}
}
}
}
else
{
uint8_t v___x_573_; 
lean_dec_ref_known(v_x_557_, 3);
lean_dec(v_x_558_);
v___x_573_ = 0;
return v___x_573_;
}
}
case 2:
{
if (lean_obj_tag(v_x_558_) == 2)
{
lean_object* v_info_574_; lean_object* v_val_575_; lean_object* v_info_576_; lean_object* v_val_577_; uint8_t v___x_578_; 
v_info_574_ = lean_ctor_get(v_x_557_, 0);
lean_inc(v_info_574_);
v_val_575_ = lean_ctor_get(v_x_557_, 1);
lean_inc_ref(v_val_575_);
lean_dec_ref_known(v_x_557_, 2);
v_info_576_ = lean_ctor_get(v_x_558_, 0);
lean_inc(v_info_576_);
v_val_577_ = lean_ctor_get(v_x_558_, 1);
lean_inc_ref(v_val_577_);
lean_dec_ref_known(v_x_558_, 2);
v___x_578_ = l_Lean_instBEqSourceInfo__lean_beq(v_info_574_, v_info_576_);
if (v___x_578_ == 0)
{
lean_dec_ref(v_val_577_);
lean_dec_ref(v_val_575_);
return v___x_578_;
}
else
{
uint8_t v___x_579_; 
v___x_579_ = lean_string_dec_eq(v_val_575_, v_val_577_);
lean_dec_ref(v_val_577_);
lean_dec_ref(v_val_575_);
return v___x_579_;
}
}
else
{
uint8_t v___x_580_; 
lean_dec_ref_known(v_x_557_, 2);
lean_dec(v_x_558_);
v___x_580_ = 0;
return v___x_580_;
}
}
default: 
{
if (lean_obj_tag(v_x_558_) == 3)
{
lean_object* v_info_581_; lean_object* v_rawVal_582_; lean_object* v_val_583_; lean_object* v_preresolved_584_; lean_object* v_info_585_; lean_object* v_rawVal_586_; lean_object* v_val_587_; lean_object* v_preresolved_588_; uint8_t v___x_589_; 
v_info_581_ = lean_ctor_get(v_x_557_, 0);
lean_inc(v_info_581_);
v_rawVal_582_ = lean_ctor_get(v_x_557_, 1);
lean_inc_ref(v_rawVal_582_);
v_val_583_ = lean_ctor_get(v_x_557_, 2);
lean_inc(v_val_583_);
v_preresolved_584_ = lean_ctor_get(v_x_557_, 3);
lean_inc(v_preresolved_584_);
lean_dec_ref_known(v_x_557_, 4);
v_info_585_ = lean_ctor_get(v_x_558_, 0);
lean_inc(v_info_585_);
v_rawVal_586_ = lean_ctor_get(v_x_558_, 1);
lean_inc_ref(v_rawVal_586_);
v_val_587_ = lean_ctor_get(v_x_558_, 2);
lean_inc(v_val_587_);
v_preresolved_588_ = lean_ctor_get(v_x_558_, 3);
lean_inc(v_preresolved_588_);
lean_dec_ref_known(v_x_558_, 4);
v___x_589_ = l_Lean_instBEqSourceInfo__lean_beq(v_info_581_, v_info_585_);
if (v___x_589_ == 0)
{
lean_dec(v_preresolved_588_);
lean_dec(v_val_587_);
lean_dec_ref(v_rawVal_586_);
lean_dec(v_preresolved_584_);
lean_dec(v_val_583_);
lean_dec_ref(v_rawVal_582_);
return v___x_589_;
}
else
{
uint8_t v___x_590_; 
v___x_590_ = l_Substring_Raw_beq(v_rawVal_582_, v_rawVal_586_);
if (v___x_590_ == 0)
{
lean_dec(v_preresolved_588_);
lean_dec(v_val_587_);
lean_dec(v_preresolved_584_);
lean_dec(v_val_583_);
return v___x_590_;
}
else
{
uint8_t v___x_591_; 
v___x_591_ = lean_name_eq(v_val_583_, v_val_587_);
lean_dec(v_val_587_);
lean_dec(v_val_583_);
if (v___x_591_ == 0)
{
lean_dec(v_preresolved_588_);
lean_dec(v_preresolved_584_);
return v___x_591_;
}
else
{
uint8_t v___x_592_; 
v___x_592_ = l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(v_preresolved_584_, v_preresolved_588_);
lean_dec(v_preresolved_588_);
lean_dec(v_preresolved_584_);
return v___x_592_;
}
}
}
}
else
{
uint8_t v___x_593_; 
lean_dec_ref_known(v_x_557_, 4);
lean_dec(v_x_558_);
v___x_593_ = 0;
return v___x_593_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(lean_object* v_xs_594_, lean_object* v_ys_595_, lean_object* v_x_596_){
_start:
{
lean_object* v_zero_597_; uint8_t v_isZero_598_; 
v_zero_597_ = lean_unsigned_to_nat(0u);
v_isZero_598_ = lean_nat_dec_eq(v_x_596_, v_zero_597_);
if (v_isZero_598_ == 1)
{
lean_dec(v_x_596_);
return v_isZero_598_;
}
else
{
lean_object* v_one_599_; lean_object* v_n_600_; lean_object* v___x_601_; lean_object* v___x_602_; uint8_t v___x_603_; 
v_one_599_ = lean_unsigned_to_nat(1u);
v_n_600_ = lean_nat_sub(v_x_596_, v_one_599_);
lean_dec(v_x_596_);
v___x_601_ = lean_array_fget_borrowed(v_xs_594_, v_n_600_);
v___x_602_ = lean_array_fget_borrowed(v_ys_595_, v_n_600_);
lean_inc(v___x_602_);
lean_inc(v___x_601_);
v___x_603_ = l_Lean_Syntax_eqWithInfo(v___x_601_, v___x_602_);
if (v___x_603_ == 0)
{
lean_dec(v_n_600_);
return v___x_603_;
}
else
{
v_x_596_ = v_n_600_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg___boxed(lean_object* v_xs_605_, lean_object* v_ys_606_, lean_object* v_x_607_){
_start:
{
uint8_t v_res_608_; lean_object* v_r_609_; 
v_res_608_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(v_xs_605_, v_ys_606_, v_x_607_);
lean_dec_ref(v_ys_606_);
lean_dec_ref(v_xs_605_);
v_r_609_ = lean_box(v_res_608_);
return v_r_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_eqWithInfo___boxed(lean_object* v_x_610_, lean_object* v_x_611_){
_start:
{
uint8_t v_res_612_; lean_object* v_r_613_; 
v_res_612_ = l_Lean_Syntax_eqWithInfo(v_x_610_, v_x_611_);
v_r_613_ = lean_box(v_res_612_);
return v_r_613_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0(lean_object* v_xs_614_, lean_object* v_ys_615_, lean_object* v_hsz_616_, lean_object* v_x_617_, lean_object* v_x_618_){
_start:
{
uint8_t v___x_619_; 
v___x_619_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(v_xs_614_, v_ys_615_, v_x_617_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___boxed(lean_object* v_xs_620_, lean_object* v_ys_621_, lean_object* v_hsz_622_, lean_object* v_x_623_, lean_object* v_x_624_){
_start:
{
uint8_t v_res_625_; lean_object* v_r_626_; 
v_res_625_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0(v_xs_620_, v_ys_621_, v_hsz_622_, v_x_623_, v_x_624_);
lean_dec_ref(v_ys_621_);
lean_dec_ref(v_xs_620_);
v_r_626_ = lean_box(v_res_625_);
return v_r_626_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_eqWithInfoAndTraceReuse(lean_object* v_opts_627_, lean_object* v_stx1_628_, lean_object* v_stx2_629_){
_start:
{
uint8_t v___x_630_; uint8_t v___x_631_; 
lean_inc(v_stx2_629_);
lean_inc(v_stx1_628_);
v___x_630_ = l_Lean_Syntax_eqWithInfo(v_stx1_628_, v_stx2_629_);
v___x_631_ = 1;
if (v___x_630_ == 0)
{
lean_object* v_map_632_; lean_object* v___x_633_; lean_object* v___x_634_; 
v_map_632_ = lean_ctor_get(v_opts_627_, 0);
v___x_633_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3));
v___x_634_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_632_, v___x_633_);
if (lean_obj_tag(v___x_634_) == 0)
{
lean_dec(v_stx2_629_);
lean_dec(v_stx1_628_);
return v___x_630_;
}
else
{
lean_object* v_val_635_; 
v_val_635_ = lean_ctor_get(v___x_634_, 0);
lean_inc(v_val_635_);
lean_dec_ref_known(v___x_634_, 1);
if (lean_obj_tag(v_val_635_) == 1)
{
uint8_t v_v_636_; 
v_v_636_ = lean_ctor_get_uint8(v_val_635_, 0);
lean_dec_ref_known(v_val_635_, 0);
if (v_v_636_ == 0)
{
lean_dec(v_stx2_629_);
lean_dec(v_stx1_628_);
return v___x_630_;
}
else
{
lean_object* v___x_637_; lean_object* v___f_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; uint8_t v___x_652_; 
v___x_637_ = lean_box(v___x_630_);
v___f_638_ = lean_alloc_closure((void*)(l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0___boxed), 2, 1);
lean_closure_set(v___f_638_, 0, v___x_637_);
v___x_639_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__4));
v___x_640_ = lean_box(0);
v___x_641_ = l_Lean_Syntax_formatStx(v_stx1_628_, v___x_640_, v___x_631_);
v___x_642_ = l_Std_Format_defWidth;
v___x_643_ = lean_unsigned_to_nat(0u);
v___x_644_ = l_Std_Format_pretty(v___x_641_, v___x_642_, v___x_643_, v___x_643_);
v___x_645_ = lean_string_append(v___x_639_, v___x_644_);
lean_dec_ref(v___x_644_);
v___x_646_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__5));
v___x_647_ = lean_string_append(v___x_645_, v___x_646_);
v___x_648_ = l_Lean_Syntax_formatStx(v_stx2_629_, v___x_640_, v___x_631_);
v___x_649_ = l_Std_Format_pretty(v___x_648_, v___x_642_, v___x_643_, v___x_643_);
v___x_650_ = lean_string_append(v___x_647_, v___x_649_);
lean_dec_ref(v___x_649_);
v___x_651_ = lean_dbg_trace(v___x_650_, v___f_638_);
v___x_652_ = lean_unbox(v___x_651_);
lean_dec(v___x_651_);
return v___x_652_;
}
}
else
{
lean_dec(v_val_635_);
lean_dec(v_stx2_629_);
lean_dec(v_stx1_628_);
return v___x_630_;
}
}
}
else
{
lean_dec(v_stx2_629_);
lean_dec(v_stx1_628_);
return v___x_631_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_eqWithInfoAndTraceReuse___boxed(lean_object* v_opts_653_, lean_object* v_stx1_654_, lean_object* v_stx2_655_){
_start:
{
uint8_t v_res_656_; lean_object* v_r_657_; 
v_res_656_ = l_Lean_Syntax_eqWithInfoAndTraceReuse(v_opts_653_, v_stx1_654_, v_stx2_655_);
lean_dec_ref(v_opts_653_);
v_r_657_ = lean_box(v_res_656_);
return v_r_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAtomVal(lean_object* v_x_659_){
_start:
{
if (lean_obj_tag(v_x_659_) == 2)
{
lean_object* v_val_660_; 
v_val_660_ = lean_ctor_get(v_x_659_, 1);
lean_inc_ref(v_val_660_);
return v_val_660_;
}
else
{
lean_object* v___x_661_; 
v___x_661_ = ((lean_object*)(l_Lean_Syntax_getAtomVal___closed__0));
return v___x_661_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAtomVal___boxed(lean_object* v_x_662_){
_start:
{
lean_object* v_res_663_; 
v_res_663_ = l_Lean_Syntax_getAtomVal(v_x_662_);
lean_dec(v_x_662_);
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setAtomVal(lean_object* v_x_664_, lean_object* v_x_665_){
_start:
{
if (lean_obj_tag(v_x_664_) == 2)
{
lean_object* v_info_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_673_; 
v_info_666_ = lean_ctor_get(v_x_664_, 0);
v_isSharedCheck_673_ = !lean_is_exclusive(v_x_664_);
if (v_isSharedCheck_673_ == 0)
{
lean_object* v_unused_674_; 
v_unused_674_ = lean_ctor_get(v_x_664_, 1);
lean_dec(v_unused_674_);
v___x_668_ = v_x_664_;
v_isShared_669_ = v_isSharedCheck_673_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_info_666_);
lean_dec(v_x_664_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_673_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_671_; 
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 1, v_x_665_);
v___x_671_ = v___x_668_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v_info_666_);
lean_ctor_set(v_reuseFailAlloc_672_, 1, v_x_665_);
v___x_671_ = v_reuseFailAlloc_672_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
return v___x_671_;
}
}
}
else
{
lean_dec_ref(v_x_665_);
return v_x_664_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNode___redArg(lean_object* v_stx_675_, lean_object* v_hyes_676_, lean_object* v_hno_677_){
_start:
{
if (lean_obj_tag(v_stx_675_) == 1)
{
lean_object* v___x_678_; 
lean_dec(v_hno_677_);
v___x_678_ = lean_apply_1(v_hyes_676_, v_stx_675_);
return v___x_678_;
}
else
{
lean_object* v___x_679_; lean_object* v___x_680_; 
lean_dec(v_hyes_676_);
lean_dec(v_stx_675_);
v___x_679_ = lean_box(0);
v___x_680_ = lean_apply_1(v_hno_677_, v___x_679_);
return v___x_680_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNode(lean_object* v_00_u03b2_681_, lean_object* v_stx_682_, lean_object* v_hyes_683_, lean_object* v_hno_684_){
_start:
{
if (lean_obj_tag(v_stx_682_) == 1)
{
lean_object* v___x_685_; 
lean_dec(v_hno_684_);
v___x_685_ = lean_apply_1(v_hyes_683_, v_stx_682_);
return v___x_685_;
}
else
{
lean_object* v___x_686_; lean_object* v___x_687_; 
lean_dec(v_hyes_683_);
lean_dec(v_stx_682_);
v___x_686_ = lean_box(0);
v___x_687_ = lean_apply_1(v_hno_684_, v___x_686_);
return v___x_687_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___redArg(lean_object* v_stx_688_, lean_object* v_kind_689_, lean_object* v_hyes_690_, lean_object* v_hno_691_){
_start:
{
if (lean_obj_tag(v_stx_688_) == 1)
{
lean_object* v_kind_692_; uint8_t v___x_693_; 
v_kind_692_ = lean_ctor_get(v_stx_688_, 1);
v___x_693_ = lean_name_eq(v_kind_692_, v_kind_689_);
if (v___x_693_ == 0)
{
lean_object* v___x_694_; lean_object* v___x_695_; 
lean_dec_ref_known(v_stx_688_, 3);
lean_dec(v_hyes_690_);
v___x_694_ = lean_box(0);
v___x_695_ = lean_apply_1(v_hno_691_, v___x_694_);
return v___x_695_;
}
else
{
lean_object* v___x_696_; 
lean_dec(v_hno_691_);
v___x_696_ = lean_apply_1(v_hyes_690_, v_stx_688_);
return v___x_696_;
}
}
else
{
lean_object* v___x_697_; lean_object* v___x_698_; 
lean_dec(v_hyes_690_);
lean_dec(v_stx_688_);
v___x_697_ = lean_box(0);
v___x_698_ = lean_apply_1(v_hno_691_, v___x_697_);
return v___x_698_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___redArg___boxed(lean_object* v_stx_699_, lean_object* v_kind_700_, lean_object* v_hyes_701_, lean_object* v_hno_702_){
_start:
{
lean_object* v_res_703_; 
v_res_703_ = l_Lean_Syntax_ifNodeKind___redArg(v_stx_699_, v_kind_700_, v_hyes_701_, v_hno_702_);
lean_dec(v_kind_700_);
return v_res_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind(lean_object* v_00_u03b2_704_, lean_object* v_stx_705_, lean_object* v_kind_706_, lean_object* v_hyes_707_, lean_object* v_hno_708_){
_start:
{
if (lean_obj_tag(v_stx_705_) == 1)
{
lean_object* v_kind_709_; uint8_t v___x_710_; 
v_kind_709_ = lean_ctor_get(v_stx_705_, 1);
v___x_710_ = lean_name_eq(v_kind_709_, v_kind_706_);
if (v___x_710_ == 0)
{
lean_object* v___x_711_; lean_object* v___x_712_; 
lean_dec_ref_known(v_stx_705_, 3);
lean_dec(v_hyes_707_);
v___x_711_ = lean_box(0);
v___x_712_ = lean_apply_1(v_hno_708_, v___x_711_);
return v___x_712_;
}
else
{
lean_object* v___x_713_; 
lean_dec(v_hno_708_);
v___x_713_ = lean_apply_1(v_hyes_707_, v_stx_705_);
return v___x_713_;
}
}
else
{
lean_object* v___x_714_; lean_object* v___x_715_; 
lean_dec(v_hyes_707_);
lean_dec(v_stx_705_);
v___x_714_ = lean_box(0);
v___x_715_ = lean_apply_1(v_hno_708_, v___x_714_);
return v___x_715_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___boxed(lean_object* v_00_u03b2_716_, lean_object* v_stx_717_, lean_object* v_kind_718_, lean_object* v_hyes_719_, lean_object* v_hno_720_){
_start:
{
lean_object* v_res_721_; 
v_res_721_ = l_Lean_Syntax_ifNodeKind(v_00_u03b2_716_, v_stx_717_, v_kind_718_, v_hyes_719_, v_hno_720_);
lean_dec(v_kind_718_);
return v_res_721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_asNode(lean_object* v_x_731_){
_start:
{
if (lean_obj_tag(v_x_731_) == 1)
{
lean_inc_ref(v_x_731_);
return v_x_731_;
}
else
{
lean_object* v___x_732_; 
v___x_732_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__3));
return v___x_732_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_asNode___boxed(lean_object* v_x_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_Lean_Syntax_asNode(v_x_733_);
lean_dec(v_x_733_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getIdAt(lean_object* v_stx_735_, lean_object* v_i_736_){
_start:
{
lean_object* v___x_737_; lean_object* v___x_738_; 
v___x_737_ = l_Lean_Syntax_getArg(v_stx_735_, v_i_736_);
v___x_738_ = l_Lean_Syntax_getId(v___x_737_);
lean_dec(v___x_737_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getIdAt___boxed(lean_object* v_stx_739_, lean_object* v_i_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Lean_Syntax_getIdAt(v_stx_739_, v_i_740_);
lean_dec(v_i_740_);
lean_dec(v_stx_739_);
return v_res_741_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_hasIdent(lean_object* v_id_742_, lean_object* v_x_743_){
_start:
{
switch(lean_obj_tag(v_x_743_))
{
case 3:
{
lean_object* v_val_744_; uint8_t v___x_745_; 
v_val_744_ = lean_ctor_get(v_x_743_, 2);
v___x_745_ = lean_name_eq(v_id_742_, v_val_744_);
return v___x_745_;
}
case 1:
{
lean_object* v_args_746_; lean_object* v___x_747_; lean_object* v___x_748_; uint8_t v___x_749_; 
v_args_746_ = lean_ctor_get(v_x_743_, 2);
v___x_747_ = lean_unsigned_to_nat(0u);
v___x_748_ = lean_array_get_size(v_args_746_);
v___x_749_ = lean_nat_dec_lt(v___x_747_, v___x_748_);
if (v___x_749_ == 0)
{
return v___x_749_;
}
else
{
if (v___x_749_ == 0)
{
return v___x_749_;
}
else
{
size_t v___x_750_; size_t v___x_751_; uint8_t v___x_752_; 
v___x_750_ = ((size_t)0ULL);
v___x_751_ = lean_usize_of_nat(v___x_748_);
v___x_752_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0(v_id_742_, v_args_746_, v___x_750_, v___x_751_);
return v___x_752_;
}
}
}
default: 
{
uint8_t v___x_753_; 
v___x_753_ = 0;
return v___x_753_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0(lean_object* v_id_754_, lean_object* v_as_755_, size_t v_i_756_, size_t v_stop_757_){
_start:
{
uint8_t v___x_758_; 
v___x_758_ = lean_usize_dec_eq(v_i_756_, v_stop_757_);
if (v___x_758_ == 0)
{
lean_object* v___x_759_; uint8_t v___x_760_; 
v___x_759_ = lean_array_uget_borrowed(v_as_755_, v_i_756_);
v___x_760_ = l_Lean_Syntax_hasIdent(v_id_754_, v___x_759_);
if (v___x_760_ == 0)
{
size_t v___x_761_; size_t v___x_762_; 
v___x_761_ = ((size_t)1ULL);
v___x_762_ = lean_usize_add(v_i_756_, v___x_761_);
v_i_756_ = v___x_762_;
goto _start;
}
else
{
return v___x_760_;
}
}
else
{
uint8_t v___x_764_; 
v___x_764_ = 0;
return v___x_764_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0___boxed(lean_object* v_id_765_, lean_object* v_as_766_, lean_object* v_i_767_, lean_object* v_stop_768_){
_start:
{
size_t v_i_boxed_769_; size_t v_stop_boxed_770_; uint8_t v_res_771_; lean_object* v_r_772_; 
v_i_boxed_769_ = lean_unbox_usize(v_i_767_);
lean_dec(v_i_767_);
v_stop_boxed_770_ = lean_unbox_usize(v_stop_768_);
lean_dec(v_stop_768_);
v_res_771_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0(v_id_765_, v_as_766_, v_i_boxed_769_, v_stop_boxed_770_);
lean_dec_ref(v_as_766_);
lean_dec(v_id_765_);
v_r_772_ = lean_box(v_res_771_);
return v_r_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_hasIdent___boxed(lean_object* v_id_773_, lean_object* v_x_774_){
_start:
{
uint8_t v_res_775_; lean_object* v_r_776_; 
v_res_775_ = l_Lean_Syntax_hasIdent(v_id_773_, v_x_774_);
lean_dec(v_x_774_);
lean_dec(v_id_773_);
v_r_776_ = lean_box(v_res_775_);
return v_r_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArgs(lean_object* v_stx_777_, lean_object* v_fn_778_){
_start:
{
if (lean_obj_tag(v_stx_777_) == 1)
{
lean_object* v_info_779_; lean_object* v_kind_780_; lean_object* v_args_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_789_; 
v_info_779_ = lean_ctor_get(v_stx_777_, 0);
v_kind_780_ = lean_ctor_get(v_stx_777_, 1);
v_args_781_ = lean_ctor_get(v_stx_777_, 2);
v_isSharedCheck_789_ = !lean_is_exclusive(v_stx_777_);
if (v_isSharedCheck_789_ == 0)
{
v___x_783_ = v_stx_777_;
v_isShared_784_ = v_isSharedCheck_789_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_args_781_);
lean_inc(v_kind_780_);
lean_inc(v_info_779_);
lean_dec(v_stx_777_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_789_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
lean_object* v___x_785_; lean_object* v___x_787_; 
v___x_785_ = lean_apply_1(v_fn_778_, v_args_781_);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 2, v___x_785_);
v___x_787_ = v___x_783_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_info_779_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v_kind_780_);
lean_ctor_set(v_reuseFailAlloc_788_, 2, v___x_785_);
v___x_787_ = v_reuseFailAlloc_788_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
return v___x_787_;
}
}
}
else
{
lean_dec_ref(v_fn_778_);
return v_stx_777_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArg(lean_object* v_stx_790_, lean_object* v_i_791_, lean_object* v_fn_792_){
_start:
{
if (lean_obj_tag(v_stx_790_) == 1)
{
lean_object* v_info_793_; lean_object* v_kind_794_; lean_object* v_args_795_; lean_object* v___x_796_; uint8_t v___x_797_; 
v_info_793_ = lean_ctor_get(v_stx_790_, 0);
v_kind_794_ = lean_ctor_get(v_stx_790_, 1);
v_args_795_ = lean_ctor_get(v_stx_790_, 2);
v___x_796_ = lean_array_get_size(v_args_795_);
v___x_797_ = lean_nat_dec_lt(v_i_791_, v___x_796_);
if (v___x_797_ == 0)
{
lean_dec_ref(v_fn_792_);
return v_stx_790_;
}
else
{
lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_809_; 
lean_inc_ref(v_args_795_);
lean_inc(v_kind_794_);
lean_inc(v_info_793_);
v_isSharedCheck_809_ = !lean_is_exclusive(v_stx_790_);
if (v_isSharedCheck_809_ == 0)
{
lean_object* v_unused_810_; lean_object* v_unused_811_; lean_object* v_unused_812_; 
v_unused_810_ = lean_ctor_get(v_stx_790_, 2);
lean_dec(v_unused_810_);
v_unused_811_ = lean_ctor_get(v_stx_790_, 1);
lean_dec(v_unused_811_);
v_unused_812_ = lean_ctor_get(v_stx_790_, 0);
lean_dec(v_unused_812_);
v___x_799_ = v_stx_790_;
v_isShared_800_ = v_isSharedCheck_809_;
goto v_resetjp_798_;
}
else
{
lean_dec(v_stx_790_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_809_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
lean_object* v_v_801_; lean_object* v___x_802_; lean_object* v_xs_x27_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_807_; 
v_v_801_ = lean_array_fget(v_args_795_, v_i_791_);
v___x_802_ = lean_box(0);
v_xs_x27_803_ = lean_array_fset(v_args_795_, v_i_791_, v___x_802_);
v___x_804_ = lean_apply_1(v_fn_792_, v_v_801_);
v___x_805_ = lean_array_fset(v_xs_x27_803_, v_i_791_, v___x_804_);
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 2, v___x_805_);
v___x_807_ = v___x_799_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_info_793_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v_kind_794_);
lean_ctor_set(v_reuseFailAlloc_808_, 2, v___x_805_);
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
else
{
lean_dec_ref(v_fn_792_);
return v_stx_790_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArg___boxed(lean_object* v_stx_813_, lean_object* v_i_814_, lean_object* v_fn_815_){
_start:
{
lean_object* v_res_816_; 
v_res_816_ = l_Lean_Syntax_modifyArg(v_stx_813_, v_i_814_, v_fn_815_);
lean_dec(v_i_814_);
return v_res_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__0(lean_object* v_info_817_, lean_object* v_kind_818_, lean_object* v_toPure_819_, lean_object* v_____do__lift_820_){
_start:
{
lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_821_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_821_, 0, v_info_817_);
lean_ctor_set(v___x_821_, 1, v_kind_818_);
lean_ctor_set(v___x_821_, 2, v_____do__lift_820_);
v___x_822_ = lean_apply_2(v_toPure_819_, lean_box(0), v___x_821_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__2(lean_object* v_toPure_823_, lean_object* v_x_824_, lean_object* v_o_825_){
_start:
{
if (lean_obj_tag(v_o_825_) == 0)
{
lean_object* v___x_826_; 
v___x_826_ = lean_apply_2(v_toPure_823_, lean_box(0), v_x_824_);
return v___x_826_;
}
else
{
lean_object* v_val_827_; lean_object* v___x_828_; 
lean_dec(v_x_824_);
v_val_827_ = lean_ctor_get(v_o_825_, 0);
lean_inc(v_val_827_);
lean_dec_ref_known(v_o_825_, 1);
v___x_828_ = lean_apply_2(v_toPure_823_, lean_box(0), v_val_827_);
return v___x_828_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg(lean_object* v_inst_829_, lean_object* v_fn_830_, lean_object* v_x_831_){
_start:
{
if (lean_obj_tag(v_x_831_) == 1)
{
lean_object* v_toApplicative_832_; lean_object* v_toBind_833_; lean_object* v_toPure_834_; lean_object* v_info_835_; lean_object* v_kind_836_; lean_object* v_args_837_; lean_object* v___f_838_; lean_object* v___f_839_; lean_object* v___x_840_; lean_object* v___x_841_; 
v_toApplicative_832_ = lean_ctor_get(v_inst_829_, 0);
v_toBind_833_ = lean_ctor_get(v_inst_829_, 1);
lean_inc_n(v_toBind_833_, 2);
v_toPure_834_ = lean_ctor_get(v_toApplicative_832_, 1);
lean_inc_n(v_toPure_834_, 2);
v_info_835_ = lean_ctor_get(v_x_831_, 0);
v_kind_836_ = lean_ctor_get(v_x_831_, 1);
v_args_837_ = lean_ctor_get(v_x_831_, 2);
lean_inc(v_kind_836_);
lean_inc(v_info_835_);
v___f_838_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_838_, 0, v_info_835_);
lean_closure_set(v___f_838_, 1, v_kind_836_);
lean_closure_set(v___f_838_, 2, v_toPure_834_);
lean_inc_ref(v_args_837_);
lean_inc(v_fn_830_);
v___f_839_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg___lam__1), 7, 6);
lean_closure_set(v___f_839_, 0, v_inst_829_);
lean_closure_set(v___f_839_, 1, v_fn_830_);
lean_closure_set(v___f_839_, 2, v_args_837_);
lean_closure_set(v___f_839_, 3, v_toBind_833_);
lean_closure_set(v___f_839_, 4, v___f_838_);
lean_closure_set(v___f_839_, 5, v_toPure_834_);
v___x_840_ = lean_apply_1(v_fn_830_, v_x_831_);
v___x_841_ = lean_apply_4(v_toBind_833_, lean_box(0), lean_box(0), v___x_840_, v___f_839_);
return v___x_841_;
}
else
{
lean_object* v_toApplicative_842_; lean_object* v_toBind_843_; lean_object* v_toPure_844_; lean_object* v___f_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v_toApplicative_842_ = lean_ctor_get(v_inst_829_, 0);
lean_inc_ref(v_toApplicative_842_);
v_toBind_843_ = lean_ctor_get(v_inst_829_, 1);
lean_inc(v_toBind_843_);
lean_dec_ref(v_inst_829_);
v_toPure_844_ = lean_ctor_get(v_toApplicative_842_, 1);
lean_inc(v_toPure_844_);
lean_dec_ref(v_toApplicative_842_);
lean_inc(v_x_831_);
v___f_845_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_845_, 0, v_toPure_844_);
lean_closure_set(v___f_845_, 1, v_x_831_);
v___x_846_ = lean_apply_1(v_fn_830_, v_x_831_);
v___x_847_ = lean_apply_4(v_toBind_843_, lean_box(0), lean_box(0), v___x_846_, v___f_845_);
return v___x_847_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__1(lean_object* v_inst_848_, lean_object* v_fn_849_, lean_object* v_args_850_, lean_object* v_toBind_851_, lean_object* v___f_852_, lean_object* v_toPure_853_, lean_object* v_____do__lift_854_){
_start:
{
if (lean_obj_tag(v_____do__lift_854_) == 0)
{
lean_object* v___x_855_; size_t v_sz_856_; size_t v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
lean_dec(v_toPure_853_);
lean_inc_ref(v_inst_848_);
v___x_855_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg), 3, 2);
lean_closure_set(v___x_855_, 0, v_inst_848_);
lean_closure_set(v___x_855_, 1, v_fn_849_);
v_sz_856_ = lean_array_size(v_args_850_);
v___x_857_ = ((size_t)0ULL);
v___x_858_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_848_, v___x_855_, v_sz_856_, v___x_857_, v_args_850_);
v___x_859_ = lean_apply_4(v_toBind_851_, lean_box(0), lean_box(0), v___x_858_, v___f_852_);
return v___x_859_;
}
else
{
lean_object* v_val_860_; lean_object* v___x_861_; 
lean_dec(v___f_852_);
lean_dec(v_toBind_851_);
lean_dec_ref(v_args_850_);
lean_dec(v_fn_849_);
lean_dec_ref(v_inst_848_);
v_val_860_ = lean_ctor_get(v_____do__lift_854_, 0);
lean_inc(v_val_860_);
lean_dec_ref_known(v_____do__lift_854_, 1);
v___x_861_ = lean_apply_2(v_toPure_853_, lean_box(0), v_val_860_);
return v___x_861_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM(lean_object* v_m_862_, lean_object* v_inst_863_, lean_object* v_fn_864_, lean_object* v_x_865_){
_start:
{
lean_object* v___x_866_; 
v___x_866_ = l_Lean_Syntax_replaceM___redArg(v_inst_863_, v_fn_864_, v_x_865_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___redArg___lam__0(lean_object* v_info_867_, lean_object* v_kind_868_, lean_object* v_fn_869_, lean_object* v_args_870_){
_start:
{
lean_object* v___x_871_; lean_object* v___x_872_; 
v___x_871_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_871_, 0, v_info_867_);
lean_ctor_set(v___x_871_, 1, v_kind_868_);
lean_ctor_set(v___x_871_, 2, v_args_870_);
v___x_872_ = lean_apply_1(v_fn_869_, v___x_871_);
return v___x_872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___redArg(lean_object* v_inst_873_, lean_object* v_fn_874_, lean_object* v_x_875_){
_start:
{
if (lean_obj_tag(v_x_875_) == 1)
{
lean_object* v_toBind_876_; lean_object* v_info_877_; lean_object* v_kind_878_; lean_object* v_args_879_; lean_object* v___f_880_; lean_object* v___x_881_; size_t v_sz_882_; size_t v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v_toBind_876_ = lean_ctor_get(v_inst_873_, 1);
lean_inc(v_toBind_876_);
v_info_877_ = lean_ctor_get(v_x_875_, 0);
lean_inc(v_info_877_);
v_kind_878_ = lean_ctor_get(v_x_875_, 1);
lean_inc(v_kind_878_);
v_args_879_ = lean_ctor_get(v_x_875_, 2);
lean_inc_ref(v_args_879_);
lean_dec_ref_known(v_x_875_, 3);
lean_inc(v_fn_874_);
v___f_880_ = lean_alloc_closure((void*)(l_Lean_Syntax_rewriteBottomUpM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_880_, 0, v_info_877_);
lean_closure_set(v___f_880_, 1, v_kind_878_);
lean_closure_set(v___f_880_, 2, v_fn_874_);
lean_inc_ref(v_inst_873_);
v___x_881_ = lean_alloc_closure((void*)(l_Lean_Syntax_rewriteBottomUpM___redArg), 3, 2);
lean_closure_set(v___x_881_, 0, v_inst_873_);
lean_closure_set(v___x_881_, 1, v_fn_874_);
v_sz_882_ = lean_array_size(v_args_879_);
v___x_883_ = ((size_t)0ULL);
v___x_884_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_873_, v___x_881_, v_sz_882_, v___x_883_, v_args_879_);
v___x_885_ = lean_apply_4(v_toBind_876_, lean_box(0), lean_box(0), v___x_884_, v___f_880_);
return v___x_885_;
}
else
{
lean_object* v___x_886_; 
lean_dec_ref(v_inst_873_);
v___x_886_ = lean_apply_1(v_fn_874_, v_x_875_);
return v___x_886_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM(lean_object* v_m_887_, lean_object* v_inst_888_, lean_object* v_fn_889_, lean_object* v_x_890_){
_start:
{
lean_object* v___x_891_; 
v___x_891_ = l_Lean_Syntax_rewriteBottomUpM___redArg(v_inst_888_, v_fn_889_, v_x_890_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUp___lam__0(lean_object* v_fn_892_, lean_object* v_x_893_){
_start:
{
lean_object* v___x_894_; 
v___x_894_ = lean_apply_1(v_fn_892_, v_x_893_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUp(lean_object* v_fn_914_, lean_object* v_stx_915_){
_start:
{
lean_object* v___f_916_; lean_object* v___x_917_; lean_object* v___x_918_; 
v___f_916_ = lean_alloc_closure((void*)(l_Lean_Syntax_rewriteBottomUp___lam__0), 2, 1);
lean_closure_set(v___f_916_, 0, v_fn_914_);
v___x_917_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUp___closed__9));
v___x_918_ = l_Lean_Syntax_rewriteBottomUpM___redArg(v___x_917_, v___f_916_, v_stx_915_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__0(lean_object* v_msg_919_){
_start:
{
lean_object* v___x_920_; lean_object* v___x_921_; 
v___x_920_ = l_String_instInhabitedSlice;
v___x_921_ = lean_panic_fn_borrowed(v___x_920_, v_msg_919_);
return v___x_921_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(lean_object* v_s_922_, lean_object* v_a_923_, uint8_t v_b_924_){
_start:
{
lean_object* v_str_925_; lean_object* v_startInclusive_926_; lean_object* v_endExclusive_927_; lean_object* v___x_928_; uint8_t v_decide_929_; 
v_str_925_ = lean_ctor_get(v_s_922_, 0);
v_startInclusive_926_ = lean_ctor_get(v_s_922_, 1);
v_endExclusive_927_ = lean_ctor_get(v_s_922_, 2);
v___x_928_ = lean_nat_sub(v_endExclusive_927_, v_startInclusive_926_);
v_decide_929_ = lean_nat_dec_eq(v_a_923_, v___x_928_);
lean_dec(v___x_928_);
if (v_decide_929_ == 0)
{
uint32_t v___x_930_; lean_object* v___x_931_; uint32_t v___x_932_; uint8_t v___x_933_; 
v___x_930_ = 64;
v___x_931_ = lean_nat_add(v_startInclusive_926_, v_a_923_);
lean_dec(v_a_923_);
v___x_932_ = lean_string_utf8_get_fast(v_str_925_, v___x_931_);
v___x_933_ = lean_uint32_dec_eq(v___x_932_, v___x_930_);
if (v___x_933_ == 0)
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = lean_string_utf8_next_fast(v_str_925_, v___x_931_);
lean_dec(v___x_931_);
v___x_935_ = lean_nat_sub(v___x_934_, v_startInclusive_926_);
v_a_923_ = v___x_935_;
v_b_924_ = v___x_933_;
goto _start;
}
else
{
lean_dec(v___x_931_);
return v___x_933_;
}
}
else
{
lean_dec(v_a_923_);
return v_b_924_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg___boxed(lean_object* v_s_937_, lean_object* v_a_938_, lean_object* v_b_939_){
_start:
{
uint8_t v_b_boxed_940_; uint8_t v_res_941_; lean_object* v_r_942_; 
v_b_boxed_940_ = lean_unbox(v_b_939_);
v_res_941_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(v_s_937_, v_a_938_, v_b_boxed_940_);
lean_dec_ref(v_s_937_);
v_r_942_ = lean_box(v_res_941_);
return v_r_942_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(lean_object* v_s_943_){
_start:
{
lean_object* v_searcher_944_; uint8_t v___x_945_; uint8_t v___x_946_; 
v_searcher_944_ = lean_unsigned_to_nat(0u);
v___x_945_ = 0;
v___x_946_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(v_s_943_, v_searcher_944_, v___x_945_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1___boxed(lean_object* v_s_947_){
_start:
{
uint8_t v_res_948_; lean_object* v_r_949_; 
v_res_948_ = l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(v_s_947_);
lean_dec_ref(v_s_947_);
v_r_949_ = lean_box(v_res_948_);
return v_r_949_;
}
}
static lean_object* _init_l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3(void){
_start:
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_953_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__2));
v___x_954_ = lean_unsigned_to_nat(14u);
v___x_955_ = lean_unsigned_to_nat(22u);
v___x_956_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__1));
v___x_957_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__0));
v___x_958_ = l_mkPanicMessageWithDecl(v___x_957_, v___x_956_, v___x_955_, v___x_954_, v___x_953_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2(lean_object* v_x_959_){
_start:
{
if (lean_obj_tag(v_x_959_) == 1)
{
lean_object* v_info_960_; lean_object* v_kind_961_; lean_object* v_args_962_; lean_object* v___x_964_; uint8_t v_isShared_965_; uint8_t v_isSharedCheck_972_; 
v_info_960_ = lean_ctor_get(v_x_959_, 0);
v_kind_961_ = lean_ctor_get(v_x_959_, 1);
v_args_962_ = lean_ctor_get(v_x_959_, 2);
v_isSharedCheck_972_ = !lean_is_exclusive(v_x_959_);
if (v_isSharedCheck_972_ == 0)
{
v___x_964_ = v_x_959_;
v_isShared_965_ = v_isSharedCheck_972_;
goto v_resetjp_963_;
}
else
{
lean_inc(v_args_962_);
lean_inc(v_kind_961_);
lean_inc(v_info_960_);
lean_dec(v_x_959_);
v___x_964_ = lean_box(0);
v_isShared_965_ = v_isSharedCheck_972_;
goto v_resetjp_963_;
}
v_resetjp_963_:
{
size_t v_sz_966_; size_t v___x_967_; lean_object* v___x_968_; lean_object* v___x_970_; 
v_sz_966_ = lean_array_size(v_args_962_);
v___x_967_ = ((size_t)0ULL);
v___x_968_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3(v_sz_966_, v___x_967_, v_args_962_);
if (v_isShared_965_ == 0)
{
lean_ctor_set(v___x_964_, 2, v___x_968_);
v___x_970_ = v___x_964_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_971_; 
v_reuseFailAlloc_971_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_971_, 0, v_info_960_);
lean_ctor_set(v_reuseFailAlloc_971_, 1, v_kind_961_);
lean_ctor_set(v_reuseFailAlloc_971_, 2, v___x_968_);
v___x_970_ = v_reuseFailAlloc_971_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
return v___x_970_;
}
}
}
else
{
if (lean_obj_tag(v_x_959_) == 3)
{
lean_object* v_info_973_; lean_object* v_rawVal_974_; lean_object* v_val_975_; lean_object* v_preresolved_976_; uint8_t v___y_978_; lean_object* v_str_985_; lean_object* v_startPos_986_; lean_object* v_stopPos_987_; uint8_t v___x_988_; 
v_info_973_ = lean_ctor_get(v_x_959_, 0);
v_rawVal_974_ = lean_ctor_get(v_x_959_, 1);
v_val_975_ = lean_ctor_get(v_x_959_, 2);
v_preresolved_976_ = lean_ctor_get(v_x_959_, 3);
v_str_985_ = lean_ctor_get(v_rawVal_974_, 0);
v_startPos_986_ = lean_ctor_get(v_rawVal_974_, 1);
v_stopPos_987_ = lean_ctor_get(v_rawVal_974_, 2);
v___x_988_ = lean_string_is_valid_pos(v_str_985_, v_startPos_986_);
if (v___x_988_ == 0)
{
goto v___jp_981_;
}
else
{
uint8_t v___x_989_; 
v___x_989_ = lean_string_is_valid_pos(v_str_985_, v_stopPos_987_);
if (v___x_989_ == 0)
{
goto v___jp_981_;
}
else
{
uint8_t v___x_990_; 
v___x_990_ = lean_nat_dec_le(v_startPos_986_, v_stopPos_987_);
if (v___x_990_ == 0)
{
goto v___jp_981_;
}
else
{
lean_object* v___x_991_; uint8_t v___x_992_; 
lean_inc(v_stopPos_987_);
lean_inc(v_startPos_986_);
lean_inc_ref(v_str_985_);
v___x_991_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_991_, 0, v_str_985_);
lean_ctor_set(v___x_991_, 1, v_startPos_986_);
lean_ctor_set(v___x_991_, 2, v_stopPos_987_);
v___x_992_ = l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(v___x_991_);
lean_dec_ref_known(v___x_991_, 3);
v___y_978_ = v___x_992_;
goto v___jp_977_;
}
}
}
v___jp_977_:
{
if (v___y_978_ == 0)
{
lean_object* v___x_979_; lean_object* v___x_980_; 
lean_inc(v_preresolved_976_);
lean_inc(v_val_975_);
lean_inc_ref(v_rawVal_974_);
lean_inc(v_info_973_);
lean_dec_ref_known(v_x_959_, 4);
v___x_979_ = l_Lean_Name_eraseMacroScopes(v_val_975_);
lean_dec(v_val_975_);
v___x_980_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_980_, 0, v_info_973_);
lean_ctor_set(v___x_980_, 1, v_rawVal_974_);
lean_ctor_set(v___x_980_, 2, v___x_979_);
lean_ctor_set(v___x_980_, 3, v_preresolved_976_);
return v___x_980_;
}
else
{
return v_x_959_;
}
}
v___jp_981_:
{
lean_object* v___x_982_; lean_object* v___x_983_; uint8_t v___x_984_; 
v___x_982_ = lean_obj_once(&l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3, &l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3_once, _init_l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3);
v___x_983_ = l_panic___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__0(v___x_982_);
v___x_984_ = l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(v___x_983_);
lean_dec_ref(v___x_983_);
v___y_978_ = v___x_984_;
goto v___jp_977_;
}
}
else
{
return v_x_959_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3(size_t v_sz_993_, size_t v_i_994_, lean_object* v_bs_995_){
_start:
{
uint8_t v___x_996_; 
v___x_996_ = lean_usize_dec_lt(v_i_994_, v_sz_993_);
if (v___x_996_ == 0)
{
return v_bs_995_;
}
else
{
lean_object* v_v_997_; lean_object* v___x_998_; lean_object* v_bs_x27_999_; lean_object* v___x_1000_; size_t v___x_1001_; size_t v___x_1002_; lean_object* v___x_1003_; 
v_v_997_ = lean_array_uget(v_bs_995_, v_i_994_);
v___x_998_ = lean_unsigned_to_nat(0u);
v_bs_x27_999_ = lean_array_uset(v_bs_995_, v_i_994_, v___x_998_);
v___x_1000_ = l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2(v_v_997_);
v___x_1001_ = ((size_t)1ULL);
v___x_1002_ = lean_usize_add(v_i_994_, v___x_1001_);
v___x_1003_ = lean_array_uset(v_bs_x27_999_, v_i_994_, v___x_1000_);
v_i_994_ = v___x_1002_;
v_bs_995_ = v___x_1003_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3___boxed(lean_object* v_sz_1005_, lean_object* v_i_1006_, lean_object* v_bs_1007_){
_start:
{
size_t v_sz_boxed_1008_; size_t v_i_boxed_1009_; lean_object* v_res_1010_; 
v_sz_boxed_1008_ = lean_unbox_usize(v_sz_1005_);
lean_dec(v_sz_1005_);
v_i_boxed_1009_ = lean_unbox_usize(v_i_1006_);
lean_dec(v_i_1006_);
v_res_1010_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3(v_sz_boxed_1008_, v_i_boxed_1009_, v_bs_1007_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_eraseQuoteMacroScopes(lean_object* v_stx_1011_){
_start:
{
lean_object* v___x_1012_; 
v___x_1012_ = l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2(v_stx_1011_);
return v___x_1012_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1(lean_object* v_s_1013_, lean_object* v_inst_1014_, lean_object* v_R_1015_, lean_object* v_a_1016_, uint8_t v_b_1017_, lean_object* v_c_1018_){
_start:
{
uint8_t v___x_1019_; 
v___x_1019_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(v_s_1013_, v_a_1016_, v_b_1017_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___boxed(lean_object* v_s_1020_, lean_object* v_inst_1021_, lean_object* v_R_1022_, lean_object* v_a_1023_, lean_object* v_b_1024_, lean_object* v_c_1025_){
_start:
{
uint8_t v_b_boxed_1026_; uint8_t v_res_1027_; lean_object* v_r_1028_; 
v_b_boxed_1026_ = lean_unbox(v_b_1024_);
v_res_1027_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1(v_s_1020_, v_inst_1021_, v_R_1022_, v_a_1023_, v_b_boxed_1026_, v_c_1025_);
lean_dec_ref(v_s_1020_);
v_r_1028_ = lean_box(v_res_1027_);
return v_r_1028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(lean_object* v_x_1029_, lean_object* v_x_1030_, lean_object* v_x_1031_){
_start:
{
if (lean_obj_tag(v_x_1029_) == 0)
{
lean_object* v_leading_1032_; lean_object* v_trailing_1033_; lean_object* v_pos_1034_; lean_object* v_endPos_1035_; lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1062_; 
v_leading_1032_ = lean_ctor_get(v_x_1029_, 0);
v_trailing_1033_ = lean_ctor_get(v_x_1029_, 2);
v_pos_1034_ = lean_ctor_get(v_x_1029_, 1);
v_endPos_1035_ = lean_ctor_get(v_x_1029_, 3);
v_isSharedCheck_1062_ = !lean_is_exclusive(v_x_1029_);
if (v_isSharedCheck_1062_ == 0)
{
v___x_1037_ = v_x_1029_;
v_isShared_1038_ = v_isSharedCheck_1062_;
goto v_resetjp_1036_;
}
else
{
lean_inc(v_endPos_1035_);
lean_inc(v_trailing_1033_);
lean_inc(v_pos_1034_);
lean_inc(v_leading_1032_);
lean_dec(v_x_1029_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1062_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v_str_1039_; lean_object* v_stopPos_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1060_; 
v_str_1039_ = lean_ctor_get(v_leading_1032_, 0);
v_stopPos_1040_ = lean_ctor_get(v_leading_1032_, 2);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_leading_1032_);
if (v_isSharedCheck_1060_ == 0)
{
lean_object* v_unused_1061_; 
v_unused_1061_ = lean_ctor_get(v_leading_1032_, 1);
lean_dec(v_unused_1061_);
v___x_1042_ = v_leading_1032_;
v_isShared_1043_ = v_isSharedCheck_1060_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_stopPos_1040_);
lean_inc(v_str_1039_);
lean_dec(v_leading_1032_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1060_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v_str_1044_; lean_object* v_startPos_1045_; lean_object* v___x_1047_; uint8_t v_isShared_1048_; uint8_t v_isSharedCheck_1058_; 
v_str_1044_ = lean_ctor_get(v_trailing_1033_, 0);
v_startPos_1045_ = lean_ctor_get(v_trailing_1033_, 1);
v_isSharedCheck_1058_ = !lean_is_exclusive(v_trailing_1033_);
if (v_isSharedCheck_1058_ == 0)
{
lean_object* v_unused_1059_; 
v_unused_1059_ = lean_ctor_get(v_trailing_1033_, 2);
lean_dec(v_unused_1059_);
v___x_1047_ = v_trailing_1033_;
v_isShared_1048_ = v_isSharedCheck_1058_;
goto v_resetjp_1046_;
}
else
{
lean_inc(v_startPos_1045_);
lean_inc(v_str_1044_);
lean_dec(v_trailing_1033_);
v___x_1047_ = lean_box(0);
v_isShared_1048_ = v_isSharedCheck_1058_;
goto v_resetjp_1046_;
}
v_resetjp_1046_:
{
lean_object* v___x_1050_; 
if (v_isShared_1048_ == 0)
{
lean_ctor_set(v___x_1047_, 2, v_stopPos_1040_);
lean_ctor_set(v___x_1047_, 1, v_x_1030_);
lean_ctor_set(v___x_1047_, 0, v_str_1039_);
v___x_1050_ = v___x_1047_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v_str_1039_);
lean_ctor_set(v_reuseFailAlloc_1057_, 1, v_x_1030_);
lean_ctor_set(v_reuseFailAlloc_1057_, 2, v_stopPos_1040_);
v___x_1050_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
lean_object* v___x_1052_; 
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 2, v_x_1031_);
lean_ctor_set(v___x_1042_, 1, v_startPos_1045_);
lean_ctor_set(v___x_1042_, 0, v_str_1044_);
v___x_1052_ = v___x_1042_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_str_1044_);
lean_ctor_set(v_reuseFailAlloc_1056_, 1, v_startPos_1045_);
lean_ctor_set(v_reuseFailAlloc_1056_, 2, v_x_1031_);
v___x_1052_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
lean_object* v___x_1054_; 
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 2, v___x_1052_);
lean_ctor_set(v___x_1037_, 0, v___x_1050_);
v___x_1054_ = v___x_1037_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v___x_1050_);
lean_ctor_set(v_reuseFailAlloc_1055_, 1, v_pos_1034_);
lean_ctor_set(v_reuseFailAlloc_1055_, 2, v___x_1052_);
lean_ctor_set(v_reuseFailAlloc_1055_, 3, v_endPos_1035_);
v___x_1054_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
return v___x_1054_;
}
}
}
}
}
}
}
else
{
lean_dec(v_x_1031_);
lean_dec(v_x_1030_);
return v_x_1029_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(lean_object* v___x_1063_, lean_object* v___x_1064_, lean_object* v___x_1065_, lean_object* v_a_1066_, lean_object* v_b_1067_){
_start:
{
lean_object* v___x_1068_; uint8_t v_decide_1069_; 
v___x_1068_ = lean_nat_sub(v___x_1063_, v___x_1064_);
v_decide_1069_ = lean_nat_dec_eq(v_a_1066_, v___x_1068_);
lean_dec(v___x_1068_);
if (v_decide_1069_ == 0)
{
uint32_t v___x_1070_; lean_object* v___x_1071_; uint32_t v___x_1072_; uint8_t v___x_1073_; 
v___x_1070_ = 10;
v___x_1071_ = lean_nat_add(v___x_1064_, v_a_1066_);
v___x_1072_ = lean_string_utf8_get_fast(v___x_1065_, v___x_1071_);
v___x_1073_ = lean_uint32_dec_eq(v___x_1072_, v___x_1070_);
if (v___x_1073_ == 0)
{
lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
lean_dec(v_a_1066_);
v___x_1074_ = lean_box(0);
v___x_1075_ = lean_string_utf8_next_fast(v___x_1065_, v___x_1071_);
lean_dec(v___x_1071_);
v___x_1076_ = lean_nat_sub(v___x_1075_, v___x_1064_);
v_a_1066_ = v___x_1076_;
v_b_1067_ = v___x_1074_;
goto _start;
}
else
{
lean_object* v___x_1078_; 
lean_dec(v___x_1071_);
v___x_1078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1078_, 0, v_a_1066_);
return v___x_1078_;
}
}
else
{
lean_dec(v_a_1066_);
lean_inc(v_b_1067_);
return v_b_1067_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg___boxed(lean_object* v___x_1079_, lean_object* v___x_1080_, lean_object* v___x_1081_, lean_object* v_a_1082_, lean_object* v_b_1083_){
_start:
{
lean_object* v_res_1084_; 
v_res_1084_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(v___x_1079_, v___x_1080_, v___x_1081_, v_a_1082_, v_b_1083_);
lean_dec(v_b_1083_);
lean_dec_ref(v___x_1081_);
lean_dec(v___x_1080_);
lean_dec(v___x_1079_);
return v_res_1084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(lean_object* v_trail_1085_){
_start:
{
lean_object* v_str_1086_; lean_object* v_startPos_1087_; lean_object* v_stopPos_1088_; uint8_t v___x_1092_; 
v_str_1086_ = lean_ctor_get(v_trail_1085_, 0);
v_startPos_1087_ = lean_ctor_get(v_trail_1085_, 1);
v_stopPos_1088_ = lean_ctor_get(v_trail_1085_, 2);
v___x_1092_ = lean_string_is_valid_pos(v_str_1086_, v_startPos_1087_);
if (v___x_1092_ == 0)
{
goto v___jp_1089_;
}
else
{
uint8_t v___x_1093_; 
v___x_1093_ = lean_string_is_valid_pos(v_str_1086_, v_stopPos_1088_);
if (v___x_1093_ == 0)
{
goto v___jp_1089_;
}
else
{
uint8_t v___x_1094_; 
v___x_1094_ = lean_nat_dec_le(v_startPos_1087_, v_stopPos_1088_);
if (v___x_1094_ == 0)
{
goto v___jp_1089_;
}
else
{
lean_object* v_searcher_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
v_searcher_1095_ = lean_unsigned_to_nat(0u);
v___x_1096_ = lean_box(0);
v___x_1097_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(v_stopPos_1088_, v_startPos_1087_, v_str_1086_, v_searcher_1095_, v___x_1096_);
if (lean_obj_tag(v___x_1097_) == 0)
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1098_ = lean_nat_sub(v_stopPos_1088_, v_startPos_1087_);
v___x_1099_ = lean_nat_add(v_startPos_1087_, v___x_1098_);
lean_dec(v___x_1098_);
return v___x_1099_;
}
else
{
lean_object* v_val_1100_; lean_object* v___x_1101_; 
v_val_1100_ = lean_ctor_get(v___x_1097_, 0);
lean_inc(v_val_1100_);
lean_dec_ref_known(v___x_1097_, 1);
v___x_1101_ = lean_nat_add(v_startPos_1087_, v_val_1100_);
lean_dec(v_val_1100_);
return v___x_1101_;
}
}
}
}
v___jp_1089_:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1090_ = lean_nat_sub(v_stopPos_1088_, v_startPos_1087_);
v___x_1091_ = lean_nat_add(v_startPos_1087_, v___x_1090_);
lean_dec(v___x_1090_);
return v___x_1091_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop___boxed(lean_object* v_trail_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trail_1102_);
lean_dec_ref(v_trail_1102_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0(lean_object* v___x_1104_, lean_object* v___x_1105_, lean_object* v___x_1106_, lean_object* v___x_1107_, lean_object* v_inst_1108_, lean_object* v_R_1109_, lean_object* v_a_1110_, lean_object* v_b_1111_, lean_object* v_c_1112_){
_start:
{
lean_object* v___x_1113_; 
v___x_1113_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(v___x_1104_, v___x_1105_, v___x_1107_, v_a_1110_, v_b_1111_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___boxed(lean_object* v___x_1114_, lean_object* v___x_1115_, lean_object* v___x_1116_, lean_object* v___x_1117_, lean_object* v_inst_1118_, lean_object* v_R_1119_, lean_object* v_a_1120_, lean_object* v_b_1121_, lean_object* v_c_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0(v___x_1114_, v___x_1115_, v___x_1116_, v___x_1117_, v_inst_1118_, v_R_1119_, v_a_1120_, v_b_1121_, v_c_1122_);
lean_dec(v_b_1121_);
lean_dec_ref(v___x_1117_);
lean_dec_ref(v___x_1116_);
lean_dec(v___x_1115_);
lean_dec(v___x_1114_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_updateLeadingAux(lean_object* v_x_1124_, lean_object* v_a_1125_){
_start:
{
lean_object* v___y_1127_; 
switch(lean_obj_tag(v_x_1124_))
{
case 2:
{
lean_object* v_info_1130_; 
v_info_1130_ = lean_ctor_get(v_x_1124_, 0);
lean_inc(v_info_1130_);
if (lean_obj_tag(v_info_1130_) == 0)
{
lean_object* v_val_1131_; lean_object* v___x_1133_; uint8_t v_isShared_1134_; uint8_t v_isSharedCheck_1143_; 
v_val_1131_ = lean_ctor_get(v_x_1124_, 1);
v_isSharedCheck_1143_ = !lean_is_exclusive(v_x_1124_);
if (v_isSharedCheck_1143_ == 0)
{
lean_object* v_unused_1144_; 
v_unused_1144_ = lean_ctor_get(v_x_1124_, 0);
lean_dec(v_unused_1144_);
v___x_1133_ = v_x_1124_;
v_isShared_1134_ = v_isSharedCheck_1143_;
goto v_resetjp_1132_;
}
else
{
lean_inc(v_val_1131_);
lean_dec(v_x_1124_);
v___x_1133_ = lean_box(0);
v_isShared_1134_ = v_isSharedCheck_1143_;
goto v_resetjp_1132_;
}
v_resetjp_1132_:
{
lean_object* v_trailing_1135_; lean_object* v_trailStop_1136_; lean_object* v___x_1137_; lean_object* v___x_1139_; 
v_trailing_1135_ = lean_ctor_get(v_info_1130_, 2);
v_trailStop_1136_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1135_);
lean_inc(v_trailStop_1136_);
v___x_1137_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1130_, v_a_1125_, v_trailStop_1136_);
if (v_isShared_1134_ == 0)
{
lean_ctor_set(v___x_1133_, 0, v___x_1137_);
v___x_1139_ = v___x_1133_;
goto v_reusejp_1138_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v___x_1137_);
lean_ctor_set(v_reuseFailAlloc_1142_, 1, v_val_1131_);
v___x_1139_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1138_;
}
v_reusejp_1138_:
{
lean_object* v___x_1140_; lean_object* v___x_1141_; 
v___x_1140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1139_);
v___x_1141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1140_);
lean_ctor_set(v___x_1141_, 1, v_trailStop_1136_);
return v___x_1141_;
}
}
}
else
{
lean_dec_ref_known(v_x_1124_, 2);
lean_dec(v_info_1130_);
v___y_1127_ = v_a_1125_;
goto v___jp_1126_;
}
}
case 3:
{
lean_object* v_info_1145_; 
v_info_1145_ = lean_ctor_get(v_x_1124_, 0);
lean_inc(v_info_1145_);
if (lean_obj_tag(v_info_1145_) == 0)
{
lean_object* v_rawVal_1146_; lean_object* v_val_1147_; lean_object* v_preresolved_1148_; lean_object* v___x_1150_; uint8_t v_isShared_1151_; uint8_t v_isSharedCheck_1160_; 
v_rawVal_1146_ = lean_ctor_get(v_x_1124_, 1);
v_val_1147_ = lean_ctor_get(v_x_1124_, 2);
v_preresolved_1148_ = lean_ctor_get(v_x_1124_, 3);
v_isSharedCheck_1160_ = !lean_is_exclusive(v_x_1124_);
if (v_isSharedCheck_1160_ == 0)
{
lean_object* v_unused_1161_; 
v_unused_1161_ = lean_ctor_get(v_x_1124_, 0);
lean_dec(v_unused_1161_);
v___x_1150_ = v_x_1124_;
v_isShared_1151_ = v_isSharedCheck_1160_;
goto v_resetjp_1149_;
}
else
{
lean_inc(v_preresolved_1148_);
lean_inc(v_val_1147_);
lean_inc(v_rawVal_1146_);
lean_dec(v_x_1124_);
v___x_1150_ = lean_box(0);
v_isShared_1151_ = v_isSharedCheck_1160_;
goto v_resetjp_1149_;
}
v_resetjp_1149_:
{
lean_object* v_trailing_1152_; lean_object* v_trailStop_1153_; lean_object* v___x_1154_; lean_object* v___x_1156_; 
v_trailing_1152_ = lean_ctor_get(v_info_1145_, 2);
v_trailStop_1153_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1152_);
lean_inc(v_trailStop_1153_);
v___x_1154_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1145_, v_a_1125_, v_trailStop_1153_);
if (v_isShared_1151_ == 0)
{
lean_ctor_set(v___x_1150_, 0, v___x_1154_);
v___x_1156_ = v___x_1150_;
goto v_reusejp_1155_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v___x_1154_);
lean_ctor_set(v_reuseFailAlloc_1159_, 1, v_rawVal_1146_);
lean_ctor_set(v_reuseFailAlloc_1159_, 2, v_val_1147_);
lean_ctor_set(v_reuseFailAlloc_1159_, 3, v_preresolved_1148_);
v___x_1156_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1155_;
}
v_reusejp_1155_:
{
lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
v___x_1158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1157_);
lean_ctor_set(v___x_1158_, 1, v_trailStop_1153_);
return v___x_1158_;
}
}
}
else
{
lean_dec_ref_known(v_x_1124_, 4);
lean_dec(v_info_1145_);
v___y_1127_ = v_a_1125_;
goto v___jp_1126_;
}
}
default: 
{
lean_dec(v_x_1124_);
v___y_1127_ = v_a_1125_;
goto v___jp_1126_;
}
}
v___jp_1126_:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1128_ = lean_box(0);
v___x_1129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1129_, 0, v___x_1128_);
lean_ctor_set(v___x_1129_, 1, v___y_1127_);
return v___x_1129_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0___lam__0(lean_object* v___y_1162_, lean_object* v___y_1163_){
_start:
{
switch(lean_obj_tag(v___y_1162_))
{
case 2:
{
lean_object* v_info_1167_; 
v_info_1167_ = lean_ctor_get(v___y_1162_, 0);
lean_inc(v_info_1167_);
if (lean_obj_tag(v_info_1167_) == 0)
{
lean_object* v_val_1168_; lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1180_; 
v_val_1168_ = lean_ctor_get(v___y_1162_, 1);
v_isSharedCheck_1180_ = !lean_is_exclusive(v___y_1162_);
if (v_isSharedCheck_1180_ == 0)
{
lean_object* v_unused_1181_; 
v_unused_1181_ = lean_ctor_get(v___y_1162_, 0);
lean_dec(v_unused_1181_);
v___x_1170_ = v___y_1162_;
v_isShared_1171_ = v_isSharedCheck_1180_;
goto v_resetjp_1169_;
}
else
{
lean_inc(v_val_1168_);
lean_dec(v___y_1162_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1180_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
lean_object* v_trailing_1172_; lean_object* v_trailStop_1173_; lean_object* v___x_1174_; lean_object* v___x_1176_; 
v_trailing_1172_ = lean_ctor_get(v_info_1167_, 2);
v_trailStop_1173_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1172_);
lean_inc(v_trailStop_1173_);
v___x_1174_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1167_, v___y_1163_, v_trailStop_1173_);
if (v_isShared_1171_ == 0)
{
lean_ctor_set(v___x_1170_, 0, v___x_1174_);
v___x_1176_ = v___x_1170_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___x_1174_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v_val_1168_);
v___x_1176_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1176_);
v___x_1178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1178_, 0, v___x_1177_);
lean_ctor_set(v___x_1178_, 1, v_trailStop_1173_);
return v___x_1178_;
}
}
}
else
{
lean_dec_ref_known(v___y_1162_, 2);
lean_dec(v_info_1167_);
goto v___jp_1164_;
}
}
case 3:
{
lean_object* v_info_1182_; 
v_info_1182_ = lean_ctor_get(v___y_1162_, 0);
lean_inc(v_info_1182_);
if (lean_obj_tag(v_info_1182_) == 0)
{
lean_object* v_rawVal_1183_; lean_object* v_val_1184_; lean_object* v_preresolved_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1197_; 
v_rawVal_1183_ = lean_ctor_get(v___y_1162_, 1);
v_val_1184_ = lean_ctor_get(v___y_1162_, 2);
v_preresolved_1185_ = lean_ctor_get(v___y_1162_, 3);
v_isSharedCheck_1197_ = !lean_is_exclusive(v___y_1162_);
if (v_isSharedCheck_1197_ == 0)
{
lean_object* v_unused_1198_; 
v_unused_1198_ = lean_ctor_get(v___y_1162_, 0);
lean_dec(v_unused_1198_);
v___x_1187_ = v___y_1162_;
v_isShared_1188_ = v_isSharedCheck_1197_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_preresolved_1185_);
lean_inc(v_val_1184_);
lean_inc(v_rawVal_1183_);
lean_dec(v___y_1162_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1197_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v_trailing_1189_; lean_object* v_trailStop_1190_; lean_object* v___x_1191_; lean_object* v___x_1193_; 
v_trailing_1189_ = lean_ctor_get(v_info_1182_, 2);
v_trailStop_1190_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1189_);
lean_inc(v_trailStop_1190_);
v___x_1191_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1182_, v___y_1163_, v_trailStop_1190_);
if (v_isShared_1188_ == 0)
{
lean_ctor_set(v___x_1187_, 0, v___x_1191_);
v___x_1193_ = v___x_1187_;
goto v_reusejp_1192_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v___x_1191_);
lean_ctor_set(v_reuseFailAlloc_1196_, 1, v_rawVal_1183_);
lean_ctor_set(v_reuseFailAlloc_1196_, 2, v_val_1184_);
lean_ctor_set(v_reuseFailAlloc_1196_, 3, v_preresolved_1185_);
v___x_1193_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1192_;
}
v_reusejp_1192_:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; 
v___x_1194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1193_);
v___x_1195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1194_);
lean_ctor_set(v___x_1195_, 1, v_trailStop_1190_);
return v___x_1195_;
}
}
}
else
{
lean_dec(v_info_1182_);
lean_dec_ref_known(v___y_1162_, 4);
goto v___jp_1164_;
}
}
default: 
{
lean_dec(v___y_1162_);
goto v___jp_1164_;
}
}
v___jp_1164_:
{
lean_object* v___x_1165_; lean_object* v___x_1166_; 
v___x_1165_ = lean_box(0);
v___x_1166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1166_, 0, v___x_1165_);
lean_ctor_set(v___x_1166_, 1, v___y_1163_);
return v___x_1166_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0(lean_object* v_x_1199_, lean_object* v___y_1200_){
_start:
{
if (lean_obj_tag(v_x_1199_) == 1)
{
lean_object* v_info_1201_; lean_object* v_kind_1202_; lean_object* v_args_1203_; lean_object* v___x_1204_; lean_object* v_fst_1205_; 
v_info_1201_ = lean_ctor_get(v_x_1199_, 0);
lean_inc(v_info_1201_);
v_kind_1202_ = lean_ctor_get(v_x_1199_, 1);
lean_inc(v_kind_1202_);
v_args_1203_ = lean_ctor_get(v_x_1199_, 2);
lean_inc_ref(v_args_1203_);
v___x_1204_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0___lam__0(v_x_1199_, v___y_1200_);
v_fst_1205_ = lean_ctor_get(v___x_1204_, 0);
if (lean_obj_tag(v_fst_1205_) == 0)
{
lean_object* v_snd_1206_; size_t v_sz_1207_; size_t v___x_1208_; lean_object* v___x_1209_; lean_object* v_fst_1210_; lean_object* v_snd_1211_; lean_object* v___x_1213_; uint8_t v_isShared_1214_; uint8_t v_isSharedCheck_1219_; 
v_snd_1206_ = lean_ctor_get(v___x_1204_, 1);
lean_inc(v_snd_1206_);
lean_dec_ref(v___x_1204_);
v_sz_1207_ = lean_array_size(v_args_1203_);
v___x_1208_ = ((size_t)0ULL);
v___x_1209_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0(v_sz_1207_, v___x_1208_, v_args_1203_, v_snd_1206_);
v_fst_1210_ = lean_ctor_get(v___x_1209_, 0);
v_snd_1211_ = lean_ctor_get(v___x_1209_, 1);
v_isSharedCheck_1219_ = !lean_is_exclusive(v___x_1209_);
if (v_isSharedCheck_1219_ == 0)
{
v___x_1213_ = v___x_1209_;
v_isShared_1214_ = v_isSharedCheck_1219_;
goto v_resetjp_1212_;
}
else
{
lean_inc(v_snd_1211_);
lean_inc(v_fst_1210_);
lean_dec(v___x_1209_);
v___x_1213_ = lean_box(0);
v_isShared_1214_ = v_isSharedCheck_1219_;
goto v_resetjp_1212_;
}
v_resetjp_1212_:
{
lean_object* v___x_1215_; lean_object* v___x_1217_; 
v___x_1215_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1215_, 0, v_info_1201_);
lean_ctor_set(v___x_1215_, 1, v_kind_1202_);
lean_ctor_set(v___x_1215_, 2, v_fst_1210_);
if (v_isShared_1214_ == 0)
{
lean_ctor_set(v___x_1213_, 0, v___x_1215_);
v___x_1217_ = v___x_1213_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v___x_1215_);
lean_ctor_set(v_reuseFailAlloc_1218_, 1, v_snd_1211_);
v___x_1217_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
return v___x_1217_;
}
}
}
else
{
lean_object* v_snd_1220_; lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1228_; 
lean_inc_ref(v_fst_1205_);
lean_dec_ref(v_args_1203_);
lean_dec(v_kind_1202_);
lean_dec(v_info_1201_);
v_snd_1220_ = lean_ctor_get(v___x_1204_, 1);
v_isSharedCheck_1228_ = !lean_is_exclusive(v___x_1204_);
if (v_isSharedCheck_1228_ == 0)
{
lean_object* v_unused_1229_; 
v_unused_1229_ = lean_ctor_get(v___x_1204_, 0);
lean_dec(v_unused_1229_);
v___x_1222_ = v___x_1204_;
v_isShared_1223_ = v_isSharedCheck_1228_;
goto v_resetjp_1221_;
}
else
{
lean_inc(v_snd_1220_);
lean_dec(v___x_1204_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1228_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
lean_object* v_val_1224_; lean_object* v___x_1226_; 
v_val_1224_ = lean_ctor_get(v_fst_1205_, 0);
lean_inc(v_val_1224_);
lean_dec_ref_known(v_fst_1205_, 1);
if (v_isShared_1223_ == 0)
{
lean_ctor_set(v___x_1222_, 0, v_val_1224_);
v___x_1226_ = v___x_1222_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v_val_1224_);
lean_ctor_set(v_reuseFailAlloc_1227_, 1, v_snd_1220_);
v___x_1226_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
return v___x_1226_;
}
}
}
}
else
{
lean_object* v___x_1230_; lean_object* v_fst_1231_; 
lean_inc(v_x_1199_);
v___x_1230_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0___lam__0(v_x_1199_, v___y_1200_);
v_fst_1231_ = lean_ctor_get(v___x_1230_, 0);
if (lean_obj_tag(v_fst_1231_) == 0)
{
lean_object* v_snd_1232_; lean_object* v___x_1234_; uint8_t v_isShared_1235_; uint8_t v_isSharedCheck_1239_; 
v_snd_1232_ = lean_ctor_get(v___x_1230_, 1);
v_isSharedCheck_1239_ = !lean_is_exclusive(v___x_1230_);
if (v_isSharedCheck_1239_ == 0)
{
lean_object* v_unused_1240_; 
v_unused_1240_ = lean_ctor_get(v___x_1230_, 0);
lean_dec(v_unused_1240_);
v___x_1234_ = v___x_1230_;
v_isShared_1235_ = v_isSharedCheck_1239_;
goto v_resetjp_1233_;
}
else
{
lean_inc(v_snd_1232_);
lean_dec(v___x_1230_);
v___x_1234_ = lean_box(0);
v_isShared_1235_ = v_isSharedCheck_1239_;
goto v_resetjp_1233_;
}
v_resetjp_1233_:
{
lean_object* v___x_1237_; 
if (v_isShared_1235_ == 0)
{
lean_ctor_set(v___x_1234_, 0, v_x_1199_);
v___x_1237_ = v___x_1234_;
goto v_reusejp_1236_;
}
else
{
lean_object* v_reuseFailAlloc_1238_; 
v_reuseFailAlloc_1238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1238_, 0, v_x_1199_);
lean_ctor_set(v_reuseFailAlloc_1238_, 1, v_snd_1232_);
v___x_1237_ = v_reuseFailAlloc_1238_;
goto v_reusejp_1236_;
}
v_reusejp_1236_:
{
return v___x_1237_;
}
}
}
else
{
lean_object* v_snd_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1249_; 
lean_inc_ref(v_fst_1231_);
lean_dec(v_x_1199_);
v_snd_1241_ = lean_ctor_get(v___x_1230_, 1);
v_isSharedCheck_1249_ = !lean_is_exclusive(v___x_1230_);
if (v_isSharedCheck_1249_ == 0)
{
lean_object* v_unused_1250_; 
v_unused_1250_ = lean_ctor_get(v___x_1230_, 0);
lean_dec(v_unused_1250_);
v___x_1243_ = v___x_1230_;
v_isShared_1244_ = v_isSharedCheck_1249_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_snd_1241_);
lean_dec(v___x_1230_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1249_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
lean_object* v_val_1245_; lean_object* v___x_1247_; 
v_val_1245_ = lean_ctor_get(v_fst_1231_, 0);
lean_inc(v_val_1245_);
lean_dec_ref_known(v_fst_1231_, 1);
if (v_isShared_1244_ == 0)
{
lean_ctor_set(v___x_1243_, 0, v_val_1245_);
v___x_1247_ = v___x_1243_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v_val_1245_);
lean_ctor_set(v_reuseFailAlloc_1248_, 1, v_snd_1241_);
v___x_1247_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
return v___x_1247_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0(size_t v_sz_1251_, size_t v_i_1252_, lean_object* v_bs_1253_, lean_object* v___y_1254_){
_start:
{
uint8_t v___x_1255_; 
v___x_1255_ = lean_usize_dec_lt(v_i_1252_, v_sz_1251_);
if (v___x_1255_ == 0)
{
lean_object* v___x_1256_; 
v___x_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1256_, 0, v_bs_1253_);
lean_ctor_set(v___x_1256_, 1, v___y_1254_);
return v___x_1256_;
}
else
{
lean_object* v_v_1257_; lean_object* v___x_1258_; lean_object* v_fst_1259_; lean_object* v_snd_1260_; lean_object* v___x_1261_; lean_object* v_bs_x27_1262_; size_t v___x_1263_; size_t v___x_1264_; lean_object* v___x_1265_; 
v_v_1257_ = lean_array_uget_borrowed(v_bs_1253_, v_i_1252_);
lean_inc(v_v_1257_);
v___x_1258_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0(v_v_1257_, v___y_1254_);
v_fst_1259_ = lean_ctor_get(v___x_1258_, 0);
lean_inc(v_fst_1259_);
v_snd_1260_ = lean_ctor_get(v___x_1258_, 1);
lean_inc(v_snd_1260_);
lean_dec_ref(v___x_1258_);
v___x_1261_ = lean_unsigned_to_nat(0u);
v_bs_x27_1262_ = lean_array_uset(v_bs_1253_, v_i_1252_, v___x_1261_);
v___x_1263_ = ((size_t)1ULL);
v___x_1264_ = lean_usize_add(v_i_1252_, v___x_1263_);
v___x_1265_ = lean_array_uset(v_bs_x27_1262_, v_i_1252_, v_fst_1259_);
v_i_1252_ = v___x_1264_;
v_bs_1253_ = v___x_1265_;
v___y_1254_ = v_snd_1260_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0___boxed(lean_object* v_sz_1267_, lean_object* v_i_1268_, lean_object* v_bs_1269_, lean_object* v___y_1270_){
_start:
{
size_t v_sz_boxed_1271_; size_t v_i_boxed_1272_; lean_object* v_res_1273_; 
v_sz_boxed_1271_ = lean_unbox_usize(v_sz_1267_);
lean_dec(v_sz_1267_);
v_i_boxed_1272_ = lean_unbox_usize(v_i_1268_);
lean_dec(v_i_1268_);
v_res_1273_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0(v_sz_boxed_1271_, v_i_boxed_1272_, v_bs_1269_, v___y_1270_);
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_updateLeading(lean_object* v_stx_1274_){
_start:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v_fst_1277_; 
v___x_1275_ = lean_unsigned_to_nat(0u);
v___x_1276_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0(v_stx_1274_, v___x_1275_);
v_fst_1277_ = lean_ctor_get(v___x_1276_, 0);
lean_inc(v_fst_1277_);
lean_dec_ref(v___x_1276_);
return v_fst_1277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_updateTrailing(lean_object* v_trailing_1278_, lean_object* v_x_1279_){
_start:
{
switch(lean_obj_tag(v_x_1279_))
{
case 2:
{
lean_object* v_info_1280_; lean_object* v_val_1281_; lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1289_; 
v_info_1280_ = lean_ctor_get(v_x_1279_, 0);
v_val_1281_ = lean_ctor_get(v_x_1279_, 1);
v_isSharedCheck_1289_ = !lean_is_exclusive(v_x_1279_);
if (v_isSharedCheck_1289_ == 0)
{
v___x_1283_ = v_x_1279_;
v_isShared_1284_ = v_isSharedCheck_1289_;
goto v_resetjp_1282_;
}
else
{
lean_inc(v_val_1281_);
lean_inc(v_info_1280_);
lean_dec(v_x_1279_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1289_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
lean_object* v___x_1285_; lean_object* v___x_1287_; 
v___x_1285_ = l_Lean_SourceInfo_updateTrailing(v_trailing_1278_, v_info_1280_);
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 0, v___x_1285_);
v___x_1287_ = v___x_1283_;
goto v_reusejp_1286_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v___x_1285_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_val_1281_);
v___x_1287_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1286_;
}
v_reusejp_1286_:
{
return v___x_1287_;
}
}
}
case 3:
{
lean_object* v_info_1290_; lean_object* v_rawVal_1291_; lean_object* v_val_1292_; lean_object* v_preresolved_1293_; lean_object* v___x_1295_; uint8_t v_isShared_1296_; uint8_t v_isSharedCheck_1301_; 
v_info_1290_ = lean_ctor_get(v_x_1279_, 0);
v_rawVal_1291_ = lean_ctor_get(v_x_1279_, 1);
v_val_1292_ = lean_ctor_get(v_x_1279_, 2);
v_preresolved_1293_ = lean_ctor_get(v_x_1279_, 3);
v_isSharedCheck_1301_ = !lean_is_exclusive(v_x_1279_);
if (v_isSharedCheck_1301_ == 0)
{
v___x_1295_ = v_x_1279_;
v_isShared_1296_ = v_isSharedCheck_1301_;
goto v_resetjp_1294_;
}
else
{
lean_inc(v_preresolved_1293_);
lean_inc(v_val_1292_);
lean_inc(v_rawVal_1291_);
lean_inc(v_info_1290_);
lean_dec(v_x_1279_);
v___x_1295_ = lean_box(0);
v_isShared_1296_ = v_isSharedCheck_1301_;
goto v_resetjp_1294_;
}
v_resetjp_1294_:
{
lean_object* v___x_1297_; lean_object* v___x_1299_; 
v___x_1297_ = l_Lean_SourceInfo_updateTrailing(v_trailing_1278_, v_info_1290_);
if (v_isShared_1296_ == 0)
{
lean_ctor_set(v___x_1295_, 0, v___x_1297_);
v___x_1299_ = v___x_1295_;
goto v_reusejp_1298_;
}
else
{
lean_object* v_reuseFailAlloc_1300_; 
v_reuseFailAlloc_1300_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1300_, 0, v___x_1297_);
lean_ctor_set(v_reuseFailAlloc_1300_, 1, v_rawVal_1291_);
lean_ctor_set(v_reuseFailAlloc_1300_, 2, v_val_1292_);
lean_ctor_set(v_reuseFailAlloc_1300_, 3, v_preresolved_1293_);
v___x_1299_ = v_reuseFailAlloc_1300_;
goto v_reusejp_1298_;
}
v_reusejp_1298_:
{
return v___x_1299_;
}
}
}
case 1:
{
lean_object* v_info_1302_; lean_object* v_kind_1303_; lean_object* v_args_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; uint8_t v___x_1307_; 
v_info_1302_ = lean_ctor_get(v_x_1279_, 0);
v_kind_1303_ = lean_ctor_get(v_x_1279_, 1);
v_args_1304_ = lean_ctor_get(v_x_1279_, 2);
v___x_1305_ = lean_array_get_size(v_args_1304_);
v___x_1306_ = lean_unsigned_to_nat(0u);
v___x_1307_ = lean_nat_dec_eq(v___x_1305_, v___x_1306_);
if (v___x_1307_ == 0)
{
lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1319_; 
lean_inc_ref(v_args_1304_);
lean_inc(v_kind_1303_);
lean_inc(v_info_1302_);
v_isSharedCheck_1319_ = !lean_is_exclusive(v_x_1279_);
if (v_isSharedCheck_1319_ == 0)
{
lean_object* v_unused_1320_; lean_object* v_unused_1321_; lean_object* v_unused_1322_; 
v_unused_1320_ = lean_ctor_get(v_x_1279_, 2);
lean_dec(v_unused_1320_);
v_unused_1321_ = lean_ctor_get(v_x_1279_, 1);
lean_dec(v_unused_1321_);
v_unused_1322_ = lean_ctor_get(v_x_1279_, 0);
lean_dec(v_unused_1322_);
v___x_1309_ = v_x_1279_;
v_isShared_1310_ = v_isSharedCheck_1319_;
goto v_resetjp_1308_;
}
else
{
lean_dec(v_x_1279_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1319_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v___x_1311_; lean_object* v_i_1312_; lean_object* v___x_1313_; lean_object* v_last_1314_; lean_object* v_args_1315_; lean_object* v___x_1317_; 
v___x_1311_ = lean_unsigned_to_nat(1u);
v_i_1312_ = lean_nat_sub(v___x_1305_, v___x_1311_);
v___x_1313_ = lean_array_fget_borrowed(v_args_1304_, v_i_1312_);
lean_inc(v___x_1313_);
v_last_1314_ = l_Lean_Syntax_updateTrailing(v_trailing_1278_, v___x_1313_);
v_args_1315_ = lean_array_fset(v_args_1304_, v_i_1312_, v_last_1314_);
lean_dec(v_i_1312_);
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 2, v_args_1315_);
v___x_1317_ = v___x_1309_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v_info_1302_);
lean_ctor_set(v_reuseFailAlloc_1318_, 1, v_kind_1303_);
lean_ctor_set(v_reuseFailAlloc_1318_, 2, v_args_1315_);
v___x_1317_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
return v___x_1317_;
}
}
}
else
{
lean_dec_ref(v_trailing_1278_);
return v_x_1279_;
}
}
default: 
{
lean_dec_ref(v_trailing_1278_);
return v_x_1279_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(lean_object* v_a_1323_, lean_object* v_b_1324_){
_start:
{
lean_object* v_countdown_1325_; lean_object* v_inner_1326_; lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1349_; 
v_countdown_1325_ = lean_ctor_get(v_a_1323_, 0);
v_inner_1326_ = lean_ctor_get(v_a_1323_, 1);
v_isSharedCheck_1349_ = !lean_is_exclusive(v_a_1323_);
if (v_isSharedCheck_1349_ == 0)
{
v___x_1328_ = v_a_1323_;
v_isShared_1329_ = v_isSharedCheck_1349_;
goto v_resetjp_1327_;
}
else
{
lean_inc(v_inner_1326_);
lean_inc(v_countdown_1325_);
lean_dec(v_a_1323_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1349_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
lean_object* v___x_1330_; lean_object* v_it_1332_; lean_object* v_out_1333_; uint8_t v___x_1340_; 
v___x_1330_ = lean_unsigned_to_nat(1u);
v___x_1340_ = lean_nat_dec_eq(v_countdown_1325_, v___x_1330_);
if (v___x_1340_ == 0)
{
switch(lean_obj_tag(v_inner_1326_))
{
case 0:
{
lean_del_object(v___x_1328_);
lean_dec(v_countdown_1325_);
return v_b_1324_;
}
case 1:
{
lean_object* v_pre_1341_; lean_object* v_str_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; 
v_pre_1341_ = lean_ctor_get(v_inner_1326_, 0);
lean_inc(v_pre_1341_);
v_str_1342_ = lean_ctor_get(v_inner_1326_, 1);
lean_inc_ref(v_str_1342_);
lean_dec_ref_known(v_inner_1326_, 2);
v___x_1343_ = lean_box(0);
v___x_1344_ = l_Lean_Name_str___override(v___x_1343_, v_str_1342_);
v_it_1332_ = v_pre_1341_;
v_out_1333_ = v___x_1344_;
goto v___jp_1331_;
}
default: 
{
lean_object* v_pre_1345_; lean_object* v_i_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v_pre_1345_ = lean_ctor_get(v_inner_1326_, 0);
lean_inc(v_pre_1345_);
v_i_1346_ = lean_ctor_get(v_inner_1326_, 1);
lean_inc(v_i_1346_);
lean_dec_ref_known(v_inner_1326_, 2);
v___x_1347_ = lean_box(0);
v___x_1348_ = l_Lean_Name_num___override(v___x_1347_, v_i_1346_);
v_it_1332_ = v_pre_1345_;
v_out_1333_ = v___x_1348_;
goto v___jp_1331_;
}
}
}
else
{
lean_del_object(v___x_1328_);
lean_dec(v_inner_1326_);
lean_dec(v_countdown_1325_);
return v_b_1324_;
}
v___jp_1331_:
{
lean_object* v___x_1334_; lean_object* v___x_1336_; 
v___x_1334_ = lean_nat_sub(v_countdown_1325_, v___x_1330_);
lean_dec(v_countdown_1325_);
if (v_isShared_1329_ == 0)
{
lean_ctor_set(v___x_1328_, 1, v_it_1332_);
lean_ctor_set(v___x_1328_, 0, v___x_1334_);
v___x_1336_ = v___x_1328_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v___x_1334_);
lean_ctor_set(v_reuseFailAlloc_1339_, 1, v_it_1332_);
v___x_1336_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
lean_object* v___x_1337_; 
v___x_1337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1337_, 0, v_out_1333_);
lean_ctor_set(v___x_1337_, 1, v_b_1324_);
v_a_1323_ = v___x_1336_;
v_b_1324_ = v___x_1337_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps(lean_object* v_n_1350_, lean_object* v_nFields_x3f_1351_){
_start:
{
if (lean_obj_tag(v_nFields_x3f_1351_) == 1)
{
lean_object* v_val_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
v_val_1352_ = lean_ctor_get(v_nFields_x3f_1351_, 0);
lean_inc_n(v_val_1352_, 2);
lean_dec_ref_known(v_nFields_x3f_1351_, 1);
v___x_1353_ = l_Lean_Name_dropLastComponents(v_n_1350_, v_val_1352_);
v___x_1354_ = l_Lean_Name_revIter(v_n_1350_);
lean_dec(v_n_1350_);
v___x_1355_ = lean_unsigned_to_nat(1u);
v___x_1356_ = lean_nat_add(v_val_1352_, v___x_1355_);
lean_dec(v_val_1352_);
v___x_1357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1357_, 0, v___x_1356_);
lean_ctor_set(v___x_1357_, 1, v___x_1354_);
v___x_1358_ = lean_box(0);
v___x_1359_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(v___x_1357_, v___x_1358_);
v___x_1360_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1353_);
lean_ctor_set(v___x_1360_, 1, v___x_1359_);
return v___x_1360_;
}
else
{
lean_object* v___x_1361_; 
lean_dec(v_nFields_x3f_1351_);
v___x_1361_ = l_Lean_Name_components(v_n_1350_);
return v___x_1361_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0(lean_object* v_inst_1362_, lean_object* v_R_1363_, lean_object* v_a_1364_, lean_object* v_b_1365_){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(v_a_1364_, v_b_1365_);
return v___x_1366_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_identComponents_x3f_spec__3(lean_object* v_msg_1367_){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1368_ = lean_box(0);
v___x_1369_ = lean_panic_fn_borrowed(v___x_1368_, v_msg_1367_);
return v___x_1369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents_x3f___lam__0(lean_object* v_fst_1370_, lean_object* v_snd_1371_){
_start:
{
lean_object* v___x_1372_; 
v___x_1372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1372_, 0, v_fst_1370_);
lean_ctor_set(v___x_1372_, 1, v_snd_1371_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2(lean_object* v_x_1373_, lean_object* v_x_1374_){
_start:
{
if (lean_obj_tag(v_x_1374_) == 0)
{
return v_x_1373_;
}
else
{
lean_object* v_head_1375_; lean_object* v_tail_1376_; lean_object* v_startPos_1377_; lean_object* v_stopPos_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v_head_1375_ = lean_ctor_get(v_x_1374_, 0);
v_tail_1376_ = lean_ctor_get(v_x_1374_, 1);
v_startPos_1377_ = lean_ctor_get(v_head_1375_, 1);
v_stopPos_1378_ = lean_ctor_get(v_head_1375_, 2);
v___x_1379_ = lean_nat_sub(v_stopPos_1378_, v_startPos_1377_);
v___x_1380_ = lean_nat_add(v_x_1373_, v___x_1379_);
lean_dec(v___x_1379_);
lean_dec(v_x_1373_);
v___x_1381_ = lean_unsigned_to_nat(1u);
v___x_1382_ = lean_nat_add(v___x_1380_, v___x_1381_);
lean_dec(v___x_1380_);
v_x_1373_ = v___x_1382_;
v_x_1374_ = v_tail_1376_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2___boxed(lean_object* v_x_1384_, lean_object* v_x_1385_){
_start:
{
lean_object* v_res_1386_; 
v_res_1386_ = l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2(v_x_1384_, v_x_1385_);
lean_dec(v_x_1385_);
return v_res_1386_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1(lean_object* v_rawVal_1391_, lean_object* v_pos_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_){
_start:
{
if (lean_obj_tag(v_a_1393_) == 0)
{
lean_object* v___x_1395_; 
v___x_1395_ = l_List_reverse___redArg(v_a_1394_);
return v___x_1395_;
}
else
{
lean_object* v_head_1396_; lean_object* v_tail_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1415_; 
v_head_1396_ = lean_ctor_get(v_a_1393_, 0);
v_tail_1397_ = lean_ctor_get(v_a_1393_, 1);
v_isSharedCheck_1415_ = !lean_is_exclusive(v_a_1393_);
if (v_isSharedCheck_1415_ == 0)
{
v___x_1399_ = v_a_1393_;
v_isShared_1400_ = v_isSharedCheck_1415_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_tail_1397_);
lean_inc(v_head_1396_);
lean_dec(v_a_1393_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1415_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v_stopPos_1401_; lean_object* v_startPos_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v_info_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1412_; 
v_stopPos_1401_ = lean_ctor_get(v_head_1396_, 2);
lean_inc(v_stopPos_1401_);
lean_dec(v_head_1396_);
v_startPos_1402_ = lean_ctor_get(v_rawVal_1391_, 1);
v___x_1403_ = lean_nat_sub(v_stopPos_1401_, v_startPos_1402_);
lean_dec(v_stopPos_1401_);
v___x_1404_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___x_1405_ = lean_nat_add(v___x_1403_, v_pos_1392_);
lean_dec(v___x_1403_);
v___x_1406_ = lean_unsigned_to_nat(1u);
v___x_1407_ = lean_nat_add(v___x_1406_, v___x_1405_);
v_info_1408_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_1408_, 0, v___x_1404_);
lean_ctor_set(v_info_1408_, 1, v___x_1405_);
lean_ctor_set(v_info_1408_, 2, v___x_1404_);
lean_ctor_set(v_info_1408_, 3, v___x_1407_);
v___x_1409_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__1));
v___x_1410_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1410_, 0, v_info_1408_);
lean_ctor_set(v___x_1410_, 1, v___x_1409_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 1, v_a_1394_);
lean_ctor_set(v___x_1399_, 0, v___x_1410_);
v___x_1412_ = v___x_1399_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v___x_1410_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v_a_1394_);
v___x_1412_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
v_a_1393_ = v_tail_1397_;
v_a_1394_ = v___x_1412_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___boxed(lean_object* v_rawVal_1416_, lean_object* v_pos_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_){
_start:
{
lean_object* v_res_1420_; 
v_res_1420_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1(v_rawVal_1416_, v_pos_1417_, v_a_1418_, v_a_1419_);
lean_dec(v_pos_1417_);
lean_dec_ref(v_rawVal_1416_);
return v_res_1420_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0(lean_object* v_rawVal_1421_, lean_object* v_pos_1422_, lean_object* v_trailing_1423_, lean_object* v_leading_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_){
_start:
{
if (lean_obj_tag(v_a_1425_) == 0)
{
lean_object* v___x_1427_; 
lean_dec_ref(v_leading_1424_);
lean_dec_ref(v_trailing_1423_);
v___x_1427_ = l_List_reverse___redArg(v_a_1426_);
return v___x_1427_;
}
else
{
lean_object* v_head_1428_; lean_object* v_snd_1429_; lean_object* v_tail_1430_; lean_object* v___x_1432_; uint8_t v_isShared_1433_; uint8_t v_isSharedCheck_1460_; 
v_head_1428_ = lean_ctor_get(v_a_1425_, 0);
lean_inc(v_head_1428_);
v_snd_1429_ = lean_ctor_get(v_head_1428_, 1);
lean_inc(v_snd_1429_);
v_tail_1430_ = lean_ctor_get(v_a_1425_, 1);
v_isSharedCheck_1460_ = !lean_is_exclusive(v_a_1425_);
if (v_isSharedCheck_1460_ == 0)
{
lean_object* v_unused_1461_; 
v_unused_1461_ = lean_ctor_get(v_a_1425_, 0);
lean_dec(v_unused_1461_);
v___x_1432_ = v_a_1425_;
v_isShared_1433_ = v_isSharedCheck_1460_;
goto v_resetjp_1431_;
}
else
{
lean_inc(v_tail_1430_);
lean_dec(v_a_1425_);
v___x_1432_ = lean_box(0);
v_isShared_1433_ = v_isSharedCheck_1460_;
goto v_resetjp_1431_;
}
v_resetjp_1431_:
{
lean_object* v_fst_1434_; lean_object* v_startPos_1435_; lean_object* v_stopPos_1436_; lean_object* v_startPos_1437_; lean_object* v_stopPos_1438_; lean_object* v_off_1439_; lean_object* v___y_1441_; lean_object* v___y_1442_; lean_object* v___y_1454_; lean_object* v___x_1457_; uint8_t v_decide_1458_; 
v_fst_1434_ = lean_ctor_get(v_head_1428_, 0);
lean_inc(v_fst_1434_);
lean_dec(v_head_1428_);
v_startPos_1435_ = lean_ctor_get(v_snd_1429_, 1);
v_stopPos_1436_ = lean_ctor_get(v_snd_1429_, 2);
v_startPos_1437_ = lean_ctor_get(v_rawVal_1421_, 1);
v_stopPos_1438_ = lean_ctor_get(v_rawVal_1421_, 2);
v_off_1439_ = lean_nat_sub(v_startPos_1435_, v_startPos_1437_);
v___x_1457_ = lean_unsigned_to_nat(0u);
v_decide_1458_ = lean_nat_dec_eq(v_off_1439_, v___x_1457_);
if (v_decide_1458_ == 0)
{
lean_object* v___x_1459_; 
v___x_1459_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___y_1454_ = v___x_1459_;
goto v___jp_1453_;
}
else
{
lean_inc_ref(v_leading_1424_);
v___y_1454_ = v_leading_1424_;
goto v___jp_1453_;
}
v___jp_1440_:
{
lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v_info_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1450_; 
v___x_1443_ = lean_nat_add(v_off_1439_, v_pos_1422_);
lean_dec(v_off_1439_);
v___x_1444_ = lean_nat_sub(v_stopPos_1436_, v_startPos_1435_);
v___x_1445_ = lean_nat_add(v___x_1444_, v___x_1443_);
lean_dec(v___x_1444_);
v_info_1446_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_1446_, 0, v___y_1441_);
lean_ctor_set(v_info_1446_, 1, v___x_1443_);
lean_ctor_set(v_info_1446_, 2, v___y_1442_);
lean_ctor_set(v_info_1446_, 3, v___x_1445_);
v___x_1447_ = lean_box(0);
v___x_1448_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1448_, 0, v_info_1446_);
lean_ctor_set(v___x_1448_, 1, v_snd_1429_);
lean_ctor_set(v___x_1448_, 2, v_fst_1434_);
lean_ctor_set(v___x_1448_, 3, v___x_1447_);
if (v_isShared_1433_ == 0)
{
lean_ctor_set(v___x_1432_, 1, v_a_1426_);
lean_ctor_set(v___x_1432_, 0, v___x_1448_);
v___x_1450_ = v___x_1432_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v___x_1448_);
lean_ctor_set(v_reuseFailAlloc_1452_, 1, v_a_1426_);
v___x_1450_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
v_a_1425_ = v_tail_1430_;
v_a_1426_ = v___x_1450_;
goto _start;
}
}
v___jp_1453_:
{
uint8_t v_decide_1455_; 
v_decide_1455_ = lean_nat_dec_eq(v_stopPos_1436_, v_stopPos_1438_);
if (v_decide_1455_ == 0)
{
lean_object* v___x_1456_; 
v___x_1456_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___y_1441_ = v___y_1454_;
v___y_1442_ = v___x_1456_;
goto v___jp_1440_;
}
else
{
lean_inc_ref(v_trailing_1423_);
v___y_1441_ = v___y_1454_;
v___y_1442_ = v_trailing_1423_;
goto v___jp_1440_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0___boxed(lean_object* v_rawVal_1462_, lean_object* v_pos_1463_, lean_object* v_trailing_1464_, lean_object* v_leading_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_){
_start:
{
lean_object* v_res_1468_; 
v_res_1468_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0(v_rawVal_1462_, v_pos_1463_, v_trailing_1464_, v_leading_1465_, v_a_1466_, v_a_1467_);
lean_dec(v_pos_1463_);
lean_dec_ref(v_rawVal_1462_);
return v_res_1468_;
}
}
static lean_object* _init_l_Lean_Syntax_identComponents_x3f___closed__6(void){
_start:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; 
v___x_1477_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__5));
v___x_1478_ = lean_unsigned_to_nat(9u);
v___x_1479_ = lean_unsigned_to_nat(358u);
v___x_1480_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__4));
v___x_1481_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__3));
v___x_1482_ = l_mkPanicMessageWithDecl(v___x_1481_, v___x_1480_, v___x_1479_, v___x_1478_, v___x_1477_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents_x3f(lean_object* v_stx_1483_, lean_object* v_nFields_x3f_1484_){
_start:
{
if (lean_obj_tag(v_stx_1483_) == 3)
{
lean_object* v_info_1485_; 
v_info_1485_ = lean_ctor_get(v_stx_1483_, 0);
lean_inc(v_info_1485_);
if (lean_obj_tag(v_info_1485_) == 0)
{
lean_object* v_rawVal_1486_; lean_object* v_val_1487_; lean_object* v_leading_1488_; lean_object* v_pos_1489_; lean_object* v_trailing_1490_; lean_object* v_rawComps_1491_; uint8_t v___x_1492_; 
v_rawVal_1486_ = lean_ctor_get(v_stx_1483_, 1);
lean_inc_ref_n(v_rawVal_1486_, 2);
v_val_1487_ = lean_ctor_get(v_stx_1483_, 2);
lean_inc(v_val_1487_);
lean_dec_ref_known(v_stx_1483_, 4);
v_leading_1488_ = lean_ctor_get(v_info_1485_, 0);
lean_inc_ref(v_leading_1488_);
v_pos_1489_ = lean_ctor_get(v_info_1485_, 1);
lean_inc(v_pos_1489_);
v_trailing_1490_ = lean_ctor_get(v_info_1485_, 2);
lean_inc_ref(v_trailing_1490_);
lean_dec_ref_known(v_info_1485_, 4);
v_rawComps_1491_ = l_Lean_Syntax_splitNameLit(v_rawVal_1486_);
v___x_1492_ = l_List_isEmpty___redArg(v_rawComps_1491_);
if (v___x_1492_ == 0)
{
lean_object* v___f_1493_; lean_object* v_val_1494_; lean_object* v_nameComps_1495_; lean_object* v___y_1497_; 
v___f_1493_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__0));
v_val_1494_ = l_Lean_Name_eraseMacroScopes(v_val_1487_);
lean_dec(v_val_1487_);
lean_inc(v_nFields_x3f_1484_);
v_nameComps_1495_ = l___private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps(v_val_1494_, v_nFields_x3f_1484_);
if (lean_obj_tag(v_nFields_x3f_1484_) == 1)
{
lean_object* v_val_1512_; lean_object* v_str_1513_; lean_object* v_startPos_1514_; lean_object* v_stopPos_1515_; lean_object* v___x_1516_; lean_object* v_nPrefix_1517_; lean_object* v___y_1519_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v_prefixSz_1525_; lean_object* v___x_1526_; lean_object* v_prefixSz_1527_; lean_object* v___y_1529_; uint8_t v___x_1534_; 
v_val_1512_ = lean_ctor_get(v_nFields_x3f_1484_, 0);
lean_inc(v_val_1512_);
lean_dec_ref_known(v_nFields_x3f_1484_, 1);
v_str_1513_ = lean_ctor_get(v_rawVal_1486_, 0);
v_startPos_1514_ = lean_ctor_get(v_rawVal_1486_, 1);
v_stopPos_1515_ = lean_ctor_get(v_rawVal_1486_, 2);
v___x_1516_ = l_List_lengthTR___redArg(v_rawComps_1491_);
v_nPrefix_1517_ = lean_nat_sub(v___x_1516_, v_val_1512_);
lean_dec(v_val_1512_);
lean_dec(v___x_1516_);
v___x_1522_ = lean_unsigned_to_nat(0u);
v___x_1523_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__2));
lean_inc(v_nPrefix_1517_);
lean_inc(v_rawComps_1491_);
v___x_1524_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_rawComps_1491_, v_rawComps_1491_, v_nPrefix_1517_, v___x_1523_);
v_prefixSz_1525_ = l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2(v___x_1522_, v___x_1524_);
lean_dec(v___x_1524_);
v___x_1526_ = lean_unsigned_to_nat(1u);
v_prefixSz_1527_ = lean_nat_sub(v_prefixSz_1525_, v___x_1526_);
lean_dec(v_prefixSz_1525_);
v___x_1534_ = lean_nat_dec_le(v_prefixSz_1527_, v___x_1522_);
if (v___x_1534_ == 0)
{
uint8_t v___x_1535_; 
v___x_1535_ = lean_nat_dec_le(v_stopPos_1515_, v_startPos_1514_);
if (v___x_1535_ == 0)
{
lean_inc(v_startPos_1514_);
v___y_1529_ = v_startPos_1514_;
goto v___jp_1528_;
}
else
{
lean_inc(v_stopPos_1515_);
v___y_1529_ = v_stopPos_1515_;
goto v___jp_1528_;
}
}
else
{
lean_object* v___x_1536_; 
lean_dec(v_prefixSz_1527_);
v___x_1536_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___y_1519_ = v___x_1536_;
goto v___jp_1518_;
}
v___jp_1518_:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; 
v___x_1520_ = l_List_drop___redArg(v_nPrefix_1517_, v_rawComps_1491_);
lean_dec(v_rawComps_1491_);
v___x_1521_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1521_, 0, v___y_1519_);
lean_ctor_set(v___x_1521_, 1, v___x_1520_);
v___y_1497_ = v___x_1521_;
goto v___jp_1496_;
}
v___jp_1528_:
{
lean_object* v___x_1530_; uint8_t v___x_1531_; 
v___x_1530_ = lean_nat_add(v_startPos_1514_, v_prefixSz_1527_);
lean_dec(v_prefixSz_1527_);
v___x_1531_ = lean_nat_dec_le(v_stopPos_1515_, v___x_1530_);
if (v___x_1531_ == 0)
{
lean_object* v___x_1532_; 
lean_inc_ref(v_str_1513_);
v___x_1532_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1532_, 0, v_str_1513_);
lean_ctor_set(v___x_1532_, 1, v___y_1529_);
lean_ctor_set(v___x_1532_, 2, v___x_1530_);
v___y_1519_ = v___x_1532_;
goto v___jp_1518_;
}
else
{
lean_object* v___x_1533_; 
lean_dec(v___x_1530_);
lean_inc(v_stopPos_1515_);
lean_inc_ref(v_str_1513_);
v___x_1533_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1533_, 0, v_str_1513_);
lean_ctor_set(v___x_1533_, 1, v___y_1529_);
lean_ctor_set(v___x_1533_, 2, v_stopPos_1515_);
v___y_1519_ = v___x_1533_;
goto v___jp_1518_;
}
}
}
else
{
lean_dec(v_nFields_x3f_1484_);
v___y_1497_ = v_rawComps_1491_;
goto v___jp_1496_;
}
v___jp_1496_:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; uint8_t v___x_1500_; 
v___x_1498_ = l_List_lengthTR___redArg(v_nameComps_1495_);
v___x_1499_ = l_List_lengthTR___redArg(v___y_1497_);
v___x_1500_ = lean_nat_dec_eq(v___x_1498_, v___x_1499_);
lean_dec(v___x_1499_);
lean_dec(v___x_1498_);
if (v___x_1500_ == 0)
{
lean_object* v___x_1501_; 
lean_dec(v___y_1497_);
lean_dec(v_nameComps_1495_);
lean_dec_ref(v_trailing_1490_);
lean_dec(v_pos_1489_);
lean_dec_ref(v_leading_1488_);
lean_dec_ref(v_rawVal_1486_);
v___x_1501_ = lean_box(0);
return v___x_1501_;
}
else
{
lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v_comps_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v_seps_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; 
v___x_1502_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__1));
lean_inc(v___y_1497_);
v___x_1503_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_box(0), lean_box(0), lean_box(0), v___f_1493_, v_nameComps_1495_, v___y_1497_, v___x_1502_);
v___x_1504_ = lean_box(0);
v_comps_1505_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0(v_rawVal_1486_, v_pos_1489_, v_trailing_1490_, v_leading_1488_, v___x_1503_, v___x_1504_);
v___x_1506_ = lean_array_mk(v___y_1497_);
v___x_1507_ = lean_array_pop(v___x_1506_);
v___x_1508_ = lean_array_to_list(v___x_1507_);
v_seps_1509_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1(v_rawVal_1486_, v_pos_1489_, v___x_1508_, v___x_1504_);
lean_dec(v_pos_1489_);
lean_dec_ref(v_rawVal_1486_);
v___x_1510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1510_, 0, v_comps_1505_);
lean_ctor_set(v___x_1510_, 1, v_seps_1509_);
v___x_1511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1511_, 0, v___x_1510_);
return v___x_1511_;
}
}
}
else
{
lean_object* v___x_1537_; 
lean_dec(v_rawComps_1491_);
lean_dec_ref(v_trailing_1490_);
lean_dec(v_pos_1489_);
lean_dec_ref(v_leading_1488_);
lean_dec(v_val_1487_);
lean_dec_ref(v_rawVal_1486_);
lean_dec(v_nFields_x3f_1484_);
v___x_1537_ = lean_box(0);
return v___x_1537_;
}
}
else
{
lean_object* v___x_1538_; 
lean_dec(v_info_1485_);
lean_dec_ref_known(v_stx_1483_, 4);
lean_dec(v_nFields_x3f_1484_);
v___x_1538_ = lean_box(0);
return v___x_1538_;
}
}
else
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
lean_dec(v_nFields_x3f_1484_);
lean_dec(v_stx_1483_);
v___x_1539_ = lean_obj_once(&l_Lean_Syntax_identComponents_x3f___closed__6, &l_Lean_Syntax_identComponents_x3f___closed__6_once, _init_l_Lean_Syntax_identComponents_x3f___closed__6);
v___x_1540_ = l_panic___at___00Lean_Syntax_identComponents_x3f_spec__3(v___x_1539_);
return v___x_1540_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_identComponents_nameComps(lean_object* v_n_1541_, lean_object* v_nFields_x3f_1542_){
_start:
{
if (lean_obj_tag(v_nFields_x3f_1542_) == 1)
{
lean_object* v_val_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; 
v_val_1543_ = lean_ctor_get(v_nFields_x3f_1542_, 0);
lean_inc_n(v_val_1543_, 2);
lean_dec_ref_known(v_nFields_x3f_1542_, 1);
v___x_1544_ = l_Lean_Name_dropLastComponents(v_n_1541_, v_val_1543_);
v___x_1545_ = l_Lean_Name_revIter(v_n_1541_);
lean_dec(v_n_1541_);
v___x_1546_ = lean_unsigned_to_nat(1u);
v___x_1547_ = lean_nat_add(v_val_1543_, v___x_1546_);
lean_dec(v_val_1543_);
v___x_1548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
lean_ctor_set(v___x_1548_, 1, v___x_1545_);
v___x_1549_ = lean_box(0);
v___x_1550_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(v___x_1548_, v___x_1549_);
v___x_1551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1544_);
lean_ctor_set(v___x_1551_, 1, v___x_1550_);
return v___x_1551_;
}
else
{
lean_object* v___x_1552_; 
lean_dec(v_nFields_x3f_1542_);
v___x_1552_ = l_Lean_Name_components(v_n_1541_);
return v___x_1552_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_identComponents_spec__1(lean_object* v_msg_1553_){
_start:
{
lean_object* v___x_1554_; lean_object* v___x_1555_; 
v___x_1554_ = lean_box(0);
v___x_1555_ = lean_panic_fn_borrowed(v___x_1554_, v_msg_1553_);
return v___x_1555_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_spec__0(lean_object* v_info_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_){
_start:
{
if (lean_obj_tag(v_a_1557_) == 0)
{
lean_object* v___x_1559_; 
lean_dec(v_info_1556_);
v___x_1559_ = l_List_reverse___redArg(v_a_1558_);
return v___x_1559_;
}
else
{
lean_object* v_head_1560_; lean_object* v_tail_1561_; lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1576_; 
v_head_1560_ = lean_ctor_get(v_a_1557_, 0);
v_tail_1561_ = lean_ctor_get(v_a_1557_, 1);
v_isSharedCheck_1576_ = !lean_is_exclusive(v_a_1557_);
if (v_isSharedCheck_1576_ == 0)
{
v___x_1563_ = v_a_1557_;
v_isShared_1564_ = v_isSharedCheck_1576_;
goto v_resetjp_1562_;
}
else
{
lean_inc(v_tail_1561_);
lean_inc(v_head_1560_);
lean_dec(v_a_1557_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1576_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
uint8_t v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1573_; 
v___x_1565_ = 1;
lean_inc(v_head_1560_);
v___x_1566_ = l_Lean_Name_toString(v_head_1560_, v___x_1565_);
v___x_1567_ = lean_unsigned_to_nat(0u);
v___x_1568_ = lean_string_utf8_byte_size(v___x_1566_);
v___x_1569_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1569_, 0, v___x_1566_);
lean_ctor_set(v___x_1569_, 1, v___x_1567_);
lean_ctor_set(v___x_1569_, 2, v___x_1568_);
v___x_1570_ = lean_box(0);
lean_inc(v_info_1556_);
v___x_1571_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1571_, 0, v_info_1556_);
lean_ctor_set(v___x_1571_, 1, v___x_1569_);
lean_ctor_set(v___x_1571_, 2, v_head_1560_);
lean_ctor_set(v___x_1571_, 3, v___x_1570_);
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 1, v_a_1558_);
lean_ctor_set(v___x_1563_, 0, v___x_1571_);
v___x_1573_ = v___x_1563_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v___x_1571_);
lean_ctor_set(v_reuseFailAlloc_1575_, 1, v_a_1558_);
v___x_1573_ = v_reuseFailAlloc_1575_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
v_a_1557_ = v_tail_1561_;
v_a_1558_ = v___x_1573_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_Lean_Syntax_identComponents___closed__1(void){
_start:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; 
v___x_1578_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__5));
v___x_1579_ = lean_unsigned_to_nat(9u);
v___x_1580_ = lean_unsigned_to_nat(390u);
v___x_1581_ = ((lean_object*)(l_Lean_Syntax_identComponents___closed__0));
v___x_1582_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__3));
v___x_1583_ = l_mkPanicMessageWithDecl(v___x_1582_, v___x_1581_, v___x_1580_, v___x_1579_, v___x_1578_);
return v___x_1583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents(lean_object* v_stx_1584_, lean_object* v_nFields_x3f_1585_){
_start:
{
if (lean_obj_tag(v_stx_1584_) == 3)
{
lean_object* v_info_1586_; lean_object* v_rawVal_1587_; lean_object* v_val_1588_; lean_object* v_val_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; uint8_t v___x_1592_; 
v_info_1586_ = lean_ctor_get(v_stx_1584_, 0);
lean_inc(v_info_1586_);
v_rawVal_1587_ = lean_ctor_get(v_stx_1584_, 1);
v_val_1588_ = lean_ctor_get(v_stx_1584_, 2);
v_val_1589_ = l_Lean_Name_eraseMacroScopes(v_val_1588_);
v___x_1590_ = l_Lean_Name_getNumParts(v_val_1589_);
v___x_1591_ = lean_unsigned_to_nat(1u);
v___x_1592_ = lean_nat_dec_le(v___x_1590_, v___x_1591_);
lean_dec(v___x_1590_);
if (v___x_1592_ == 0)
{
if (lean_obj_tag(v_info_1586_) == 0)
{
lean_object* v___x_1593_; 
lean_inc(v_nFields_x3f_1585_);
v___x_1593_ = l_Lean_Syntax_identComponents_x3f(v_stx_1584_, v_nFields_x3f_1585_);
if (lean_obj_tag(v___x_1593_) == 1)
{
lean_object* v_val_1594_; lean_object* v_fst_1595_; 
lean_dec_ref_known(v_info_1586_, 4);
lean_dec(v_val_1589_);
lean_dec(v_nFields_x3f_1585_);
v_val_1594_ = lean_ctor_get(v___x_1593_, 0);
lean_inc(v_val_1594_);
lean_dec_ref_known(v___x_1593_, 1);
v_fst_1595_ = lean_ctor_get(v_val_1594_, 0);
lean_inc(v_fst_1595_);
lean_dec(v_val_1594_);
return v_fst_1595_;
}
else
{
lean_object* v_nameComps_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
lean_dec(v___x_1593_);
v_nameComps_1596_ = l___private_Lean_Syntax_0__Lean_Syntax_identComponents_nameComps(v_val_1589_, v_nFields_x3f_1585_);
v___x_1597_ = lean_box(0);
v___x_1598_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_spec__0(v_info_1586_, v_nameComps_1596_, v___x_1597_);
return v___x_1598_;
}
}
else
{
lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; 
lean_dec_ref_known(v_stx_1584_, 4);
v___x_1599_ = l___private_Lean_Syntax_0__Lean_Syntax_identComponents_nameComps(v_val_1589_, v_nFields_x3f_1585_);
v___x_1600_ = lean_box(0);
v___x_1601_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_spec__0(v_info_1586_, v___x_1599_, v___x_1600_);
return v___x_1601_;
}
}
else
{
lean_object* v___x_1603_; uint8_t v_isShared_1604_; uint8_t v_isSharedCheck_1610_; 
lean_inc_ref(v_rawVal_1587_);
lean_dec(v_nFields_x3f_1585_);
v_isSharedCheck_1610_ = !lean_is_exclusive(v_stx_1584_);
if (v_isSharedCheck_1610_ == 0)
{
lean_object* v_unused_1611_; lean_object* v_unused_1612_; lean_object* v_unused_1613_; lean_object* v_unused_1614_; 
v_unused_1611_ = lean_ctor_get(v_stx_1584_, 3);
lean_dec(v_unused_1611_);
v_unused_1612_ = lean_ctor_get(v_stx_1584_, 2);
lean_dec(v_unused_1612_);
v_unused_1613_ = lean_ctor_get(v_stx_1584_, 1);
lean_dec(v_unused_1613_);
v_unused_1614_ = lean_ctor_get(v_stx_1584_, 0);
lean_dec(v_unused_1614_);
v___x_1603_ = v_stx_1584_;
v_isShared_1604_ = v_isSharedCheck_1610_;
goto v_resetjp_1602_;
}
else
{
lean_dec(v_stx_1584_);
v___x_1603_ = lean_box(0);
v_isShared_1604_ = v_isSharedCheck_1610_;
goto v_resetjp_1602_;
}
v_resetjp_1602_:
{
lean_object* v___x_1605_; lean_object* v___x_1607_; 
v___x_1605_ = lean_box(0);
if (v_isShared_1604_ == 0)
{
lean_ctor_set(v___x_1603_, 3, v___x_1605_);
lean_ctor_set(v___x_1603_, 2, v_val_1589_);
v___x_1607_ = v___x_1603_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v_info_1586_);
lean_ctor_set(v_reuseFailAlloc_1609_, 1, v_rawVal_1587_);
lean_ctor_set(v_reuseFailAlloc_1609_, 2, v_val_1589_);
lean_ctor_set(v_reuseFailAlloc_1609_, 3, v___x_1605_);
v___x_1607_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
lean_object* v___x_1608_; 
v___x_1608_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1608_, 0, v___x_1607_);
lean_ctor_set(v___x_1608_, 1, v___x_1605_);
return v___x_1608_;
}
}
}
}
else
{
lean_object* v___x_1615_; lean_object* v___x_1616_; 
lean_dec(v_nFields_x3f_1585_);
lean_dec(v_stx_1584_);
v___x_1615_ = lean_obj_once(&l_Lean_Syntax_identComponents___closed__1, &l_Lean_Syntax_identComponents___closed__1_once, _init_l_Lean_Syntax_identComponents___closed__1);
v___x_1616_ = l_panic___at___00Lean_Syntax_identComponents_spec__1(v___x_1615_);
return v___x_1616_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_topDown(lean_object* v_stx_1617_, uint8_t v_firstChoiceOnly_1618_){
_start:
{
lean_object* v___x_1619_; 
v___x_1619_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1619_, 0, v_stx_1617_);
lean_ctor_set_uint8(v___x_1619_, sizeof(void*)*1, v_firstChoiceOnly_1618_);
return v___x_1619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_topDown___boxed(lean_object* v_stx_1620_, lean_object* v_firstChoiceOnly_1621_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1622_; lean_object* v_res_1623_; 
v_firstChoiceOnly_boxed_1622_ = lean_unbox(v_firstChoiceOnly_1621_);
v_res_1623_ = l_Lean_Syntax_topDown(v_stx_1620_, v_firstChoiceOnly_boxed_1622_);
return v_res_1623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__0(lean_object* v_toPure_1624_, lean_object* v_____r_1625_, lean_object* v_b_1626_){
_start:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1627_, 0, v_b_1626_);
v___x_1628_ = lean_apply_2(v_toPure_1624_, lean_box(0), v___x_1627_);
return v___x_1628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__1(lean_object* v___f_1629_, lean_object* v_toPure_1630_, lean_object* v_____s_1631_){
_start:
{
lean_object* v_fst_1632_; 
v_fst_1632_ = lean_ctor_get(v_____s_1631_, 0);
if (lean_obj_tag(v_fst_1632_) == 0)
{
lean_object* v_snd_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
lean_dec(v_toPure_1630_);
v_snd_1633_ = lean_ctor_get(v_____s_1631_, 1);
lean_inc(v_snd_1633_);
lean_dec_ref(v_____s_1631_);
v___x_1634_ = lean_box(0);
v___x_1635_ = lean_apply_2(v___f_1629_, v___x_1634_, v_snd_1633_);
return v___x_1635_;
}
else
{
lean_object* v_val_1636_; lean_object* v___x_1637_; 
lean_inc_ref(v_fst_1632_);
lean_dec_ref(v_____s_1631_);
lean_dec(v___f_1629_);
v_val_1636_ = lean_ctor_get(v_fst_1632_, 0);
lean_inc(v_val_1636_);
lean_dec_ref_known(v_fst_1632_, 1);
v___x_1637_ = lean_apply_2(v_toPure_1630_, lean_box(0), v_val_1636_);
return v___x_1637_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__2(lean_object* v_snd_1638_, lean_object* v_toPure_1639_, lean_object* v___x_1640_, lean_object* v_____do__lift_1641_){
_start:
{
if (lean_obj_tag(v_____do__lift_1641_) == 0)
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
lean_dec(v___x_1640_);
v___x_1642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1642_, 0, v_____do__lift_1641_);
v___x_1643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1643_, 0, v___x_1642_);
lean_ctor_set(v___x_1643_, 1, v_snd_1638_);
v___x_1644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1644_, 0, v___x_1643_);
v___x_1645_ = lean_apply_2(v_toPure_1639_, lean_box(0), v___x_1644_);
return v___x_1645_;
}
else
{
lean_object* v_a_1646_; lean_object* v___x_1648_; uint8_t v_isShared_1649_; uint8_t v_isSharedCheck_1655_; 
lean_dec(v_snd_1638_);
v_a_1646_ = lean_ctor_get(v_____do__lift_1641_, 0);
v_isSharedCheck_1655_ = !lean_is_exclusive(v_____do__lift_1641_);
if (v_isSharedCheck_1655_ == 0)
{
v___x_1648_ = v_____do__lift_1641_;
v_isShared_1649_ = v_isSharedCheck_1655_;
goto v_resetjp_1647_;
}
else
{
lean_inc(v_a_1646_);
lean_dec(v_____do__lift_1641_);
v___x_1648_ = lean_box(0);
v_isShared_1649_ = v_isSharedCheck_1655_;
goto v_resetjp_1647_;
}
v_resetjp_1647_:
{
lean_object* v___x_1650_; lean_object* v___x_1652_; 
v___x_1650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1640_);
lean_ctor_set(v___x_1650_, 1, v_a_1646_);
if (v_isShared_1649_ == 0)
{
lean_ctor_set(v___x_1648_, 0, v___x_1650_);
v___x_1652_ = v___x_1648_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v___x_1650_);
v___x_1652_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
lean_object* v___x_1653_; 
v___x_1653_ = lean_apply_2(v_toPure_1639_, lean_box(0), v___x_1652_);
return v___x_1653_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3___boxed(lean_object* v_toPure_1656_, lean_object* v___x_1657_, lean_object* v_inst_1658_, lean_object* v_f_1659_, lean_object* v_firstChoiceOnly_1660_, lean_object* v_toBind_1661_, lean_object* v_a_1662_, lean_object* v_x_1663_, lean_object* v___y_1664_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1665_; lean_object* v_res_1666_; 
v_firstChoiceOnly_boxed_1665_ = lean_unbox(v_firstChoiceOnly_1660_);
v_res_1666_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3(v_toPure_1656_, v___x_1657_, v_inst_1658_, v_f_1659_, v_firstChoiceOnly_boxed_1665_, v_toBind_1661_, v_a_1662_, v_x_1663_, v___y_1664_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4(lean_object* v_toPure_1670_, lean_object* v_stx_1671_, lean_object* v_inst_1672_, lean_object* v_f_1673_, uint8_t v_firstChoiceOnly_1674_, lean_object* v_toBind_1675_, lean_object* v___f_1676_, lean_object* v___x_1677_, lean_object* v___f_1678_, lean_object* v_____do__lift_1679_){
_start:
{
if (lean_obj_tag(v_____do__lift_1679_) == 0)
{
lean_object* v___x_1680_; 
lean_dec(v___f_1678_);
lean_dec(v___f_1676_);
lean_dec(v_toBind_1675_);
lean_dec(v_f_1673_);
lean_dec_ref(v_inst_1672_);
lean_dec(v_stx_1671_);
v___x_1680_ = lean_apply_2(v_toPure_1670_, lean_box(0), v_____do__lift_1679_);
return v___x_1680_;
}
else
{
if (lean_obj_tag(v_stx_1671_) == 1)
{
lean_object* v_a_1681_; lean_object* v_kind_1682_; lean_object* v_args_1683_; 
lean_dec(v___f_1678_);
v_a_1681_ = lean_ctor_get(v_____do__lift_1679_, 0);
lean_inc(v_a_1681_);
lean_dec_ref_known(v_____do__lift_1679_, 1);
v_kind_1682_ = lean_ctor_get(v_stx_1671_, 1);
lean_inc(v_kind_1682_);
v_args_1683_ = lean_ctor_get(v_stx_1671_, 2);
lean_inc_ref(v_args_1683_);
lean_dec_ref_known(v_stx_1671_, 3);
if (v_firstChoiceOnly_1674_ == 0)
{
lean_dec(v_kind_1682_);
goto v___jp_1684_;
}
else
{
lean_object* v___x_1693_; uint8_t v___x_1694_; 
v___x_1693_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1694_ = lean_name_eq(v_kind_1682_, v___x_1693_);
lean_dec(v_kind_1682_);
if (v___x_1694_ == 0)
{
goto v___jp_1684_;
}
else
{
lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
lean_dec(v___f_1676_);
lean_dec(v_toBind_1675_);
lean_dec(v_toPure_1670_);
v___x_1695_ = lean_unsigned_to_nat(0u);
v___x_1696_ = lean_array_get(v___x_1677_, v_args_1683_, v___x_1695_);
lean_dec_ref(v_args_1683_);
v___x_1697_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1672_, v_f_1673_, v_firstChoiceOnly_1674_, v___x_1696_, v_a_1681_);
return v___x_1697_;
}
}
v___jp_1684_:
{
lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___f_1687_; lean_object* v___x_1688_; size_t v_sz_1689_; size_t v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1685_ = lean_box(0);
v___x_1686_ = lean_box(v_firstChoiceOnly_1674_);
lean_inc(v_toBind_1675_);
lean_inc_ref(v_inst_1672_);
v___f_1687_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3___boxed), 9, 6);
lean_closure_set(v___f_1687_, 0, v_toPure_1670_);
lean_closure_set(v___f_1687_, 1, v___x_1685_);
lean_closure_set(v___f_1687_, 2, v_inst_1672_);
lean_closure_set(v___f_1687_, 3, v_f_1673_);
lean_closure_set(v___f_1687_, 4, v___x_1686_);
lean_closure_set(v___f_1687_, 5, v_toBind_1675_);
v___x_1688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1688_, 0, v___x_1685_);
lean_ctor_set(v___x_1688_, 1, v_a_1681_);
v_sz_1689_ = lean_array_size(v_args_1683_);
v___x_1690_ = ((size_t)0ULL);
v___x_1691_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1672_, v_args_1683_, v___f_1687_, v_sz_1689_, v___x_1690_, v___x_1688_);
v___x_1692_ = lean_apply_4(v_toBind_1675_, lean_box(0), lean_box(0), v___x_1691_, v___f_1676_);
return v___x_1692_;
}
}
else
{
lean_object* v_a_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; 
lean_dec(v___f_1676_);
lean_dec(v_toBind_1675_);
lean_dec(v_f_1673_);
lean_dec_ref(v_inst_1672_);
lean_dec(v_stx_1671_);
lean_dec(v_toPure_1670_);
v_a_1698_ = lean_ctor_get(v_____do__lift_1679_, 0);
lean_inc(v_a_1698_);
lean_dec_ref_known(v_____do__lift_1679_, 1);
v___x_1699_ = lean_box(0);
v___x_1700_ = lean_apply_2(v___f_1678_, v___x_1699_, v_a_1698_);
return v___x_1700_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___boxed(lean_object* v_toPure_1701_, lean_object* v_stx_1702_, lean_object* v_inst_1703_, lean_object* v_f_1704_, lean_object* v_firstChoiceOnly_1705_, lean_object* v_toBind_1706_, lean_object* v___f_1707_, lean_object* v___x_1708_, lean_object* v___f_1709_, lean_object* v_____do__lift_1710_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1711_; lean_object* v_res_1712_; 
v_firstChoiceOnly_boxed_1711_ = lean_unbox(v_firstChoiceOnly_1705_);
v_res_1712_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4(v_toPure_1701_, v_stx_1702_, v_inst_1703_, v_f_1704_, v_firstChoiceOnly_boxed_1711_, v_toBind_1706_, v___f_1707_, v___x_1708_, v___f_1709_, v_____do__lift_1710_);
lean_dec(v___x_1708_);
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(lean_object* v_inst_1713_, lean_object* v_f_1714_, uint8_t v_firstChoiceOnly_1715_, lean_object* v_stx_1716_, lean_object* v_b_1717_){
_start:
{
lean_object* v_toApplicative_1718_; lean_object* v_toBind_1719_; lean_object* v_toPure_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___f_1723_; lean_object* v___f_1724_; lean_object* v___x_1725_; lean_object* v___f_1726_; lean_object* v___x_1727_; 
v_toApplicative_1718_ = lean_ctor_get(v_inst_1713_, 0);
v_toBind_1719_ = lean_ctor_get(v_inst_1713_, 1);
lean_inc_n(v_toBind_1719_, 2);
v_toPure_1720_ = lean_ctor_get(v_toApplicative_1718_, 1);
lean_inc_n(v_toPure_1720_, 3);
v___x_1721_ = lean_box(0);
lean_inc(v_f_1714_);
lean_inc(v_stx_1716_);
v___x_1722_ = lean_apply_2(v_f_1714_, v_stx_1716_, v_b_1717_);
v___f_1723_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1723_, 0, v_toPure_1720_);
lean_inc_ref(v___f_1723_);
v___f_1724_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1724_, 0, v___f_1723_);
lean_closure_set(v___f_1724_, 1, v_toPure_1720_);
v___x_1725_ = lean_box(v_firstChoiceOnly_1715_);
v___f_1726_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___boxed), 10, 9);
lean_closure_set(v___f_1726_, 0, v_toPure_1720_);
lean_closure_set(v___f_1726_, 1, v_stx_1716_);
lean_closure_set(v___f_1726_, 2, v_inst_1713_);
lean_closure_set(v___f_1726_, 3, v_f_1714_);
lean_closure_set(v___f_1726_, 4, v___x_1725_);
lean_closure_set(v___f_1726_, 5, v_toBind_1719_);
lean_closure_set(v___f_1726_, 6, v___f_1724_);
lean_closure_set(v___f_1726_, 7, v___x_1721_);
lean_closure_set(v___f_1726_, 8, v___f_1723_);
v___x_1727_ = lean_apply_4(v_toBind_1719_, lean_box(0), lean_box(0), v___x_1722_, v___f_1726_);
return v___x_1727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3(lean_object* v_toPure_1728_, lean_object* v___x_1729_, lean_object* v_inst_1730_, lean_object* v_f_1731_, uint8_t v_firstChoiceOnly_1732_, lean_object* v_toBind_1733_, lean_object* v_a_1734_, lean_object* v_x_1735_, lean_object* v___y_1736_){
_start:
{
lean_object* v_snd_1737_; lean_object* v___f_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
v_snd_1737_ = lean_ctor_get(v___y_1736_, 1);
lean_inc_n(v_snd_1737_, 2);
lean_dec_ref(v___y_1736_);
v___f_1738_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1738_, 0, v_snd_1737_);
lean_closure_set(v___f_1738_, 1, v_toPure_1728_);
lean_closure_set(v___f_1738_, 2, v___x_1729_);
v___x_1739_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1730_, v_f_1731_, v_firstChoiceOnly_1732_, v_a_1734_, v_snd_1737_);
v___x_1740_ = lean_apply_4(v_toBind_1733_, lean_box(0), lean_box(0), v___x_1739_, v___f_1738_);
return v___x_1740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___boxed(lean_object* v_inst_1741_, lean_object* v_f_1742_, lean_object* v_firstChoiceOnly_1743_, lean_object* v_stx_1744_, lean_object* v_b_1745_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1746_; lean_object* v_res_1747_; 
v_firstChoiceOnly_boxed_1746_ = lean_unbox(v_firstChoiceOnly_1743_);
v_res_1747_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1741_, v_f_1742_, v_firstChoiceOnly_boxed_1746_, v_stx_1744_, v_b_1745_);
return v_res_1747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop(lean_object* v_m_1748_, lean_object* v_inst_1749_, lean_object* v_00_u03b2_1750_, lean_object* v_f_1751_, uint8_t v_firstChoiceOnly_1752_, lean_object* v_stx_1753_, lean_object* v_b_1754_, lean_object* v_inst_1755_){
_start:
{
lean_object* v___x_1756_; 
v___x_1756_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1749_, v_f_1751_, v_firstChoiceOnly_1752_, v_stx_1753_, v_b_1754_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___boxed(lean_object* v_m_1757_, lean_object* v_inst_1758_, lean_object* v_00_u03b2_1759_, lean_object* v_f_1760_, lean_object* v_firstChoiceOnly_1761_, lean_object* v_stx_1762_, lean_object* v_b_1763_, lean_object* v_inst_1764_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1765_; lean_object* v_res_1766_; 
v_firstChoiceOnly_boxed_1765_ = lean_unbox(v_firstChoiceOnly_1761_);
v_res_1766_ = l_Lean_Syntax_instForInTopDownOfMonad_loop(v_m_1757_, v_inst_1758_, v_00_u03b2_1759_, v_f_1760_, v_firstChoiceOnly_boxed_1765_, v_stx_1762_, v_b_1763_, v_inst_1764_);
lean_dec(v_inst_1764_);
return v_res_1766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__0(lean_object* v_toPure_1767_, lean_object* v_____do__lift_1768_){
_start:
{
lean_object* v_a_1769_; lean_object* v___x_1770_; 
v_a_1769_ = lean_ctor_get(v_____do__lift_1768_, 0);
lean_inc(v_a_1769_);
lean_dec_ref(v_____do__lift_1768_);
v___x_1770_ = lean_apply_2(v_toPure_1767_, lean_box(0), v_a_1769_);
return v___x_1770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__1(lean_object* v_inst_1771_, lean_object* v_toBind_1772_, lean_object* v___f_1773_, lean_object* v_00_u03b2_1774_, lean_object* v_x_1775_, lean_object* v_init_1776_, lean_object* v_f_1777_){
_start:
{
uint8_t v_firstChoiceOnly_1778_; lean_object* v_stx_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; 
v_firstChoiceOnly_1778_ = lean_ctor_get_uint8(v_x_1775_, sizeof(void*)*1);
v_stx_1779_ = lean_ctor_get(v_x_1775_, 0);
lean_inc(v_stx_1779_);
lean_dec_ref(v_x_1775_);
v___x_1780_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1771_, v_f_1777_, v_firstChoiceOnly_1778_, v_stx_1779_, v_init_1776_);
v___x_1781_ = lean_apply_4(v_toBind_1772_, lean_box(0), lean_box(0), v___x_1780_, v___f_1773_);
return v___x_1781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg(lean_object* v_inst_1782_){
_start:
{
lean_object* v_toApplicative_1783_; lean_object* v_toBind_1784_; lean_object* v_toPure_1785_; lean_object* v___f_1786_; lean_object* v___f_1787_; 
v_toApplicative_1783_ = lean_ctor_get(v_inst_1782_, 0);
v_toBind_1784_ = lean_ctor_get(v_inst_1782_, 1);
lean_inc(v_toBind_1784_);
v_toPure_1785_ = lean_ctor_get(v_toApplicative_1783_, 1);
lean_inc(v_toPure_1785_);
v___f_1786_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1786_, 0, v_toPure_1785_);
v___f_1787_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__1), 7, 3);
lean_closure_set(v___f_1787_, 0, v_inst_1782_);
lean_closure_set(v___f_1787_, 1, v_toBind_1784_);
lean_closure_set(v___f_1787_, 2, v___f_1786_);
return v___f_1787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad(lean_object* v_m_1788_, lean_object* v_inst_1789_){
_start:
{
lean_object* v___x_1790_; 
v___x_1790_ = l_Lean_Syntax_instForInTopDownOfMonad___redArg(v_inst_1789_);
return v___x_1790_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(lean_object* v_info_1792_, lean_object* v_val_1793_){
_start:
{
if (lean_obj_tag(v_info_1792_) == 0)
{
lean_object* v_leading_1794_; lean_object* v_trailing_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
v_leading_1794_ = lean_ctor_get(v_info_1792_, 0);
lean_inc_ref(v_leading_1794_);
v_trailing_1795_ = lean_ctor_get(v_info_1792_, 2);
lean_inc_ref(v_trailing_1795_);
lean_dec_ref_known(v_info_1792_, 4);
v___x_1796_ = lean_substring_tostring(v_leading_1794_);
v___x_1797_ = lean_string_append(v___x_1796_, v_val_1793_);
v___x_1798_ = lean_substring_tostring(v_trailing_1795_);
v___x_1799_ = lean_string_append(v___x_1797_, v___x_1798_);
lean_dec_ref(v___x_1798_);
return v___x_1799_;
}
else
{
lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; 
lean_dec(v_info_1792_);
v___x_1800_ = ((lean_object*)(l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf___closed__0));
v___x_1801_ = lean_string_append(v___x_1800_, v_val_1793_);
v___x_1802_ = lean_string_append(v___x_1801_, v___x_1800_);
return v___x_1802_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf___boxed(lean_object* v_info_1803_, lean_object* v_val_1804_){
_start:
{
lean_object* v_res_1805_; 
v_res_1805_ = l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(v_info_1803_, v_val_1804_);
lean_dec_ref(v_val_1804_);
return v_res_1805_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1(uint8_t v_firstChoiceOnly_1806_, lean_object* v_as_1807_, size_t v_sz_1808_, size_t v_i_1809_, lean_object* v_b_1810_){
_start:
{
uint8_t v___x_1811_; 
v___x_1811_ = lean_usize_dec_lt(v_i_1809_, v_sz_1808_);
if (v___x_1811_ == 0)
{
lean_object* v___x_1812_; 
v___x_1812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1812_, 0, v_b_1810_);
return v___x_1812_;
}
else
{
lean_object* v_snd_1813_; lean_object* v___x_1815_; uint8_t v_isShared_1816_; uint8_t v_isSharedCheck_1840_; 
v_snd_1813_ = lean_ctor_get(v_b_1810_, 1);
v_isSharedCheck_1840_ = !lean_is_exclusive(v_b_1810_);
if (v_isSharedCheck_1840_ == 0)
{
lean_object* v_unused_1841_; 
v_unused_1841_ = lean_ctor_get(v_b_1810_, 0);
lean_dec(v_unused_1841_);
v___x_1815_ = v_b_1810_;
v_isShared_1816_ = v_isSharedCheck_1840_;
goto v_resetjp_1814_;
}
else
{
lean_inc(v_snd_1813_);
lean_dec(v_b_1810_);
v___x_1815_ = lean_box(0);
v_isShared_1816_ = v_isSharedCheck_1840_;
goto v_resetjp_1814_;
}
v_resetjp_1814_:
{
lean_object* v_a_1817_; lean_object* v___x_1818_; 
v_a_1817_ = lean_array_uget_borrowed(v_as_1807_, v_i_1809_);
lean_inc(v_snd_1813_);
lean_inc(v_a_1817_);
v___x_1818_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(v_firstChoiceOnly_1806_, v_a_1817_, v_snd_1813_);
if (lean_obj_tag(v___x_1818_) == 0)
{
lean_object* v___x_1819_; 
lean_del_object(v___x_1815_);
lean_dec(v_snd_1813_);
v___x_1819_ = lean_box(0);
return v___x_1819_;
}
else
{
lean_object* v_val_1820_; 
v_val_1820_ = lean_ctor_get(v___x_1818_, 0);
lean_inc(v_val_1820_);
if (lean_obj_tag(v_val_1820_) == 0)
{
lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1830_; 
v_isSharedCheck_1830_ = !lean_is_exclusive(v_val_1820_);
if (v_isSharedCheck_1830_ == 0)
{
lean_object* v_unused_1831_; 
v_unused_1831_ = lean_ctor_get(v_val_1820_, 0);
lean_dec(v_unused_1831_);
v___x_1822_ = v_val_1820_;
v_isShared_1823_ = v_isSharedCheck_1830_;
goto v_resetjp_1821_;
}
else
{
lean_dec(v_val_1820_);
v___x_1822_ = lean_box(0);
v_isShared_1823_ = v_isSharedCheck_1830_;
goto v_resetjp_1821_;
}
v_resetjp_1821_:
{
lean_object* v___x_1825_; 
if (v_isShared_1816_ == 0)
{
lean_ctor_set(v___x_1815_, 0, v___x_1818_);
v___x_1825_ = v___x_1815_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v___x_1818_);
lean_ctor_set(v_reuseFailAlloc_1829_, 1, v_snd_1813_);
v___x_1825_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
lean_object* v___x_1827_; 
if (v_isShared_1823_ == 0)
{
lean_ctor_set_tag(v___x_1822_, 1);
lean_ctor_set(v___x_1822_, 0, v___x_1825_);
v___x_1827_ = v___x_1822_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v___x_1825_);
v___x_1827_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
return v___x_1827_;
}
}
}
}
else
{
lean_object* v_a_1832_; lean_object* v___x_1833_; lean_object* v___x_1835_; 
lean_dec_ref_known(v___x_1818_, 1);
lean_dec(v_snd_1813_);
v_a_1832_ = lean_ctor_get(v_val_1820_, 0);
lean_inc(v_a_1832_);
lean_dec_ref_known(v_val_1820_, 1);
v___x_1833_ = lean_box(0);
if (v_isShared_1816_ == 0)
{
lean_ctor_set(v___x_1815_, 1, v_a_1832_);
lean_ctor_set(v___x_1815_, 0, v___x_1833_);
v___x_1835_ = v___x_1815_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v___x_1833_);
lean_ctor_set(v_reuseFailAlloc_1839_, 1, v_a_1832_);
v___x_1835_ = v_reuseFailAlloc_1839_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
size_t v___x_1836_; size_t v___x_1837_; 
v___x_1836_ = ((size_t)1ULL);
v___x_1837_ = lean_usize_add(v_i_1809_, v___x_1836_);
v_i_1809_ = v___x_1837_;
v_b_1810_ = v___x_1835_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(lean_object* v_val_1842_, lean_object* v_a_1843_, lean_object* v_b_1844_){
_start:
{
lean_object* v_array_1845_; lean_object* v_start_1846_; lean_object* v_stop_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1866_; 
v_array_1845_ = lean_ctor_get(v_a_1843_, 0);
v_start_1846_ = lean_ctor_get(v_a_1843_, 1);
v_stop_1847_ = lean_ctor_get(v_a_1843_, 2);
v_isSharedCheck_1866_ = !lean_is_exclusive(v_a_1843_);
if (v_isSharedCheck_1866_ == 0)
{
v___x_1849_ = v_a_1843_;
v_isShared_1850_ = v_isSharedCheck_1866_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_stop_1847_);
lean_inc(v_start_1846_);
lean_inc(v_array_1845_);
lean_dec(v_a_1843_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1866_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
uint8_t v___x_1851_; 
v___x_1851_ = lean_nat_dec_lt(v_start_1846_, v_stop_1847_);
if (v___x_1851_ == 0)
{
lean_object* v___x_1852_; 
lean_del_object(v___x_1849_);
lean_dec(v_stop_1847_);
lean_dec(v_start_1846_);
lean_dec_ref(v_array_1845_);
v___x_1852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1852_, 0, v_b_1844_);
return v___x_1852_;
}
else
{
lean_object* v___x_1853_; lean_object* v___x_1854_; 
v___x_1853_ = lean_array_fget_borrowed(v_array_1845_, v_start_1846_);
lean_inc(v___x_1853_);
v___x_1854_ = l_Lean_Syntax_reprint(v___x_1853_);
if (lean_obj_tag(v___x_1854_) == 0)
{
lean_object* v___x_1855_; 
lean_del_object(v___x_1849_);
lean_dec(v_stop_1847_);
lean_dec(v_start_1846_);
lean_dec_ref(v_array_1845_);
v___x_1855_ = lean_box(0);
return v___x_1855_;
}
else
{
lean_object* v_val_1856_; uint8_t v___x_1857_; 
v_val_1856_ = lean_ctor_get(v___x_1854_, 0);
lean_inc(v_val_1856_);
lean_dec_ref_known(v___x_1854_, 1);
v___x_1857_ = lean_string_dec_eq(v_val_1842_, v_val_1856_);
lean_dec(v_val_1856_);
if (v___x_1857_ == 0)
{
lean_object* v___x_1858_; 
lean_del_object(v___x_1849_);
lean_dec(v_stop_1847_);
lean_dec(v_start_1846_);
lean_dec_ref(v_array_1845_);
v___x_1858_ = lean_box(0);
return v___x_1858_;
}
else
{
lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1863_; 
v___x_1859_ = lean_box(0);
v___x_1860_ = lean_unsigned_to_nat(1u);
v___x_1861_ = lean_nat_add(v_start_1846_, v___x_1860_);
lean_dec(v_start_1846_);
if (v_isShared_1850_ == 0)
{
lean_ctor_set(v___x_1849_, 1, v___x_1861_);
v___x_1863_ = v___x_1849_;
goto v_reusejp_1862_;
}
else
{
lean_object* v_reuseFailAlloc_1865_; 
v_reuseFailAlloc_1865_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1865_, 0, v_array_1845_);
lean_ctor_set(v_reuseFailAlloc_1865_, 1, v___x_1861_);
lean_ctor_set(v_reuseFailAlloc_1865_, 2, v_stop_1847_);
v___x_1863_ = v_reuseFailAlloc_1865_;
goto v_reusejp_1862_;
}
v_reusejp_1862_:
{
v_a_1843_ = v___x_1863_;
v_b_1844_ = v___x_1859_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(uint8_t v_firstChoiceOnly_1867_, lean_object* v_stx_1868_, lean_object* v_b_1869_){
_start:
{
lean_object* v_b_1871_; lean_object* v___y_1875_; lean_object* v___y_1876_; lean_object* v___x_1885_; lean_object* v_a_1887_; 
v___x_1885_ = lean_box(0);
switch(lean_obj_tag(v_stx_1868_))
{
case 2:
{
lean_object* v_info_1896_; lean_object* v_val_1897_; lean_object* v___x_1898_; lean_object* v_s_1899_; 
v_info_1896_ = lean_ctor_get(v_stx_1868_, 0);
v_val_1897_ = lean_ctor_get(v_stx_1868_, 1);
lean_inc(v_info_1896_);
v___x_1898_ = l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(v_info_1896_, v_val_1897_);
v_s_1899_ = lean_string_append(v_b_1869_, v___x_1898_);
lean_dec_ref(v___x_1898_);
v_a_1887_ = v_s_1899_;
goto v___jp_1886_;
}
case 3:
{
lean_object* v_rawVal_1900_; lean_object* v_info_1901_; lean_object* v_str_1902_; lean_object* v_startPos_1903_; lean_object* v_stopPos_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v_s_1907_; 
v_rawVal_1900_ = lean_ctor_get(v_stx_1868_, 1);
v_info_1901_ = lean_ctor_get(v_stx_1868_, 0);
v_str_1902_ = lean_ctor_get(v_rawVal_1900_, 0);
v_startPos_1903_ = lean_ctor_get(v_rawVal_1900_, 1);
v_stopPos_1904_ = lean_ctor_get(v_rawVal_1900_, 2);
v___x_1905_ = lean_string_utf8_extract(v_str_1902_, v_startPos_1903_, v_stopPos_1904_);
lean_inc(v_info_1901_);
v___x_1906_ = l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(v_info_1901_, v___x_1905_);
lean_dec_ref(v___x_1905_);
v_s_1907_ = lean_string_append(v_b_1869_, v___x_1906_);
lean_dec_ref(v___x_1906_);
v_a_1887_ = v_s_1907_;
goto v___jp_1886_;
}
case 1:
{
lean_object* v_kind_1908_; lean_object* v_args_1909_; lean_object* v___x_1910_; uint8_t v___x_1911_; 
v_kind_1908_ = lean_ctor_get(v_stx_1868_, 1);
v_args_1909_ = lean_ctor_get(v_stx_1868_, 2);
v___x_1910_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1911_ = lean_name_eq(v_kind_1908_, v___x_1910_);
if (v___x_1911_ == 0)
{
v_a_1887_ = v_b_1869_;
goto v___jp_1886_;
}
else
{
lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; 
v___x_1912_ = lean_unsigned_to_nat(0u);
v___x_1913_ = lean_array_get_borrowed(v___x_1885_, v_args_1909_, v___x_1912_);
lean_inc(v___x_1913_);
v___x_1914_ = l_Lean_Syntax_reprint(v___x_1913_);
if (lean_obj_tag(v___x_1914_) == 0)
{
lean_object* v___x_1915_; 
lean_dec_ref_known(v_stx_1868_, 3);
lean_dec_ref(v_b_1869_);
v___x_1915_ = lean_box(0);
return v___x_1915_;
}
else
{
lean_object* v_val_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; 
v_val_1916_ = lean_ctor_get(v___x_1914_, 0);
lean_inc(v_val_1916_);
lean_dec_ref_known(v___x_1914_, 1);
v___x_1917_ = lean_unsigned_to_nat(1u);
v___x_1918_ = lean_array_get_size(v_args_1909_);
lean_inc_ref(v_args_1909_);
v___x_1919_ = l_Array_toSubarray___redArg(v_args_1909_, v___x_1917_, v___x_1918_);
v___x_1920_ = lean_box(0);
v___x_1921_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(v_val_1916_, v___x_1919_, v___x_1920_);
lean_dec(v_val_1916_);
if (lean_obj_tag(v___x_1921_) == 0)
{
lean_object* v___x_1922_; 
lean_dec_ref_known(v_stx_1868_, 3);
lean_dec_ref(v_b_1869_);
v___x_1922_ = lean_box(0);
return v___x_1922_;
}
else
{
lean_dec_ref_known(v___x_1921_, 1);
v_a_1887_ = v_b_1869_;
goto v___jp_1886_;
}
}
}
}
default: 
{
v_a_1887_ = v_b_1869_;
goto v___jp_1886_;
}
}
v___jp_1870_:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1872_, 0, v_b_1871_);
v___x_1873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1872_);
return v___x_1873_;
}
v___jp_1874_:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; size_t v_sz_1879_; size_t v___x_1880_; lean_object* v___x_1881_; 
v___x_1877_ = lean_box(0);
v___x_1878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1877_);
lean_ctor_set(v___x_1878_, 1, v___y_1876_);
v_sz_1879_ = lean_array_size(v___y_1875_);
v___x_1880_ = ((size_t)0ULL);
v___x_1881_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1(v_firstChoiceOnly_1867_, v___y_1875_, v_sz_1879_, v___x_1880_, v___x_1878_);
lean_dec_ref(v___y_1875_);
if (lean_obj_tag(v___x_1881_) == 0)
{
return v___x_1877_;
}
else
{
lean_object* v_val_1882_; lean_object* v_fst_1883_; 
v_val_1882_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_val_1882_);
lean_dec_ref_known(v___x_1881_, 1);
v_fst_1883_ = lean_ctor_get(v_val_1882_, 0);
if (lean_obj_tag(v_fst_1883_) == 0)
{
lean_object* v_snd_1884_; 
v_snd_1884_ = lean_ctor_get(v_val_1882_, 1);
lean_inc(v_snd_1884_);
lean_dec(v_val_1882_);
v_b_1871_ = v_snd_1884_;
goto v___jp_1870_;
}
else
{
lean_inc_ref(v_fst_1883_);
lean_dec(v_val_1882_);
return v_fst_1883_;
}
}
}
v___jp_1886_:
{
if (lean_obj_tag(v_stx_1868_) == 1)
{
if (v_firstChoiceOnly_1867_ == 0)
{
lean_object* v_args_1888_; 
v_args_1888_ = lean_ctor_get(v_stx_1868_, 2);
lean_inc_ref(v_args_1888_);
lean_dec_ref_known(v_stx_1868_, 3);
v___y_1875_ = v_args_1888_;
v___y_1876_ = v_a_1887_;
goto v___jp_1874_;
}
else
{
lean_object* v_kind_1889_; lean_object* v_args_1890_; lean_object* v___x_1891_; uint8_t v___x_1892_; 
v_kind_1889_ = lean_ctor_get(v_stx_1868_, 1);
lean_inc(v_kind_1889_);
v_args_1890_ = lean_ctor_get(v_stx_1868_, 2);
lean_inc_ref(v_args_1890_);
lean_dec_ref_known(v_stx_1868_, 3);
v___x_1891_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1892_ = lean_name_eq(v_kind_1889_, v___x_1891_);
lean_dec(v_kind_1889_);
if (v___x_1892_ == 0)
{
v___y_1875_ = v_args_1890_;
v___y_1876_ = v_a_1887_;
goto v___jp_1874_;
}
else
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
v___x_1893_ = lean_unsigned_to_nat(0u);
v___x_1894_ = lean_array_get(v___x_1885_, v_args_1890_, v___x_1893_);
lean_dec_ref(v_args_1890_);
v_stx_1868_ = v___x_1894_;
v_b_1869_ = v_a_1887_;
goto _start;
}
}
}
else
{
lean_dec(v_stx_1868_);
v_b_1871_ = v_a_1887_;
goto v___jp_1870_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_reprint(lean_object* v_stx_1923_){
_start:
{
lean_object* v_s_1924_; uint8_t v___x_1925_; lean_object* v___x_1926_; 
v_s_1924_ = ((lean_object*)(l_Lean_Syntax_getAtomVal___closed__0));
v___x_1925_ = 1;
v___x_1926_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(v___x_1925_, v_stx_1923_, v_s_1924_);
if (lean_obj_tag(v___x_1926_) == 0)
{
lean_object* v___x_1927_; 
v___x_1927_ = lean_box(0);
return v___x_1927_;
}
else
{
lean_object* v_val_1928_; lean_object* v___x_1930_; uint8_t v_isShared_1931_; uint8_t v_isSharedCheck_1936_; 
v_val_1928_ = lean_ctor_get(v___x_1926_, 0);
v_isSharedCheck_1936_ = !lean_is_exclusive(v___x_1926_);
if (v_isSharedCheck_1936_ == 0)
{
v___x_1930_ = v___x_1926_;
v_isShared_1931_ = v_isSharedCheck_1936_;
goto v_resetjp_1929_;
}
else
{
lean_inc(v_val_1928_);
lean_dec(v___x_1926_);
v___x_1930_ = lean_box(0);
v_isShared_1931_ = v_isSharedCheck_1936_;
goto v_resetjp_1929_;
}
v_resetjp_1929_:
{
lean_object* v_a_1932_; lean_object* v___x_1934_; 
v_a_1932_ = lean_ctor_get(v_val_1928_, 0);
lean_inc(v_a_1932_);
lean_dec(v_val_1928_);
if (v_isShared_1931_ == 0)
{
lean_ctor_set(v___x_1930_, 0, v_a_1932_);
v___x_1934_ = v___x_1930_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v_a_1932_);
v___x_1934_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
return v___x_1934_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg___boxed(lean_object* v_val_1937_, lean_object* v_a_1938_, lean_object* v_b_1939_){
_start:
{
lean_object* v_res_1940_; 
v_res_1940_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(v_val_1937_, v_a_1938_, v_b_1939_);
lean_dec_ref(v_val_1937_);
return v_res_1940_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1___boxed(lean_object* v_firstChoiceOnly_1941_, lean_object* v_as_1942_, lean_object* v_sz_1943_, lean_object* v_i_1944_, lean_object* v_b_1945_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1946_; size_t v_sz_boxed_1947_; size_t v_i_boxed_1948_; lean_object* v_res_1949_; 
v_firstChoiceOnly_boxed_1946_ = lean_unbox(v_firstChoiceOnly_1941_);
v_sz_boxed_1947_ = lean_unbox_usize(v_sz_1943_);
lean_dec(v_sz_1943_);
v_i_boxed_1948_ = lean_unbox_usize(v_i_1944_);
lean_dec(v_i_1944_);
v_res_1949_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1(v_firstChoiceOnly_boxed_1946_, v_as_1942_, v_sz_boxed_1947_, v_i_boxed_1948_, v_b_1945_);
lean_dec_ref(v_as_1942_);
return v_res_1949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1___boxed(lean_object* v_firstChoiceOnly_1950_, lean_object* v_stx_1951_, lean_object* v_b_1952_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1953_; lean_object* v_res_1954_; 
v_firstChoiceOnly_boxed_1953_ = lean_unbox(v_firstChoiceOnly_1950_);
v_res_1954_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(v_firstChoiceOnly_boxed_1953_, v_stx_1951_, v_b_1952_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0(lean_object* v_val_1955_, lean_object* v_inst_1956_, lean_object* v_R_1957_, lean_object* v_a_1958_, lean_object* v_b_1959_, lean_object* v_c_1960_){
_start:
{
lean_object* v___x_1961_; 
v___x_1961_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(v_val_1955_, v_a_1958_, v_b_1959_);
return v___x_1961_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___boxed(lean_object* v_val_1962_, lean_object* v_inst_1963_, lean_object* v_R_1964_, lean_object* v_a_1965_, lean_object* v_b_1966_, lean_object* v_c_1967_){
_start:
{
lean_object* v_res_1968_; 
v_res_1968_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0(v_val_1962_, v_inst_1963_, v_R_1964_, v_a_1965_, v_b_1966_, v_c_1967_);
lean_dec_ref(v_val_1962_);
return v_res_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(uint8_t v_firstChoiceOnly_1977_, lean_object* v_stx_1978_){
_start:
{
lean_object* v___x_1979_; uint8_t v___x_1980_; 
v___x_1979_ = lean_box(0);
v___x_1980_ = l_Lean_Syntax_isMissing(v_stx_1978_);
if (v___x_1980_ == 0)
{
if (lean_obj_tag(v_stx_1978_) == 1)
{
lean_object* v_kind_1981_; lean_object* v_args_1982_; 
v_kind_1981_ = lean_ctor_get(v_stx_1978_, 1);
v_args_1982_ = lean_ctor_get(v_stx_1978_, 2);
if (v_firstChoiceOnly_1977_ == 0)
{
goto v___jp_1983_;
}
else
{
lean_object* v___x_1992_; uint8_t v___x_1993_; 
v___x_1992_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1993_ = lean_name_eq(v_kind_1981_, v___x_1992_);
if (v___x_1993_ == 0)
{
goto v___jp_1983_;
}
else
{
lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; 
v___x_1994_ = lean_box(0);
v___x_1995_ = lean_unsigned_to_nat(0u);
v___x_1996_ = lean_array_get_borrowed(v___x_1994_, v_args_1982_, v___x_1995_);
v_stx_1978_ = v___x_1996_;
goto _start;
}
}
v___jp_1983_:
{
lean_object* v___x_1984_; size_t v_sz_1985_; size_t v___x_1986_; lean_object* v___x_1987_; lean_object* v_fst_1988_; 
v___x_1984_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__1));
v_sz_1985_ = lean_array_size(v_args_1982_);
v___x_1986_ = ((size_t)0ULL);
v___x_1987_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0(v_firstChoiceOnly_1977_, v_args_1982_, v_sz_1985_, v___x_1986_, v___x_1984_);
v_fst_1988_ = lean_ctor_get(v___x_1987_, 0);
if (lean_obj_tag(v_fst_1988_) == 0)
{
lean_object* v_snd_1989_; lean_object* v___x_1990_; 
v_snd_1989_ = lean_ctor_get(v___x_1987_, 1);
lean_inc(v_snd_1989_);
lean_dec_ref(v___x_1987_);
v___x_1990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1990_, 0, v_snd_1989_);
return v___x_1990_;
}
else
{
lean_object* v_val_1991_; 
lean_inc_ref(v_fst_1988_);
lean_dec_ref(v___x_1987_);
v_val_1991_ = lean_ctor_get(v_fst_1988_, 0);
lean_inc(v_val_1991_);
lean_dec_ref_known(v_fst_1988_, 1);
return v_val_1991_;
}
}
}
else
{
lean_object* v___x_1998_; 
v___x_1998_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__2));
return v___x_1998_;
}
}
else
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; 
v___x_1999_ = lean_box(v___x_1980_);
v___x_2000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2000_, 0, v___x_1999_);
v___x_2001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2001_, 0, v___x_2000_);
lean_ctor_set(v___x_2001_, 1, v___x_1979_);
v___x_2002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2002_, 0, v___x_2001_);
return v___x_2002_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0(uint8_t v_firstChoiceOnly_2003_, lean_object* v_as_2004_, size_t v_sz_2005_, size_t v_i_2006_, lean_object* v_b_2007_){
_start:
{
uint8_t v___x_2008_; 
v___x_2008_ = lean_usize_dec_lt(v_i_2006_, v_sz_2005_);
if (v___x_2008_ == 0)
{
return v_b_2007_;
}
else
{
lean_object* v_snd_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2027_; 
v_snd_2009_ = lean_ctor_get(v_b_2007_, 1);
v_isSharedCheck_2027_ = !lean_is_exclusive(v_b_2007_);
if (v_isSharedCheck_2027_ == 0)
{
lean_object* v_unused_2028_; 
v_unused_2028_ = lean_ctor_get(v_b_2007_, 0);
lean_dec(v_unused_2028_);
v___x_2011_ = v_b_2007_;
v_isShared_2012_ = v_isSharedCheck_2027_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_snd_2009_);
lean_dec(v_b_2007_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2027_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
lean_object* v_a_2013_; lean_object* v___x_2014_; 
v_a_2013_ = lean_array_uget_borrowed(v_as_2004_, v_i_2006_);
v___x_2014_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v_firstChoiceOnly_2003_, v_a_2013_);
if (lean_obj_tag(v___x_2014_) == 0)
{
lean_object* v___x_2015_; lean_object* v___x_2017_; 
v___x_2015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2014_);
if (v_isShared_2012_ == 0)
{
lean_ctor_set(v___x_2011_, 0, v___x_2015_);
v___x_2017_ = v___x_2011_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v___x_2015_);
lean_ctor_set(v_reuseFailAlloc_2018_, 1, v_snd_2009_);
v___x_2017_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
return v___x_2017_;
}
}
else
{
lean_object* v_a_2019_; lean_object* v___x_2020_; lean_object* v___x_2022_; 
lean_dec(v_snd_2009_);
v_a_2019_ = lean_ctor_get(v___x_2014_, 0);
lean_inc(v_a_2019_);
lean_dec_ref_known(v___x_2014_, 1);
v___x_2020_ = lean_box(0);
if (v_isShared_2012_ == 0)
{
lean_ctor_set(v___x_2011_, 1, v_a_2019_);
lean_ctor_set(v___x_2011_, 0, v___x_2020_);
v___x_2022_ = v___x_2011_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v___x_2020_);
lean_ctor_set(v_reuseFailAlloc_2026_, 1, v_a_2019_);
v___x_2022_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
size_t v___x_2023_; size_t v___x_2024_; 
v___x_2023_ = ((size_t)1ULL);
v___x_2024_ = lean_usize_add(v_i_2006_, v___x_2023_);
v_i_2006_ = v___x_2024_;
v_b_2007_ = v___x_2022_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0___boxed(lean_object* v_firstChoiceOnly_2029_, lean_object* v_as_2030_, lean_object* v_sz_2031_, lean_object* v_i_2032_, lean_object* v_b_2033_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_2034_; size_t v_sz_boxed_2035_; size_t v_i_boxed_2036_; lean_object* v_res_2037_; 
v_firstChoiceOnly_boxed_2034_ = lean_unbox(v_firstChoiceOnly_2029_);
v_sz_boxed_2035_ = lean_unbox_usize(v_sz_2031_);
lean_dec(v_sz_2031_);
v_i_boxed_2036_ = lean_unbox_usize(v_i_2032_);
lean_dec(v_i_2032_);
v_res_2037_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0(v_firstChoiceOnly_boxed_2034_, v_as_2030_, v_sz_boxed_2035_, v_i_boxed_2036_, v_b_2033_);
lean_dec_ref(v_as_2030_);
return v_res_2037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___boxed(lean_object* v_firstChoiceOnly_2038_, lean_object* v_stx_2039_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_2040_; lean_object* v_res_2041_; 
v_firstChoiceOnly_boxed_2040_ = lean_unbox(v_firstChoiceOnly_2038_);
v_res_2041_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v_firstChoiceOnly_boxed_2040_, v_stx_2039_);
lean_dec(v_stx_2039_);
return v_res_2041_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_hasMissing(lean_object* v_stx_2042_){
_start:
{
uint8_t v___x_2043_; lean_object* v___y_2045_; lean_object* v___x_2049_; lean_object* v_a_2050_; 
v___x_2043_ = 0;
v___x_2049_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v___x_2043_, v_stx_2042_);
v_a_2050_ = lean_ctor_get(v___x_2049_, 0);
lean_inc(v_a_2050_);
lean_dec_ref(v___x_2049_);
v___y_2045_ = v_a_2050_;
goto v___jp_2044_;
v___jp_2044_:
{
lean_object* v_fst_2046_; 
v_fst_2046_ = lean_ctor_get(v___y_2045_, 0);
lean_inc(v_fst_2046_);
lean_dec_ref(v___y_2045_);
if (lean_obj_tag(v_fst_2046_) == 0)
{
return v___x_2043_;
}
else
{
lean_object* v_val_2047_; uint8_t v___x_2048_; 
v_val_2047_ = lean_ctor_get(v_fst_2046_, 0);
lean_inc(v_val_2047_);
lean_dec_ref_known(v_fst_2046_, 1);
v___x_2048_ = lean_unbox(v_val_2047_);
lean_dec(v_val_2047_);
return v___x_2048_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_hasMissing___boxed(lean_object* v_stx_2051_){
_start:
{
uint8_t v_res_2052_; lean_object* v_r_2053_; 
v_res_2052_ = l_Lean_Syntax_hasMissing(v_stx_2051_);
lean_dec(v_stx_2051_);
v_r_2053_ = lean_box(v_res_2052_);
return v_r_2053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0(uint8_t v_firstChoiceOnly_2054_, lean_object* v_stx_2055_, lean_object* v_b_2056_){
_start:
{
lean_object* v___x_2057_; 
v___x_2057_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v_firstChoiceOnly_2054_, v_stx_2055_);
return v___x_2057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___boxed(lean_object* v_firstChoiceOnly_2058_, lean_object* v_stx_2059_, lean_object* v_b_2060_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_2061_; lean_object* v_res_2062_; 
v_firstChoiceOnly_boxed_2061_ = lean_unbox(v_firstChoiceOnly_2058_);
v_res_2062_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0(v_firstChoiceOnly_boxed_2061_, v_stx_2059_, v_b_2060_);
lean_dec_ref(v_b_2060_);
lean_dec(v_stx_2059_);
return v_res_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRange_x3f(lean_object* v_stx_2063_, uint8_t v_canonicalOnly_2064_){
_start:
{
lean_object* v___x_2065_; 
v___x_2065_ = l_Lean_Syntax_getPos_x3f(v_stx_2063_, v_canonicalOnly_2064_);
if (lean_obj_tag(v___x_2065_) == 1)
{
lean_object* v_val_2066_; lean_object* v___x_2067_; 
v_val_2066_ = lean_ctor_get(v___x_2065_, 0);
lean_inc(v_val_2066_);
lean_dec_ref_known(v___x_2065_, 1);
v___x_2067_ = l_Lean_Syntax_getTailPos_x3f(v_stx_2063_, v_canonicalOnly_2064_);
if (lean_obj_tag(v___x_2067_) == 1)
{
lean_object* v_val_2068_; lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2076_; 
v_val_2068_ = lean_ctor_get(v___x_2067_, 0);
v_isSharedCheck_2076_ = !lean_is_exclusive(v___x_2067_);
if (v_isSharedCheck_2076_ == 0)
{
v___x_2070_ = v___x_2067_;
v_isShared_2071_ = v_isSharedCheck_2076_;
goto v_resetjp_2069_;
}
else
{
lean_inc(v_val_2068_);
lean_dec(v___x_2067_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2076_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v___x_2072_; lean_object* v___x_2074_; 
v___x_2072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2072_, 0, v_val_2066_);
lean_ctor_set(v___x_2072_, 1, v_val_2068_);
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 0, v___x_2072_);
v___x_2074_ = v___x_2070_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v___x_2072_);
v___x_2074_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
return v___x_2074_;
}
}
}
else
{
lean_object* v___x_2077_; 
lean_dec(v___x_2067_);
lean_dec(v_val_2066_);
v___x_2077_ = lean_box(0);
return v___x_2077_;
}
}
else
{
lean_object* v___x_2078_; 
lean_dec(v___x_2065_);
v___x_2078_ = lean_box(0);
return v___x_2078_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRange_x3f___boxed(lean_object* v_stx_2079_, lean_object* v_canonicalOnly_2080_){
_start:
{
uint8_t v_canonicalOnly_boxed_2081_; lean_object* v_res_2082_; 
v_canonicalOnly_boxed_2081_ = lean_unbox(v_canonicalOnly_2080_);
v_res_2082_ = l_Lean_Syntax_getRange_x3f(v_stx_2079_, v_canonicalOnly_boxed_2081_);
lean_dec(v_stx_2079_);
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRangeWithTrailing_x3f(lean_object* v_stx_2083_, uint8_t v_canonicalOnly_2084_){
_start:
{
lean_object* v___x_2085_; 
v___x_2085_ = l_Lean_Syntax_getPos_x3f(v_stx_2083_, v_canonicalOnly_2084_);
if (lean_obj_tag(v___x_2085_) == 0)
{
lean_object* v___x_2086_; 
v___x_2086_ = lean_box(0);
return v___x_2086_;
}
else
{
lean_object* v_val_2087_; lean_object* v___x_2088_; 
v_val_2087_ = lean_ctor_get(v___x_2085_, 0);
lean_inc(v_val_2087_);
lean_dec_ref_known(v___x_2085_, 1);
v___x_2088_ = l_Lean_Syntax_getTrailingTailPos_x3f(v_stx_2083_, v_canonicalOnly_2084_);
if (lean_obj_tag(v___x_2088_) == 0)
{
lean_object* v___x_2089_; 
lean_dec(v_val_2087_);
v___x_2089_ = lean_box(0);
return v___x_2089_;
}
else
{
lean_object* v_val_2090_; lean_object* v___x_2092_; uint8_t v_isShared_2093_; uint8_t v_isSharedCheck_2098_; 
v_val_2090_ = lean_ctor_get(v___x_2088_, 0);
v_isSharedCheck_2098_ = !lean_is_exclusive(v___x_2088_);
if (v_isSharedCheck_2098_ == 0)
{
v___x_2092_ = v___x_2088_;
v_isShared_2093_ = v_isSharedCheck_2098_;
goto v_resetjp_2091_;
}
else
{
lean_inc(v_val_2090_);
lean_dec(v___x_2088_);
v___x_2092_ = lean_box(0);
v_isShared_2093_ = v_isSharedCheck_2098_;
goto v_resetjp_2091_;
}
v_resetjp_2091_:
{
lean_object* v___x_2094_; lean_object* v___x_2096_; 
v___x_2094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2094_, 0, v_val_2087_);
lean_ctor_set(v___x_2094_, 1, v_val_2090_);
if (v_isShared_2093_ == 0)
{
lean_ctor_set(v___x_2092_, 0, v___x_2094_);
v___x_2096_ = v___x_2092_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v___x_2094_);
v___x_2096_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
return v___x_2096_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRangeWithTrailing_x3f___boxed(lean_object* v_stx_2099_, lean_object* v_canonicalOnly_2100_){
_start:
{
uint8_t v_canonicalOnly_boxed_2101_; lean_object* v_res_2102_; 
v_canonicalOnly_boxed_2101_ = lean_unbox(v_canonicalOnly_2100_);
v_res_2102_ = l_Lean_Syntax_getRangeWithTrailing_x3f(v_stx_2099_, v_canonicalOnly_boxed_2101_);
lean_dec(v_stx_2099_);
return v_res_2102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ofRange(lean_object* v_range_2103_, uint8_t v_canonical_2104_){
_start:
{
lean_object* v_start_2105_; lean_object* v_stop_2106_; lean_object* v___x_2108_; uint8_t v_isShared_2109_; uint8_t v_isSharedCheck_2115_; 
v_start_2105_ = lean_ctor_get(v_range_2103_, 0);
v_stop_2106_ = lean_ctor_get(v_range_2103_, 1);
v_isSharedCheck_2115_ = !lean_is_exclusive(v_range_2103_);
if (v_isSharedCheck_2115_ == 0)
{
v___x_2108_ = v_range_2103_;
v_isShared_2109_ = v_isSharedCheck_2115_;
goto v_resetjp_2107_;
}
else
{
lean_inc(v_stop_2106_);
lean_inc(v_start_2105_);
lean_dec(v_range_2103_);
v___x_2108_ = lean_box(0);
v_isShared_2109_ = v_isSharedCheck_2115_;
goto v_resetjp_2107_;
}
v_resetjp_2107_:
{
lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2113_; 
v___x_2110_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_2110_, 0, v_start_2105_);
lean_ctor_set(v___x_2110_, 1, v_stop_2106_);
lean_ctor_set_uint8(v___x_2110_, sizeof(void*)*2, v_canonical_2104_);
v___x_2111_ = ((lean_object*)(l_Lean_Syntax_getAtomVal___closed__0));
if (v_isShared_2109_ == 0)
{
lean_ctor_set_tag(v___x_2108_, 2);
lean_ctor_set(v___x_2108_, 1, v___x_2111_);
lean_ctor_set(v___x_2108_, 0, v___x_2110_);
v___x_2113_ = v___x_2108_;
goto v_reusejp_2112_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v___x_2110_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v___x_2111_);
v___x_2113_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2112_;
}
v_reusejp_2112_:
{
return v___x_2113_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ofRange___boxed(lean_object* v_range_2116_, lean_object* v_canonical_2117_){
_start:
{
uint8_t v_canonical_boxed_2118_; lean_object* v_res_2119_; 
v_canonical_boxed_2118_ = lean_unbox(v_canonical_2117_);
v_res_2119_ = l_Lean_Syntax_ofRange(v_range_2116_, v_canonical_boxed_2118_);
return v_res_2119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_fromSyntax(lean_object* v_stx_2122_){
_start:
{
lean_object* v___x_2123_; lean_object* v___x_2124_; 
v___x_2123_ = ((lean_object*)(l_Lean_Syntax_Traverser_fromSyntax___closed__0));
v___x_2124_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2124_, 0, v_stx_2122_);
lean_ctor_set(v___x_2124_, 1, v___x_2123_);
lean_ctor_set(v___x_2124_, 2, v___x_2123_);
return v___x_2124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_setCur(lean_object* v_t_2125_, lean_object* v_stx_2126_){
_start:
{
lean_object* v_parents_2127_; lean_object* v_idxs_2128_; lean_object* v___x_2130_; uint8_t v_isShared_2131_; uint8_t v_isSharedCheck_2135_; 
v_parents_2127_ = lean_ctor_get(v_t_2125_, 1);
v_idxs_2128_ = lean_ctor_get(v_t_2125_, 2);
v_isSharedCheck_2135_ = !lean_is_exclusive(v_t_2125_);
if (v_isSharedCheck_2135_ == 0)
{
lean_object* v_unused_2136_; 
v_unused_2136_ = lean_ctor_get(v_t_2125_, 0);
lean_dec(v_unused_2136_);
v___x_2130_ = v_t_2125_;
v_isShared_2131_ = v_isSharedCheck_2135_;
goto v_resetjp_2129_;
}
else
{
lean_inc(v_idxs_2128_);
lean_inc(v_parents_2127_);
lean_dec(v_t_2125_);
v___x_2130_ = lean_box(0);
v_isShared_2131_ = v_isSharedCheck_2135_;
goto v_resetjp_2129_;
}
v_resetjp_2129_:
{
lean_object* v___x_2133_; 
if (v_isShared_2131_ == 0)
{
lean_ctor_set(v___x_2130_, 0, v_stx_2126_);
v___x_2133_ = v___x_2130_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2134_; 
v_reuseFailAlloc_2134_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2134_, 0, v_stx_2126_);
lean_ctor_set(v_reuseFailAlloc_2134_, 1, v_parents_2127_);
lean_ctor_set(v_reuseFailAlloc_2134_, 2, v_idxs_2128_);
v___x_2133_ = v_reuseFailAlloc_2134_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
return v___x_2133_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_down(lean_object* v_t_2137_, lean_object* v_idx_2138_){
_start:
{
lean_object* v_cur_2139_; lean_object* v_parents_2140_; lean_object* v_idxs_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2161_; 
v_cur_2139_ = lean_ctor_get(v_t_2137_, 0);
v_parents_2140_ = lean_ctor_get(v_t_2137_, 1);
v_idxs_2141_ = lean_ctor_get(v_t_2137_, 2);
v_isSharedCheck_2161_ = !lean_is_exclusive(v_t_2137_);
if (v_isSharedCheck_2161_ == 0)
{
v___x_2143_ = v_t_2137_;
v_isShared_2144_ = v_isSharedCheck_2161_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_idxs_2141_);
lean_inc(v_parents_2140_);
lean_inc(v_cur_2139_);
lean_dec(v_t_2137_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2161_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v___x_2145_; uint8_t v___x_2146_; 
v___x_2145_ = l_Lean_Syntax_getNumArgs(v_cur_2139_);
v___x_2146_ = lean_nat_dec_lt(v_idx_2138_, v___x_2145_);
lean_dec(v___x_2145_);
if (v___x_2146_ == 0)
{
lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2151_; 
v___x_2147_ = lean_box(0);
v___x_2148_ = lean_array_push(v_parents_2140_, v_cur_2139_);
v___x_2149_ = lean_array_push(v_idxs_2141_, v_idx_2138_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 2, v___x_2149_);
lean_ctor_set(v___x_2143_, 1, v___x_2148_);
lean_ctor_set(v___x_2143_, 0, v___x_2147_);
v___x_2151_ = v___x_2143_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v___x_2147_);
lean_ctor_set(v_reuseFailAlloc_2152_, 1, v___x_2148_);
lean_ctor_set(v_reuseFailAlloc_2152_, 2, v___x_2149_);
v___x_2151_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2150_;
}
v_reusejp_2150_:
{
return v___x_2151_;
}
}
else
{
lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2159_; 
v___x_2153_ = l_Lean_Syntax_getArg(v_cur_2139_, v_idx_2138_);
v___x_2154_ = lean_box(0);
v___x_2155_ = l_Lean_Syntax_setArg(v_cur_2139_, v_idx_2138_, v___x_2154_);
v___x_2156_ = lean_array_push(v_parents_2140_, v___x_2155_);
v___x_2157_ = lean_array_push(v_idxs_2141_, v_idx_2138_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 2, v___x_2157_);
lean_ctor_set(v___x_2143_, 1, v___x_2156_);
lean_ctor_set(v___x_2143_, 0, v___x_2153_);
v___x_2159_ = v___x_2143_;
goto v_reusejp_2158_;
}
else
{
lean_object* v_reuseFailAlloc_2160_; 
v_reuseFailAlloc_2160_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2160_, 0, v___x_2153_);
lean_ctor_set(v_reuseFailAlloc_2160_, 1, v___x_2156_);
lean_ctor_set(v_reuseFailAlloc_2160_, 2, v___x_2157_);
v___x_2159_ = v_reuseFailAlloc_2160_;
goto v_reusejp_2158_;
}
v_reusejp_2158_:
{
return v___x_2159_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_up(lean_object* v_t_2162_){
_start:
{
lean_object* v_cur_2163_; lean_object* v_parents_2164_; lean_object* v_idxs_2165_; lean_object* v___y_2167_; lean_object* v___x_2171_; lean_object* v___x_2172_; uint8_t v___x_2173_; 
v_cur_2163_ = lean_ctor_get(v_t_2162_, 0);
v_parents_2164_ = lean_ctor_get(v_t_2162_, 1);
v_idxs_2165_ = lean_ctor_get(v_t_2162_, 2);
v___x_2171_ = lean_unsigned_to_nat(0u);
v___x_2172_ = lean_array_get_size(v_parents_2164_);
v___x_2173_ = lean_nat_dec_lt(v___x_2171_, v___x_2172_);
if (v___x_2173_ == 0)
{
return v_t_2162_;
}
else
{
lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; uint8_t v___x_2182_; 
lean_inc_ref(v_idxs_2165_);
lean_inc_ref(v_parents_2164_);
lean_inc(v_cur_2163_);
lean_dec_ref(v_t_2162_);
v___x_2174_ = lean_box(0);
v___x_2175_ = lean_array_get_size(v_idxs_2165_);
v___x_2176_ = lean_unsigned_to_nat(1u);
v___x_2177_ = lean_nat_sub(v___x_2175_, v___x_2176_);
v___x_2178_ = lean_array_get_borrowed(v___x_2171_, v_idxs_2165_, v___x_2177_);
lean_dec(v___x_2177_);
v___x_2179_ = lean_nat_sub(v___x_2172_, v___x_2176_);
v___x_2180_ = lean_array_get_borrowed(v___x_2174_, v_parents_2164_, v___x_2179_);
lean_dec(v___x_2179_);
v___x_2181_ = l_Lean_Syntax_getNumArgs(v___x_2180_);
v___x_2182_ = lean_nat_dec_lt(v___x_2178_, v___x_2181_);
lean_dec(v___x_2181_);
if (v___x_2182_ == 0)
{
lean_dec(v_cur_2163_);
lean_inc(v___x_2180_);
v___y_2167_ = v___x_2180_;
goto v___jp_2166_;
}
else
{
lean_object* v___x_2183_; 
lean_inc(v___x_2180_);
v___x_2183_ = l_Lean_Syntax_setArg(v___x_2180_, v___x_2178_, v_cur_2163_);
v___y_2167_ = v___x_2183_;
goto v___jp_2166_;
}
}
v___jp_2166_:
{
lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2168_ = lean_array_pop(v_parents_2164_);
v___x_2169_ = lean_array_pop(v_idxs_2165_);
v___x_2170_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2170_, 0, v___y_2167_);
lean_ctor_set(v___x_2170_, 1, v___x_2168_);
lean_ctor_set(v___x_2170_, 2, v___x_2169_);
return v___x_2170_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_left(lean_object* v_t_2184_){
_start:
{
lean_object* v_parents_2185_; lean_object* v_idxs_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; uint8_t v___x_2189_; 
v_parents_2185_ = lean_ctor_get(v_t_2184_, 1);
v_idxs_2186_ = lean_ctor_get(v_t_2184_, 2);
v___x_2187_ = lean_unsigned_to_nat(0u);
v___x_2188_ = lean_array_get_size(v_parents_2185_);
v___x_2189_ = lean_nat_dec_lt(v___x_2187_, v___x_2188_);
if (v___x_2189_ == 0)
{
return v_t_2184_;
}
else
{
lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; 
lean_inc_ref(v_idxs_2186_);
v___x_2190_ = l_Lean_Syntax_Traverser_up(v_t_2184_);
v___x_2191_ = lean_array_get_size(v_idxs_2186_);
v___x_2192_ = lean_unsigned_to_nat(1u);
v___x_2193_ = lean_nat_sub(v___x_2191_, v___x_2192_);
v___x_2194_ = lean_array_get(v___x_2187_, v_idxs_2186_, v___x_2193_);
lean_dec(v___x_2193_);
lean_dec_ref(v_idxs_2186_);
v___x_2195_ = lean_nat_sub(v___x_2194_, v___x_2192_);
lean_dec(v___x_2194_);
v___x_2196_ = l_Lean_Syntax_Traverser_down(v___x_2190_, v___x_2195_);
return v___x_2196_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_right(lean_object* v_t_2197_){
_start:
{
lean_object* v_parents_2198_; lean_object* v_idxs_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; uint8_t v___x_2202_; 
v_parents_2198_ = lean_ctor_get(v_t_2197_, 1);
v_idxs_2199_ = lean_ctor_get(v_t_2197_, 2);
v___x_2200_ = lean_unsigned_to_nat(0u);
v___x_2201_ = lean_array_get_size(v_parents_2198_);
v___x_2202_ = lean_nat_dec_lt(v___x_2200_, v___x_2201_);
if (v___x_2202_ == 0)
{
return v_t_2197_;
}
else
{
lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; 
lean_inc_ref(v_idxs_2199_);
v___x_2203_ = l_Lean_Syntax_Traverser_up(v_t_2197_);
v___x_2204_ = lean_array_get_size(v_idxs_2199_);
v___x_2205_ = lean_unsigned_to_nat(1u);
v___x_2206_ = lean_nat_sub(v___x_2204_, v___x_2205_);
v___x_2207_ = lean_array_get(v___x_2200_, v_idxs_2199_, v___x_2206_);
lean_dec(v___x_2206_);
lean_dec_ref(v_idxs_2199_);
v___x_2208_ = lean_nat_add(v___x_2207_, v___x_2205_);
lean_dec(v___x_2207_);
v___x_2209_ = l_Lean_Syntax_Traverser_down(v___x_2203_, v___x_2208_);
return v___x_2209_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0(lean_object* v_self_2210_){
_start:
{
lean_object* v_cur_2211_; 
v_cur_2211_ = lean_ctor_get(v_self_2210_, 0);
lean_inc(v_cur_2211_);
return v_cur_2211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0___boxed(lean_object* v_self_2212_){
_start:
{
lean_object* v_res_2213_; 
v_res_2213_ = l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0(v_self_2212_);
lean_dec_ref(v_self_2212_);
return v_res_2213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg(lean_object* v_inst_2215_, lean_object* v_t_2216_){
_start:
{
lean_object* v_toApplicative_2217_; lean_object* v_toFunctor_2218_; lean_object* v_map_2219_; lean_object* v_get_2220_; lean_object* v___f_2221_; lean_object* v___x_2222_; 
v_toApplicative_2217_ = lean_ctor_get(v_inst_2215_, 0);
lean_inc_ref(v_toApplicative_2217_);
lean_dec_ref(v_inst_2215_);
v_toFunctor_2218_ = lean_ctor_get(v_toApplicative_2217_, 0);
lean_inc_ref(v_toFunctor_2218_);
lean_dec_ref(v_toApplicative_2217_);
v_map_2219_ = lean_ctor_get(v_toFunctor_2218_, 0);
lean_inc(v_map_2219_);
lean_dec_ref(v_toFunctor_2218_);
v_get_2220_ = lean_ctor_get(v_t_2216_, 0);
lean_inc(v_get_2220_);
lean_dec_ref(v_t_2216_);
v___f_2221_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_getCur___redArg___closed__0));
v___x_2222_ = lean_apply_4(v_map_2219_, lean_box(0), lean_box(0), v___f_2221_, v_get_2220_);
return v___x_2222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur(lean_object* v_m_2223_, lean_object* v_inst_2224_, lean_object* v_t_2225_){
_start:
{
lean_object* v___x_2226_; 
v___x_2226_ = l_Lean_Syntax_MonadTraverser_getCur___redArg(v_inst_2224_, v_t_2225_);
return v___x_2226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur___redArg___lam__0(lean_object* v_stx_2227_, lean_object* v_s_2228_){
_start:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; 
v___x_2229_ = lean_box(0);
v___x_2230_ = l_Lean_Syntax_Traverser_setCur(v_s_2228_, v_stx_2227_);
v___x_2231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2231_, 0, v___x_2229_);
lean_ctor_set(v___x_2231_, 1, v___x_2230_);
return v___x_2231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur___redArg(lean_object* v_t_2232_, lean_object* v_stx_2233_){
_start:
{
lean_object* v_modifyGet_2234_; lean_object* v___f_2235_; lean_object* v___x_2236_; 
v_modifyGet_2234_ = lean_ctor_get(v_t_2232_, 2);
lean_inc(v_modifyGet_2234_);
lean_dec_ref(v_t_2232_);
v___f_2235_ = lean_alloc_closure((void*)(l_Lean_Syntax_MonadTraverser_setCur___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2235_, 0, v_stx_2233_);
v___x_2236_ = lean_apply_2(v_modifyGet_2234_, lean_box(0), v___f_2235_);
return v___x_2236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur(lean_object* v_m_2237_, lean_object* v_t_2238_, lean_object* v_stx_2239_){
_start:
{
lean_object* v___x_2240_; 
v___x_2240_ = l_Lean_Syntax_MonadTraverser_setCur___redArg(v_t_2238_, v_stx_2239_);
return v___x_2240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown___redArg___lam__0(lean_object* v_idx_2241_, lean_object* v_s_2242_){
_start:
{
lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; 
v___x_2243_ = lean_box(0);
v___x_2244_ = l_Lean_Syntax_Traverser_down(v_s_2242_, v_idx_2241_);
v___x_2245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2245_, 0, v___x_2243_);
lean_ctor_set(v___x_2245_, 1, v___x_2244_);
return v___x_2245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown___redArg(lean_object* v_t_2246_, lean_object* v_idx_2247_){
_start:
{
lean_object* v_modifyGet_2248_; lean_object* v___f_2249_; lean_object* v___x_2250_; 
v_modifyGet_2248_ = lean_ctor_get(v_t_2246_, 2);
lean_inc(v_modifyGet_2248_);
lean_dec_ref(v_t_2246_);
v___f_2249_ = lean_alloc_closure((void*)(l_Lean_Syntax_MonadTraverser_goDown___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2249_, 0, v_idx_2247_);
v___x_2250_ = lean_apply_2(v_modifyGet_2248_, lean_box(0), v___f_2249_);
return v___x_2250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown(lean_object* v_m_2251_, lean_object* v_t_2252_, lean_object* v_idx_2253_){
_start:
{
lean_object* v___x_2254_; 
v___x_2254_ = l_Lean_Syntax_MonadTraverser_goDown___redArg(v_t_2252_, v_idx_2253_);
return v___x_2254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp___redArg___lam__0(lean_object* v_s_2255_){
_start:
{
lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2256_ = lean_box(0);
v___x_2257_ = l_Lean_Syntax_Traverser_up(v_s_2255_);
v___x_2258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2258_, 0, v___x_2256_);
lean_ctor_set(v___x_2258_, 1, v___x_2257_);
return v___x_2258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp___redArg(lean_object* v_t_2260_){
_start:
{
lean_object* v_modifyGet_2261_; lean_object* v___f_2262_; lean_object* v___x_2263_; 
v_modifyGet_2261_ = lean_ctor_get(v_t_2260_, 2);
lean_inc(v_modifyGet_2261_);
lean_dec_ref(v_t_2260_);
v___f_2262_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_goUp___redArg___closed__0));
v___x_2263_ = lean_apply_2(v_modifyGet_2261_, lean_box(0), v___f_2262_);
return v___x_2263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp(lean_object* v_m_2264_, lean_object* v_t_2265_){
_start:
{
lean_object* v___x_2266_; 
v___x_2266_ = l_Lean_Syntax_MonadTraverser_goUp___redArg(v_t_2265_);
return v___x_2266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___redArg___lam__0(lean_object* v_s_2267_){
_start:
{
lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; 
v___x_2268_ = lean_box(0);
v___x_2269_ = l_Lean_Syntax_Traverser_left(v_s_2267_);
v___x_2270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2270_, 0, v___x_2268_);
lean_ctor_set(v___x_2270_, 1, v___x_2269_);
return v___x_2270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___redArg(lean_object* v_t_2272_){
_start:
{
lean_object* v_modifyGet_2273_; lean_object* v___f_2274_; lean_object* v___x_2275_; 
v_modifyGet_2273_ = lean_ctor_get(v_t_2272_, 2);
lean_inc(v_modifyGet_2273_);
lean_dec_ref(v_t_2272_);
v___f_2274_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_goLeft___redArg___closed__0));
v___x_2275_ = lean_apply_2(v_modifyGet_2273_, lean_box(0), v___f_2274_);
return v___x_2275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft(lean_object* v_m_2276_, lean_object* v_t_2277_){
_start:
{
lean_object* v___x_2278_; 
v___x_2278_ = l_Lean_Syntax_MonadTraverser_goLeft___redArg(v_t_2277_);
return v___x_2278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight___redArg___lam__0(lean_object* v_s_2279_){
_start:
{
lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v___x_2280_ = lean_box(0);
v___x_2281_ = l_Lean_Syntax_Traverser_right(v_s_2279_);
v___x_2282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2282_, 0, v___x_2280_);
lean_ctor_set(v___x_2282_, 1, v___x_2281_);
return v___x_2282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight___redArg(lean_object* v_t_2284_){
_start:
{
lean_object* v_modifyGet_2285_; lean_object* v___f_2286_; lean_object* v___x_2287_; 
v_modifyGet_2285_ = lean_ctor_get(v_t_2284_, 2);
lean_inc(v_modifyGet_2285_);
lean_dec_ref(v_t_2284_);
v___f_2286_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_goRight___redArg___closed__0));
v___x_2287_ = lean_apply_2(v_modifyGet_2285_, lean_box(0), v___f_2286_);
return v___x_2287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight(lean_object* v_m_2288_, lean_object* v_t_2289_){
_start:
{
lean_object* v___x_2290_; 
v___x_2290_ = l_Lean_Syntax_MonadTraverser_goRight___redArg(v_t_2289_);
return v___x_2290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0(lean_object* v_toPure_2291_, lean_object* v_st_2292_){
_start:
{
lean_object* v_idxs_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; uint8_t v___x_2297_; 
v_idxs_2293_ = lean_ctor_get(v_st_2292_, 2);
v___x_2294_ = lean_array_get_size(v_idxs_2293_);
v___x_2295_ = lean_unsigned_to_nat(1u);
v___x_2296_ = lean_nat_sub(v___x_2294_, v___x_2295_);
v___x_2297_ = lean_nat_dec_lt(v___x_2296_, v___x_2294_);
if (v___x_2297_ == 0)
{
lean_object* v___x_2298_; lean_object* v___x_2299_; 
lean_dec(v___x_2296_);
v___x_2298_ = lean_unsigned_to_nat(0u);
v___x_2299_ = lean_apply_2(v_toPure_2291_, lean_box(0), v___x_2298_);
return v___x_2299_;
}
else
{
lean_object* v___x_2300_; lean_object* v___x_2301_; 
v___x_2300_ = lean_array_fget_borrowed(v_idxs_2293_, v___x_2296_);
lean_dec(v___x_2296_);
lean_inc(v___x_2300_);
v___x_2301_ = lean_apply_2(v_toPure_2291_, lean_box(0), v___x_2300_);
return v___x_2301_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0___boxed(lean_object* v_toPure_2302_, lean_object* v_st_2303_){
_start:
{
lean_object* v_res_2304_; 
v_res_2304_ = l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0(v_toPure_2302_, v_st_2303_);
lean_dec_ref(v_st_2303_);
return v_res_2304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg(lean_object* v_inst_2305_, lean_object* v_t_2306_){
_start:
{
lean_object* v_toApplicative_2307_; lean_object* v_toBind_2308_; lean_object* v_get_2309_; lean_object* v_toPure_2310_; lean_object* v___f_2311_; lean_object* v___x_2312_; 
v_toApplicative_2307_ = lean_ctor_get(v_inst_2305_, 0);
lean_inc_ref(v_toApplicative_2307_);
v_toBind_2308_ = lean_ctor_get(v_inst_2305_, 1);
lean_inc(v_toBind_2308_);
lean_dec_ref(v_inst_2305_);
v_get_2309_ = lean_ctor_get(v_t_2306_, 0);
lean_inc(v_get_2309_);
lean_dec_ref(v_t_2306_);
v_toPure_2310_ = lean_ctor_get(v_toApplicative_2307_, 1);
lean_inc(v_toPure_2310_);
lean_dec_ref(v_toApplicative_2307_);
v___f_2311_ = lean_alloc_closure((void*)(l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2311_, 0, v_toPure_2310_);
v___x_2312_ = lean_apply_4(v_toBind_2308_, lean_box(0), lean_box(0), v_get_2309_, v___f_2311_);
return v___x_2312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx(lean_object* v_m_2313_, lean_object* v_inst_2314_, lean_object* v_t_2315_){
_start:
{
lean_object* v___x_2316_; 
v___x_2316_ = l_Lean_Syntax_MonadTraverser_getIdx___redArg(v_inst_2314_, v_t_2315_);
return v___x_2316_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getIdAt(lean_object* v_n_2317_, lean_object* v_i_2318_){
_start:
{
lean_object* v_args_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; 
v_args_2319_ = lean_ctor_get(v_n_2317_, 2);
v___x_2320_ = lean_box(0);
v___x_2321_ = lean_array_get_borrowed(v___x_2320_, v_args_2319_, v_i_2318_);
v___x_2322_ = l_Lean_Syntax_getId(v___x_2321_);
return v___x_2322_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getIdAt___boxed(lean_object* v_n_2323_, lean_object* v_i_2324_){
_start:
{
lean_object* v_res_2325_; 
v_res_2325_ = l_Lean_SyntaxNode_getIdAt(v_n_2323_, v_i_2324_);
lean_dec(v_i_2324_);
lean_dec(v_n_2323_);
return v_res_2325_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkListNode(lean_object* v_args_2326_){
_start:
{
lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; 
v___x_2327_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2328_ = lean_box(2);
v___x_2329_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2329_, 0, v___x_2328_);
lean_ctor_set(v___x_2329_, 1, v___x_2327_);
lean_ctor_set(v___x_2329_, 2, v_args_2326_);
return v___x_2329_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isQuot(lean_object* v_x_2335_){
_start:
{
if (lean_obj_tag(v_x_2335_) == 1)
{
lean_object* v_kind_2336_; 
v_kind_2336_ = lean_ctor_get(v_x_2335_, 1);
if (lean_obj_tag(v_kind_2336_) == 1)
{
lean_object* v_pre_2337_; lean_object* v_str_2338_; lean_object* v___x_2339_; uint8_t v___x_2340_; 
v_pre_2337_ = lean_ctor_get(v_kind_2336_, 0);
v_str_2338_ = lean_ctor_get(v_kind_2336_, 1);
v___x_2339_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__0));
v___x_2340_ = lean_string_dec_eq(v_str_2338_, v___x_2339_);
if (v___x_2340_ == 0)
{
lean_object* v___x_2341_; uint8_t v___x_2342_; 
v___x_2341_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__1));
v___x_2342_ = lean_string_dec_eq(v_str_2338_, v___x_2341_);
if (v___x_2342_ == 0)
{
return v___x_2342_;
}
else
{
if (lean_obj_tag(v_pre_2337_) == 1)
{
lean_object* v_pre_2343_; 
v_pre_2343_ = lean_ctor_get(v_pre_2337_, 0);
if (lean_obj_tag(v_pre_2343_) == 1)
{
lean_object* v_pre_2344_; 
v_pre_2344_ = lean_ctor_get(v_pre_2343_, 0);
if (lean_obj_tag(v_pre_2344_) == 1)
{
lean_object* v_pre_2345_; 
v_pre_2345_ = lean_ctor_get(v_pre_2344_, 0);
if (lean_obj_tag(v_pre_2345_) == 0)
{
lean_object* v_str_2346_; lean_object* v_str_2347_; lean_object* v_str_2348_; lean_object* v___x_2349_; uint8_t v___x_2350_; 
v_str_2346_ = lean_ctor_get(v_pre_2337_, 1);
v_str_2347_ = lean_ctor_get(v_pre_2343_, 1);
v_str_2348_ = lean_ctor_get(v_pre_2344_, 1);
v___x_2349_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__2));
v___x_2350_ = lean_string_dec_eq(v_str_2348_, v___x_2349_);
if (v___x_2350_ == 0)
{
return v___x_2340_;
}
else
{
lean_object* v___x_2351_; uint8_t v___x_2352_; 
v___x_2351_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__3));
v___x_2352_ = lean_string_dec_eq(v_str_2347_, v___x_2351_);
if (v___x_2352_ == 0)
{
return v___x_2352_;
}
else
{
lean_object* v___x_2353_; uint8_t v___x_2354_; 
v___x_2353_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__4));
v___x_2354_ = lean_string_dec_eq(v_str_2346_, v___x_2353_);
return v___x_2354_;
}
}
}
else
{
return v___x_2340_;
}
}
else
{
return v___x_2340_;
}
}
else
{
return v___x_2340_;
}
}
else
{
return v___x_2340_;
}
}
}
else
{
return v___x_2340_;
}
}
else
{
uint8_t v___x_2355_; 
v___x_2355_ = 0;
return v___x_2355_;
}
}
else
{
uint8_t v___x_2356_; 
v___x_2356_ = 0;
return v___x_2356_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isQuot___boxed(lean_object* v_x_2357_){
_start:
{
uint8_t v_res_2358_; lean_object* v_r_2359_; 
v_res_2358_ = l_Lean_Syntax_isQuot(v_x_2357_);
lean_dec(v_x_2357_);
v_r_2359_ = lean_box(v_res_2358_);
return v_r_2359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getQuotContent(lean_object* v_stx_2365_){
_start:
{
lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___y_2369_; uint8_t v___x_2375_; 
v___x_2366_ = l_Lean_Syntax_getNumArgs(v_stx_2365_);
v___x_2367_ = lean_unsigned_to_nat(1u);
v___x_2375_ = lean_nat_dec_eq(v___x_2366_, v___x_2367_);
lean_dec(v___x_2366_);
if (v___x_2375_ == 0)
{
v___y_2369_ = v_stx_2365_;
goto v___jp_2368_;
}
else
{
lean_object* v___x_2376_; lean_object* v___x_2377_; 
v___x_2376_ = lean_unsigned_to_nat(0u);
v___x_2377_ = l_Lean_Syntax_getArg(v_stx_2365_, v___x_2376_);
lean_dec(v_stx_2365_);
v___y_2369_ = v___x_2377_;
goto v___jp_2368_;
}
v___jp_2368_:
{
lean_object* v___x_2370_; uint8_t v___x_2371_; 
v___x_2370_ = ((lean_object*)(l_Lean_Syntax_getQuotContent___closed__0));
lean_inc(v___y_2369_);
v___x_2371_ = l_Lean_Syntax_isOfKind(v___y_2369_, v___x_2370_);
if (v___x_2371_ == 0)
{
lean_object* v___x_2372_; 
v___x_2372_ = l_Lean_Syntax_getArg(v___y_2369_, v___x_2367_);
lean_dec(v___y_2369_);
return v___x_2372_;
}
else
{
lean_object* v___x_2373_; lean_object* v___x_2374_; 
v___x_2373_ = lean_unsigned_to_nat(3u);
v___x_2374_ = l_Lean_Syntax_getArg(v___y_2369_, v___x_2373_);
lean_dec(v___y_2369_);
return v___x_2374_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquot(lean_object* v_x_2379_){
_start:
{
if (lean_obj_tag(v_x_2379_) == 1)
{
lean_object* v_kind_2380_; 
v_kind_2380_ = lean_ctor_get(v_x_2379_, 1);
if (lean_obj_tag(v_kind_2380_) == 1)
{
lean_object* v_str_2381_; lean_object* v___x_2382_; uint8_t v___x_2383_; 
v_str_2381_ = lean_ctor_get(v_kind_2380_, 1);
v___x_2382_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2383_ = lean_string_dec_eq(v_str_2381_, v___x_2382_);
return v___x_2383_;
}
else
{
uint8_t v___x_2384_; 
v___x_2384_ = 0;
return v___x_2384_;
}
}
else
{
uint8_t v___x_2385_; 
v___x_2385_ = 0;
return v___x_2385_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquot___boxed(lean_object* v_x_2386_){
_start:
{
uint8_t v_res_2387_; lean_object* v_r_2388_; 
v_res_2387_ = l_Lean_Syntax_isAntiquot(v_x_2386_);
lean_dec(v_x_2386_);
v_r_2388_ = lean_box(v_res_2387_);
return v_r_2388_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0(lean_object* v___x_2389_, uint8_t v___x_2390_, lean_object* v_as_2391_, size_t v_i_2392_, size_t v_stop_2393_){
_start:
{
uint8_t v___x_2394_; 
v___x_2394_ = lean_usize_dec_eq(v_i_2392_, v_stop_2393_);
if (v___x_2394_ == 0)
{
uint8_t v___x_2395_; uint8_t v___y_2397_; lean_object* v___x_2401_; uint8_t v___x_2402_; 
v___x_2395_ = 1;
v___x_2401_ = lean_array_uget_borrowed(v_as_2391_, v_i_2392_);
v___x_2402_ = l_Lean_Syntax_isAntiquot(v___x_2401_);
if (v___x_2402_ == 0)
{
lean_object* v___x_2403_; uint8_t v___x_2404_; 
v___x_2403_ = lean_unsigned_to_nat(0u);
v___x_2404_ = lean_nat_dec_lt(v___x_2403_, v___x_2389_);
v___y_2397_ = v___x_2404_;
goto v___jp_2396_;
}
else
{
v___y_2397_ = v___x_2390_;
goto v___jp_2396_;
}
v___jp_2396_:
{
if (v___y_2397_ == 0)
{
size_t v___x_2398_; size_t v___x_2399_; 
v___x_2398_ = ((size_t)1ULL);
v___x_2399_ = lean_usize_add(v_i_2392_, v___x_2398_);
v_i_2392_ = v___x_2399_;
goto _start;
}
else
{
return v___x_2395_;
}
}
}
else
{
uint8_t v___x_2405_; 
v___x_2405_ = 0;
return v___x_2405_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0___boxed(lean_object* v___x_2406_, lean_object* v___x_2407_, lean_object* v_as_2408_, lean_object* v_i_2409_, lean_object* v_stop_2410_){
_start:
{
uint8_t v___x_341__boxed_2411_; size_t v_i_boxed_2412_; size_t v_stop_boxed_2413_; uint8_t v_res_2414_; lean_object* v_r_2415_; 
v___x_341__boxed_2411_ = lean_unbox(v___x_2407_);
v_i_boxed_2412_ = lean_unbox_usize(v_i_2409_);
lean_dec(v_i_2409_);
v_stop_boxed_2413_ = lean_unbox_usize(v_stop_2410_);
lean_dec(v_stop_2410_);
v_res_2414_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0(v___x_2406_, v___x_341__boxed_2411_, v_as_2408_, v_i_boxed_2412_, v_stop_boxed_2413_);
lean_dec_ref(v_as_2408_);
lean_dec(v___x_2406_);
v_r_2415_ = lean_box(v_res_2414_);
return v_r_2415_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquots(lean_object* v_stx_2416_){
_start:
{
uint8_t v___x_2417_; 
v___x_2417_ = l_Lean_Syntax_isAntiquot(v_stx_2416_);
if (v___x_2417_ == 0)
{
lean_object* v___x_2418_; uint8_t v___x_2419_; 
v___x_2418_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
lean_inc(v_stx_2416_);
v___x_2419_ = l_Lean_Syntax_isOfKind(v_stx_2416_, v___x_2418_);
if (v___x_2419_ == 0)
{
lean_dec(v_stx_2416_);
return v___x_2419_;
}
else
{
lean_object* v___x_2420_; lean_object* v___x_2421_; uint8_t v___x_2422_; 
v___x_2420_ = lean_unsigned_to_nat(0u);
v___x_2421_ = l_Lean_Syntax_getNumArgs(v_stx_2416_);
v___x_2422_ = lean_nat_dec_lt(v___x_2420_, v___x_2421_);
if (v___x_2422_ == 0)
{
lean_dec(v___x_2421_);
lean_dec(v_stx_2416_);
return v___x_2422_;
}
else
{
lean_object* v___x_2423_; lean_object* v___x_2424_; uint8_t v___x_2425_; 
v___x_2423_ = l_Lean_Syntax_getArgs(v_stx_2416_);
lean_dec(v_stx_2416_);
v___x_2424_ = lean_array_get_size(v___x_2423_);
v___x_2425_ = lean_nat_dec_lt(v___x_2420_, v___x_2424_);
if (v___x_2425_ == 0)
{
lean_dec_ref(v___x_2423_);
lean_dec(v___x_2421_);
return v___x_2422_;
}
else
{
if (v___x_2425_ == 0)
{
lean_dec_ref(v___x_2423_);
lean_dec(v___x_2421_);
return v___x_2422_;
}
else
{
size_t v___x_2426_; size_t v___x_2427_; uint8_t v___x_2428_; 
v___x_2426_ = ((size_t)0ULL);
v___x_2427_ = lean_usize_of_nat(v___x_2424_);
v___x_2428_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0(v___x_2421_, v___x_2417_, v___x_2423_, v___x_2426_, v___x_2427_);
lean_dec_ref(v___x_2423_);
lean_dec(v___x_2421_);
if (v___x_2428_ == 0)
{
return v___x_2425_;
}
else
{
return v___x_2417_;
}
}
}
}
}
}
else
{
lean_dec(v_stx_2416_);
return v___x_2417_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquots___boxed(lean_object* v_stx_2429_){
_start:
{
uint8_t v_res_2430_; lean_object* v_r_2431_; 
v_res_2430_ = l_Lean_Syntax_isAntiquots(v_stx_2429_);
v_r_2431_ = lean_box(v_res_2430_);
return v_r_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getCanonicalAntiquot(lean_object* v_stx_2432_){
_start:
{
lean_object* v___x_2433_; uint8_t v___x_2434_; 
v___x_2433_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
lean_inc(v_stx_2432_);
v___x_2434_ = l_Lean_Syntax_isOfKind(v_stx_2432_, v___x_2433_);
if (v___x_2434_ == 0)
{
return v_stx_2432_;
}
else
{
lean_object* v___x_2435_; lean_object* v___x_2436_; 
v___x_2435_ = lean_unsigned_to_nat(0u);
v___x_2436_ = l_Lean_Syntax_getArg(v_stx_2432_, v___x_2435_);
lean_dec(v_stx_2432_);
return v___x_2436_;
}
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__1(void){
_start:
{
lean_object* v___x_2438_; lean_object* v___x_2439_; 
v___x_2438_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__0));
v___x_2439_ = l_Lean_mkAtom(v___x_2438_);
return v___x_2439_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__3(void){
_start:
{
lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; 
v___x_2442_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2443_ = lean_unsigned_to_nat(4u);
v___x_2444_ = lean_mk_empty_array_with_capacity(v___x_2443_);
v___x_2445_ = lean_array_push(v___x_2444_, v___x_2442_);
return v___x_2445_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__9(void){
_start:
{
lean_object* v___x_2453_; lean_object* v___x_2454_; 
v___x_2453_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__8));
v___x_2454_ = l_Lean_mkAtom(v___x_2453_);
return v___x_2454_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__10(void){
_start:
{
lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___x_2455_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__9, &l_Lean_Syntax_mkAntiquotNode___closed__9_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__9);
v___x_2456_ = lean_unsigned_to_nat(2u);
v___x_2457_ = lean_mk_empty_array_with_capacity(v___x_2456_);
v___x_2458_ = lean_array_push(v___x_2457_, v___x_2455_);
return v___x_2458_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__16(void){
_start:
{
lean_object* v___x_2469_; lean_object* v___x_2470_; 
v___x_2469_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__15));
v___x_2470_ = l_Lean_mkAtom(v___x_2469_);
return v___x_2470_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__18(void){
_start:
{
lean_object* v___x_2472_; lean_object* v___x_2473_; 
v___x_2472_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__17));
v___x_2473_ = l_Lean_mkAtom(v___x_2472_);
return v___x_2473_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__19(void){
_start:
{
lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; 
v___x_2474_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__16, &l_Lean_Syntax_mkAntiquotNode___closed__16_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__16);
v___x_2475_ = lean_unsigned_to_nat(3u);
v___x_2476_ = lean_mk_empty_array_with_capacity(v___x_2475_);
v___x_2477_ = lean_array_push(v___x_2476_, v___x_2474_);
return v___x_2477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotNode(lean_object* v_kind_2478_, lean_object* v_term_2479_, lean_object* v_nesting_2480_, lean_object* v_name_2481_, uint8_t v_isPseudoKind_2482_){
_start:
{
lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v_nesting_2487_; lean_object* v___y_2489_; lean_object* v___y_2490_; lean_object* v___y_2491_; lean_object* v___y_2501_; lean_object* v___y_2502_; lean_object* v___y_2506_; uint8_t v___x_2514_; 
v___x_2483_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2484_ = lean_mk_array(v_nesting_2480_, v___x_2483_);
v___x_2485_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2486_ = lean_box(2);
v_nesting_2487_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_nesting_2487_, 0, v___x_2486_);
lean_ctor_set(v_nesting_2487_, 1, v___x_2485_);
lean_ctor_set(v_nesting_2487_, 2, v___x_2484_);
v___x_2514_ = l_Lean_Syntax_isIdent(v_term_2479_);
if (v___x_2514_ == 0)
{
lean_object* v___x_2515_; uint8_t v___x_2516_; 
v___x_2515_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__12));
lean_inc(v_term_2479_);
v___x_2516_ = l_Lean_Syntax_isOfKind(v_term_2479_, v___x_2515_);
if (v___x_2516_ == 0)
{
lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; 
v___x_2517_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__14));
v___x_2518_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__18, &l_Lean_Syntax_mkAntiquotNode___closed__18_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__18);
v___x_2519_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__19, &l_Lean_Syntax_mkAntiquotNode___closed__19_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__19);
v___x_2520_ = lean_array_push(v___x_2519_, v_term_2479_);
v___x_2521_ = lean_array_push(v___x_2520_, v___x_2518_);
v___x_2522_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2522_, 0, v___x_2486_);
lean_ctor_set(v___x_2522_, 1, v___x_2517_);
lean_ctor_set(v___x_2522_, 2, v___x_2521_);
v___y_2506_ = v___x_2522_;
goto v___jp_2505_;
}
else
{
lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2523_ = lean_unsigned_to_nat(0u);
v___x_2524_ = l_Lean_Syntax_getArg(v_term_2479_, v___x_2523_);
lean_dec(v_term_2479_);
v___y_2506_ = v___x_2524_;
goto v___jp_2505_;
}
}
else
{
v___y_2506_ = v_term_2479_;
goto v___jp_2505_;
}
v___jp_2488_:
{
lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; 
lean_inc(v___y_2491_);
v___x_2492_ = l_Lean_Name_append(v_kind_2478_, v___y_2491_);
v___x_2493_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__2));
v___x_2494_ = l_Lean_Name_append(v___x_2492_, v___x_2493_);
v___x_2495_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__3, &l_Lean_Syntax_mkAntiquotNode___closed__3_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__3);
v___x_2496_ = lean_array_push(v___x_2495_, v_nesting_2487_);
v___x_2497_ = lean_array_push(v___x_2496_, v___y_2490_);
v___x_2498_ = lean_array_push(v___x_2497_, v___y_2489_);
v___x_2499_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2499_, 0, v___x_2486_);
lean_ctor_set(v___x_2499_, 1, v___x_2494_);
lean_ctor_set(v___x_2499_, 2, v___x_2498_);
return v___x_2499_;
}
v___jp_2500_:
{
if (v_isPseudoKind_2482_ == 0)
{
lean_object* v___x_2503_; 
v___x_2503_ = lean_box(0);
v___y_2489_ = v___y_2502_;
v___y_2490_ = v___y_2501_;
v___y_2491_ = v___x_2503_;
goto v___jp_2488_;
}
else
{
lean_object* v___x_2504_; 
v___x_2504_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__5));
v___y_2489_ = v___y_2502_;
v___y_2490_ = v___y_2501_;
v___y_2491_ = v___x_2504_;
goto v___jp_2488_;
}
}
v___jp_2505_:
{
if (lean_obj_tag(v_name_2481_) == 0)
{
lean_object* v___x_2507_; 
v___x_2507_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__3));
v___y_2501_ = v___y_2506_;
v___y_2502_ = v___x_2507_;
goto v___jp_2500_;
}
else
{
lean_object* v_val_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; 
v_val_2508_ = lean_ctor_get(v_name_2481_, 0);
lean_inc(v_val_2508_);
lean_dec_ref_known(v_name_2481_, 1);
v___x_2509_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__7));
v___x_2510_ = l_Lean_mkAtom(v_val_2508_);
v___x_2511_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__10, &l_Lean_Syntax_mkAntiquotNode___closed__10_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__10);
v___x_2512_ = lean_array_push(v___x_2511_, v___x_2510_);
v___x_2513_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2513_, 0, v___x_2486_);
lean_ctor_set(v___x_2513_, 1, v___x_2509_);
lean_ctor_set(v___x_2513_, 2, v___x_2512_);
v___y_2501_ = v___y_2506_;
v___y_2502_ = v___x_2513_;
goto v___jp_2500_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotNode___boxed(lean_object* v_kind_2525_, lean_object* v_term_2526_, lean_object* v_nesting_2527_, lean_object* v_name_2528_, lean_object* v_isPseudoKind_2529_){
_start:
{
uint8_t v_isPseudoKind_boxed_2530_; lean_object* v_res_2531_; 
v_isPseudoKind_boxed_2530_ = lean_unbox(v_isPseudoKind_2529_);
v_res_2531_ = l_Lean_Syntax_mkAntiquotNode(v_kind_2525_, v_term_2526_, v_nesting_2527_, v_name_2528_, v_isPseudoKind_boxed_2530_);
return v_res_2531_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isEscapedAntiquot(lean_object* v_stx_2532_){
_start:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; uint8_t v___x_2538_; 
v___x_2533_ = lean_unsigned_to_nat(1u);
v___x_2534_ = l_Lean_Syntax_getArg(v_stx_2532_, v___x_2533_);
v___x_2535_ = l_Lean_Syntax_getArgs(v___x_2534_);
lean_dec(v___x_2534_);
v___x_2536_ = lean_array_get_size(v___x_2535_);
lean_dec_ref(v___x_2535_);
v___x_2537_ = lean_unsigned_to_nat(0u);
v___x_2538_ = lean_nat_dec_eq(v___x_2536_, v___x_2537_);
if (v___x_2538_ == 0)
{
uint8_t v___x_2539_; 
v___x_2539_ = 1;
return v___x_2539_;
}
else
{
uint8_t v___x_2540_; 
v___x_2540_ = 0;
return v___x_2540_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isEscapedAntiquot___boxed(lean_object* v_stx_2541_){
_start:
{
uint8_t v_res_2542_; lean_object* v_r_2543_; 
v_res_2542_ = l_Lean_Syntax_isEscapedAntiquot(v_stx_2541_);
lean_dec(v_stx_2541_);
v_r_2543_ = lean_box(v_res_2542_);
return v_r_2543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_unescapeAntiquot(lean_object* v_stx_2544_){
_start:
{
uint8_t v___x_2545_; 
v___x_2545_ = l_Lean_Syntax_isAntiquot(v_stx_2544_);
if (v___x_2545_ == 0)
{
return v_stx_2544_;
}
else
{
lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; 
v___x_2546_ = lean_unsigned_to_nat(1u);
v___x_2547_ = l_Lean_Syntax_getArg(v_stx_2544_, v___x_2546_);
v___x_2548_ = l_Lean_Syntax_getArgs(v___x_2547_);
lean_dec(v___x_2547_);
v___x_2549_ = lean_array_pop(v___x_2548_);
v___x_2550_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2551_ = lean_box(2);
v___x_2552_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2552_, 0, v___x_2551_);
lean_ctor_set(v___x_2552_, 1, v___x_2550_);
lean_ctor_set(v___x_2552_, 2, v___x_2549_);
v___x_2553_ = l_Lean_Syntax_setArg(v_stx_2544_, v___x_2546_, v___x_2552_);
return v___x_2553_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotTerm(lean_object* v_stx_2554_){
_start:
{
lean_object* v___y_2556_; uint8_t v___x_2567_; 
v___x_2567_ = l_Lean_Syntax_isAntiquot(v_stx_2554_);
if (v___x_2567_ == 0)
{
lean_object* v___x_2568_; lean_object* v___x_2569_; 
v___x_2568_ = lean_unsigned_to_nat(3u);
v___x_2569_ = l_Lean_Syntax_getArg(v_stx_2554_, v___x_2568_);
v___y_2556_ = v___x_2569_;
goto v___jp_2555_;
}
else
{
lean_object* v___x_2570_; lean_object* v___x_2571_; 
v___x_2570_ = lean_unsigned_to_nat(2u);
v___x_2571_ = l_Lean_Syntax_getArg(v_stx_2554_, v___x_2570_);
v___y_2556_ = v___x_2571_;
goto v___jp_2555_;
}
v___jp_2555_:
{
uint8_t v___x_2557_; 
v___x_2557_ = l_Lean_Syntax_isIdent(v___y_2556_);
if (v___x_2557_ == 0)
{
uint8_t v___x_2558_; 
v___x_2558_ = l_Lean_Syntax_isAtom(v___y_2556_);
if (v___x_2558_ == 0)
{
lean_object* v___x_2559_; lean_object* v___x_2560_; 
v___x_2559_ = lean_unsigned_to_nat(1u);
v___x_2560_ = l_Lean_Syntax_getArg(v___y_2556_, v___x_2559_);
lean_dec(v___y_2556_);
return v___x_2560_;
}
else
{
lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; 
v___x_2561_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__12));
v___x_2562_ = lean_unsigned_to_nat(1u);
v___x_2563_ = lean_mk_empty_array_with_capacity(v___x_2562_);
v___x_2564_ = lean_array_push(v___x_2563_, v___y_2556_);
v___x_2565_ = lean_box(2);
v___x_2566_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2566_, 0, v___x_2565_);
lean_ctor_set(v___x_2566_, 1, v___x_2561_);
lean_ctor_set(v___x_2566_, 2, v___x_2564_);
return v___x_2566_;
}
}
else
{
return v___y_2556_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotTerm___boxed(lean_object* v_stx_2572_){
_start:
{
lean_object* v_res_2573_; 
v_res_2573_ = l_Lean_Syntax_getAntiquotTerm(v_stx_2572_);
lean_dec(v_stx_2572_);
return v_res_2573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKind_x3f(lean_object* v_x_2574_){
_start:
{
if (lean_obj_tag(v_x_2574_) == 1)
{
lean_object* v_kind_2575_; 
v_kind_2575_ = lean_ctor_get(v_x_2574_, 1);
if (lean_obj_tag(v_kind_2575_) == 1)
{
lean_object* v_pre_2576_; lean_object* v_str_2577_; 
v_pre_2576_ = lean_ctor_get(v_kind_2575_, 0);
v_str_2577_ = lean_ctor_get(v_kind_2575_, 1);
if (lean_obj_tag(v_pre_2576_) == 1)
{
lean_object* v_pre_2583_; lean_object* v_str_2584_; lean_object* v___x_2585_; uint8_t v___x_2586_; 
v_pre_2583_ = lean_ctor_get(v_pre_2576_, 0);
v_str_2584_ = lean_ctor_get(v_pre_2576_, 1);
v___x_2585_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__4));
v___x_2586_ = lean_string_dec_eq(v_str_2584_, v___x_2585_);
if (v___x_2586_ == 0)
{
lean_object* v___x_2587_; uint8_t v___x_2588_; 
v___x_2587_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2588_ = lean_string_dec_eq(v_str_2577_, v___x_2587_);
if (v___x_2588_ == 0)
{
lean_object* v___x_2589_; 
v___x_2589_ = lean_box(0);
return v___x_2589_;
}
else
{
goto v___jp_2578_;
}
}
else
{
lean_object* v___x_2590_; uint8_t v___x_2591_; 
v___x_2590_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2591_ = lean_string_dec_eq(v_str_2577_, v___x_2590_);
if (v___x_2591_ == 0)
{
lean_object* v___x_2592_; 
v___x_2592_ = lean_box(0);
return v___x_2592_;
}
else
{
lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; 
v___x_2593_ = lean_box(v___x_2591_);
lean_inc(v_pre_2583_);
v___x_2594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2594_, 0, v_pre_2583_);
lean_ctor_set(v___x_2594_, 1, v___x_2593_);
v___x_2595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2595_, 0, v___x_2594_);
return v___x_2595_;
}
}
}
else
{
lean_object* v___x_2596_; uint8_t v___x_2597_; 
v___x_2596_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2597_ = lean_string_dec_eq(v_str_2577_, v___x_2596_);
if (v___x_2597_ == 0)
{
lean_object* v___x_2598_; 
v___x_2598_ = lean_box(0);
return v___x_2598_;
}
else
{
goto v___jp_2578_;
}
}
v___jp_2578_:
{
uint8_t v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; 
v___x_2579_ = 0;
v___x_2580_ = lean_box(v___x_2579_);
lean_inc(v_pre_2576_);
v___x_2581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2581_, 0, v_pre_2576_);
lean_ctor_set(v___x_2581_, 1, v___x_2580_);
v___x_2582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2582_, 0, v___x_2581_);
return v___x_2582_;
}
}
else
{
lean_object* v___x_2599_; 
v___x_2599_ = lean_box(0);
return v___x_2599_;
}
}
else
{
lean_object* v___x_2600_; 
v___x_2600_ = lean_box(0);
return v___x_2600_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKind_x3f___boxed(lean_object* v_x_2601_){
_start:
{
lean_object* v_res_2602_; 
v_res_2602_ = l_Lean_Syntax_antiquotKind_x3f(v_x_2601_);
lean_dec(v_x_2601_);
return v_res_2602_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(lean_object* v_as_2603_, size_t v_i_2604_, size_t v_stop_2605_, lean_object* v_b_2606_){
_start:
{
lean_object* v___y_2608_; uint8_t v___x_2612_; 
v___x_2612_ = lean_usize_dec_eq(v_i_2604_, v_stop_2605_);
if (v___x_2612_ == 0)
{
lean_object* v___x_2613_; lean_object* v___x_2614_; 
v___x_2613_ = lean_array_uget_borrowed(v_as_2603_, v_i_2604_);
v___x_2614_ = l_Lean_Syntax_antiquotKind_x3f(v___x_2613_);
if (lean_obj_tag(v___x_2614_) == 0)
{
v___y_2608_ = v_b_2606_;
goto v___jp_2607_;
}
else
{
lean_object* v_val_2615_; lean_object* v___x_2616_; 
v_val_2615_ = lean_ctor_get(v___x_2614_, 0);
lean_inc(v_val_2615_);
lean_dec_ref_known(v___x_2614_, 1);
v___x_2616_ = lean_array_push(v_b_2606_, v_val_2615_);
v___y_2608_ = v___x_2616_;
goto v___jp_2607_;
}
}
else
{
return v_b_2606_;
}
v___jp_2607_:
{
size_t v___x_2609_; size_t v___x_2610_; 
v___x_2609_ = ((size_t)1ULL);
v___x_2610_ = lean_usize_add(v_i_2604_, v___x_2609_);
v_i_2604_ = v___x_2610_;
v_b_2606_ = v___y_2608_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0___boxed(lean_object* v_as_2617_, lean_object* v_i_2618_, lean_object* v_stop_2619_, lean_object* v_b_2620_){
_start:
{
size_t v_i_boxed_2621_; size_t v_stop_boxed_2622_; lean_object* v_res_2623_; 
v_i_boxed_2621_ = lean_unbox_usize(v_i_2618_);
lean_dec(v_i_2618_);
v_stop_boxed_2622_ = lean_unbox_usize(v_stop_2619_);
lean_dec(v_stop_2619_);
v_res_2623_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(v_as_2617_, v_i_boxed_2621_, v_stop_boxed_2622_, v_b_2620_);
lean_dec_ref(v_as_2617_);
return v_res_2623_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0(lean_object* v_as_2626_, lean_object* v_start_2627_, lean_object* v_stop_2628_){
_start:
{
lean_object* v___x_2629_; uint8_t v___x_2630_; 
v___x_2629_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0___closed__0));
v___x_2630_ = lean_nat_dec_lt(v_start_2627_, v_stop_2628_);
if (v___x_2630_ == 0)
{
return v___x_2629_;
}
else
{
lean_object* v___x_2631_; uint8_t v___x_2632_; 
v___x_2631_ = lean_array_get_size(v_as_2626_);
v___x_2632_ = lean_nat_dec_le(v_stop_2628_, v___x_2631_);
if (v___x_2632_ == 0)
{
uint8_t v___x_2633_; 
v___x_2633_ = lean_nat_dec_lt(v_start_2627_, v___x_2631_);
if (v___x_2633_ == 0)
{
return v___x_2629_;
}
else
{
size_t v___x_2634_; size_t v___x_2635_; lean_object* v___x_2636_; 
v___x_2634_ = lean_usize_of_nat(v_start_2627_);
v___x_2635_ = lean_usize_of_nat(v___x_2631_);
v___x_2636_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(v_as_2626_, v___x_2634_, v___x_2635_, v___x_2629_);
return v___x_2636_;
}
}
else
{
size_t v___x_2637_; size_t v___x_2638_; lean_object* v___x_2639_; 
v___x_2637_ = lean_usize_of_nat(v_start_2627_);
v___x_2638_ = lean_usize_of_nat(v_stop_2628_);
v___x_2639_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(v_as_2626_, v___x_2637_, v___x_2638_, v___x_2629_);
return v___x_2639_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0___boxed(lean_object* v_as_2640_, lean_object* v_start_2641_, lean_object* v_stop_2642_){
_start:
{
lean_object* v_res_2643_; 
v_res_2643_ = l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0(v_as_2640_, v_start_2641_, v_stop_2642_);
lean_dec(v_stop_2642_);
lean_dec(v_start_2641_);
lean_dec_ref(v_as_2640_);
return v_res_2643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKinds(lean_object* v_stx_2644_){
_start:
{
lean_object* v___x_2645_; uint8_t v___x_2646_; 
v___x_2645_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
lean_inc(v_stx_2644_);
v___x_2646_ = l_Lean_Syntax_isOfKind(v_stx_2644_, v___x_2645_);
if (v___x_2646_ == 0)
{
lean_object* v___x_2647_; 
v___x_2647_ = l_Lean_Syntax_antiquotKind_x3f(v_stx_2644_);
lean_dec(v_stx_2644_);
if (lean_obj_tag(v___x_2647_) == 0)
{
lean_object* v___x_2648_; 
v___x_2648_ = lean_box(0);
return v___x_2648_;
}
else
{
lean_object* v_val_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; 
v_val_2649_ = lean_ctor_get(v___x_2647_, 0);
lean_inc(v_val_2649_);
lean_dec_ref_known(v___x_2647_, 1);
v___x_2650_ = lean_box(0);
v___x_2651_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2651_, 0, v_val_2649_);
lean_ctor_set(v___x_2651_, 1, v___x_2650_);
return v___x_2651_;
}
}
else
{
lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; 
v___x_2652_ = l_Lean_Syntax_getArgs(v_stx_2644_);
lean_dec(v_stx_2644_);
v___x_2653_ = lean_unsigned_to_nat(0u);
v___x_2654_ = lean_array_get_size(v___x_2652_);
v___x_2655_ = l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0(v___x_2652_, v___x_2653_, v___x_2654_);
lean_dec_ref(v___x_2652_);
v___x_2656_ = lean_array_to_list(v___x_2655_);
return v___x_2656_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSpliceKind_x3f(lean_object* v_x_2658_){
_start:
{
if (lean_obj_tag(v_x_2658_) == 1)
{
lean_object* v_kind_2659_; 
v_kind_2659_ = lean_ctor_get(v_x_2658_, 1);
if (lean_obj_tag(v_kind_2659_) == 1)
{
lean_object* v_pre_2660_; lean_object* v_str_2661_; lean_object* v___x_2662_; uint8_t v___x_2663_; 
v_pre_2660_ = lean_ctor_get(v_kind_2659_, 0);
v_str_2661_ = lean_ctor_get(v_kind_2659_, 1);
v___x_2662_ = ((lean_object*)(l_Lean_Syntax_antiquotSpliceKind_x3f___closed__0));
v___x_2663_ = lean_string_dec_eq(v_str_2661_, v___x_2662_);
if (v___x_2663_ == 0)
{
lean_object* v___x_2664_; 
v___x_2664_ = lean_box(0);
return v___x_2664_;
}
else
{
lean_object* v___x_2665_; 
lean_inc(v_pre_2660_);
v___x_2665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2665_, 0, v_pre_2660_);
return v___x_2665_;
}
}
else
{
lean_object* v___x_2666_; 
v___x_2666_ = lean_box(0);
return v___x_2666_;
}
}
else
{
lean_object* v___x_2667_; 
v___x_2667_ = lean_box(0);
return v___x_2667_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSpliceKind_x3f___boxed(lean_object* v_x_2668_){
_start:
{
lean_object* v_res_2669_; 
v_res_2669_ = l_Lean_Syntax_antiquotSpliceKind_x3f(v_x_2668_);
lean_dec(v_x_2668_);
return v_res_2669_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquotSplice(lean_object* v_stx_2670_){
_start:
{
lean_object* v___x_2671_; 
v___x_2671_ = l_Lean_Syntax_antiquotSpliceKind_x3f(v_stx_2670_);
if (lean_obj_tag(v___x_2671_) == 0)
{
uint8_t v___x_2672_; 
v___x_2672_ = 0;
return v___x_2672_;
}
else
{
uint8_t v___x_2673_; 
lean_dec_ref_known(v___x_2671_, 1);
v___x_2673_ = 1;
return v___x_2673_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquotSplice___boxed(lean_object* v_stx_2674_){
_start:
{
uint8_t v_res_2675_; lean_object* v_r_2676_; 
v_res_2675_ = l_Lean_Syntax_isAntiquotSplice(v_stx_2674_);
lean_dec(v_stx_2674_);
v_r_2676_ = lean_box(v_res_2675_);
return v_r_2676_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceContents(lean_object* v_stx_2677_){
_start:
{
lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; 
v___x_2678_ = lean_unsigned_to_nat(3u);
v___x_2679_ = l_Lean_Syntax_getArg(v_stx_2677_, v___x_2678_);
v___x_2680_ = l_Lean_Syntax_getArgs(v___x_2679_);
lean_dec(v___x_2679_);
return v___x_2680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceContents___boxed(lean_object* v_stx_2681_){
_start:
{
lean_object* v_res_2682_; 
v_res_2682_ = l_Lean_Syntax_getAntiquotSpliceContents(v_stx_2681_);
lean_dec(v_stx_2681_);
return v_res_2682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceSuffix(lean_object* v_stx_2683_){
_start:
{
uint8_t v___x_2684_; 
v___x_2684_ = l_Lean_Syntax_isAntiquotSplice(v_stx_2683_);
if (v___x_2684_ == 0)
{
lean_object* v___x_2685_; lean_object* v___x_2686_; 
v___x_2685_ = lean_unsigned_to_nat(1u);
v___x_2686_ = l_Lean_Syntax_getArg(v_stx_2683_, v___x_2685_);
return v___x_2686_;
}
else
{
lean_object* v___x_2687_; lean_object* v___x_2688_; 
v___x_2687_ = lean_unsigned_to_nat(5u);
v___x_2688_ = l_Lean_Syntax_getArg(v_stx_2683_, v___x_2687_);
return v___x_2688_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceSuffix___boxed(lean_object* v_stx_2689_){
_start:
{
lean_object* v_res_2690_; 
v_res_2690_ = l_Lean_Syntax_getAntiquotSpliceSuffix(v_stx_2689_);
lean_dec(v_stx_2689_);
return v_res_2690_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__3(void){
_start:
{
lean_object* v___x_2695_; lean_object* v___x_2696_; 
v___x_2695_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSpliceNode___closed__2));
v___x_2696_ = l_Lean_mkAtom(v___x_2695_);
return v___x_2696_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__5(void){
_start:
{
lean_object* v___x_2698_; lean_object* v___x_2699_; 
v___x_2698_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSpliceNode___closed__4));
v___x_2699_ = l_Lean_mkAtom(v___x_2698_);
return v___x_2699_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__6(void){
_start:
{
lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; 
v___x_2700_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2701_ = lean_unsigned_to_nat(6u);
v___x_2702_ = lean_mk_empty_array_with_capacity(v___x_2701_);
v___x_2703_ = lean_array_push(v___x_2702_, v___x_2700_);
return v___x_2703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotSpliceNode(lean_object* v_kind_2704_, lean_object* v_contents_2705_, lean_object* v_suffix_2706_, lean_object* v_nesting_2707_){
_start:
{
lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v_nesting_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; 
v___x_2708_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2709_ = lean_mk_array(v_nesting_2707_, v___x_2708_);
v___x_2710_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2711_ = lean_box(2);
v_nesting_2712_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_nesting_2712_, 0, v___x_2711_);
lean_ctor_set(v_nesting_2712_, 1, v___x_2710_);
lean_ctor_set(v_nesting_2712_, 2, v___x_2709_);
v___x_2713_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSpliceNode___closed__1));
v___x_2714_ = l_Lean_Name_append(v_kind_2704_, v___x_2713_);
v___x_2715_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotSpliceNode___closed__3, &l_Lean_Syntax_mkAntiquotSpliceNode___closed__3_once, _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__3);
v___x_2716_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2716_, 0, v___x_2711_);
lean_ctor_set(v___x_2716_, 1, v___x_2710_);
lean_ctor_set(v___x_2716_, 2, v_contents_2705_);
v___x_2717_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotSpliceNode___closed__5, &l_Lean_Syntax_mkAntiquotSpliceNode___closed__5_once, _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__5);
v___x_2718_ = l_Lean_mkAtom(v_suffix_2706_);
v___x_2719_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotSpliceNode___closed__6, &l_Lean_Syntax_mkAntiquotSpliceNode___closed__6_once, _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__6);
v___x_2720_ = lean_array_push(v___x_2719_, v_nesting_2712_);
v___x_2721_ = lean_array_push(v___x_2720_, v___x_2715_);
v___x_2722_ = lean_array_push(v___x_2721_, v___x_2716_);
v___x_2723_ = lean_array_push(v___x_2722_, v___x_2717_);
v___x_2724_ = lean_array_push(v___x_2723_, v___x_2718_);
v___x_2725_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2725_, 0, v___x_2711_);
lean_ctor_set(v___x_2725_, 1, v___x_2714_);
lean_ctor_set(v___x_2725_, 2, v___x_2724_);
return v___x_2725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSuffixSplice_x3f(lean_object* v_x_2727_){
_start:
{
if (lean_obj_tag(v_x_2727_) == 1)
{
lean_object* v_kind_2728_; 
v_kind_2728_ = lean_ctor_get(v_x_2727_, 1);
if (lean_obj_tag(v_kind_2728_) == 1)
{
lean_object* v_pre_2729_; lean_object* v_str_2730_; lean_object* v___x_2731_; uint8_t v___x_2732_; 
v_pre_2729_ = lean_ctor_get(v_kind_2728_, 0);
v_str_2730_ = lean_ctor_get(v_kind_2728_, 1);
v___x_2731_ = ((lean_object*)(l_Lean_Syntax_antiquotSuffixSplice_x3f___closed__0));
v___x_2732_ = lean_string_dec_eq(v_str_2730_, v___x_2731_);
if (v___x_2732_ == 0)
{
lean_object* v___x_2733_; 
v___x_2733_ = lean_box(0);
return v___x_2733_;
}
else
{
lean_object* v___x_2734_; 
lean_inc(v_pre_2729_);
v___x_2734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2734_, 0, v_pre_2729_);
return v___x_2734_;
}
}
else
{
lean_object* v___x_2735_; 
v___x_2735_ = lean_box(0);
return v___x_2735_;
}
}
else
{
lean_object* v___x_2736_; 
v___x_2736_ = lean_box(0);
return v___x_2736_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSuffixSplice_x3f___boxed(lean_object* v_x_2737_){
_start:
{
lean_object* v_res_2738_; 
v_res_2738_ = l_Lean_Syntax_antiquotSuffixSplice_x3f(v_x_2737_);
lean_dec(v_x_2737_);
return v_res_2738_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquotSuffixSplice(lean_object* v_stx_2739_){
_start:
{
lean_object* v___x_2740_; 
v___x_2740_ = l_Lean_Syntax_antiquotSuffixSplice_x3f(v_stx_2739_);
if (lean_obj_tag(v___x_2740_) == 0)
{
uint8_t v___x_2741_; 
v___x_2741_ = 0;
return v___x_2741_;
}
else
{
uint8_t v___x_2742_; 
lean_dec_ref_known(v___x_2740_, 1);
v___x_2742_ = 1;
return v___x_2742_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquotSuffixSplice___boxed(lean_object* v_stx_2743_){
_start:
{
uint8_t v_res_2744_; lean_object* v_r_2745_; 
v_res_2744_ = l_Lean_Syntax_isAntiquotSuffixSplice(v_stx_2743_);
lean_dec(v_stx_2743_);
v_r_2745_ = lean_box(v_res_2744_);
return v_r_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSuffixSpliceInner(lean_object* v_stx_2746_){
_start:
{
lean_object* v___x_2747_; lean_object* v___x_2748_; 
v___x_2747_ = lean_unsigned_to_nat(0u);
v___x_2748_ = l_Lean_Syntax_getArg(v_stx_2746_, v___x_2747_);
return v___x_2748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSuffixSpliceInner___boxed(lean_object* v_stx_2749_){
_start:
{
lean_object* v_res_2750_; 
v_res_2750_ = l_Lean_Syntax_getAntiquotSuffixSpliceInner(v_stx_2749_);
lean_dec(v_stx_2749_);
return v_res_2750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotSuffixSpliceNode(lean_object* v_kind_2753_, lean_object* v_inner_2754_, lean_object* v_suffix_2755_){
_start:
{
lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; 
v___x_2756_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSuffixSpliceNode___closed__0));
v___x_2757_ = l_Lean_Name_append(v_kind_2753_, v___x_2756_);
v___x_2758_ = l_Lean_mkAtom(v_suffix_2755_);
v___x_2759_ = lean_unsigned_to_nat(2u);
v___x_2760_ = lean_mk_empty_array_with_capacity(v___x_2759_);
v___x_2761_ = lean_array_push(v___x_2760_, v_inner_2754_);
v___x_2762_ = lean_array_push(v___x_2761_, v___x_2758_);
v___x_2763_ = lean_box(2);
v___x_2764_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2764_, 0, v___x_2763_);
lean_ctor_set(v___x_2764_, 1, v___x_2757_);
lean_ctor_set(v___x_2764_, 2, v___x_2762_);
return v___x_2764_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isTokenAntiquot(lean_object* v_stx_2768_){
_start:
{
lean_object* v___x_2769_; uint8_t v___x_2770_; 
v___x_2769_ = ((lean_object*)(l_Lean_Syntax_isTokenAntiquot___closed__1));
v___x_2770_ = l_Lean_Syntax_isOfKind(v_stx_2768_, v___x_2769_);
return v___x_2770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isTokenAntiquot___boxed(lean_object* v_stx_2771_){
_start:
{
uint8_t v_res_2772_; lean_object* v_r_2773_; 
v_res_2772_ = l_Lean_Syntax_isTokenAntiquot(v_stx_2771_);
v_r_2773_ = lean_box(v_res_2772_);
return v_r_2773_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAnyAntiquot(lean_object* v_stx_2774_){
_start:
{
uint8_t v___x_2775_; 
v___x_2775_ = l_Lean_Syntax_isAntiquot(v_stx_2774_);
if (v___x_2775_ == 0)
{
uint8_t v___x_2776_; 
v___x_2776_ = l_Lean_Syntax_isAntiquotSplice(v_stx_2774_);
if (v___x_2776_ == 0)
{
uint8_t v___x_2777_; 
v___x_2777_ = l_Lean_Syntax_isAntiquotSuffixSplice(v_stx_2774_);
if (v___x_2777_ == 0)
{
uint8_t v___x_2778_; 
v___x_2778_ = l_Lean_Syntax_isTokenAntiquot(v_stx_2774_);
return v___x_2778_;
}
else
{
lean_dec(v_stx_2774_);
return v___x_2777_;
}
}
else
{
lean_dec(v_stx_2774_);
return v___x_2776_;
}
}
else
{
lean_dec(v_stx_2774_);
return v___x_2775_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAnyAntiquot___boxed(lean_object* v_stx_2779_){
_start:
{
uint8_t v_res_2780_; lean_object* v_r_2781_; 
v_res_2780_ = l_Lean_Syntax_isAnyAntiquot(v_stx_2779_);
v_r_2781_ = lean_box(v_res_2780_);
return v_r_2781_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(lean_object* v_upperBound_2785_, lean_object* v_stx_2786_, lean_object* v_visit_2787_, lean_object* v_stack_2788_, lean_object* v_accept_2789_, lean_object* v_a_2790_, lean_object* v_b_2791_){
_start:
{
lean_object* v_a_2793_; uint8_t v___x_2797_; 
v___x_2797_ = lean_nat_dec_lt(v_a_2790_, v_upperBound_2785_);
if (v___x_2797_ == 0)
{
lean_dec(v_a_2790_);
lean_dec_ref(v_accept_2789_);
lean_dec(v_stack_2788_);
lean_dec_ref(v_visit_2787_);
lean_dec(v_stx_2786_);
lean_inc_ref(v_b_2791_);
return v_b_2791_;
}
else
{
lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; uint8_t v___x_2802_; 
v___x_2798_ = lean_box(0);
v___x_2799_ = ((lean_object*)(l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go___closed__0));
v___x_2800_ = l_Lean_Syntax_getArg(v_stx_2786_, v_a_2790_);
lean_inc_ref(v_visit_2787_);
lean_inc(v___x_2800_);
v___x_2801_ = lean_apply_1(v_visit_2787_, v___x_2800_);
v___x_2802_ = lean_unbox(v___x_2801_);
if (v___x_2802_ == 0)
{
lean_dec(v___x_2800_);
v_a_2793_ = v___x_2799_;
goto v___jp_2792_;
}
else
{
lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; 
lean_inc(v_a_2790_);
lean_inc(v_stx_2786_);
v___x_2803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2803_, 0, v_stx_2786_);
lean_ctor_set(v___x_2803_, 1, v_a_2790_);
lean_inc(v_stack_2788_);
v___x_2804_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2804_, 0, v___x_2803_);
lean_ctor_set(v___x_2804_, 1, v_stack_2788_);
lean_inc_ref(v_accept_2789_);
lean_inc_ref(v_visit_2787_);
v___x_2805_ = l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go(v_visit_2787_, v_accept_2789_, v___x_2804_, v___x_2800_);
if (lean_obj_tag(v___x_2805_) == 1)
{
lean_object* v___x_2806_; lean_object* v___x_2807_; 
lean_dec(v_a_2790_);
lean_dec_ref(v_accept_2789_);
lean_dec(v_stack_2788_);
lean_dec_ref(v_visit_2787_);
lean_dec(v_stx_2786_);
v___x_2806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2806_, 0, v___x_2805_);
v___x_2807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2807_, 0, v___x_2806_);
lean_ctor_set(v___x_2807_, 1, v___x_2798_);
return v___x_2807_;
}
else
{
lean_dec(v___x_2805_);
v_a_2793_ = v___x_2799_;
goto v___jp_2792_;
}
}
}
v___jp_2792_:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; 
v___x_2794_ = lean_unsigned_to_nat(1u);
v___x_2795_ = lean_nat_add(v_a_2790_, v___x_2794_);
lean_dec(v_a_2790_);
v_a_2790_ = v___x_2795_;
v_b_2791_ = v_a_2793_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go(lean_object* v_visit_2808_, lean_object* v_accept_2809_, lean_object* v_stack_2810_, lean_object* v_stx_2811_){
_start:
{
lean_object* v___x_2812_; uint8_t v___x_2813_; 
lean_inc_ref(v_accept_2809_);
lean_inc(v_stx_2811_);
v___x_2812_ = lean_apply_1(v_accept_2809_, v_stx_2811_);
v___x_2813_ = lean_unbox(v___x_2812_);
if (v___x_2813_ == 0)
{
lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v_fst_2819_; 
v___x_2814_ = l_Lean_Syntax_getNumArgs(v_stx_2811_);
v___x_2815_ = lean_unsigned_to_nat(0u);
v___x_2816_ = lean_box(0);
v___x_2817_ = ((lean_object*)(l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go___closed__0));
v___x_2818_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(v___x_2814_, v_stx_2811_, v_visit_2808_, v_stack_2810_, v_accept_2809_, v___x_2815_, v___x_2817_);
lean_dec(v___x_2814_);
v_fst_2819_ = lean_ctor_get(v___x_2818_, 0);
lean_inc(v_fst_2819_);
lean_dec_ref(v___x_2818_);
if (lean_obj_tag(v_fst_2819_) == 0)
{
return v___x_2816_;
}
else
{
lean_object* v_val_2820_; 
v_val_2820_ = lean_ctor_get(v_fst_2819_, 0);
lean_inc(v_val_2820_);
lean_dec_ref_known(v_fst_2819_, 1);
return v_val_2820_;
}
}
else
{
lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; 
lean_dec_ref(v_accept_2809_);
lean_dec_ref(v_visit_2808_);
v___x_2821_ = lean_unsigned_to_nat(0u);
v___x_2822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2822_, 0, v_stx_2811_);
lean_ctor_set(v___x_2822_, 1, v___x_2821_);
v___x_2823_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2823_, 0, v___x_2822_);
lean_ctor_set(v___x_2823_, 1, v_stack_2810_);
v___x_2824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2824_, 0, v___x_2823_);
return v___x_2824_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg___boxed(lean_object* v_upperBound_2825_, lean_object* v_stx_2826_, lean_object* v_visit_2827_, lean_object* v_stack_2828_, lean_object* v_accept_2829_, lean_object* v_a_2830_, lean_object* v_b_2831_){
_start:
{
lean_object* v_res_2832_; 
v_res_2832_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(v_upperBound_2825_, v_stx_2826_, v_visit_2827_, v_stack_2828_, v_accept_2829_, v_a_2830_, v_b_2831_);
lean_dec_ref(v_b_2831_);
lean_dec(v_upperBound_2825_);
return v_res_2832_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0(lean_object* v_upperBound_2833_, lean_object* v_stx_2834_, lean_object* v_visit_2835_, lean_object* v_stack_2836_, lean_object* v_accept_2837_, lean_object* v_inst_2838_, lean_object* v_R_2839_, lean_object* v_a_2840_, lean_object* v_b_2841_, lean_object* v_c_2842_){
_start:
{
lean_object* v___x_2843_; 
v___x_2843_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(v_upperBound_2833_, v_stx_2834_, v_visit_2835_, v_stack_2836_, v_accept_2837_, v_a_2840_, v_b_2841_);
return v___x_2843_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___boxed(lean_object* v_upperBound_2844_, lean_object* v_stx_2845_, lean_object* v_visit_2846_, lean_object* v_stack_2847_, lean_object* v_accept_2848_, lean_object* v_inst_2849_, lean_object* v_R_2850_, lean_object* v_a_2851_, lean_object* v_b_2852_, lean_object* v_c_2853_){
_start:
{
lean_object* v_res_2854_; 
v_res_2854_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0(v_upperBound_2844_, v_stx_2845_, v_visit_2846_, v_stack_2847_, v_accept_2848_, v_inst_2849_, v_R_2850_, v_a_2851_, v_b_2852_, v_c_2853_);
lean_dec_ref(v_b_2852_);
lean_dec(v_upperBound_2844_);
return v_res_2854_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_findStack_x3f(lean_object* v_root_2855_, lean_object* v_visit_2856_, lean_object* v_accept_2857_){
_start:
{
lean_object* v___x_2858_; uint8_t v___x_2859_; 
lean_inc_ref(v_visit_2856_);
lean_inc(v_root_2855_);
v___x_2858_ = lean_apply_1(v_visit_2856_, v_root_2855_);
v___x_2859_ = lean_unbox(v___x_2858_);
if (v___x_2859_ == 0)
{
lean_object* v___x_2860_; 
lean_dec_ref(v_accept_2857_);
lean_dec_ref(v_visit_2856_);
lean_dec(v_root_2855_);
v___x_2860_ = lean_box(0);
return v___x_2860_;
}
else
{
lean_object* v___x_2861_; lean_object* v___x_2862_; 
v___x_2861_ = lean_box(0);
v___x_2862_ = l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go(v_visit_2856_, v_accept_2857_, v___x_2861_, v_root_2855_);
return v___x_2862_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_Stack_matches___lam__0(uint8_t v___x_2863_, lean_object* v_x_2864_, lean_object* v_p_2865_){
_start:
{
if (lean_obj_tag(v_p_2865_) == 0)
{
lean_dec_ref(v_x_2864_);
return v___x_2863_;
}
else
{
lean_object* v_fst_2866_; lean_object* v_val_2867_; uint8_t v___x_2868_; 
v_fst_2866_ = lean_ctor_get(v_x_2864_, 0);
lean_inc(v_fst_2866_);
lean_dec_ref(v_x_2864_);
v_val_2867_ = lean_ctor_get(v_p_2865_, 0);
v___x_2868_ = l_Lean_Syntax_isOfKind(v_fst_2866_, v_val_2867_);
return v___x_2868_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Stack_matches___lam__0___boxed(lean_object* v___x_2869_, lean_object* v_x_2870_, lean_object* v_p_2871_){
_start:
{
uint8_t v___x_123__boxed_2872_; uint8_t v_res_2873_; lean_object* v_r_2874_; 
v___x_123__boxed_2872_ = lean_unbox(v___x_2869_);
v_res_2873_ = l_Lean_Syntax_Stack_matches___lam__0(v___x_123__boxed_2872_, v_x_2870_, v_p_2871_);
lean_dec(v_p_2871_);
v_r_2874_ = lean_box(v_res_2873_);
return v_r_2874_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Lean_Syntax_Stack_matches_spec__0(lean_object* v_x_2875_){
_start:
{
if (lean_obj_tag(v_x_2875_) == 0)
{
uint8_t v___x_2876_; 
v___x_2876_ = 1;
return v___x_2876_;
}
else
{
lean_object* v_head_2877_; uint8_t v___x_2878_; 
v_head_2877_ = lean_ctor_get(v_x_2875_, 0);
v___x_2878_ = lean_unbox(v_head_2877_);
if (v___x_2878_ == 0)
{
uint8_t v___x_2879_; 
v___x_2879_ = lean_unbox(v_head_2877_);
return v___x_2879_;
}
else
{
lean_object* v_tail_2880_; 
v_tail_2880_ = lean_ctor_get(v_x_2875_, 1);
v_x_2875_ = v_tail_2880_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Lean_Syntax_Stack_matches_spec__0___boxed(lean_object* v_x_2882_){
_start:
{
uint8_t v_res_2883_; lean_object* v_r_2884_; 
v_res_2883_ = l_List_all___at___00Lean_Syntax_Stack_matches_spec__0(v_x_2882_);
lean_dec(v_x_2882_);
v_r_2884_ = lean_box(v_res_2883_);
return v_r_2884_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_Stack_matches(lean_object* v_stack_2887_, lean_object* v_pattern_2888_){
_start:
{
lean_object* v___x_2889_; lean_object* v___x_2890_; uint8_t v___x_2891_; 
v___x_2889_ = l_List_lengthTR___redArg(v_pattern_2888_);
v___x_2890_ = l_List_lengthTR___redArg(v_stack_2887_);
v___x_2891_ = lean_nat_dec_le(v___x_2889_, v___x_2890_);
lean_dec(v___x_2890_);
lean_dec(v___x_2889_);
if (v___x_2891_ == 0)
{
lean_dec(v_pattern_2888_);
lean_dec(v_stack_2887_);
return v___x_2891_;
}
else
{
lean_object* v___x_2892_; lean_object* v___f_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; uint8_t v___x_2896_; 
v___x_2892_ = lean_box(v___x_2891_);
v___f_2893_ = lean_alloc_closure((void*)(l_Lean_Syntax_Stack_matches___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2893_, 0, v___x_2892_);
v___x_2894_ = ((lean_object*)(l_Lean_Syntax_Stack_matches___closed__0));
v___x_2895_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_box(0), lean_box(0), lean_box(0), v___f_2893_, v_stack_2887_, v_pattern_2888_, v___x_2894_);
v___x_2896_ = l_List_all___at___00Lean_Syntax_Stack_matches_spec__0(v___x_2895_);
lean_dec(v___x_2895_);
return v___x_2896_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Stack_matches___boxed(lean_object* v_stack_2897_, lean_object* v_pattern_2898_){
_start:
{
uint8_t v_res_2899_; lean_object* v_r_2900_; 
v_res_2899_ = l_Lean_Syntax_Stack_matches(v_stack_2897_, v_pattern_2898_);
v_r_2900_ = lean_box(v_res_2899_);
return v_r_2900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_addTrailing_x3f(lean_object* v_stx_2901_, lean_object* v_trailing_2902_){
_start:
{
lean_object* v___x_2903_; 
v___x_2903_ = l_Lean_Syntax_getTailInfo_x3f(v_stx_2901_);
if (lean_obj_tag(v___x_2903_) == 1)
{
lean_object* v_val_2904_; lean_object* v___x_2906_; uint8_t v_isShared_2907_; uint8_t v_isSharedCheck_2939_; 
v_val_2904_ = lean_ctor_get(v___x_2903_, 0);
v_isSharedCheck_2939_ = !lean_is_exclusive(v___x_2903_);
if (v_isSharedCheck_2939_ == 0)
{
v___x_2906_ = v___x_2903_;
v_isShared_2907_ = v_isSharedCheck_2939_;
goto v_resetjp_2905_;
}
else
{
lean_inc(v_val_2904_);
lean_dec(v___x_2903_);
v___x_2906_ = lean_box(0);
v_isShared_2907_ = v_isSharedCheck_2939_;
goto v_resetjp_2905_;
}
v_resetjp_2905_:
{
if (lean_obj_tag(v_val_2904_) == 0)
{
lean_object* v_trailing_2908_; lean_object* v_leading_2909_; lean_object* v_pos_2910_; lean_object* v_endPos_2911_; lean_object* v___x_2913_; uint8_t v_isShared_2914_; uint8_t v_isSharedCheck_2937_; 
v_trailing_2908_ = lean_ctor_get(v_val_2904_, 2);
v_leading_2909_ = lean_ctor_get(v_val_2904_, 0);
v_pos_2910_ = lean_ctor_get(v_val_2904_, 1);
v_endPos_2911_ = lean_ctor_get(v_val_2904_, 3);
v_isSharedCheck_2937_ = !lean_is_exclusive(v_val_2904_);
if (v_isSharedCheck_2937_ == 0)
{
v___x_2913_ = v_val_2904_;
v_isShared_2914_ = v_isSharedCheck_2937_;
goto v_resetjp_2912_;
}
else
{
lean_inc(v_endPos_2911_);
lean_inc(v_trailing_2908_);
lean_inc(v_pos_2910_);
lean_inc(v_leading_2909_);
lean_dec(v_val_2904_);
v___x_2913_ = lean_box(0);
v_isShared_2914_ = v_isSharedCheck_2937_;
goto v_resetjp_2912_;
}
v_resetjp_2912_:
{
lean_object* v_str_2915_; lean_object* v_startPos_2916_; lean_object* v_stopPos_2917_; lean_object* v_startPos_2918_; lean_object* v_stopPos_2919_; lean_object* v___x_2921_; uint8_t v_isShared_2922_; uint8_t v_isSharedCheck_2935_; 
v_str_2915_ = lean_ctor_get(v_trailing_2908_, 0);
lean_inc_ref(v_str_2915_);
v_startPos_2916_ = lean_ctor_get(v_trailing_2908_, 1);
lean_inc(v_startPos_2916_);
v_stopPos_2917_ = lean_ctor_get(v_trailing_2908_, 2);
lean_inc(v_stopPos_2917_);
lean_dec_ref(v_trailing_2908_);
v_startPos_2918_ = lean_ctor_get(v_trailing_2902_, 1);
v_stopPos_2919_ = lean_ctor_get(v_trailing_2902_, 2);
v_isSharedCheck_2935_ = !lean_is_exclusive(v_trailing_2902_);
if (v_isSharedCheck_2935_ == 0)
{
lean_object* v_unused_2936_; 
v_unused_2936_ = lean_ctor_get(v_trailing_2902_, 0);
lean_dec(v_unused_2936_);
v___x_2921_ = v_trailing_2902_;
v_isShared_2922_ = v_isSharedCheck_2935_;
goto v_resetjp_2920_;
}
else
{
lean_inc(v_stopPos_2919_);
lean_inc(v_startPos_2918_);
lean_dec(v_trailing_2902_);
v___x_2921_ = lean_box(0);
v_isShared_2922_ = v_isSharedCheck_2935_;
goto v_resetjp_2920_;
}
v_resetjp_2920_:
{
uint8_t v_decide_2923_; 
v_decide_2923_ = lean_nat_dec_eq(v_stopPos_2917_, v_startPos_2918_);
lean_dec(v_startPos_2918_);
lean_dec(v_stopPos_2917_);
if (v_decide_2923_ == 0)
{
lean_object* v___x_2924_; 
lean_del_object(v___x_2921_);
lean_dec(v_stopPos_2919_);
lean_dec(v_startPos_2916_);
lean_dec_ref(v_str_2915_);
lean_del_object(v___x_2913_);
lean_dec(v_endPos_2911_);
lean_dec(v_pos_2910_);
lean_dec_ref(v_leading_2909_);
lean_del_object(v___x_2906_);
lean_dec(v_stx_2901_);
v___x_2924_ = lean_box(0);
return v___x_2924_;
}
else
{
lean_object* v_trailing_2926_; 
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 1, v_startPos_2916_);
lean_ctor_set(v___x_2921_, 0, v_str_2915_);
v_trailing_2926_ = v___x_2921_;
goto v_reusejp_2925_;
}
else
{
lean_object* v_reuseFailAlloc_2934_; 
v_reuseFailAlloc_2934_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2934_, 0, v_str_2915_);
lean_ctor_set(v_reuseFailAlloc_2934_, 1, v_startPos_2916_);
lean_ctor_set(v_reuseFailAlloc_2934_, 2, v_stopPos_2919_);
v_trailing_2926_ = v_reuseFailAlloc_2934_;
goto v_reusejp_2925_;
}
v_reusejp_2925_:
{
lean_object* v___x_2928_; 
if (v_isShared_2914_ == 0)
{
lean_ctor_set(v___x_2913_, 2, v_trailing_2926_);
v___x_2928_ = v___x_2913_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2933_; 
v_reuseFailAlloc_2933_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2933_, 0, v_leading_2909_);
lean_ctor_set(v_reuseFailAlloc_2933_, 1, v_pos_2910_);
lean_ctor_set(v_reuseFailAlloc_2933_, 2, v_trailing_2926_);
lean_ctor_set(v_reuseFailAlloc_2933_, 3, v_endPos_2911_);
v___x_2928_ = v_reuseFailAlloc_2933_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
lean_object* v___x_2929_; lean_object* v___x_2931_; 
v___x_2929_ = l_Lean_Syntax_setTailInfo(v_stx_2901_, v___x_2928_);
if (v_isShared_2907_ == 0)
{
lean_ctor_set(v___x_2906_, 0, v___x_2929_);
v___x_2931_ = v___x_2906_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v___x_2929_);
v___x_2931_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
return v___x_2931_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2938_; 
lean_del_object(v___x_2906_);
lean_dec(v_val_2904_);
lean_dec_ref(v_trailing_2902_);
lean_dec(v_stx_2901_);
v___x_2938_ = lean_box(0);
return v___x_2938_;
}
}
}
else
{
lean_object* v___x_2940_; 
lean_dec(v___x_2903_);
lean_dec_ref(v_trailing_2902_);
lean_dec(v_stx_2901_);
v___x_2940_ = lean_box(0);
return v___x_2940_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_addTrailing(lean_object* v_stx_2941_, lean_object* v_trailing_2942_){
_start:
{
lean_object* v___x_2943_; 
lean_inc(v_stx_2941_);
v___x_2943_ = l_Lean_Syntax_addTrailing_x3f(v_stx_2941_, v_trailing_2942_);
if (lean_obj_tag(v___x_2943_) == 0)
{
return v_stx_2941_;
}
else
{
lean_object* v_val_2944_; 
lean_dec(v_stx_2941_);
v_val_2944_ = lean_ctor_get(v___x_2943_, 0);
lean_inc(v_val_2944_);
lean_dec_ref_known(v___x_2943_, 1);
return v_val_2944_;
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
