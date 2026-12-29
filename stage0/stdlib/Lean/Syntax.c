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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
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
uint8_t v___x_124_; 
v___x_124_ = lean_nat_dec_lt(v_pos_119_, v_stop_122_);
return v___x_124_;
}
else
{
uint8_t v___x_125_; 
v___x_125_ = lean_nat_dec_le(v_pos_119_, v_stop_122_);
return v___x_125_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_contains___boxed(lean_object* v_r_126_, lean_object* v_pos_127_, lean_object* v_includeStop_128_){
_start:
{
uint8_t v_includeStop_boxed_129_; uint8_t v_res_130_; lean_object* v_r_131_; 
v_includeStop_boxed_129_ = lean_unbox(v_includeStop_128_);
v_res_130_ = l_Lean_Syntax_Range_contains(v_r_126_, v_pos_127_, v_includeStop_boxed_129_);
lean_dec(v_pos_127_);
lean_dec_ref(v_r_126_);
v_r_131_ = lean_box(v_res_130_);
return v_r_131_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_Range_includes(lean_object* v_super_132_, lean_object* v_sub_133_, uint8_t v_includeSuperStop_134_, uint8_t v_includeSubStop_135_){
_start:
{
lean_object* v_start_136_; lean_object* v_stop_137_; lean_object* v_start_138_; lean_object* v_stop_139_; uint8_t v___y_144_; uint8_t v___x_146_; 
v_start_136_ = lean_ctor_get(v_super_132_, 0);
v_stop_137_ = lean_ctor_get(v_super_132_, 1);
v_start_138_ = lean_ctor_get(v_sub_133_, 0);
v_stop_139_ = lean_ctor_get(v_sub_133_, 1);
v___x_146_ = lean_nat_dec_le(v_start_136_, v_start_138_);
if (v___x_146_ == 0)
{
return v___x_146_;
}
else
{
if (v_includeSuperStop_134_ == 0)
{
v___y_144_ = v_includeSuperStop_134_;
goto v___jp_143_;
}
else
{
if (v_includeSubStop_135_ == 0)
{
lean_object* v___x_147_; lean_object* v___x_148_; uint8_t v___x_149_; 
v___x_147_ = lean_unsigned_to_nat(1u);
v___x_148_ = lean_nat_add(v_stop_137_, v___x_147_);
v___x_149_ = lean_nat_dec_le(v_stop_139_, v___x_148_);
lean_dec(v___x_148_);
return v___x_149_;
}
else
{
uint8_t v___x_150_; 
v___x_150_ = 0;
v___y_144_ = v___x_150_;
goto v___jp_143_;
}
}
}
v___jp_140_:
{
if (v_includeSubStop_135_ == 0)
{
uint8_t v___x_141_; 
v___x_141_ = lean_nat_dec_le(v_stop_139_, v_stop_137_);
return v___x_141_;
}
else
{
uint8_t v___x_142_; 
v___x_142_ = lean_nat_dec_lt(v_stop_139_, v_stop_137_);
return v___x_142_;
}
}
v___jp_143_:
{
if (v_includeSuperStop_134_ == 0)
{
goto v___jp_140_;
}
else
{
if (v___y_144_ == 0)
{
uint8_t v___x_145_; 
v___x_145_ = lean_nat_dec_le(v_stop_139_, v_stop_137_);
return v___x_145_;
}
else
{
goto v___jp_140_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_includes___boxed(lean_object* v_super_151_, lean_object* v_sub_152_, lean_object* v_includeSuperStop_153_, lean_object* v_includeSubStop_154_){
_start:
{
uint8_t v_includeSuperStop_boxed_155_; uint8_t v_includeSubStop_boxed_156_; uint8_t v_res_157_; lean_object* v_r_158_; 
v_includeSuperStop_boxed_155_ = lean_unbox(v_includeSuperStop_153_);
v_includeSubStop_boxed_156_ = lean_unbox(v_includeSubStop_154_);
v_res_157_ = l_Lean_Syntax_Range_includes(v_super_151_, v_sub_152_, v_includeSuperStop_boxed_155_, v_includeSubStop_boxed_156_);
lean_dec_ref(v_sub_152_);
lean_dec_ref(v_super_151_);
v_r_158_ = lean_box(v_res_157_);
return v_r_158_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_Range_overlaps(lean_object* v_first_159_, lean_object* v_second_160_, uint8_t v_includeFirstStop_161_, uint8_t v_includeSecondStop_162_){
_start:
{
uint8_t v___y_164_; 
if (v_includeFirstStop_161_ == 0)
{
lean_object* v_start_171_; lean_object* v_stop_172_; uint8_t v___x_173_; 
v_start_171_ = lean_ctor_get(v_second_160_, 0);
v_stop_172_ = lean_ctor_get(v_first_159_, 1);
v___x_173_ = lean_nat_dec_lt(v_start_171_, v_stop_172_);
v___y_164_ = v___x_173_;
goto v___jp_163_;
}
else
{
lean_object* v_start_174_; lean_object* v_stop_175_; uint8_t v___x_176_; 
v_start_174_ = lean_ctor_get(v_second_160_, 0);
v_stop_175_ = lean_ctor_get(v_first_159_, 1);
v___x_176_ = lean_nat_dec_le(v_start_174_, v_stop_175_);
v___y_164_ = v___x_176_;
goto v___jp_163_;
}
v___jp_163_:
{
if (v___y_164_ == 0)
{
return v___y_164_;
}
else
{
if (v_includeSecondStop_162_ == 0)
{
lean_object* v_start_165_; lean_object* v_stop_166_; uint8_t v___x_167_; 
v_start_165_ = lean_ctor_get(v_first_159_, 0);
v_stop_166_ = lean_ctor_get(v_second_160_, 1);
v___x_167_ = lean_nat_dec_lt(v_start_165_, v_stop_166_);
return v___x_167_;
}
else
{
lean_object* v_start_168_; lean_object* v_stop_169_; uint8_t v___x_170_; 
v_start_168_ = lean_ctor_get(v_first_159_, 0);
v_stop_169_ = lean_ctor_get(v_second_160_, 1);
v___x_170_ = lean_nat_dec_le(v_start_168_, v_stop_169_);
return v___x_170_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_overlaps___boxed(lean_object* v_first_177_, lean_object* v_second_178_, lean_object* v_includeFirstStop_179_, lean_object* v_includeSecondStop_180_){
_start:
{
uint8_t v_includeFirstStop_boxed_181_; uint8_t v_includeSecondStop_boxed_182_; uint8_t v_res_183_; lean_object* v_r_184_; 
v_includeFirstStop_boxed_181_ = lean_unbox(v_includeFirstStop_179_);
v_includeSecondStop_boxed_182_ = lean_unbox(v_includeSecondStop_180_);
v_res_183_ = l_Lean_Syntax_Range_overlaps(v_first_177_, v_second_178_, v_includeFirstStop_boxed_181_, v_includeSecondStop_boxed_182_);
lean_dec_ref(v_second_178_);
lean_dec_ref(v_first_177_);
v_r_184_ = lean_box(v_res_183_);
return v_r_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_bsize(lean_object* v_r_185_){
_start:
{
lean_object* v_start_186_; lean_object* v_stop_187_; lean_object* v___x_188_; 
v_start_186_ = lean_ctor_get(v_r_185_, 0);
v_stop_187_ = lean_ctor_get(v_r_185_, 1);
v___x_188_ = lean_nat_sub(v_stop_187_, v_start_186_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Range_bsize___boxed(lean_object* v_r_189_){
_start:
{
lean_object* v_res_190_; 
v_res_190_ = l_Lean_Syntax_Range_bsize(v_r_189_);
lean_dec_ref(v_r_189_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_updateTrailing(lean_object* v_trailing_191_, lean_object* v_x_192_){
_start:
{
if (lean_obj_tag(v_x_192_) == 0)
{
lean_object* v_leading_193_; lean_object* v_pos_194_; lean_object* v_endPos_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_202_; 
v_leading_193_ = lean_ctor_get(v_x_192_, 0);
v_pos_194_ = lean_ctor_get(v_x_192_, 1);
v_endPos_195_ = lean_ctor_get(v_x_192_, 3);
v_isSharedCheck_202_ = !lean_is_exclusive(v_x_192_);
if (v_isSharedCheck_202_ == 0)
{
lean_object* v_unused_203_; 
v_unused_203_ = lean_ctor_get(v_x_192_, 2);
lean_dec(v_unused_203_);
v___x_197_ = v_x_192_;
v_isShared_198_ = v_isSharedCheck_202_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_endPos_195_);
lean_inc(v_pos_194_);
lean_inc(v_leading_193_);
lean_dec(v_x_192_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_202_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___x_200_; 
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 2, v_trailing_191_);
v___x_200_ = v___x_197_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_201_; 
v_reuseFailAlloc_201_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_201_, 0, v_leading_193_);
lean_ctor_set(v_reuseFailAlloc_201_, 1, v_pos_194_);
lean_ctor_set(v_reuseFailAlloc_201_, 2, v_trailing_191_);
lean_ctor_set(v_reuseFailAlloc_201_, 3, v_endPos_195_);
v___x_200_ = v_reuseFailAlloc_201_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
return v___x_200_;
}
}
}
else
{
lean_dec_ref(v_trailing_191_);
return v_x_192_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRange_x3f(uint8_t v_canonicalOnly_204_, lean_object* v_info_205_){
_start:
{
lean_object* v___x_206_; 
v___x_206_ = l_Lean_SourceInfo_getPos_x3f(v_info_205_, v_canonicalOnly_204_);
if (!lean_is_scalar(v___x_206_))
{
lean_object* v_val_208_; lean_object* v___x_209_; 
v_val_208_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_val_208_);
lean_dec_ref_known(v___x_206_, 1);
v___x_209_ = l_Lean_SourceInfo_getTailPos_x3f(v_info_205_, v_canonicalOnly_204_);
if (!lean_is_scalar(v___x_209_))
{
lean_object* v_val_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_219_; 
v_val_211_ = lean_ctor_get(v___x_209_, 0);
v_isSharedCheck_219_ = !lean_is_exclusive(v___x_209_);
if (v_isSharedCheck_219_ == 0)
{
v___x_213_ = v___x_209_;
v_isShared_214_ = v_isSharedCheck_219_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_val_211_);
lean_dec(v___x_209_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_219_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v___x_215_; lean_object* v___x_217_; 
v___x_215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_215_, 0, v_val_208_);
lean_ctor_set(v___x_215_, 1, v_val_211_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 0, v___x_215_);
v___x_217_ = v___x_213_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v___x_215_);
v___x_217_ = v_reuseFailAlloc_218_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
return v___x_217_;
}
}
}
else
{
lean_object* v___x_210_; 
lean_dec(v_val_208_);
v___x_210_ = lean_box(0);
return v___x_210_;
}
}
else
{
lean_object* v___x_207_; 
v___x_207_ = lean_box(0);
return v___x_207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRange_x3f___boxed(lean_object* v_canonicalOnly_220_, lean_object* v_info_221_){
_start:
{
uint8_t v_canonicalOnly_boxed_222_; lean_object* v_res_223_; 
v_canonicalOnly_boxed_222_ = lean_unbox(v_canonicalOnly_220_);
v_res_223_ = l_Lean_SourceInfo_getRange_x3f(v_canonicalOnly_boxed_222_, v_info_221_);
lean_dec(v_info_221_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRangeWithTrailing_x3f(uint8_t v_canonicalOnly_224_, lean_object* v_info_225_){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = l_Lean_SourceInfo_getPos_x3f(v_info_225_, v_canonicalOnly_224_);
if (!lean_is_scalar(v___x_226_))
{
lean_object* v_val_228_; lean_object* v___x_229_; 
v_val_228_ = lean_ctor_get(v___x_226_, 0);
lean_inc(v_val_228_);
lean_dec_ref_known(v___x_226_, 1);
v___x_229_ = l_Lean_SourceInfo_getTrailingTailPos_x3f(v_info_225_, v_canonicalOnly_224_);
if (!lean_is_scalar(v___x_229_))
{
lean_object* v_val_231_; lean_object* v___x_233_; uint8_t v_isShared_234_; uint8_t v_isSharedCheck_239_; 
v_val_231_ = lean_ctor_get(v___x_229_, 0);
v_isSharedCheck_239_ = !lean_is_exclusive(v___x_229_);
if (v_isSharedCheck_239_ == 0)
{
v___x_233_ = v___x_229_;
v_isShared_234_ = v_isSharedCheck_239_;
goto v_resetjp_232_;
}
else
{
lean_inc(v_val_231_);
lean_dec(v___x_229_);
v___x_233_ = lean_box(0);
v_isShared_234_ = v_isSharedCheck_239_;
goto v_resetjp_232_;
}
v_resetjp_232_:
{
lean_object* v___x_235_; lean_object* v___x_237_; 
v___x_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_235_, 0, v_val_228_);
lean_ctor_set(v___x_235_, 1, v_val_231_);
if (v_isShared_234_ == 0)
{
lean_ctor_set(v___x_233_, 0, v___x_235_);
v___x_237_ = v___x_233_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v___x_235_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
return v___x_237_;
}
}
}
else
{
lean_object* v___x_230_; 
lean_dec(v_val_228_);
v___x_230_ = lean_box(0);
return v___x_230_;
}
}
else
{
lean_object* v___x_227_; 
v___x_227_ = lean_box(0);
return v___x_227_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_getRangeWithTrailing_x3f___boxed(lean_object* v_canonicalOnly_240_, lean_object* v_info_241_){
_start:
{
uint8_t v_canonicalOnly_boxed_242_; lean_object* v_res_243_; 
v_canonicalOnly_boxed_242_ = lean_unbox(v_canonicalOnly_240_);
v_res_243_ = l_Lean_SourceInfo_getRangeWithTrailing_x3f(v_canonicalOnly_boxed_242_, v_info_241_);
lean_dec(v_info_241_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_SourceInfo_nonCanonicalSynthetic(lean_object* v_x_244_){
_start:
{
switch(lean_obj_tag(v_x_244_))
{
case 0:
{
lean_object* v_pos_245_; lean_object* v_endPos_246_; uint8_t v___x_247_; lean_object* v___x_248_; 
v_pos_245_ = lean_ctor_get(v_x_244_, 1);
lean_inc(v_pos_245_);
v_endPos_246_ = lean_ctor_get(v_x_244_, 3);
lean_inc(v_endPos_246_);
lean_dec_ref_known(v_x_244_, 4);
v___x_247_ = 0;
v___x_248_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_248_, 0, v_pos_245_);
lean_ctor_set(v___x_248_, 1, v_endPos_246_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*2, v___x_247_);
return v___x_248_;
}
case 1:
{
lean_object* v_pos_249_; lean_object* v_endPos_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_258_; 
v_pos_249_ = lean_ctor_get(v_x_244_, 0);
v_endPos_250_ = lean_ctor_get(v_x_244_, 1);
v_isSharedCheck_258_ = !lean_is_exclusive(v_x_244_);
if (v_isSharedCheck_258_ == 0)
{
v___x_252_ = v_x_244_;
v_isShared_253_ = v_isSharedCheck_258_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_endPos_250_);
lean_inc(v_pos_249_);
lean_dec(v_x_244_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_258_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
uint8_t v___x_254_; lean_object* v___x_256_; 
v___x_254_ = 0;
if (v_isShared_253_ == 0)
{
v___x_256_ = v___x_252_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v_pos_249_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v_endPos_250_);
v___x_256_ = v_reuseFailAlloc_257_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
lean_ctor_set_uint8(v___x_256_, sizeof(void*)*2, v___x_254_);
return v___x_256_;
}
}
}
case 2:
{
return v_x_244_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqSourceInfo__lean_beq(lean_object* v_x_259_, lean_object* v_x_260_){
_start:
{
switch(lean_obj_tag(v_x_259_))
{
case 0:
{
if (lean_obj_tag(v_x_260_) == 0)
{
lean_object* v_leading_261_; lean_object* v_pos_262_; lean_object* v_trailing_263_; lean_object* v_endPos_264_; lean_object* v_leading_265_; lean_object* v_pos_266_; lean_object* v_trailing_267_; lean_object* v_endPos_268_; uint8_t v___x_269_; 
v_leading_261_ = lean_ctor_get(v_x_259_, 0);
lean_inc_ref(v_leading_261_);
v_pos_262_ = lean_ctor_get(v_x_259_, 1);
lean_inc(v_pos_262_);
v_trailing_263_ = lean_ctor_get(v_x_259_, 2);
lean_inc_ref(v_trailing_263_);
v_endPos_264_ = lean_ctor_get(v_x_259_, 3);
lean_inc(v_endPos_264_);
lean_dec_ref_known(v_x_259_, 4);
v_leading_265_ = lean_ctor_get(v_x_260_, 0);
lean_inc_ref(v_leading_265_);
v_pos_266_ = lean_ctor_get(v_x_260_, 1);
lean_inc(v_pos_266_);
v_trailing_267_ = lean_ctor_get(v_x_260_, 2);
lean_inc_ref(v_trailing_267_);
v_endPos_268_ = lean_ctor_get(v_x_260_, 3);
lean_inc(v_endPos_268_);
lean_dec_ref_known(v_x_260_, 4);
v___x_269_ = l_Substring_Raw_beq(v_leading_261_, v_leading_265_);
if (v___x_269_ == 0)
{
lean_dec(v_endPos_268_);
lean_dec_ref(v_trailing_267_);
lean_dec(v_pos_266_);
lean_dec(v_endPos_264_);
lean_dec_ref(v_trailing_263_);
lean_dec(v_pos_262_);
return v___x_269_;
}
else
{
uint8_t v_decide_270_; 
v_decide_270_ = lean_nat_dec_eq(v_pos_262_, v_pos_266_);
lean_dec(v_pos_266_);
lean_dec(v_pos_262_);
if (v_decide_270_ == 0)
{
lean_dec(v_endPos_268_);
lean_dec_ref(v_trailing_267_);
lean_dec(v_endPos_264_);
lean_dec_ref(v_trailing_263_);
return v_decide_270_;
}
else
{
uint8_t v___x_271_; 
v___x_271_ = l_Substring_Raw_beq(v_trailing_263_, v_trailing_267_);
if (v___x_271_ == 0)
{
lean_dec(v_endPos_268_);
lean_dec(v_endPos_264_);
return v___x_271_;
}
else
{
uint8_t v_decide_272_; 
v_decide_272_ = lean_nat_dec_eq(v_endPos_264_, v_endPos_268_);
lean_dec(v_endPos_268_);
lean_dec(v_endPos_264_);
return v_decide_272_;
}
}
}
}
else
{
uint8_t v___x_273_; 
lean_dec_ref_known(v_x_259_, 4);
lean_dec(v_x_260_);
v___x_273_ = 0;
return v___x_273_;
}
}
case 1:
{
if (lean_obj_tag(v_x_260_) == 1)
{
lean_object* v_pos_274_; lean_object* v_endPos_275_; uint8_t v_canonical_276_; lean_object* v_pos_277_; lean_object* v_endPos_278_; uint8_t v_canonical_279_; uint8_t v_decide_280_; 
v_pos_274_ = lean_ctor_get(v_x_259_, 0);
lean_inc(v_pos_274_);
v_endPos_275_ = lean_ctor_get(v_x_259_, 1);
lean_inc(v_endPos_275_);
v_canonical_276_ = lean_ctor_get_uint8(v_x_259_, sizeof(void*)*2);
lean_dec_ref_known(v_x_259_, 2);
v_pos_277_ = lean_ctor_get(v_x_260_, 0);
lean_inc(v_pos_277_);
v_endPos_278_ = lean_ctor_get(v_x_260_, 1);
lean_inc(v_endPos_278_);
v_canonical_279_ = lean_ctor_get_uint8(v_x_260_, sizeof(void*)*2);
lean_dec_ref_known(v_x_260_, 2);
v_decide_280_ = lean_nat_dec_eq(v_pos_274_, v_pos_277_);
lean_dec(v_pos_277_);
lean_dec(v_pos_274_);
if (v_decide_280_ == 0)
{
lean_dec(v_endPos_278_);
lean_dec(v_endPos_275_);
return v_decide_280_;
}
else
{
uint8_t v_decide_281_; 
v_decide_281_ = lean_nat_dec_eq(v_endPos_275_, v_endPos_278_);
lean_dec(v_endPos_278_);
lean_dec(v_endPos_275_);
if (v_decide_281_ == 0)
{
return v_decide_281_;
}
else
{
if (v_canonical_279_ == 0)
{
if (v_canonical_276_ == 0)
{
return v_decide_281_;
}
else
{
return v_canonical_279_;
}
}
else
{
return v_canonical_276_;
}
}
}
}
else
{
uint8_t v___x_282_; 
lean_dec_ref_known(v_x_259_, 2);
lean_dec(v_x_260_);
v___x_282_ = 0;
return v___x_282_;
}
}
case 2:
{
if (lean_obj_tag(v_x_260_) == 2)
{
uint8_t v___x_283_; 
v___x_283_ = 1;
return v___x_283_;
}
else
{
uint8_t v___x_284_; 
lean_dec(v_x_260_);
v___x_284_ = 0;
return v___x_284_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqSourceInfo__lean_beq___boxed(lean_object* v_x_285_, lean_object* v_x_286_){
_start:
{
uint8_t v_res_287_; lean_object* v_r_288_; 
v_res_287_ = l_Lean_instBEqSourceInfo__lean_beq(v_x_285_, v_x_286_);
v_r_288_ = lean_box(v_res_287_);
return v_r_288_;
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeMissing___redArg(){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeMissing___redArg___boxed(lean_object* v___dummy_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_Lean_unreachIsNodeMissing___redArg();
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeMissing(lean_object* v_00_u03b2_294_, lean_object* v_a_295_){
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
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeAtom___redArg___boxed(lean_object* v___dummy_297_){
_start:
{
lean_object* v_res_298_; 
v_res_298_ = l_Lean_unreachIsNodeAtom___redArg();
return v_res_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeAtom(lean_object* v_00_u03b2_299_, lean_object* v_info_300_, lean_object* v_val_301_, lean_object* v_a_302_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeAtom___boxed(lean_object* v_00_u03b2_303_, lean_object* v_info_304_, lean_object* v_val_305_, lean_object* v_a_306_){
_start:
{
lean_object* v_res_307_; 
v_res_307_ = l_Lean_unreachIsNodeAtom(v_00_u03b2_303_, v_info_304_, v_val_305_, v_a_306_);
lean_dec_ref(v_val_305_);
lean_dec(v_info_304_);
return v_res_307_;
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent___redArg(){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent___redArg___boxed(lean_object* v___dummy_309_){
_start:
{
lean_object* v_res_310_; 
v_res_310_ = l_Lean_unreachIsNodeIdent___redArg();
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent(lean_object* v_00_u03b2_311_, lean_object* v_info_312_, lean_object* v_rawVal_313_, lean_object* v_val_314_, lean_object* v_preresolved_315_, lean_object* v_a_316_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_Lean_unreachIsNodeIdent___boxed(lean_object* v_00_u03b2_317_, lean_object* v_info_318_, lean_object* v_rawVal_319_, lean_object* v_val_320_, lean_object* v_preresolved_321_, lean_object* v_a_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l_Lean_unreachIsNodeIdent(v_00_u03b2_317_, v_info_318_, v_rawVal_319_, v_val_320_, v_preresolved_321_, v_a_322_);
lean_dec(v_preresolved_321_);
lean_dec(v_val_320_);
lean_dec_ref(v_rawVal_319_);
lean_dec(v_info_318_);
return v_res_323_;
}
}
LEAN_EXPORT uint8_t l_Lean_isLitKind(lean_object* v_k_342_){
_start:
{
lean_object* v___x_343_; uint8_t v___x_344_; 
v___x_343_ = ((lean_object*)(l_Lean_isLitKind___closed__1));
v___x_344_ = lean_name_eq(v_k_342_, v___x_343_);
if (v___x_344_ == 0)
{
lean_object* v___x_345_; uint8_t v___x_346_; 
v___x_345_ = ((lean_object*)(l_Lean_isLitKind___closed__3));
v___x_346_ = lean_name_eq(v_k_342_, v___x_345_);
if (v___x_346_ == 0)
{
lean_object* v___x_347_; uint8_t v___x_348_; 
v___x_347_ = ((lean_object*)(l_Lean_isLitKind___closed__5));
v___x_348_ = lean_name_eq(v_k_342_, v___x_347_);
if (v___x_348_ == 0)
{
lean_object* v___x_349_; uint8_t v___x_350_; 
v___x_349_ = ((lean_object*)(l_Lean_isLitKind___closed__7));
v___x_350_ = lean_name_eq(v_k_342_, v___x_349_);
if (v___x_350_ == 0)
{
lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_351_ = ((lean_object*)(l_Lean_isLitKind___closed__9));
v___x_352_ = lean_name_eq(v_k_342_, v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; uint8_t v___x_354_; 
v___x_353_ = ((lean_object*)(l_Lean_isLitKind___closed__11));
v___x_354_ = lean_name_eq(v_k_342_, v___x_353_);
return v___x_354_;
}
else
{
return v___x_352_;
}
}
else
{
return v___x_350_;
}
}
else
{
return v___x_348_;
}
}
else
{
return v___x_346_;
}
}
else
{
return v___x_344_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLitKind___boxed(lean_object* v_k_355_){
_start:
{
uint8_t v_res_356_; lean_object* v_r_357_; 
v_res_356_ = l_Lean_isLitKind(v_k_355_);
lean_dec(v_k_355_);
v_r_357_ = lean_box(v_res_356_);
return v_r_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getKind(lean_object* v_n_358_){
_start:
{
lean_object* v_kind_359_; 
v_kind_359_ = lean_ctor_get(v_n_358_, 1);
lean_inc(v_kind_359_);
return v_kind_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getKind___boxed(lean_object* v_n_360_){
_start:
{
lean_object* v_res_361_; 
v_res_361_ = l_Lean_SyntaxNode_getKind(v_n_360_);
lean_dec(v_n_360_);
return v_res_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_withArgs___redArg(lean_object* v_n_362_, lean_object* v_fn_363_){
_start:
{
lean_object* v_args_364_; lean_object* v___x_365_; 
v_args_364_ = lean_ctor_get(v_n_362_, 2);
lean_inc_ref(v_args_364_);
lean_dec(v_n_362_);
v___x_365_ = lean_apply_1(v_fn_363_, v_args_364_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_withArgs(lean_object* v_00_u03b2_366_, lean_object* v_n_367_, lean_object* v_fn_368_){
_start:
{
lean_object* v_args_369_; lean_object* v___x_370_; 
v_args_369_ = lean_ctor_get(v_n_367_, 2);
lean_inc_ref(v_args_369_);
lean_dec(v_n_367_);
v___x_370_ = lean_apply_1(v_fn_368_, v_args_369_);
return v___x_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getNumArgs(lean_object* v_n_371_){
_start:
{
lean_object* v_args_372_; lean_object* v___x_373_; 
v_args_372_ = lean_ctor_get(v_n_371_, 2);
v___x_373_ = lean_array_get_size(v_args_372_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getNumArgs___boxed(lean_object* v_n_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l_Lean_SyntaxNode_getNumArgs(v_n_374_);
lean_dec(v_n_374_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArg(lean_object* v_n_376_, lean_object* v_i_377_){
_start:
{
lean_object* v_args_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v_args_378_ = lean_ctor_get(v_n_376_, 2);
v___x_379_ = lean_box(0);
v___x_380_ = lean_array_get_borrowed(v___x_379_, v_args_378_, v_i_377_);
lean_inc(v___x_380_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArg___boxed(lean_object* v_n_381_, lean_object* v_i_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_Lean_SyntaxNode_getArg(v_n_381_, v_i_382_);
lean_dec(v_i_382_);
lean_dec(v_n_381_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArgs(lean_object* v_n_384_){
_start:
{
lean_object* v_args_385_; 
v_args_385_ = lean_ctor_get(v_n_384_, 2);
lean_inc_ref(v_args_385_);
return v_args_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getArgs___boxed(lean_object* v_n_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Lean_SyntaxNode_getArgs(v_n_386_);
lean_dec(v_n_386_);
return v_res_387_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_modifyArgs(lean_object* v_n_388_, lean_object* v_fn_389_){
_start:
{
lean_object* v_info_390_; lean_object* v_kind_391_; lean_object* v_args_392_; lean_object* v___x_394_; uint8_t v_isShared_395_; uint8_t v_isSharedCheck_400_; 
v_info_390_ = lean_ctor_get(v_n_388_, 0);
v_kind_391_ = lean_ctor_get(v_n_388_, 1);
v_args_392_ = lean_ctor_get(v_n_388_, 2);
v_isSharedCheck_400_ = !lean_is_exclusive(v_n_388_);
if (v_isSharedCheck_400_ == 0)
{
v___x_394_ = v_n_388_;
v_isShared_395_ = v_isSharedCheck_400_;
goto v_resetjp_393_;
}
else
{
lean_inc(v_args_392_);
lean_inc(v_kind_391_);
lean_inc(v_info_390_);
lean_dec(v_n_388_);
v___x_394_ = lean_box(0);
v_isShared_395_ = v_isSharedCheck_400_;
goto v_resetjp_393_;
}
v_resetjp_393_:
{
lean_object* v___x_396_; lean_object* v___x_398_; 
v___x_396_ = lean_apply_1(v_fn_389_, v_args_392_);
if (v_isShared_395_ == 0)
{
lean_ctor_set(v___x_394_, 2, v___x_396_);
v___x_398_ = v___x_394_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v_info_390_);
lean_ctor_set(v_reuseFailAlloc_399_, 1, v_kind_391_);
lean_ctor_set(v_reuseFailAlloc_399_, 2, v___x_396_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(lean_object* v_x_401_, lean_object* v_x_402_){
_start:
{
if (!lean_is_scalar(v_x_401_))
{
if (!lean_is_scalar(v_x_402_))
{
lean_object* v_val_406_; lean_object* v_val_407_; uint8_t v___x_408_; 
v_val_406_ = lean_ctor_get(v_x_401_, 0);
v_val_407_ = lean_ctor_get(v_x_402_, 0);
v___x_408_ = l_Lean_Syntax_instBEqRange_beq(v_val_406_, v_val_407_);
return v___x_408_;
}
else
{
uint8_t v___x_405_; 
v___x_405_ = 0;
return v___x_405_;
}
}
else
{
if (!lean_is_scalar(v_x_402_))
{
uint8_t v___x_404_; 
v___x_404_ = 0;
return v___x_404_;
}
else
{
uint8_t v___x_403_; 
v___x_403_ = 1;
return v___x_403_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0___boxed(lean_object* v_x_409_, lean_object* v_x_410_){
_start:
{
uint8_t v_res_411_; lean_object* v_r_412_; 
v_res_411_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v_x_409_, v_x_410_);
lean_dec(v_x_410_);
lean_dec(v_x_409_);
v_r_412_ = lean_box(v_res_411_);
return v_r_412_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(lean_object* v_x_413_, lean_object* v_x_414_){
_start:
{
if (!lean_is_scalar(v_x_413_))
{
if (!lean_is_scalar(v_x_414_))
{
lean_object* v_head_418_; lean_object* v_tail_419_; lean_object* v_head_420_; lean_object* v_tail_421_; uint8_t v___x_422_; 
v_head_418_ = lean_ctor_get(v_x_413_, 0);
v_tail_419_ = lean_ctor_get(v_x_413_, 1);
v_head_420_ = lean_ctor_get(v_x_414_, 0);
v_tail_421_ = lean_ctor_get(v_x_414_, 1);
v___x_422_ = l_Lean_Syntax_instBEqPreresolved_beq(v_head_418_, v_head_420_);
if (v___x_422_ == 0)
{
return v___x_422_;
}
else
{
v_x_413_ = v_tail_419_;
v_x_414_ = v_tail_421_;
goto _start;
}
}
else
{
uint8_t v___x_417_; 
v___x_417_ = 0;
return v___x_417_;
}
}
else
{
if (!lean_is_scalar(v_x_414_))
{
uint8_t v___x_416_; 
v___x_416_ = 0;
return v___x_416_;
}
else
{
uint8_t v___x_415_; 
v___x_415_ = 1;
return v___x_415_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2___boxed(lean_object* v_x_424_, lean_object* v_x_425_){
_start:
{
uint8_t v_res_426_; lean_object* v_r_427_; 
v_res_426_ = l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(v_x_424_, v_x_425_);
lean_dec(v_x_425_);
lean_dec(v_x_424_);
v_r_427_ = lean_box(v_res_426_);
return v_r_427_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEq(lean_object* v_x_428_, lean_object* v_x_429_){
_start:
{
switch(lean_obj_tag(v_x_428_))
{
case 0:
{
if (lean_obj_tag(v_x_429_) == 0)
{
uint8_t v___x_430_; 
v___x_430_ = 1;
return v___x_430_;
}
else
{
uint8_t v___x_431_; 
lean_dec(v_x_429_);
v___x_431_ = 0;
return v___x_431_;
}
}
case 1:
{
if (lean_obj_tag(v_x_429_) == 1)
{
lean_object* v_info_432_; lean_object* v_kind_433_; lean_object* v_args_434_; lean_object* v_info_435_; lean_object* v_kind_436_; lean_object* v_args_437_; uint8_t v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; uint8_t v___x_441_; 
v_info_432_ = lean_ctor_get(v_x_428_, 0);
lean_inc(v_info_432_);
v_kind_433_ = lean_ctor_get(v_x_428_, 1);
lean_inc(v_kind_433_);
v_args_434_ = lean_ctor_get(v_x_428_, 2);
lean_inc_ref(v_args_434_);
lean_dec_ref_known(v_x_428_, 3);
v_info_435_ = lean_ctor_get(v_x_429_, 0);
lean_inc(v_info_435_);
v_kind_436_ = lean_ctor_get(v_x_429_, 1);
lean_inc(v_kind_436_);
v_args_437_ = lean_ctor_get(v_x_429_, 2);
lean_inc_ref(v_args_437_);
lean_dec_ref_known(v_x_429_, 3);
v___x_438_ = 0;
v___x_439_ = l_Lean_SourceInfo_getRange_x3f(v___x_438_, v_info_432_);
lean_dec(v_info_432_);
v___x_440_ = l_Lean_SourceInfo_getRange_x3f(v___x_438_, v_info_435_);
lean_dec(v_info_435_);
v___x_441_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v___x_439_, v___x_440_);
lean_dec(v___x_440_);
lean_dec(v___x_439_);
if (v___x_441_ == 0)
{
lean_dec_ref(v_args_437_);
lean_dec(v_kind_436_);
lean_dec_ref(v_args_434_);
lean_dec(v_kind_433_);
return v___x_441_;
}
else
{
uint8_t v___x_442_; 
v___x_442_ = lean_name_eq(v_kind_433_, v_kind_436_);
lean_dec(v_kind_436_);
lean_dec(v_kind_433_);
if (v___x_442_ == 0)
{
lean_dec_ref(v_args_437_);
lean_dec_ref(v_args_434_);
return v___x_442_;
}
else
{
lean_object* v___x_443_; lean_object* v___x_444_; uint8_t v___x_445_; 
v___x_443_ = lean_array_get_size(v_args_434_);
v___x_444_ = lean_array_get_size(v_args_437_);
v___x_445_ = lean_nat_dec_eq(v___x_443_, v___x_444_);
if (v___x_445_ == 0)
{
lean_dec_ref(v_args_437_);
lean_dec_ref(v_args_434_);
return v___x_445_;
}
else
{
uint8_t v___x_446_; 
v___x_446_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(v_args_434_, v_args_437_, v___x_443_);
lean_dec_ref(v_args_437_);
lean_dec_ref(v_args_434_);
return v___x_446_;
}
}
}
}
else
{
uint8_t v___x_447_; 
lean_dec_ref_known(v_x_428_, 3);
lean_dec(v_x_429_);
v___x_447_ = 0;
return v___x_447_;
}
}
case 2:
{
if (lean_obj_tag(v_x_429_) == 2)
{
lean_object* v_info_448_; lean_object* v_val_449_; lean_object* v_info_450_; lean_object* v_val_451_; uint8_t v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; uint8_t v___x_455_; 
v_info_448_ = lean_ctor_get(v_x_428_, 0);
lean_inc(v_info_448_);
v_val_449_ = lean_ctor_get(v_x_428_, 1);
lean_inc_ref(v_val_449_);
lean_dec_ref_known(v_x_428_, 2);
v_info_450_ = lean_ctor_get(v_x_429_, 0);
lean_inc(v_info_450_);
v_val_451_ = lean_ctor_get(v_x_429_, 1);
lean_inc_ref(v_val_451_);
lean_dec_ref_known(v_x_429_, 2);
v___x_452_ = 0;
v___x_453_ = l_Lean_SourceInfo_getRange_x3f(v___x_452_, v_info_448_);
lean_dec(v_info_448_);
v___x_454_ = l_Lean_SourceInfo_getRange_x3f(v___x_452_, v_info_450_);
lean_dec(v_info_450_);
v___x_455_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v___x_453_, v___x_454_);
lean_dec(v___x_454_);
lean_dec(v___x_453_);
if (v___x_455_ == 0)
{
lean_dec_ref(v_val_451_);
lean_dec_ref(v_val_449_);
return v___x_455_;
}
else
{
uint8_t v___x_456_; 
v___x_456_ = lean_string_dec_eq(v_val_449_, v_val_451_);
lean_dec_ref(v_val_451_);
lean_dec_ref(v_val_449_);
return v___x_456_;
}
}
else
{
uint8_t v___x_457_; 
lean_dec_ref_known(v_x_428_, 2);
lean_dec(v_x_429_);
v___x_457_ = 0;
return v___x_457_;
}
}
case 3:
{
if (lean_obj_tag(v_x_429_) == 3)
{
lean_object* v_info_458_; lean_object* v_rawVal_459_; lean_object* v_val_460_; lean_object* v_preresolved_461_; lean_object* v_info_462_; lean_object* v_rawVal_463_; lean_object* v_val_464_; lean_object* v_preresolved_465_; uint8_t v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; uint8_t v___x_469_; 
v_info_458_ = lean_ctor_get(v_x_428_, 0);
lean_inc(v_info_458_);
v_rawVal_459_ = lean_ctor_get(v_x_428_, 1);
lean_inc_ref(v_rawVal_459_);
v_val_460_ = lean_ctor_get(v_x_428_, 2);
lean_inc(v_val_460_);
v_preresolved_461_ = lean_ctor_get(v_x_428_, 3);
lean_inc(v_preresolved_461_);
lean_dec_ref_known(v_x_428_, 4);
v_info_462_ = lean_ctor_get(v_x_429_, 0);
lean_inc(v_info_462_);
v_rawVal_463_ = lean_ctor_get(v_x_429_, 1);
lean_inc_ref(v_rawVal_463_);
v_val_464_ = lean_ctor_get(v_x_429_, 2);
lean_inc(v_val_464_);
v_preresolved_465_ = lean_ctor_get(v_x_429_, 3);
lean_inc(v_preresolved_465_);
lean_dec_ref_known(v_x_429_, 4);
v___x_466_ = 0;
v___x_467_ = l_Lean_SourceInfo_getRange_x3f(v___x_466_, v_info_458_);
lean_dec(v_info_458_);
v___x_468_ = l_Lean_SourceInfo_getRange_x3f(v___x_466_, v_info_462_);
lean_dec(v_info_462_);
v___x_469_ = l_instBEqOption_beq___at___00Lean_Syntax_structRangeEq_spec__0(v___x_467_, v___x_468_);
lean_dec(v___x_468_);
lean_dec(v___x_467_);
if (v___x_469_ == 0)
{
lean_dec(v_preresolved_465_);
lean_dec(v_val_464_);
lean_dec_ref(v_rawVal_463_);
lean_dec(v_preresolved_461_);
lean_dec(v_val_460_);
lean_dec_ref(v_rawVal_459_);
return v___x_469_;
}
else
{
uint8_t v___x_470_; 
v___x_470_ = l_Substring_Raw_beq(v_rawVal_459_, v_rawVal_463_);
if (v___x_470_ == 0)
{
lean_dec(v_preresolved_465_);
lean_dec(v_val_464_);
lean_dec(v_preresolved_461_);
lean_dec(v_val_460_);
return v___x_470_;
}
else
{
uint8_t v___x_471_; 
v___x_471_ = lean_name_eq(v_val_460_, v_val_464_);
lean_dec(v_val_464_);
lean_dec(v_val_460_);
if (v___x_471_ == 0)
{
lean_dec(v_preresolved_465_);
lean_dec(v_preresolved_461_);
return v___x_471_;
}
else
{
uint8_t v___x_472_; 
v___x_472_ = l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(v_preresolved_461_, v_preresolved_465_);
lean_dec(v_preresolved_465_);
lean_dec(v_preresolved_461_);
return v___x_472_;
}
}
}
}
else
{
uint8_t v___x_473_; 
lean_dec_ref_known(v_x_428_, 4);
lean_dec(v_x_429_);
v___x_473_ = 0;
return v___x_473_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(lean_object* v_xs_474_, lean_object* v_ys_475_, lean_object* v_x_476_){
_start:
{
lean_object* v_zero_477_; uint8_t v_isZero_478_; 
v_zero_477_ = lean_unsigned_to_nat(0u);
v_isZero_478_ = lean_nat_dec_eq(v_x_476_, v_zero_477_);
if (v_isZero_478_ == 1)
{
lean_dec(v_x_476_);
return v_isZero_478_;
}
else
{
lean_object* v_one_479_; lean_object* v_n_480_; lean_object* v___x_481_; lean_object* v___x_482_; uint8_t v___x_483_; 
v_one_479_ = lean_unsigned_to_nat(1u);
v_n_480_ = lean_nat_sub(v_x_476_, v_one_479_);
lean_dec(v_x_476_);
v___x_481_ = lean_array_fget_borrowed(v_xs_474_, v_n_480_);
v___x_482_ = lean_array_fget_borrowed(v_ys_475_, v_n_480_);
lean_inc(v___x_482_);
lean_inc(v___x_481_);
v___x_483_ = l_Lean_Syntax_structRangeEq(v___x_481_, v___x_482_);
if (v___x_483_ == 0)
{
lean_dec(v_n_480_);
return v___x_483_;
}
else
{
v_x_476_ = v_n_480_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg___boxed(lean_object* v_xs_485_, lean_object* v_ys_486_, lean_object* v_x_487_){
_start:
{
uint8_t v_res_488_; lean_object* v_r_489_; 
v_res_488_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(v_xs_485_, v_ys_486_, v_x_487_);
lean_dec_ref(v_ys_486_);
lean_dec_ref(v_xs_485_);
v_r_489_ = lean_box(v_res_488_);
return v_r_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEq___boxed(lean_object* v_x_490_, lean_object* v_x_491_){
_start:
{
uint8_t v_res_492_; lean_object* v_r_493_; 
v_res_492_ = l_Lean_Syntax_structRangeEq(v_x_490_, v_x_491_);
v_r_493_ = lean_box(v_res_492_);
return v_r_493_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1(lean_object* v_xs_494_, lean_object* v_ys_495_, lean_object* v_hsz_496_, lean_object* v_x_497_, lean_object* v_x_498_){
_start:
{
uint8_t v___x_499_; 
v___x_499_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___redArg(v_xs_494_, v_ys_495_, v_x_497_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1___boxed(lean_object* v_xs_500_, lean_object* v_ys_501_, lean_object* v_hsz_502_, lean_object* v_x_503_, lean_object* v_x_504_){
_start:
{
uint8_t v_res_505_; lean_object* v_r_506_; 
v_res_505_ = l_Array_isEqvAux___at___00Lean_Syntax_structRangeEq_spec__1(v_xs_500_, v_ys_501_, v_hsz_502_, v_x_503_, v_x_504_);
lean_dec_ref(v_ys_501_);
lean_dec_ref(v_xs_500_);
v_r_506_ = lean_box(v_res_505_);
return v_r_506_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0(uint8_t v___x_507_, lean_object* v_x_508_){
_start:
{
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0___boxed(lean_object* v___x_509_, lean_object* v_x_510_){
_start:
{
uint8_t v___x_113__boxed_511_; uint8_t v_res_512_; lean_object* v_r_513_; 
v___x_113__boxed_511_ = lean_unbox(v___x_509_);
v_res_512_ = l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0(v___x_113__boxed_511_, v_x_510_);
v_r_513_ = lean_box(v_res_512_);
return v_r_513_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_structRangeEqWithTraceReuse(lean_object* v_opts_523_, lean_object* v_stx1_524_, lean_object* v_stx2_525_){
_start:
{
uint8_t v___x_526_; uint8_t v___x_527_; 
lean_inc(v_stx2_525_);
lean_inc(v_stx1_524_);
v___x_526_ = l_Lean_Syntax_structRangeEq(v_stx1_524_, v_stx2_525_);
v___x_527_ = 1;
if (v___x_526_ == 0)
{
lean_object* v_map_528_; lean_object* v___x_529_; lean_object* v___x_530_; 
v_map_528_ = lean_ctor_get(v_opts_523_, 0);
v___x_529_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3));
v___x_530_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_528_, v___x_529_);
if (!lean_is_scalar(v___x_530_))
{
lean_object* v_val_531_; 
v_val_531_ = lean_ctor_get(v___x_530_, 0);
lean_inc(v_val_531_);
lean_dec_ref_known(v___x_530_, 1);
if (lean_obj_tag(v_val_531_) == 1)
{
uint8_t v_v_532_; 
v_v_532_ = lean_ctor_get_uint8(v_val_531_, 0);
lean_dec_ref_known(v_val_531_, 0);
if (v_v_532_ == 0)
{
lean_dec(v_stx2_525_);
lean_dec(v_stx1_524_);
return v___x_526_;
}
else
{
lean_object* v___x_533_; lean_object* v___f_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; uint8_t v___x_548_; 
v___x_533_ = lean_box(v___x_526_);
v___f_534_ = lean_alloc_closure((void*)(l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0___boxed), 2, 1);
lean_closure_set(v___f_534_, 0, v___x_533_);
v___x_535_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__4));
v___x_536_ = lean_box(0);
v___x_537_ = l_Lean_Syntax_formatStx(v_stx1_524_, v___x_536_, v___x_527_);
v___x_538_ = l_Std_Format_defWidth;
v___x_539_ = lean_unsigned_to_nat(0u);
v___x_540_ = l_Std_Format_pretty(v___x_537_, v___x_538_, v___x_539_, v___x_539_);
v___x_541_ = lean_string_append(v___x_535_, v___x_540_);
lean_dec_ref(v___x_540_);
v___x_542_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__5));
v___x_543_ = lean_string_append(v___x_541_, v___x_542_);
v___x_544_ = l_Lean_Syntax_formatStx(v_stx2_525_, v___x_536_, v___x_527_);
v___x_545_ = l_Std_Format_pretty(v___x_544_, v___x_538_, v___x_539_, v___x_539_);
v___x_546_ = lean_string_append(v___x_543_, v___x_545_);
lean_dec_ref(v___x_545_);
v___x_547_ = lean_dbg_trace(v___x_546_, v___f_534_);
v___x_548_ = lean_unbox(v___x_547_);
lean_dec(v___x_547_);
return v___x_548_;
}
}
else
{
lean_dec(v_val_531_);
lean_dec(v_stx2_525_);
lean_dec(v_stx1_524_);
return v___x_526_;
}
}
else
{
lean_dec(v_stx2_525_);
lean_dec(v_stx1_524_);
return v___x_526_;
}
}
else
{
lean_dec(v_stx2_525_);
lean_dec(v_stx1_524_);
return v___x_527_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_structRangeEqWithTraceReuse___boxed(lean_object* v_opts_549_, lean_object* v_stx1_550_, lean_object* v_stx2_551_){
_start:
{
uint8_t v_res_552_; lean_object* v_r_553_; 
v_res_552_ = l_Lean_Syntax_structRangeEqWithTraceReuse(v_opts_549_, v_stx1_550_, v_stx2_551_);
lean_dec_ref(v_opts_549_);
v_r_553_ = lean_box(v_res_552_);
return v_r_553_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_eqWithInfo(lean_object* v_x_554_, lean_object* v_x_555_){
_start:
{
switch(lean_obj_tag(v_x_554_))
{
case 0:
{
if (lean_obj_tag(v_x_555_) == 0)
{
uint8_t v___x_556_; 
v___x_556_ = 1;
return v___x_556_;
}
else
{
uint8_t v___x_557_; 
lean_dec(v_x_555_);
v___x_557_ = 0;
return v___x_557_;
}
}
case 1:
{
if (lean_obj_tag(v_x_555_) == 1)
{
lean_object* v_info_558_; lean_object* v_kind_559_; lean_object* v_args_560_; lean_object* v_info_561_; lean_object* v_kind_562_; lean_object* v_args_563_; uint8_t v___x_564_; 
v_info_558_ = lean_ctor_get(v_x_554_, 0);
lean_inc(v_info_558_);
v_kind_559_ = lean_ctor_get(v_x_554_, 1);
lean_inc(v_kind_559_);
v_args_560_ = lean_ctor_get(v_x_554_, 2);
lean_inc_ref(v_args_560_);
lean_dec_ref_known(v_x_554_, 3);
v_info_561_ = lean_ctor_get(v_x_555_, 0);
lean_inc(v_info_561_);
v_kind_562_ = lean_ctor_get(v_x_555_, 1);
lean_inc(v_kind_562_);
v_args_563_ = lean_ctor_get(v_x_555_, 2);
lean_inc_ref(v_args_563_);
lean_dec_ref_known(v_x_555_, 3);
v___x_564_ = l_Lean_instBEqSourceInfo__lean_beq(v_info_558_, v_info_561_);
if (v___x_564_ == 0)
{
lean_dec_ref(v_args_563_);
lean_dec(v_kind_562_);
lean_dec_ref(v_args_560_);
lean_dec(v_kind_559_);
return v___x_564_;
}
else
{
uint8_t v___x_565_; 
v___x_565_ = lean_name_eq(v_kind_559_, v_kind_562_);
lean_dec(v_kind_562_);
lean_dec(v_kind_559_);
if (v___x_565_ == 0)
{
lean_dec_ref(v_args_563_);
lean_dec_ref(v_args_560_);
return v___x_565_;
}
else
{
lean_object* v___x_566_; lean_object* v___x_567_; uint8_t v___x_568_; 
v___x_566_ = lean_array_get_size(v_args_560_);
v___x_567_ = lean_array_get_size(v_args_563_);
v___x_568_ = lean_nat_dec_eq(v___x_566_, v___x_567_);
if (v___x_568_ == 0)
{
lean_dec_ref(v_args_563_);
lean_dec_ref(v_args_560_);
return v___x_568_;
}
else
{
uint8_t v___x_569_; 
v___x_569_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(v_args_560_, v_args_563_, v___x_566_);
lean_dec_ref(v_args_563_);
lean_dec_ref(v_args_560_);
return v___x_569_;
}
}
}
}
else
{
uint8_t v___x_570_; 
lean_dec_ref_known(v_x_554_, 3);
lean_dec(v_x_555_);
v___x_570_ = 0;
return v___x_570_;
}
}
case 2:
{
if (lean_obj_tag(v_x_555_) == 2)
{
lean_object* v_info_571_; lean_object* v_val_572_; lean_object* v_info_573_; lean_object* v_val_574_; uint8_t v___x_575_; 
v_info_571_ = lean_ctor_get(v_x_554_, 0);
lean_inc(v_info_571_);
v_val_572_ = lean_ctor_get(v_x_554_, 1);
lean_inc_ref(v_val_572_);
lean_dec_ref_known(v_x_554_, 2);
v_info_573_ = lean_ctor_get(v_x_555_, 0);
lean_inc(v_info_573_);
v_val_574_ = lean_ctor_get(v_x_555_, 1);
lean_inc_ref(v_val_574_);
lean_dec_ref_known(v_x_555_, 2);
v___x_575_ = l_Lean_instBEqSourceInfo__lean_beq(v_info_571_, v_info_573_);
if (v___x_575_ == 0)
{
lean_dec_ref(v_val_574_);
lean_dec_ref(v_val_572_);
return v___x_575_;
}
else
{
uint8_t v___x_576_; 
v___x_576_ = lean_string_dec_eq(v_val_572_, v_val_574_);
lean_dec_ref(v_val_574_);
lean_dec_ref(v_val_572_);
return v___x_576_;
}
}
else
{
uint8_t v___x_577_; 
lean_dec_ref_known(v_x_554_, 2);
lean_dec(v_x_555_);
v___x_577_ = 0;
return v___x_577_;
}
}
case 3:
{
if (lean_obj_tag(v_x_555_) == 3)
{
lean_object* v_info_578_; lean_object* v_rawVal_579_; lean_object* v_val_580_; lean_object* v_preresolved_581_; lean_object* v_info_582_; lean_object* v_rawVal_583_; lean_object* v_val_584_; lean_object* v_preresolved_585_; uint8_t v___x_586_; 
v_info_578_ = lean_ctor_get(v_x_554_, 0);
lean_inc(v_info_578_);
v_rawVal_579_ = lean_ctor_get(v_x_554_, 1);
lean_inc_ref(v_rawVal_579_);
v_val_580_ = lean_ctor_get(v_x_554_, 2);
lean_inc(v_val_580_);
v_preresolved_581_ = lean_ctor_get(v_x_554_, 3);
lean_inc(v_preresolved_581_);
lean_dec_ref_known(v_x_554_, 4);
v_info_582_ = lean_ctor_get(v_x_555_, 0);
lean_inc(v_info_582_);
v_rawVal_583_ = lean_ctor_get(v_x_555_, 1);
lean_inc_ref(v_rawVal_583_);
v_val_584_ = lean_ctor_get(v_x_555_, 2);
lean_inc(v_val_584_);
v_preresolved_585_ = lean_ctor_get(v_x_555_, 3);
lean_inc(v_preresolved_585_);
lean_dec_ref_known(v_x_555_, 4);
v___x_586_ = l_Lean_instBEqSourceInfo__lean_beq(v_info_578_, v_info_582_);
if (v___x_586_ == 0)
{
lean_dec(v_preresolved_585_);
lean_dec(v_val_584_);
lean_dec_ref(v_rawVal_583_);
lean_dec(v_preresolved_581_);
lean_dec(v_val_580_);
lean_dec_ref(v_rawVal_579_);
return v___x_586_;
}
else
{
uint8_t v___x_587_; 
v___x_587_ = l_Substring_Raw_beq(v_rawVal_579_, v_rawVal_583_);
if (v___x_587_ == 0)
{
lean_dec(v_preresolved_585_);
lean_dec(v_val_584_);
lean_dec(v_preresolved_581_);
lean_dec(v_val_580_);
return v___x_587_;
}
else
{
uint8_t v___x_588_; 
v___x_588_ = lean_name_eq(v_val_580_, v_val_584_);
lean_dec(v_val_584_);
lean_dec(v_val_580_);
if (v___x_588_ == 0)
{
lean_dec(v_preresolved_585_);
lean_dec(v_preresolved_581_);
return v___x_588_;
}
else
{
uint8_t v___x_589_; 
v___x_589_ = l_List_beq___at___00Lean_Syntax_structRangeEq_spec__2(v_preresolved_581_, v_preresolved_585_);
lean_dec(v_preresolved_585_);
lean_dec(v_preresolved_581_);
return v___x_589_;
}
}
}
}
else
{
uint8_t v___x_590_; 
lean_dec_ref_known(v_x_554_, 4);
lean_dec(v_x_555_);
v___x_590_ = 0;
return v___x_590_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(lean_object* v_xs_591_, lean_object* v_ys_592_, lean_object* v_x_593_){
_start:
{
lean_object* v_zero_594_; uint8_t v_isZero_595_; 
v_zero_594_ = lean_unsigned_to_nat(0u);
v_isZero_595_ = lean_nat_dec_eq(v_x_593_, v_zero_594_);
if (v_isZero_595_ == 1)
{
lean_dec(v_x_593_);
return v_isZero_595_;
}
else
{
lean_object* v_one_596_; lean_object* v_n_597_; lean_object* v___x_598_; lean_object* v___x_599_; uint8_t v___x_600_; 
v_one_596_ = lean_unsigned_to_nat(1u);
v_n_597_ = lean_nat_sub(v_x_593_, v_one_596_);
lean_dec(v_x_593_);
v___x_598_ = lean_array_fget_borrowed(v_xs_591_, v_n_597_);
v___x_599_ = lean_array_fget_borrowed(v_ys_592_, v_n_597_);
lean_inc(v___x_599_);
lean_inc(v___x_598_);
v___x_600_ = l_Lean_Syntax_eqWithInfo(v___x_598_, v___x_599_);
if (v___x_600_ == 0)
{
lean_dec(v_n_597_);
return v___x_600_;
}
else
{
v_x_593_ = v_n_597_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg___boxed(lean_object* v_xs_602_, lean_object* v_ys_603_, lean_object* v_x_604_){
_start:
{
uint8_t v_res_605_; lean_object* v_r_606_; 
v_res_605_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(v_xs_602_, v_ys_603_, v_x_604_);
lean_dec_ref(v_ys_603_);
lean_dec_ref(v_xs_602_);
v_r_606_ = lean_box(v_res_605_);
return v_r_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_eqWithInfo___boxed(lean_object* v_x_607_, lean_object* v_x_608_){
_start:
{
uint8_t v_res_609_; lean_object* v_r_610_; 
v_res_609_ = l_Lean_Syntax_eqWithInfo(v_x_607_, v_x_608_);
v_r_610_ = lean_box(v_res_609_);
return v_r_610_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0(lean_object* v_xs_611_, lean_object* v_ys_612_, lean_object* v_hsz_613_, lean_object* v_x_614_, lean_object* v_x_615_){
_start:
{
uint8_t v___x_616_; 
v___x_616_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___redArg(v_xs_611_, v_ys_612_, v_x_614_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0___boxed(lean_object* v_xs_617_, lean_object* v_ys_618_, lean_object* v_hsz_619_, lean_object* v_x_620_, lean_object* v_x_621_){
_start:
{
uint8_t v_res_622_; lean_object* v_r_623_; 
v_res_622_ = l_Array_isEqvAux___at___00Lean_Syntax_eqWithInfo_spec__0(v_xs_617_, v_ys_618_, v_hsz_619_, v_x_620_, v_x_621_);
lean_dec_ref(v_ys_618_);
lean_dec_ref(v_xs_617_);
v_r_623_ = lean_box(v_res_622_);
return v_r_623_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_eqWithInfoAndTraceReuse(lean_object* v_opts_624_, lean_object* v_stx1_625_, lean_object* v_stx2_626_){
_start:
{
uint8_t v___x_627_; uint8_t v___x_628_; 
lean_inc(v_stx2_626_);
lean_inc(v_stx1_625_);
v___x_627_ = l_Lean_Syntax_eqWithInfo(v_stx1_625_, v_stx2_626_);
v___x_628_ = 1;
if (v___x_627_ == 0)
{
lean_object* v_map_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v_map_629_ = lean_ctor_get(v_opts_624_, 0);
v___x_630_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__3));
v___x_631_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_629_, v___x_630_);
if (!lean_is_scalar(v___x_631_))
{
lean_object* v_val_632_; 
v_val_632_ = lean_ctor_get(v___x_631_, 0);
lean_inc(v_val_632_);
lean_dec_ref_known(v___x_631_, 1);
if (lean_obj_tag(v_val_632_) == 1)
{
uint8_t v_v_633_; 
v_v_633_ = lean_ctor_get_uint8(v_val_632_, 0);
lean_dec_ref_known(v_val_632_, 0);
if (v_v_633_ == 0)
{
lean_dec(v_stx2_626_);
lean_dec(v_stx1_625_);
return v___x_627_;
}
else
{
lean_object* v___x_634_; lean_object* v___f_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; uint8_t v___x_649_; 
v___x_634_ = lean_box(v___x_627_);
v___f_635_ = lean_alloc_closure((void*)(l_Lean_Syntax_structRangeEqWithTraceReuse___lam__0___boxed), 2, 1);
lean_closure_set(v___f_635_, 0, v___x_634_);
v___x_636_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__4));
v___x_637_ = lean_box(0);
v___x_638_ = l_Lean_Syntax_formatStx(v_stx1_625_, v___x_637_, v___x_628_);
v___x_639_ = l_Std_Format_defWidth;
v___x_640_ = lean_unsigned_to_nat(0u);
v___x_641_ = l_Std_Format_pretty(v___x_638_, v___x_639_, v___x_640_, v___x_640_);
v___x_642_ = lean_string_append(v___x_636_, v___x_641_);
lean_dec_ref(v___x_641_);
v___x_643_ = ((lean_object*)(l_Lean_Syntax_structRangeEqWithTraceReuse___closed__5));
v___x_644_ = lean_string_append(v___x_642_, v___x_643_);
v___x_645_ = l_Lean_Syntax_formatStx(v_stx2_626_, v___x_637_, v___x_628_);
v___x_646_ = l_Std_Format_pretty(v___x_645_, v___x_639_, v___x_640_, v___x_640_);
v___x_647_ = lean_string_append(v___x_644_, v___x_646_);
lean_dec_ref(v___x_646_);
v___x_648_ = lean_dbg_trace(v___x_647_, v___f_635_);
v___x_649_ = lean_unbox(v___x_648_);
lean_dec(v___x_648_);
return v___x_649_;
}
}
else
{
lean_dec(v_val_632_);
lean_dec(v_stx2_626_);
lean_dec(v_stx1_625_);
return v___x_627_;
}
}
else
{
lean_dec(v_stx2_626_);
lean_dec(v_stx1_625_);
return v___x_627_;
}
}
else
{
lean_dec(v_stx2_626_);
lean_dec(v_stx1_625_);
return v___x_628_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_eqWithInfoAndTraceReuse___boxed(lean_object* v_opts_650_, lean_object* v_stx1_651_, lean_object* v_stx2_652_){
_start:
{
uint8_t v_res_653_; lean_object* v_r_654_; 
v_res_653_ = l_Lean_Syntax_eqWithInfoAndTraceReuse(v_opts_650_, v_stx1_651_, v_stx2_652_);
lean_dec_ref(v_opts_650_);
v_r_654_ = lean_box(v_res_653_);
return v_r_654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAtomVal(lean_object* v_x_656_){
_start:
{
if (lean_obj_tag(v_x_656_) == 2)
{
lean_object* v_val_657_; 
v_val_657_ = lean_ctor_get(v_x_656_, 1);
lean_inc_ref(v_val_657_);
return v_val_657_;
}
else
{
lean_object* v___x_658_; 
v___x_658_ = ((lean_object*)(l_Lean_Syntax_getAtomVal___closed__0));
return v___x_658_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAtomVal___boxed(lean_object* v_x_659_){
_start:
{
lean_object* v_res_660_; 
v_res_660_ = l_Lean_Syntax_getAtomVal(v_x_659_);
lean_dec(v_x_659_);
return v_res_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_setAtomVal(lean_object* v_x_661_, lean_object* v_x_662_){
_start:
{
if (lean_obj_tag(v_x_661_) == 2)
{
lean_object* v_info_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_670_; 
v_info_663_ = lean_ctor_get(v_x_661_, 0);
v_isSharedCheck_670_ = !lean_is_exclusive(v_x_661_);
if (v_isSharedCheck_670_ == 0)
{
lean_object* v_unused_671_; 
v_unused_671_ = lean_ctor_get(v_x_661_, 1);
lean_dec(v_unused_671_);
v___x_665_ = v_x_661_;
v_isShared_666_ = v_isSharedCheck_670_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_info_663_);
lean_dec(v_x_661_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_670_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_668_; 
if (v_isShared_666_ == 0)
{
lean_ctor_set(v___x_665_, 1, v_x_662_);
v___x_668_ = v___x_665_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_info_663_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_x_662_);
v___x_668_ = v_reuseFailAlloc_669_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
return v___x_668_;
}
}
}
else
{
lean_dec_ref(v_x_662_);
return v_x_661_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNode___redArg(lean_object* v_stx_672_, lean_object* v_hyes_673_, lean_object* v_hno_674_){
_start:
{
if (lean_obj_tag(v_stx_672_) == 1)
{
lean_object* v___x_675_; 
lean_dec(v_hno_674_);
v___x_675_ = lean_apply_1(v_hyes_673_, v_stx_672_);
return v___x_675_;
}
else
{
lean_object* v___x_676_; lean_object* v___x_677_; 
lean_dec(v_hyes_673_);
lean_dec(v_stx_672_);
v___x_676_ = lean_box(0);
v___x_677_ = lean_apply_1(v_hno_674_, v___x_676_);
return v___x_677_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNode(lean_object* v_00_u03b2_678_, lean_object* v_stx_679_, lean_object* v_hyes_680_, lean_object* v_hno_681_){
_start:
{
if (lean_obj_tag(v_stx_679_) == 1)
{
lean_object* v___x_682_; 
lean_dec(v_hno_681_);
v___x_682_ = lean_apply_1(v_hyes_680_, v_stx_679_);
return v___x_682_;
}
else
{
lean_object* v___x_683_; lean_object* v___x_684_; 
lean_dec(v_hyes_680_);
lean_dec(v_stx_679_);
v___x_683_ = lean_box(0);
v___x_684_ = lean_apply_1(v_hno_681_, v___x_683_);
return v___x_684_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___redArg(lean_object* v_stx_685_, lean_object* v_kind_686_, lean_object* v_hyes_687_, lean_object* v_hno_688_){
_start:
{
if (lean_obj_tag(v_stx_685_) == 1)
{
lean_object* v_kind_689_; uint8_t v___x_690_; 
v_kind_689_ = lean_ctor_get(v_stx_685_, 1);
v___x_690_ = lean_name_eq(v_kind_689_, v_kind_686_);
if (v___x_690_ == 0)
{
lean_object* v___x_691_; lean_object* v___x_692_; 
lean_dec_ref_known(v_stx_685_, 3);
lean_dec(v_hyes_687_);
v___x_691_ = lean_box(0);
v___x_692_ = lean_apply_1(v_hno_688_, v___x_691_);
return v___x_692_;
}
else
{
lean_object* v___x_693_; 
lean_dec(v_hno_688_);
v___x_693_ = lean_apply_1(v_hyes_687_, v_stx_685_);
return v___x_693_;
}
}
else
{
lean_object* v___x_694_; lean_object* v___x_695_; 
lean_dec(v_hyes_687_);
lean_dec(v_stx_685_);
v___x_694_ = lean_box(0);
v___x_695_ = lean_apply_1(v_hno_688_, v___x_694_);
return v___x_695_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___redArg___boxed(lean_object* v_stx_696_, lean_object* v_kind_697_, lean_object* v_hyes_698_, lean_object* v_hno_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l_Lean_Syntax_ifNodeKind___redArg(v_stx_696_, v_kind_697_, v_hyes_698_, v_hno_699_);
lean_dec(v_kind_697_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind(lean_object* v_00_u03b2_701_, lean_object* v_stx_702_, lean_object* v_kind_703_, lean_object* v_hyes_704_, lean_object* v_hno_705_){
_start:
{
if (lean_obj_tag(v_stx_702_) == 1)
{
lean_object* v_kind_706_; uint8_t v___x_707_; 
v_kind_706_ = lean_ctor_get(v_stx_702_, 1);
v___x_707_ = lean_name_eq(v_kind_706_, v_kind_703_);
if (v___x_707_ == 0)
{
lean_object* v___x_708_; lean_object* v___x_709_; 
lean_dec_ref_known(v_stx_702_, 3);
lean_dec(v_hyes_704_);
v___x_708_ = lean_box(0);
v___x_709_ = lean_apply_1(v_hno_705_, v___x_708_);
return v___x_709_;
}
else
{
lean_object* v___x_710_; 
lean_dec(v_hno_705_);
v___x_710_ = lean_apply_1(v_hyes_704_, v_stx_702_);
return v___x_710_;
}
}
else
{
lean_object* v___x_711_; lean_object* v___x_712_; 
lean_dec(v_hyes_704_);
lean_dec(v_stx_702_);
v___x_711_ = lean_box(0);
v___x_712_ = lean_apply_1(v_hno_705_, v___x_711_);
return v___x_712_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ifNodeKind___boxed(lean_object* v_00_u03b2_713_, lean_object* v_stx_714_, lean_object* v_kind_715_, lean_object* v_hyes_716_, lean_object* v_hno_717_){
_start:
{
lean_object* v_res_718_; 
v_res_718_ = l_Lean_Syntax_ifNodeKind(v_00_u03b2_713_, v_stx_714_, v_kind_715_, v_hyes_716_, v_hno_717_);
lean_dec(v_kind_715_);
return v_res_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_asNode(lean_object* v_x_728_){
_start:
{
if (lean_obj_tag(v_x_728_) == 1)
{
lean_inc_ref(v_x_728_);
return v_x_728_;
}
else
{
lean_object* v___x_729_; 
v___x_729_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__3));
return v___x_729_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_asNode___boxed(lean_object* v_x_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l_Lean_Syntax_asNode(v_x_730_);
lean_dec(v_x_730_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getIdAt(lean_object* v_stx_732_, lean_object* v_i_733_){
_start:
{
lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_734_ = l_Lean_Syntax_getArg(v_stx_732_, v_i_733_);
v___x_735_ = l_Lean_Syntax_getId(v___x_734_);
lean_dec(v___x_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getIdAt___boxed(lean_object* v_stx_736_, lean_object* v_i_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l_Lean_Syntax_getIdAt(v_stx_736_, v_i_737_);
lean_dec(v_i_737_);
lean_dec(v_stx_736_);
return v_res_738_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_hasIdent(lean_object* v_id_739_, lean_object* v_x_740_){
_start:
{
switch(lean_obj_tag(v_x_740_))
{
case 3:
{
lean_object* v_val_741_; uint8_t v___x_742_; 
v_val_741_ = lean_ctor_get(v_x_740_, 2);
v___x_742_ = lean_name_eq(v_id_739_, v_val_741_);
return v___x_742_;
}
case 1:
{
lean_object* v_args_743_; lean_object* v___x_744_; lean_object* v___x_745_; uint8_t v___x_746_; 
v_args_743_ = lean_ctor_get(v_x_740_, 2);
v___x_744_ = lean_unsigned_to_nat(0u);
v___x_745_ = lean_array_get_size(v_args_743_);
v___x_746_ = lean_nat_dec_lt(v___x_744_, v___x_745_);
if (v___x_746_ == 0)
{
return v___x_746_;
}
else
{
if (v___x_746_ == 0)
{
return v___x_746_;
}
else
{
size_t v___x_747_; size_t v___x_748_; uint8_t v___x_749_; 
v___x_747_ = ((size_t)0ULL);
v___x_748_ = lean_usize_of_nat(v___x_745_);
v___x_749_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0(v_id_739_, v_args_743_, v___x_747_, v___x_748_);
return v___x_749_;
}
}
}
default: 
{
uint8_t v___x_750_; 
v___x_750_ = 0;
return v___x_750_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0(lean_object* v_id_751_, lean_object* v_as_752_, size_t v_i_753_, size_t v_stop_754_){
_start:
{
uint8_t v___x_755_; 
v___x_755_ = lean_usize_dec_eq(v_i_753_, v_stop_754_);
if (v___x_755_ == 0)
{
lean_object* v___x_756_; uint8_t v___x_757_; 
v___x_756_ = lean_array_uget_borrowed(v_as_752_, v_i_753_);
v___x_757_ = l_Lean_Syntax_hasIdent(v_id_751_, v___x_756_);
if (v___x_757_ == 0)
{
size_t v___x_758_; size_t v___x_759_; 
v___x_758_ = ((size_t)1ULL);
v___x_759_ = lean_usize_add(v_i_753_, v___x_758_);
v_i_753_ = v___x_759_;
goto _start;
}
else
{
return v___x_757_;
}
}
else
{
uint8_t v___x_761_; 
v___x_761_ = 0;
return v___x_761_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0___boxed(lean_object* v_id_762_, lean_object* v_as_763_, lean_object* v_i_764_, lean_object* v_stop_765_){
_start:
{
size_t v_i_boxed_766_; size_t v_stop_boxed_767_; uint8_t v_res_768_; lean_object* v_r_769_; 
v_i_boxed_766_ = lean_unbox_usize(v_i_764_);
lean_dec(v_i_764_);
v_stop_boxed_767_ = lean_unbox_usize(v_stop_765_);
lean_dec(v_stop_765_);
v_res_768_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_hasIdent_spec__0(v_id_762_, v_as_763_, v_i_boxed_766_, v_stop_boxed_767_);
lean_dec_ref(v_as_763_);
lean_dec(v_id_762_);
v_r_769_ = lean_box(v_res_768_);
return v_r_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_hasIdent___boxed(lean_object* v_id_770_, lean_object* v_x_771_){
_start:
{
uint8_t v_res_772_; lean_object* v_r_773_; 
v_res_772_ = l_Lean_Syntax_hasIdent(v_id_770_, v_x_771_);
lean_dec(v_x_771_);
lean_dec(v_id_770_);
v_r_773_ = lean_box(v_res_772_);
return v_r_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArgs(lean_object* v_stx_774_, lean_object* v_fn_775_){
_start:
{
if (lean_obj_tag(v_stx_774_) == 1)
{
lean_object* v_info_776_; lean_object* v_kind_777_; lean_object* v_args_778_; lean_object* v___x_780_; uint8_t v_isShared_781_; uint8_t v_isSharedCheck_786_; 
v_info_776_ = lean_ctor_get(v_stx_774_, 0);
v_kind_777_ = lean_ctor_get(v_stx_774_, 1);
v_args_778_ = lean_ctor_get(v_stx_774_, 2);
v_isSharedCheck_786_ = !lean_is_exclusive(v_stx_774_);
if (v_isSharedCheck_786_ == 0)
{
v___x_780_ = v_stx_774_;
v_isShared_781_ = v_isSharedCheck_786_;
goto v_resetjp_779_;
}
else
{
lean_inc(v_args_778_);
lean_inc(v_kind_777_);
lean_inc(v_info_776_);
lean_dec(v_stx_774_);
v___x_780_ = lean_box(0);
v_isShared_781_ = v_isSharedCheck_786_;
goto v_resetjp_779_;
}
v_resetjp_779_:
{
lean_object* v___x_782_; lean_object* v___x_784_; 
v___x_782_ = lean_apply_1(v_fn_775_, v_args_778_);
if (v_isShared_781_ == 0)
{
lean_ctor_set(v___x_780_, 2, v___x_782_);
v___x_784_ = v___x_780_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_info_776_);
lean_ctor_set(v_reuseFailAlloc_785_, 1, v_kind_777_);
lean_ctor_set(v_reuseFailAlloc_785_, 2, v___x_782_);
v___x_784_ = v_reuseFailAlloc_785_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
return v___x_784_;
}
}
}
else
{
lean_dec_ref(v_fn_775_);
return v_stx_774_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArg(lean_object* v_stx_787_, lean_object* v_i_788_, lean_object* v_fn_789_){
_start:
{
if (lean_obj_tag(v_stx_787_) == 1)
{
lean_object* v_info_790_; lean_object* v_kind_791_; lean_object* v_args_792_; lean_object* v___x_793_; uint8_t v___x_794_; 
v_info_790_ = lean_ctor_get(v_stx_787_, 0);
v_kind_791_ = lean_ctor_get(v_stx_787_, 1);
v_args_792_ = lean_ctor_get(v_stx_787_, 2);
v___x_793_ = lean_array_get_size(v_args_792_);
v___x_794_ = lean_nat_dec_lt(v_i_788_, v___x_793_);
if (v___x_794_ == 0)
{
lean_dec_ref(v_fn_789_);
return v_stx_787_;
}
else
{
lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_807_; 
lean_inc_ref(v_args_792_);
lean_inc(v_kind_791_);
lean_inc(v_info_790_);
v_isSharedCheck_807_ = !lean_is_exclusive(v_stx_787_);
if (v_isSharedCheck_807_ == 0)
{
lean_object* v_unused_808_; lean_object* v_unused_809_; lean_object* v_unused_810_; 
v_unused_808_ = lean_ctor_get(v_stx_787_, 2);
lean_dec(v_unused_808_);
v_unused_809_ = lean_ctor_get(v_stx_787_, 1);
lean_dec(v_unused_809_);
v_unused_810_ = lean_ctor_get(v_stx_787_, 0);
lean_dec(v_unused_810_);
v___x_796_ = v_stx_787_;
v_isShared_797_ = v_isSharedCheck_807_;
goto v_resetjp_795_;
}
else
{
lean_dec(v_stx_787_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_807_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v_xs_798_; lean_object* v_v_799_; lean_object* v___x_800_; lean_object* v_xs_x27_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_805_; 
v_xs_798_ = lean_ensure_exclusive_array(v_args_792_);
v_v_799_ = lean_array_fget_borrowed(v_xs_798_, v_i_788_);
v___x_800_ = lean_box(0);
v_xs_x27_801_ = lean_array_fset_exclusive_no_dec(v_xs_798_, v_i_788_, v___x_800_);
v___x_802_ = lean_apply_1(v_fn_789_, v_v_799_);
v___x_803_ = lean_array_fset(v_xs_x27_801_, v_i_788_, v___x_802_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 2, v___x_803_);
v___x_805_ = v___x_796_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v_info_790_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_kind_791_);
lean_ctor_set(v_reuseFailAlloc_806_, 2, v___x_803_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
}
}
else
{
lean_dec_ref(v_fn_789_);
return v_stx_787_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_modifyArg___boxed(lean_object* v_stx_811_, lean_object* v_i_812_, lean_object* v_fn_813_){
_start:
{
lean_object* v_res_814_; 
v_res_814_ = l_Lean_Syntax_modifyArg(v_stx_811_, v_i_812_, v_fn_813_);
lean_dec(v_i_812_);
return v_res_814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__0(lean_object* v_info_815_, lean_object* v_kind_816_, lean_object* v_toPure_817_, lean_object* v_____do__lift_818_){
_start:
{
lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_819_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_819_, 0, v_info_815_);
lean_ctor_set(v___x_819_, 1, v_kind_816_);
lean_ctor_set(v___x_819_, 2, v_____do__lift_818_);
v___x_820_ = lean_apply_2(v_toPure_817_, lean_box(0), v___x_819_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__2(lean_object* v_toPure_821_, lean_object* v_x_822_, lean_object* v_o_823_){
_start:
{
if (!lean_is_scalar(v_o_823_))
{
lean_object* v_val_825_; lean_object* v___x_826_; 
lean_dec(v_x_822_);
v_val_825_ = lean_ctor_get(v_o_823_, 0);
lean_inc(v_val_825_);
lean_dec_ref_known(v_o_823_, 1);
v___x_826_ = lean_apply_2(v_toPure_821_, lean_box(0), v_val_825_);
return v___x_826_;
}
else
{
lean_object* v___x_824_; 
v___x_824_ = lean_apply_2(v_toPure_821_, lean_box(0), v_x_822_);
return v___x_824_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg(lean_object* v_inst_827_, lean_object* v_fn_828_, lean_object* v_x_829_){
_start:
{
if (lean_obj_tag(v_x_829_) == 1)
{
lean_object* v_toApplicative_830_; lean_object* v_toBind_831_; lean_object* v_toPure_832_; lean_object* v_info_833_; lean_object* v_kind_834_; lean_object* v_args_835_; lean_object* v___f_836_; lean_object* v___f_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
v_toApplicative_830_ = lean_ctor_get(v_inst_827_, 0);
v_toBind_831_ = lean_ctor_get(v_inst_827_, 1);
lean_inc_n(v_toBind_831_, 2);
v_toPure_832_ = lean_ctor_get(v_toApplicative_830_, 1);
lean_inc_n(v_toPure_832_, 2);
v_info_833_ = lean_ctor_get(v_x_829_, 0);
v_kind_834_ = lean_ctor_get(v_x_829_, 1);
v_args_835_ = lean_ctor_get(v_x_829_, 2);
lean_inc(v_kind_834_);
lean_inc(v_info_833_);
v___f_836_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_836_, 0, v_info_833_);
lean_closure_set(v___f_836_, 1, v_kind_834_);
lean_closure_set(v___f_836_, 2, v_toPure_832_);
lean_inc_ref(v_args_835_);
lean_inc(v_fn_828_);
v___f_837_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg___lam__1), 7, 6);
lean_closure_set(v___f_837_, 0, v_inst_827_);
lean_closure_set(v___f_837_, 1, v_fn_828_);
lean_closure_set(v___f_837_, 2, v_args_835_);
lean_closure_set(v___f_837_, 3, v_toBind_831_);
lean_closure_set(v___f_837_, 4, v___f_836_);
lean_closure_set(v___f_837_, 5, v_toPure_832_);
v___x_838_ = lean_apply_1(v_fn_828_, v_x_829_);
v___x_839_ = lean_apply_4(v_toBind_831_, lean_box(0), lean_box(0), v___x_838_, v___f_837_);
return v___x_839_;
}
else
{
lean_object* v_toApplicative_840_; lean_object* v_toBind_841_; lean_object* v_toPure_842_; lean_object* v___f_843_; lean_object* v___x_844_; lean_object* v___x_845_; 
v_toApplicative_840_ = lean_ctor_get(v_inst_827_, 0);
lean_inc_ref(v_toApplicative_840_);
v_toBind_841_ = lean_ctor_get(v_inst_827_, 1);
lean_inc(v_toBind_841_);
lean_dec_ref(v_inst_827_);
v_toPure_842_ = lean_ctor_get(v_toApplicative_840_, 1);
lean_inc(v_toPure_842_);
lean_dec_ref(v_toApplicative_840_);
lean_inc(v_x_829_);
v___f_843_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_843_, 0, v_toPure_842_);
lean_closure_set(v___f_843_, 1, v_x_829_);
v___x_844_ = lean_apply_1(v_fn_828_, v_x_829_);
v___x_845_ = lean_apply_4(v_toBind_841_, lean_box(0), lean_box(0), v___x_844_, v___f_843_);
return v___x_845_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___redArg___lam__1(lean_object* v_inst_846_, lean_object* v_fn_847_, lean_object* v_args_848_, lean_object* v_toBind_849_, lean_object* v___f_850_, lean_object* v_toPure_851_, lean_object* v_____do__lift_852_){
_start:
{
if (!lean_is_scalar(v_____do__lift_852_))
{
lean_object* v_val_858_; lean_object* v___x_859_; 
lean_dec(v___f_850_);
lean_dec(v_toBind_849_);
lean_dec_ref(v_args_848_);
lean_dec(v_fn_847_);
lean_dec_ref(v_inst_846_);
v_val_858_ = lean_ctor_get(v_____do__lift_852_, 0);
lean_inc(v_val_858_);
lean_dec_ref_known(v_____do__lift_852_, 1);
v___x_859_ = lean_apply_2(v_toPure_851_, lean_box(0), v_val_858_);
return v___x_859_;
}
else
{
lean_object* v___x_853_; size_t v_sz_854_; size_t v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; 
lean_dec(v_toPure_851_);
lean_inc_ref(v_inst_846_);
v___x_853_ = lean_alloc_closure((void*)(l_Lean_Syntax_replaceM___redArg), 3, 2);
lean_closure_set(v___x_853_, 0, v_inst_846_);
lean_closure_set(v___x_853_, 1, v_fn_847_);
v_sz_854_ = lean_array_size(v_args_848_);
v___x_855_ = ((size_t)0ULL);
v___x_856_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_846_, v___x_853_, v_sz_854_, v___x_855_, v_args_848_);
v___x_857_ = lean_apply_4(v_toBind_849_, lean_box(0), lean_box(0), v___x_856_, v___f_850_);
return v___x_857_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM(lean_object* v_m_860_, lean_object* v_inst_861_, lean_object* v_fn_862_, lean_object* v_x_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Lean_Syntax_replaceM___redArg(v_inst_861_, v_fn_862_, v_x_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___redArg___lam__0(lean_object* v_info_865_, lean_object* v_kind_866_, lean_object* v_fn_867_, lean_object* v_args_868_){
_start:
{
lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_869_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_869_, 0, v_info_865_);
lean_ctor_set(v___x_869_, 1, v_kind_866_);
lean_ctor_set(v___x_869_, 2, v_args_868_);
v___x_870_ = lean_apply_1(v_fn_867_, v___x_869_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___redArg(lean_object* v_inst_871_, lean_object* v_fn_872_, lean_object* v_x_873_){
_start:
{
if (lean_obj_tag(v_x_873_) == 1)
{
lean_object* v_toBind_874_; lean_object* v_info_875_; lean_object* v_kind_876_; lean_object* v_args_877_; lean_object* v___f_878_; lean_object* v___x_879_; size_t v_sz_880_; size_t v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; 
v_toBind_874_ = lean_ctor_get(v_inst_871_, 1);
lean_inc(v_toBind_874_);
v_info_875_ = lean_ctor_get(v_x_873_, 0);
lean_inc(v_info_875_);
v_kind_876_ = lean_ctor_get(v_x_873_, 1);
lean_inc(v_kind_876_);
v_args_877_ = lean_ctor_get(v_x_873_, 2);
lean_inc_ref(v_args_877_);
lean_dec_ref_known(v_x_873_, 3);
lean_inc(v_fn_872_);
v___f_878_ = lean_alloc_closure((void*)(l_Lean_Syntax_rewriteBottomUpM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_878_, 0, v_info_875_);
lean_closure_set(v___f_878_, 1, v_kind_876_);
lean_closure_set(v___f_878_, 2, v_fn_872_);
lean_inc_ref(v_inst_871_);
v___x_879_ = lean_alloc_closure((void*)(l_Lean_Syntax_rewriteBottomUpM___redArg), 3, 2);
lean_closure_set(v___x_879_, 0, v_inst_871_);
lean_closure_set(v___x_879_, 1, v_fn_872_);
v_sz_880_ = lean_array_size(v_args_877_);
v___x_881_ = ((size_t)0ULL);
v___x_882_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_871_, v___x_879_, v_sz_880_, v___x_881_, v_args_877_);
v___x_883_ = lean_apply_4(v_toBind_874_, lean_box(0), lean_box(0), v___x_882_, v___f_878_);
return v___x_883_;
}
else
{
lean_object* v___x_884_; 
lean_dec_ref(v_inst_871_);
v___x_884_ = lean_apply_1(v_fn_872_, v_x_873_);
return v___x_884_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM(lean_object* v_m_885_, lean_object* v_inst_886_, lean_object* v_fn_887_, lean_object* v_x_888_){
_start:
{
lean_object* v___x_889_; 
v___x_889_ = l_Lean_Syntax_rewriteBottomUpM___redArg(v_inst_886_, v_fn_887_, v_x_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUp___lam__0(lean_object* v_fn_890_, lean_object* v_x_891_){
_start:
{
lean_object* v___x_892_; 
v___x_892_ = lean_apply_1(v_fn_890_, v_x_891_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUp(lean_object* v_fn_912_, lean_object* v_stx_913_){
_start:
{
lean_object* v___f_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
v___f_914_ = lean_alloc_closure((void*)(l_Lean_Syntax_rewriteBottomUp___lam__0), 2, 1);
lean_closure_set(v___f_914_, 0, v_fn_912_);
v___x_915_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUp___closed__9));
v___x_916_ = l_Lean_Syntax_rewriteBottomUpM___redArg(v___x_915_, v___f_914_, v_stx_913_);
return v___x_916_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__0(lean_object* v_msg_917_){
_start:
{
lean_object* v___x_918_; lean_object* v___x_919_; 
v___x_918_ = l_String_instInhabitedSlice;
v___x_919_ = lean_panic_fn_borrowed(v___x_918_, v_msg_917_);
return v___x_919_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(lean_object* v_s_920_, lean_object* v_a_921_, uint8_t v_b_922_){
_start:
{
lean_object* v_str_923_; lean_object* v_startInclusive_924_; lean_object* v_endExclusive_925_; lean_object* v___x_926_; uint8_t v_decide_927_; 
v_str_923_ = lean_ctor_get(v_s_920_, 0);
v_startInclusive_924_ = lean_ctor_get(v_s_920_, 1);
v_endExclusive_925_ = lean_ctor_get(v_s_920_, 2);
v___x_926_ = lean_nat_sub(v_endExclusive_925_, v_startInclusive_924_);
v_decide_927_ = lean_nat_dec_eq(v_a_921_, v___x_926_);
lean_dec(v___x_926_);
if (v_decide_927_ == 0)
{
uint32_t v___x_928_; lean_object* v___x_929_; uint32_t v___x_930_; uint8_t v___x_931_; 
v___x_928_ = 64;
v___x_929_ = lean_nat_add(v_startInclusive_924_, v_a_921_);
lean_dec(v_a_921_);
v___x_930_ = lean_string_utf8_get_fast(v_str_923_, v___x_929_);
v___x_931_ = lean_uint32_dec_eq(v___x_930_, v___x_928_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_932_ = lean_string_utf8_next_fast(v_str_923_, v___x_929_);
lean_dec(v___x_929_);
v___x_933_ = lean_nat_sub(v___x_932_, v_startInclusive_924_);
v_a_921_ = v___x_933_;
v_b_922_ = v___x_931_;
goto _start;
}
else
{
lean_dec(v___x_929_);
return v___x_931_;
}
}
else
{
lean_dec(v_a_921_);
return v_b_922_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg___boxed(lean_object* v_s_935_, lean_object* v_a_936_, lean_object* v_b_937_){
_start:
{
uint8_t v_b_boxed_938_; uint8_t v_res_939_; lean_object* v_r_940_; 
v_b_boxed_938_ = lean_unbox(v_b_937_);
v_res_939_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(v_s_935_, v_a_936_, v_b_boxed_938_);
lean_dec_ref(v_s_935_);
v_r_940_ = lean_box(v_res_939_);
return v_r_940_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(lean_object* v_s_941_){
_start:
{
lean_object* v_searcher_942_; uint8_t v___x_943_; uint8_t v___x_944_; 
v_searcher_942_ = lean_unsigned_to_nat(0u);
v___x_943_ = 0;
v___x_944_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(v_s_941_, v_searcher_942_, v___x_943_);
return v___x_944_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1___boxed(lean_object* v_s_945_){
_start:
{
uint8_t v_res_946_; lean_object* v_r_947_; 
v_res_946_ = l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(v_s_945_);
lean_dec_ref(v_s_945_);
v_r_947_ = lean_box(v_res_946_);
return v_r_947_;
}
}
static lean_object* _init_l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3(void){
_start:
{
lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_951_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__2));
v___x_952_ = lean_unsigned_to_nat(14u);
v___x_953_ = lean_unsigned_to_nat(22u);
v___x_954_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__1));
v___x_955_ = ((lean_object*)(l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__0));
v___x_956_ = l_mkPanicMessageWithDecl(v___x_955_, v___x_954_, v___x_953_, v___x_952_, v___x_951_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2(lean_object* v_x_957_){
_start:
{
if (lean_obj_tag(v_x_957_) == 1)
{
lean_object* v_info_958_; lean_object* v_kind_959_; lean_object* v_args_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_970_; 
v_info_958_ = lean_ctor_get(v_x_957_, 0);
v_kind_959_ = lean_ctor_get(v_x_957_, 1);
v_args_960_ = lean_ctor_get(v_x_957_, 2);
v_isSharedCheck_970_ = !lean_is_exclusive(v_x_957_);
if (v_isSharedCheck_970_ == 0)
{
v___x_962_ = v_x_957_;
v_isShared_963_ = v_isSharedCheck_970_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_args_960_);
lean_inc(v_kind_959_);
lean_inc(v_info_958_);
lean_dec(v_x_957_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_970_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
size_t v_sz_964_; size_t v___x_965_; lean_object* v___x_966_; lean_object* v___x_968_; 
v_sz_964_ = lean_array_size(v_args_960_);
v___x_965_ = ((size_t)0ULL);
v___x_966_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3(v_sz_964_, v___x_965_, v_args_960_);
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 2, v___x_966_);
v___x_968_ = v___x_962_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v_info_958_);
lean_ctor_set(v_reuseFailAlloc_969_, 1, v_kind_959_);
lean_ctor_set(v_reuseFailAlloc_969_, 2, v___x_966_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
return v___x_968_;
}
}
}
else
{
if (lean_obj_tag(v_x_957_) == 3)
{
lean_object* v_info_971_; lean_object* v_rawVal_972_; lean_object* v_val_973_; lean_object* v_preresolved_974_; uint8_t v___y_976_; lean_object* v_str_983_; lean_object* v_startPos_984_; lean_object* v_stopPos_985_; uint8_t v___x_986_; 
v_info_971_ = lean_ctor_get(v_x_957_, 0);
v_rawVal_972_ = lean_ctor_get(v_x_957_, 1);
v_val_973_ = lean_ctor_get(v_x_957_, 2);
v_preresolved_974_ = lean_ctor_get(v_x_957_, 3);
v_str_983_ = lean_ctor_get(v_rawVal_972_, 0);
v_startPos_984_ = lean_ctor_get(v_rawVal_972_, 1);
v_stopPos_985_ = lean_ctor_get(v_rawVal_972_, 2);
v___x_986_ = lean_string_is_valid_pos(v_str_983_, v_startPos_984_);
if (v___x_986_ == 0)
{
goto v___jp_979_;
}
else
{
uint8_t v___x_987_; 
v___x_987_ = lean_string_is_valid_pos(v_str_983_, v_stopPos_985_);
if (v___x_987_ == 0)
{
goto v___jp_979_;
}
else
{
uint8_t v___x_988_; 
v___x_988_ = lean_nat_dec_le(v_startPos_984_, v_stopPos_985_);
if (v___x_988_ == 0)
{
goto v___jp_979_;
}
else
{
lean_object* v___x_989_; uint8_t v___x_990_; 
lean_inc(v_stopPos_985_);
lean_inc(v_startPos_984_);
lean_inc_ref(v_str_983_);
v___x_989_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_989_, 0, v_str_983_);
lean_ctor_set(v___x_989_, 1, v_startPos_984_);
lean_ctor_set(v___x_989_, 2, v_stopPos_985_);
v___x_990_ = l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(v___x_989_);
lean_dec_ref_known(v___x_989_, 3);
v___y_976_ = v___x_990_;
goto v___jp_975_;
}
}
}
v___jp_975_:
{
if (v___y_976_ == 0)
{
lean_object* v___x_977_; lean_object* v___x_978_; 
lean_inc(v_preresolved_974_);
lean_inc(v_val_973_);
lean_inc_ref(v_rawVal_972_);
lean_inc(v_info_971_);
lean_dec_ref_known(v_x_957_, 4);
v___x_977_ = l_Lean_Name_eraseMacroScopes(v_val_973_);
lean_dec(v_val_973_);
v___x_978_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_978_, 0, v_info_971_);
lean_ctor_set(v___x_978_, 1, v_rawVal_972_);
lean_ctor_set(v___x_978_, 2, v___x_977_);
lean_ctor_set(v___x_978_, 3, v_preresolved_974_);
return v___x_978_;
}
else
{
return v_x_957_;
}
}
v___jp_979_:
{
lean_object* v___x_980_; lean_object* v___x_981_; uint8_t v___x_982_; 
v___x_980_ = lean_obj_once(&l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3, &l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3_once, _init_l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2___closed__3);
v___x_981_ = l_panic___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__0(v___x_980_);
v___x_982_ = l_String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1(v___x_981_);
lean_dec_ref(v___x_981_);
v___y_976_ = v___x_982_;
goto v___jp_975_;
}
}
else
{
return v_x_957_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3(size_t v_sz_991_, size_t v_i_992_, lean_object* v_bs_993_){
_start:
{
uint8_t v___x_994_; 
v___x_994_ = lean_usize_dec_lt(v_i_992_, v_sz_991_);
if (v___x_994_ == 0)
{
return v_bs_993_;
}
else
{
lean_object* v_v_995_; lean_object* v___x_996_; lean_object* v_bs_x27_997_; lean_object* v___x_998_; size_t v___x_999_; size_t v___x_1000_; lean_object* v___x_1001_; 
v_v_995_ = lean_array_uget(v_bs_993_, v_i_992_);
v___x_996_ = lean_unsigned_to_nat(0u);
v_bs_x27_997_ = lean_array_uset(v_bs_993_, v_i_992_, v___x_996_);
v___x_998_ = l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2(v_v_995_);
v___x_999_ = ((size_t)1ULL);
v___x_1000_ = lean_usize_add(v_i_992_, v___x_999_);
v___x_1001_ = lean_array_uset(v_bs_x27_997_, v_i_992_, v___x_998_);
v_i_992_ = v___x_1000_;
v_bs_993_ = v___x_1001_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3___boxed(lean_object* v_sz_1003_, lean_object* v_i_1004_, lean_object* v_bs_1005_){
_start:
{
size_t v_sz_boxed_1006_; size_t v_i_boxed_1007_; lean_object* v_res_1008_; 
v_sz_boxed_1006_ = lean_unbox_usize(v_sz_1003_);
lean_dec(v_sz_1003_);
v_i_boxed_1007_ = lean_unbox_usize(v_i_1004_);
lean_dec(v_i_1004_);
v_res_1008_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2_spec__3(v_sz_boxed_1006_, v_i_boxed_1007_, v_bs_1005_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_eraseQuoteMacroScopes(lean_object* v_stx_1009_){
_start:
{
lean_object* v___x_1010_; 
v___x_1010_ = l_Lean_Syntax_rewriteBottomUpM___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__2(v_stx_1009_);
return v___x_1010_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1(lean_object* v_s_1011_, lean_object* v_inst_1012_, lean_object* v_R_1013_, lean_object* v_a_1014_, uint8_t v_b_1015_, lean_object* v_c_1016_){
_start:
{
uint8_t v___x_1017_; 
v___x_1017_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___redArg(v_s_1011_, v_a_1014_, v_b_1015_);
return v___x_1017_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1___boxed(lean_object* v_s_1018_, lean_object* v_inst_1019_, lean_object* v_R_1020_, lean_object* v_a_1021_, lean_object* v_b_1022_, lean_object* v_c_1023_){
_start:
{
uint8_t v_b_boxed_1024_; uint8_t v_res_1025_; lean_object* v_r_1026_; 
v_b_boxed_1024_ = lean_unbox(v_b_1022_);
v_res_1025_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Syntax_eraseQuoteMacroScopes_spec__1_spec__1(v_s_1018_, v_inst_1019_, v_R_1020_, v_a_1021_, v_b_boxed_1024_, v_c_1023_);
lean_dec_ref(v_s_1018_);
v_r_1026_ = lean_box(v_res_1025_);
return v_r_1026_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(lean_object* v_x_1027_, lean_object* v_x_1028_, lean_object* v_x_1029_){
_start:
{
if (lean_obj_tag(v_x_1027_) == 0)
{
lean_object* v_leading_1030_; lean_object* v_trailing_1031_; lean_object* v_pos_1032_; lean_object* v_endPos_1033_; lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1060_; 
v_leading_1030_ = lean_ctor_get(v_x_1027_, 0);
v_trailing_1031_ = lean_ctor_get(v_x_1027_, 2);
v_pos_1032_ = lean_ctor_get(v_x_1027_, 1);
v_endPos_1033_ = lean_ctor_get(v_x_1027_, 3);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_x_1027_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1035_ = v_x_1027_;
v_isShared_1036_ = v_isSharedCheck_1060_;
goto v_resetjp_1034_;
}
else
{
lean_inc(v_endPos_1033_);
lean_inc(v_trailing_1031_);
lean_inc(v_pos_1032_);
lean_inc(v_leading_1030_);
lean_dec(v_x_1027_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1060_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v_str_1037_; lean_object* v_stopPos_1038_; lean_object* v___x_1040_; uint8_t v_isShared_1041_; uint8_t v_isSharedCheck_1058_; 
v_str_1037_ = lean_ctor_get(v_leading_1030_, 0);
v_stopPos_1038_ = lean_ctor_get(v_leading_1030_, 2);
v_isSharedCheck_1058_ = !lean_is_exclusive(v_leading_1030_);
if (v_isSharedCheck_1058_ == 0)
{
lean_object* v_unused_1059_; 
v_unused_1059_ = lean_ctor_get(v_leading_1030_, 1);
lean_dec(v_unused_1059_);
v___x_1040_ = v_leading_1030_;
v_isShared_1041_ = v_isSharedCheck_1058_;
goto v_resetjp_1039_;
}
else
{
lean_inc(v_stopPos_1038_);
lean_inc(v_str_1037_);
lean_dec(v_leading_1030_);
v___x_1040_ = lean_box(0);
v_isShared_1041_ = v_isSharedCheck_1058_;
goto v_resetjp_1039_;
}
v_resetjp_1039_:
{
lean_object* v_str_1042_; lean_object* v_startPos_1043_; lean_object* v___x_1045_; uint8_t v_isShared_1046_; uint8_t v_isSharedCheck_1056_; 
v_str_1042_ = lean_ctor_get(v_trailing_1031_, 0);
v_startPos_1043_ = lean_ctor_get(v_trailing_1031_, 1);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_trailing_1031_);
if (v_isSharedCheck_1056_ == 0)
{
lean_object* v_unused_1057_; 
v_unused_1057_ = lean_ctor_get(v_trailing_1031_, 2);
lean_dec(v_unused_1057_);
v___x_1045_ = v_trailing_1031_;
v_isShared_1046_ = v_isSharedCheck_1056_;
goto v_resetjp_1044_;
}
else
{
lean_inc(v_startPos_1043_);
lean_inc(v_str_1042_);
lean_dec(v_trailing_1031_);
v___x_1045_ = lean_box(0);
v_isShared_1046_ = v_isSharedCheck_1056_;
goto v_resetjp_1044_;
}
v_resetjp_1044_:
{
lean_object* v___x_1048_; 
if (v_isShared_1046_ == 0)
{
lean_ctor_set(v___x_1045_, 2, v_stopPos_1038_);
lean_ctor_set(v___x_1045_, 1, v_x_1028_);
lean_ctor_set(v___x_1045_, 0, v_str_1037_);
v___x_1048_ = v___x_1045_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_str_1037_);
lean_ctor_set(v_reuseFailAlloc_1055_, 1, v_x_1028_);
lean_ctor_set(v_reuseFailAlloc_1055_, 2, v_stopPos_1038_);
v___x_1048_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1050_; 
if (v_isShared_1041_ == 0)
{
lean_ctor_set(v___x_1040_, 2, v_x_1029_);
lean_ctor_set(v___x_1040_, 1, v_startPos_1043_);
lean_ctor_set(v___x_1040_, 0, v_str_1042_);
v___x_1050_ = v___x_1040_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v_str_1042_);
lean_ctor_set(v_reuseFailAlloc_1054_, 1, v_startPos_1043_);
lean_ctor_set(v_reuseFailAlloc_1054_, 2, v_x_1029_);
v___x_1050_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
lean_object* v___x_1052_; 
if (v_isShared_1036_ == 0)
{
lean_ctor_set(v___x_1035_, 2, v___x_1050_);
lean_ctor_set(v___x_1035_, 0, v___x_1048_);
v___x_1052_ = v___x_1035_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v___x_1048_);
lean_ctor_set(v_reuseFailAlloc_1053_, 1, v_pos_1032_);
lean_ctor_set(v_reuseFailAlloc_1053_, 2, v___x_1050_);
lean_ctor_set(v_reuseFailAlloc_1053_, 3, v_endPos_1033_);
v___x_1052_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
return v___x_1052_;
}
}
}
}
}
}
}
else
{
lean_dec(v_x_1029_);
lean_dec(v_x_1028_);
return v_x_1027_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(lean_object* v___x_1061_, lean_object* v___x_1062_, lean_object* v___x_1063_, lean_object* v_a_1064_, lean_object* v_b_1065_){
_start:
{
lean_object* v___x_1066_; uint8_t v_decide_1067_; 
v___x_1066_ = lean_nat_sub(v___x_1061_, v___x_1062_);
v_decide_1067_ = lean_nat_dec_eq(v_a_1064_, v___x_1066_);
lean_dec(v___x_1066_);
if (v_decide_1067_ == 0)
{
uint32_t v___x_1068_; lean_object* v___x_1069_; uint32_t v___x_1070_; uint8_t v___x_1071_; 
v___x_1068_ = 10;
v___x_1069_ = lean_nat_add(v___x_1062_, v_a_1064_);
v___x_1070_ = lean_string_utf8_get_fast(v___x_1063_, v___x_1069_);
v___x_1071_ = lean_uint32_dec_eq(v___x_1070_, v___x_1068_);
if (v___x_1071_ == 0)
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
lean_dec(v_a_1064_);
v___x_1072_ = lean_box(0);
v___x_1073_ = lean_string_utf8_next_fast(v___x_1063_, v___x_1069_);
lean_dec(v___x_1069_);
v___x_1074_ = lean_nat_sub(v___x_1073_, v___x_1062_);
v_a_1064_ = v___x_1074_;
v_b_1065_ = v___x_1072_;
goto _start;
}
else
{
lean_object* v___x_1076_; 
lean_dec(v___x_1069_);
v___x_1076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1076_, 0, v_a_1064_);
return v___x_1076_;
}
}
else
{
lean_dec(v_a_1064_);
lean_inc(v_b_1065_);
return v_b_1065_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg___boxed(lean_object* v___x_1077_, lean_object* v___x_1078_, lean_object* v___x_1079_, lean_object* v_a_1080_, lean_object* v_b_1081_){
_start:
{
lean_object* v_res_1082_; 
v_res_1082_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(v___x_1077_, v___x_1078_, v___x_1079_, v_a_1080_, v_b_1081_);
lean_dec(v_b_1081_);
lean_dec_ref(v___x_1079_);
lean_dec(v___x_1078_);
lean_dec(v___x_1077_);
return v_res_1082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(lean_object* v_trail_1083_){
_start:
{
lean_object* v_str_1084_; lean_object* v_startPos_1085_; lean_object* v_stopPos_1086_; uint8_t v___x_1090_; 
v_str_1084_ = lean_ctor_get(v_trail_1083_, 0);
v_startPos_1085_ = lean_ctor_get(v_trail_1083_, 1);
v_stopPos_1086_ = lean_ctor_get(v_trail_1083_, 2);
v___x_1090_ = lean_string_is_valid_pos(v_str_1084_, v_startPos_1085_);
if (v___x_1090_ == 0)
{
goto v___jp_1087_;
}
else
{
uint8_t v___x_1091_; 
v___x_1091_ = lean_string_is_valid_pos(v_str_1084_, v_stopPos_1086_);
if (v___x_1091_ == 0)
{
goto v___jp_1087_;
}
else
{
uint8_t v___x_1092_; 
v___x_1092_ = lean_nat_dec_le(v_startPos_1085_, v_stopPos_1086_);
if (v___x_1092_ == 0)
{
goto v___jp_1087_;
}
else
{
lean_object* v_searcher_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; 
v_searcher_1093_ = lean_unsigned_to_nat(0u);
v___x_1094_ = lean_box(0);
v___x_1095_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(v_stopPos_1086_, v_startPos_1085_, v_str_1084_, v_searcher_1093_, v___x_1094_);
if (!lean_is_scalar(v___x_1095_))
{
lean_object* v_val_1098_; lean_object* v___x_1099_; 
v_val_1098_ = lean_ctor_get(v___x_1095_, 0);
lean_inc(v_val_1098_);
lean_dec_ref_known(v___x_1095_, 1);
v___x_1099_ = lean_nat_add(v_startPos_1085_, v_val_1098_);
lean_dec(v_val_1098_);
return v___x_1099_;
}
else
{
lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___x_1096_ = lean_nat_sub(v_stopPos_1086_, v_startPos_1085_);
v___x_1097_ = lean_nat_add(v_startPos_1085_, v___x_1096_);
lean_dec(v___x_1096_);
return v___x_1097_;
}
}
}
}
v___jp_1087_:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1088_ = lean_nat_sub(v_stopPos_1086_, v_startPos_1085_);
v___x_1089_ = lean_nat_add(v_startPos_1085_, v___x_1088_);
lean_dec(v___x_1088_);
return v___x_1089_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop___boxed(lean_object* v_trail_1100_){
_start:
{
lean_object* v_res_1101_; 
v_res_1101_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trail_1100_);
lean_dec_ref(v_trail_1100_);
return v_res_1101_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0(lean_object* v___x_1102_, lean_object* v___x_1103_, lean_object* v___x_1104_, lean_object* v___x_1105_, lean_object* v_inst_1106_, lean_object* v_R_1107_, lean_object* v_a_1108_, lean_object* v_b_1109_, lean_object* v_c_1110_){
_start:
{
lean_object* v___x_1111_; 
v___x_1111_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___redArg(v___x_1102_, v___x_1103_, v___x_1105_, v_a_1108_, v_b_1109_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0___boxed(lean_object* v___x_1112_, lean_object* v___x_1113_, lean_object* v___x_1114_, lean_object* v___x_1115_, lean_object* v_inst_1116_, lean_object* v_R_1117_, lean_object* v_a_1118_, lean_object* v_b_1119_, lean_object* v_c_1120_){
_start:
{
lean_object* v_res_1121_; 
v_res_1121_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop_spec__0(v___x_1112_, v___x_1113_, v___x_1114_, v___x_1115_, v_inst_1116_, v_R_1117_, v_a_1118_, v_b_1119_, v_c_1120_);
lean_dec(v_b_1119_);
lean_dec_ref(v___x_1115_);
lean_dec_ref(v___x_1114_);
lean_dec(v___x_1113_);
lean_dec(v___x_1112_);
return v_res_1121_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_updateLeadingAux(lean_object* v_x_1122_, lean_object* v_a_1123_){
_start:
{
lean_object* v___y_1125_; 
switch(lean_obj_tag(v_x_1122_))
{
case 2:
{
lean_object* v_info_1128_; 
v_info_1128_ = lean_ctor_get(v_x_1122_, 0);
lean_inc(v_info_1128_);
if (lean_obj_tag(v_info_1128_) == 0)
{
lean_object* v_val_1129_; lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1141_; 
v_val_1129_ = lean_ctor_get(v_x_1122_, 1);
v_isSharedCheck_1141_ = !lean_is_exclusive(v_x_1122_);
if (v_isSharedCheck_1141_ == 0)
{
lean_object* v_unused_1142_; 
v_unused_1142_ = lean_ctor_get(v_x_1122_, 0);
lean_dec(v_unused_1142_);
v___x_1131_ = v_x_1122_;
v_isShared_1132_ = v_isSharedCheck_1141_;
goto v_resetjp_1130_;
}
else
{
lean_inc(v_val_1129_);
lean_dec(v_x_1122_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1141_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v_trailing_1133_; lean_object* v_trailStop_1134_; lean_object* v___x_1135_; lean_object* v___x_1137_; 
v_trailing_1133_ = lean_ctor_get(v_info_1128_, 2);
v_trailStop_1134_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1133_);
lean_inc(v_trailStop_1134_);
v___x_1135_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1128_, v_a_1123_, v_trailStop_1134_);
if (v_isShared_1132_ == 0)
{
lean_ctor_set(v___x_1131_, 0, v___x_1135_);
v___x_1137_ = v___x_1131_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v___x_1135_);
lean_ctor_set(v_reuseFailAlloc_1140_, 1, v_val_1129_);
v___x_1137_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1136_;
}
v_reusejp_1136_:
{
lean_object* v___x_1138_; lean_object* v___x_1139_; 
v___x_1138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
v___x_1139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1139_, 0, v___x_1138_);
lean_ctor_set(v___x_1139_, 1, v_trailStop_1134_);
return v___x_1139_;
}
}
}
else
{
lean_dec(v_info_1128_);
lean_dec_ref_known(v_x_1122_, 2);
v___y_1125_ = v_a_1123_;
goto v___jp_1124_;
}
}
case 3:
{
lean_object* v_info_1143_; 
v_info_1143_ = lean_ctor_get(v_x_1122_, 0);
lean_inc(v_info_1143_);
if (lean_obj_tag(v_info_1143_) == 0)
{
lean_object* v_rawVal_1144_; lean_object* v_val_1145_; lean_object* v_preresolved_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1158_; 
v_rawVal_1144_ = lean_ctor_get(v_x_1122_, 1);
v_val_1145_ = lean_ctor_get(v_x_1122_, 2);
v_preresolved_1146_ = lean_ctor_get(v_x_1122_, 3);
v_isSharedCheck_1158_ = !lean_is_exclusive(v_x_1122_);
if (v_isSharedCheck_1158_ == 0)
{
lean_object* v_unused_1159_; 
v_unused_1159_ = lean_ctor_get(v_x_1122_, 0);
lean_dec(v_unused_1159_);
v___x_1148_ = v_x_1122_;
v_isShared_1149_ = v_isSharedCheck_1158_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_preresolved_1146_);
lean_inc(v_val_1145_);
lean_inc(v_rawVal_1144_);
lean_dec(v_x_1122_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1158_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v_trailing_1150_; lean_object* v_trailStop_1151_; lean_object* v___x_1152_; lean_object* v___x_1154_; 
v_trailing_1150_ = lean_ctor_get(v_info_1143_, 2);
v_trailStop_1151_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1150_);
lean_inc(v_trailStop_1151_);
v___x_1152_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1143_, v_a_1123_, v_trailStop_1151_);
if (v_isShared_1149_ == 0)
{
lean_ctor_set(v___x_1148_, 0, v___x_1152_);
v___x_1154_ = v___x_1148_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v___x_1152_);
lean_ctor_set(v_reuseFailAlloc_1157_, 1, v_rawVal_1144_);
lean_ctor_set(v_reuseFailAlloc_1157_, 2, v_val_1145_);
lean_ctor_set(v_reuseFailAlloc_1157_, 3, v_preresolved_1146_);
v___x_1154_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
v___x_1156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
lean_ctor_set(v___x_1156_, 1, v_trailStop_1151_);
return v___x_1156_;
}
}
}
else
{
lean_dec(v_info_1143_);
lean_dec_ref_known(v_x_1122_, 4);
v___y_1125_ = v_a_1123_;
goto v___jp_1124_;
}
}
default: 
{
lean_dec(v_x_1122_);
v___y_1125_ = v_a_1123_;
goto v___jp_1124_;
}
}
v___jp_1124_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1126_ = lean_box(0);
v___x_1127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1126_);
lean_ctor_set(v___x_1127_, 1, v___y_1125_);
return v___x_1127_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0___lam__0(lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
switch(lean_obj_tag(v___y_1160_))
{
case 2:
{
lean_object* v_info_1165_; 
v_info_1165_ = lean_ctor_get(v___y_1160_, 0);
lean_inc(v_info_1165_);
if (lean_obj_tag(v_info_1165_) == 0)
{
lean_object* v_val_1166_; lean_object* v___x_1168_; uint8_t v_isShared_1169_; uint8_t v_isSharedCheck_1178_; 
v_val_1166_ = lean_ctor_get(v___y_1160_, 1);
v_isSharedCheck_1178_ = !lean_is_exclusive(v___y_1160_);
if (v_isSharedCheck_1178_ == 0)
{
lean_object* v_unused_1179_; 
v_unused_1179_ = lean_ctor_get(v___y_1160_, 0);
lean_dec(v_unused_1179_);
v___x_1168_ = v___y_1160_;
v_isShared_1169_ = v_isSharedCheck_1178_;
goto v_resetjp_1167_;
}
else
{
lean_inc(v_val_1166_);
lean_dec(v___y_1160_);
v___x_1168_ = lean_box(0);
v_isShared_1169_ = v_isSharedCheck_1178_;
goto v_resetjp_1167_;
}
v_resetjp_1167_:
{
lean_object* v_trailing_1170_; lean_object* v_trailStop_1171_; lean_object* v___x_1172_; lean_object* v___x_1174_; 
v_trailing_1170_ = lean_ctor_get(v_info_1165_, 2);
v_trailStop_1171_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1170_);
lean_inc(v_trailStop_1171_);
v___x_1172_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1165_, v___y_1161_, v_trailStop_1171_);
if (v_isShared_1169_ == 0)
{
lean_ctor_set(v___x_1168_, 0, v___x_1172_);
v___x_1174_ = v___x_1168_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v___x_1172_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v_val_1166_);
v___x_1174_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
lean_object* v___x_1175_; lean_object* v___x_1176_; 
v___x_1175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1174_);
v___x_1176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1176_, 0, v___x_1175_);
lean_ctor_set(v___x_1176_, 1, v_trailStop_1171_);
return v___x_1176_;
}
}
}
else
{
lean_dec(v_info_1165_);
lean_dec_ref_known(v___y_1160_, 2);
goto v___jp_1162_;
}
}
case 3:
{
lean_object* v_info_1180_; 
v_info_1180_ = lean_ctor_get(v___y_1160_, 0);
lean_inc(v_info_1180_);
if (lean_obj_tag(v_info_1180_) == 0)
{
lean_object* v_rawVal_1181_; lean_object* v_val_1182_; lean_object* v_preresolved_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1195_; 
v_rawVal_1181_ = lean_ctor_get(v___y_1160_, 1);
v_val_1182_ = lean_ctor_get(v___y_1160_, 2);
v_preresolved_1183_ = lean_ctor_get(v___y_1160_, 3);
v_isSharedCheck_1195_ = !lean_is_exclusive(v___y_1160_);
if (v_isSharedCheck_1195_ == 0)
{
lean_object* v_unused_1196_; 
v_unused_1196_ = lean_ctor_get(v___y_1160_, 0);
lean_dec(v_unused_1196_);
v___x_1185_ = v___y_1160_;
v_isShared_1186_ = v_isSharedCheck_1195_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_preresolved_1183_);
lean_inc(v_val_1182_);
lean_inc(v_rawVal_1181_);
lean_dec(v___y_1160_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1195_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
lean_object* v_trailing_1187_; lean_object* v_trailStop_1188_; lean_object* v___x_1189_; lean_object* v___x_1191_; 
v_trailing_1187_ = lean_ctor_get(v_info_1180_, 2);
v_trailStop_1188_ = l___private_Lean_Syntax_0__Lean_Syntax_chooseNiceTrailStop(v_trailing_1187_);
lean_inc(v_trailStop_1188_);
v___x_1189_ = l___private_Lean_Syntax_0__Lean_Syntax_updateInfo(v_info_1180_, v___y_1161_, v_trailStop_1188_);
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 0, v___x_1189_);
v___x_1191_ = v___x_1185_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v___x_1189_);
lean_ctor_set(v_reuseFailAlloc_1194_, 1, v_rawVal_1181_);
lean_ctor_set(v_reuseFailAlloc_1194_, 2, v_val_1182_);
lean_ctor_set(v_reuseFailAlloc_1194_, 3, v_preresolved_1183_);
v___x_1191_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
lean_object* v___x_1192_; lean_object* v___x_1193_; 
v___x_1192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1191_);
v___x_1193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1193_, 0, v___x_1192_);
lean_ctor_set(v___x_1193_, 1, v_trailStop_1188_);
return v___x_1193_;
}
}
}
else
{
lean_dec_ref_known(v___y_1160_, 4);
lean_dec(v_info_1180_);
goto v___jp_1162_;
}
}
default: 
{
lean_dec(v___y_1160_);
goto v___jp_1162_;
}
}
v___jp_1162_:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1163_ = lean_box(0);
v___x_1164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1164_, 0, v___x_1163_);
lean_ctor_set(v___x_1164_, 1, v___y_1161_);
return v___x_1164_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0(lean_object* v_x_1197_, lean_object* v___y_1198_){
_start:
{
if (lean_obj_tag(v_x_1197_) == 1)
{
lean_object* v_info_1199_; lean_object* v_kind_1200_; lean_object* v_args_1201_; lean_object* v___x_1202_; lean_object* v_fst_1203_; 
v_info_1199_ = lean_ctor_get(v_x_1197_, 0);
lean_inc(v_info_1199_);
v_kind_1200_ = lean_ctor_get(v_x_1197_, 1);
lean_inc(v_kind_1200_);
v_args_1201_ = lean_ctor_get(v_x_1197_, 2);
lean_inc_ref(v_args_1201_);
v___x_1202_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0___lam__0(v_x_1197_, v___y_1198_);
v_fst_1203_ = lean_ctor_get(v___x_1202_, 0);
if (!lean_is_scalar(v_fst_1203_))
{
lean_object* v_snd_1218_; lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1226_; 
lean_inc_ref(v_fst_1203_);
lean_dec_ref(v_args_1201_);
lean_dec(v_kind_1200_);
lean_dec(v_info_1199_);
v_snd_1218_ = lean_ctor_get(v___x_1202_, 1);
v_isSharedCheck_1226_ = !lean_is_exclusive(v___x_1202_);
if (v_isSharedCheck_1226_ == 0)
{
lean_object* v_unused_1227_; 
v_unused_1227_ = lean_ctor_get(v___x_1202_, 0);
lean_dec(v_unused_1227_);
v___x_1220_ = v___x_1202_;
v_isShared_1221_ = v_isSharedCheck_1226_;
goto v_resetjp_1219_;
}
else
{
lean_inc(v_snd_1218_);
lean_dec(v___x_1202_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1226_;
goto v_resetjp_1219_;
}
v_resetjp_1219_:
{
lean_object* v_val_1222_; lean_object* v___x_1224_; 
v_val_1222_ = lean_ctor_get(v_fst_1203_, 0);
lean_inc(v_val_1222_);
lean_dec_ref_known(v_fst_1203_, 1);
if (v_isShared_1221_ == 0)
{
lean_ctor_set(v___x_1220_, 0, v_val_1222_);
v___x_1224_ = v___x_1220_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v_val_1222_);
lean_ctor_set(v_reuseFailAlloc_1225_, 1, v_snd_1218_);
v___x_1224_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
return v___x_1224_;
}
}
}
else
{
lean_object* v_snd_1204_; size_t v_sz_1205_; size_t v___x_1206_; lean_object* v___x_1207_; lean_object* v_fst_1208_; lean_object* v_snd_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1217_; 
v_snd_1204_ = lean_ctor_get(v___x_1202_, 1);
lean_inc(v_snd_1204_);
lean_dec_ref(v___x_1202_);
v_sz_1205_ = lean_array_size(v_args_1201_);
v___x_1206_ = ((size_t)0ULL);
v___x_1207_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0(v_sz_1205_, v___x_1206_, v_args_1201_, v_snd_1204_);
v_fst_1208_ = lean_ctor_get(v___x_1207_, 0);
v_snd_1209_ = lean_ctor_get(v___x_1207_, 1);
v_isSharedCheck_1217_ = !lean_is_exclusive(v___x_1207_);
if (v_isSharedCheck_1217_ == 0)
{
v___x_1211_ = v___x_1207_;
v_isShared_1212_ = v_isSharedCheck_1217_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_snd_1209_);
lean_inc(v_fst_1208_);
lean_dec(v___x_1207_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1217_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1213_; lean_object* v___x_1215_; 
v___x_1213_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1213_, 0, v_info_1199_);
lean_ctor_set(v___x_1213_, 1, v_kind_1200_);
lean_ctor_set(v___x_1213_, 2, v_fst_1208_);
if (v_isShared_1212_ == 0)
{
lean_ctor_set(v___x_1211_, 0, v___x_1213_);
v___x_1215_ = v___x_1211_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1216_; 
v_reuseFailAlloc_1216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1216_, 0, v___x_1213_);
lean_ctor_set(v_reuseFailAlloc_1216_, 1, v_snd_1209_);
v___x_1215_ = v_reuseFailAlloc_1216_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
return v___x_1215_;
}
}
}
}
else
{
lean_object* v___x_1228_; lean_object* v_fst_1229_; 
lean_inc(v_x_1197_);
v___x_1228_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0___lam__0(v_x_1197_, v___y_1198_);
v_fst_1229_ = lean_ctor_get(v___x_1228_, 0);
if (!lean_is_scalar(v_fst_1229_))
{
lean_object* v_snd_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1247_; 
lean_inc_ref(v_fst_1229_);
lean_dec(v_x_1197_);
v_snd_1239_ = lean_ctor_get(v___x_1228_, 1);
v_isSharedCheck_1247_ = !lean_is_exclusive(v___x_1228_);
if (v_isSharedCheck_1247_ == 0)
{
lean_object* v_unused_1248_; 
v_unused_1248_ = lean_ctor_get(v___x_1228_, 0);
lean_dec(v_unused_1248_);
v___x_1241_ = v___x_1228_;
v_isShared_1242_ = v_isSharedCheck_1247_;
goto v_resetjp_1240_;
}
else
{
lean_inc(v_snd_1239_);
lean_dec(v___x_1228_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1247_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
lean_object* v_val_1243_; lean_object* v___x_1245_; 
v_val_1243_ = lean_ctor_get(v_fst_1229_, 0);
lean_inc(v_val_1243_);
lean_dec_ref_known(v_fst_1229_, 1);
if (v_isShared_1242_ == 0)
{
lean_ctor_set(v___x_1241_, 0, v_val_1243_);
v___x_1245_ = v___x_1241_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v_val_1243_);
lean_ctor_set(v_reuseFailAlloc_1246_, 1, v_snd_1239_);
v___x_1245_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
return v___x_1245_;
}
}
}
else
{
lean_object* v_snd_1230_; lean_object* v___x_1232_; uint8_t v_isShared_1233_; uint8_t v_isSharedCheck_1237_; 
v_snd_1230_ = lean_ctor_get(v___x_1228_, 1);
v_isSharedCheck_1237_ = !lean_is_exclusive(v___x_1228_);
if (v_isSharedCheck_1237_ == 0)
{
lean_object* v_unused_1238_; 
v_unused_1238_ = lean_ctor_get(v___x_1228_, 0);
lean_dec(v_unused_1238_);
v___x_1232_ = v___x_1228_;
v_isShared_1233_ = v_isSharedCheck_1237_;
goto v_resetjp_1231_;
}
else
{
lean_inc(v_snd_1230_);
lean_dec(v___x_1228_);
v___x_1232_ = lean_box(0);
v_isShared_1233_ = v_isSharedCheck_1237_;
goto v_resetjp_1231_;
}
v_resetjp_1231_:
{
lean_object* v___x_1235_; 
if (v_isShared_1233_ == 0)
{
lean_ctor_set(v___x_1232_, 0, v_x_1197_);
v___x_1235_ = v___x_1232_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_x_1197_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_snd_1230_);
v___x_1235_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
return v___x_1235_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0(size_t v_sz_1249_, size_t v_i_1250_, lean_object* v_bs_1251_, lean_object* v___y_1252_){
_start:
{
uint8_t v___x_1253_; 
v___x_1253_ = lean_usize_dec_lt(v_i_1250_, v_sz_1249_);
if (v___x_1253_ == 0)
{
lean_object* v___x_1254_; 
v___x_1254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1254_, 0, v_bs_1251_);
lean_ctor_set(v___x_1254_, 1, v___y_1252_);
return v___x_1254_;
}
else
{
lean_object* v_v_1255_; lean_object* v___x_1256_; lean_object* v_fst_1257_; lean_object* v_snd_1258_; lean_object* v___x_1259_; lean_object* v_bs_x27_1260_; size_t v___x_1261_; size_t v___x_1262_; lean_object* v___x_1263_; 
v_v_1255_ = lean_array_uget_borrowed(v_bs_1251_, v_i_1250_);
lean_inc(v_v_1255_);
v___x_1256_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0(v_v_1255_, v___y_1252_);
v_fst_1257_ = lean_ctor_get(v___x_1256_, 0);
lean_inc(v_fst_1257_);
v_snd_1258_ = lean_ctor_get(v___x_1256_, 1);
lean_inc(v_snd_1258_);
lean_dec_ref(v___x_1256_);
v___x_1259_ = lean_unsigned_to_nat(0u);
v_bs_x27_1260_ = lean_array_uset(v_bs_1251_, v_i_1250_, v___x_1259_);
v___x_1261_ = ((size_t)1ULL);
v___x_1262_ = lean_usize_add(v_i_1250_, v___x_1261_);
v___x_1263_ = lean_array_uset(v_bs_x27_1260_, v_i_1250_, v_fst_1257_);
v_i_1250_ = v___x_1262_;
v_bs_1251_ = v___x_1263_;
v___y_1252_ = v_snd_1258_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0___boxed(lean_object* v_sz_1265_, lean_object* v_i_1266_, lean_object* v_bs_1267_, lean_object* v___y_1268_){
_start:
{
size_t v_sz_boxed_1269_; size_t v_i_boxed_1270_; lean_object* v_res_1271_; 
v_sz_boxed_1269_ = lean_unbox_usize(v_sz_1265_);
lean_dec(v_sz_1265_);
v_i_boxed_1270_ = lean_unbox_usize(v_i_1266_);
lean_dec(v_i_1266_);
v_res_1271_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0_spec__0(v_sz_boxed_1269_, v_i_boxed_1270_, v_bs_1267_, v___y_1268_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_updateLeading(lean_object* v_stx_1272_){
_start:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v_fst_1275_; 
v___x_1273_ = lean_unsigned_to_nat(0u);
v___x_1274_ = l_Lean_Syntax_replaceM___at___00Lean_Syntax_updateLeading_spec__0(v_stx_1272_, v___x_1273_);
v_fst_1275_ = lean_ctor_get(v___x_1274_, 0);
lean_inc(v_fst_1275_);
lean_dec_ref(v___x_1274_);
return v_fst_1275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_updateTrailing(lean_object* v_trailing_1276_, lean_object* v_x_1277_){
_start:
{
switch(lean_obj_tag(v_x_1277_))
{
case 2:
{
lean_object* v_info_1278_; lean_object* v_val_1279_; lean_object* v___x_1281_; uint8_t v_isShared_1282_; uint8_t v_isSharedCheck_1287_; 
v_info_1278_ = lean_ctor_get(v_x_1277_, 0);
v_val_1279_ = lean_ctor_get(v_x_1277_, 1);
v_isSharedCheck_1287_ = !lean_is_exclusive(v_x_1277_);
if (v_isSharedCheck_1287_ == 0)
{
v___x_1281_ = v_x_1277_;
v_isShared_1282_ = v_isSharedCheck_1287_;
goto v_resetjp_1280_;
}
else
{
lean_inc(v_val_1279_);
lean_inc(v_info_1278_);
lean_dec(v_x_1277_);
v___x_1281_ = lean_box(0);
v_isShared_1282_ = v_isSharedCheck_1287_;
goto v_resetjp_1280_;
}
v_resetjp_1280_:
{
lean_object* v___x_1283_; lean_object* v___x_1285_; 
v___x_1283_ = l_Lean_SourceInfo_updateTrailing(v_trailing_1276_, v_info_1278_);
if (v_isShared_1282_ == 0)
{
lean_ctor_set(v___x_1281_, 0, v___x_1283_);
v___x_1285_ = v___x_1281_;
goto v_reusejp_1284_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v___x_1283_);
lean_ctor_set(v_reuseFailAlloc_1286_, 1, v_val_1279_);
v___x_1285_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1284_;
}
v_reusejp_1284_:
{
return v___x_1285_;
}
}
}
case 3:
{
lean_object* v_info_1288_; lean_object* v_rawVal_1289_; lean_object* v_val_1290_; lean_object* v_preresolved_1291_; lean_object* v___x_1293_; uint8_t v_isShared_1294_; uint8_t v_isSharedCheck_1299_; 
v_info_1288_ = lean_ctor_get(v_x_1277_, 0);
v_rawVal_1289_ = lean_ctor_get(v_x_1277_, 1);
v_val_1290_ = lean_ctor_get(v_x_1277_, 2);
v_preresolved_1291_ = lean_ctor_get(v_x_1277_, 3);
v_isSharedCheck_1299_ = !lean_is_exclusive(v_x_1277_);
if (v_isSharedCheck_1299_ == 0)
{
v___x_1293_ = v_x_1277_;
v_isShared_1294_ = v_isSharedCheck_1299_;
goto v_resetjp_1292_;
}
else
{
lean_inc(v_preresolved_1291_);
lean_inc(v_val_1290_);
lean_inc(v_rawVal_1289_);
lean_inc(v_info_1288_);
lean_dec(v_x_1277_);
v___x_1293_ = lean_box(0);
v_isShared_1294_ = v_isSharedCheck_1299_;
goto v_resetjp_1292_;
}
v_resetjp_1292_:
{
lean_object* v___x_1295_; lean_object* v___x_1297_; 
v___x_1295_ = l_Lean_SourceInfo_updateTrailing(v_trailing_1276_, v_info_1288_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 0, v___x_1295_);
v___x_1297_ = v___x_1293_;
goto v_reusejp_1296_;
}
else
{
lean_object* v_reuseFailAlloc_1298_; 
v_reuseFailAlloc_1298_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1298_, 0, v___x_1295_);
lean_ctor_set(v_reuseFailAlloc_1298_, 1, v_rawVal_1289_);
lean_ctor_set(v_reuseFailAlloc_1298_, 2, v_val_1290_);
lean_ctor_set(v_reuseFailAlloc_1298_, 3, v_preresolved_1291_);
v___x_1297_ = v_reuseFailAlloc_1298_;
goto v_reusejp_1296_;
}
v_reusejp_1296_:
{
return v___x_1297_;
}
}
}
case 1:
{
lean_object* v_info_1300_; lean_object* v_kind_1301_; lean_object* v_args_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; uint8_t v___x_1305_; 
v_info_1300_ = lean_ctor_get(v_x_1277_, 0);
v_kind_1301_ = lean_ctor_get(v_x_1277_, 1);
v_args_1302_ = lean_ctor_get(v_x_1277_, 2);
v___x_1303_ = lean_array_get_size(v_args_1302_);
v___x_1304_ = lean_unsigned_to_nat(0u);
v___x_1305_ = lean_nat_dec_eq(v___x_1303_, v___x_1304_);
if (v___x_1305_ == 0)
{
lean_object* v___x_1307_; uint8_t v_isShared_1308_; uint8_t v_isSharedCheck_1317_; 
lean_inc_ref(v_args_1302_);
lean_inc(v_kind_1301_);
lean_inc(v_info_1300_);
v_isSharedCheck_1317_ = !lean_is_exclusive(v_x_1277_);
if (v_isSharedCheck_1317_ == 0)
{
lean_object* v_unused_1318_; lean_object* v_unused_1319_; lean_object* v_unused_1320_; 
v_unused_1318_ = lean_ctor_get(v_x_1277_, 2);
lean_dec(v_unused_1318_);
v_unused_1319_ = lean_ctor_get(v_x_1277_, 1);
lean_dec(v_unused_1319_);
v_unused_1320_ = lean_ctor_get(v_x_1277_, 0);
lean_dec(v_unused_1320_);
v___x_1307_ = v_x_1277_;
v_isShared_1308_ = v_isSharedCheck_1317_;
goto v_resetjp_1306_;
}
else
{
lean_dec(v_x_1277_);
v___x_1307_ = lean_box(0);
v_isShared_1308_ = v_isSharedCheck_1317_;
goto v_resetjp_1306_;
}
v_resetjp_1306_:
{
lean_object* v___x_1309_; lean_object* v_i_1310_; lean_object* v___x_1311_; lean_object* v_last_1312_; lean_object* v_args_1313_; lean_object* v___x_1315_; 
v___x_1309_ = lean_unsigned_to_nat(1u);
v_i_1310_ = lean_nat_sub(v___x_1303_, v___x_1309_);
v___x_1311_ = lean_array_fget_borrowed(v_args_1302_, v_i_1310_);
lean_inc(v___x_1311_);
v_last_1312_ = l_Lean_Syntax_updateTrailing(v_trailing_1276_, v___x_1311_);
v_args_1313_ = lean_array_fset(v_args_1302_, v_i_1310_, v_last_1312_);
lean_dec(v_i_1310_);
if (v_isShared_1308_ == 0)
{
lean_ctor_set(v___x_1307_, 2, v_args_1313_);
v___x_1315_ = v___x_1307_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v_info_1300_);
lean_ctor_set(v_reuseFailAlloc_1316_, 1, v_kind_1301_);
lean_ctor_set(v_reuseFailAlloc_1316_, 2, v_args_1313_);
v___x_1315_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
return v___x_1315_;
}
}
}
else
{
lean_dec_ref(v_trailing_1276_);
return v_x_1277_;
}
}
default: 
{
lean_dec_ref(v_trailing_1276_);
return v_x_1277_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(lean_object* v_a_1321_, lean_object* v_b_1322_){
_start:
{
lean_object* v_countdown_1323_; lean_object* v_inner_1324_; lean_object* v___x_1326_; uint8_t v_isShared_1327_; uint8_t v_isSharedCheck_1347_; 
v_countdown_1323_ = lean_ctor_get(v_a_1321_, 0);
v_inner_1324_ = lean_ctor_get(v_a_1321_, 1);
v_isSharedCheck_1347_ = !lean_is_exclusive(v_a_1321_);
if (v_isSharedCheck_1347_ == 0)
{
v___x_1326_ = v_a_1321_;
v_isShared_1327_ = v_isSharedCheck_1347_;
goto v_resetjp_1325_;
}
else
{
lean_inc(v_inner_1324_);
lean_inc(v_countdown_1323_);
lean_dec(v_a_1321_);
v___x_1326_ = lean_box(0);
v_isShared_1327_ = v_isSharedCheck_1347_;
goto v_resetjp_1325_;
}
v_resetjp_1325_:
{
lean_object* v___x_1328_; lean_object* v_it_1330_; lean_object* v_out_1331_; uint8_t v___x_1338_; 
v___x_1328_ = lean_unsigned_to_nat(1u);
v___x_1338_ = lean_nat_dec_eq(v_countdown_1323_, v___x_1328_);
if (v___x_1338_ == 0)
{
switch(lean_obj_tag(v_inner_1324_))
{
case 0:
{
lean_del_object(v___x_1326_);
lean_dec(v_countdown_1323_);
return v_b_1322_;
}
case 1:
{
lean_object* v_pre_1339_; lean_object* v_str_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; 
v_pre_1339_ = lean_ctor_get(v_inner_1324_, 0);
lean_inc(v_pre_1339_);
v_str_1340_ = lean_ctor_get(v_inner_1324_, 1);
lean_inc_ref(v_str_1340_);
lean_dec_ref_known(v_inner_1324_, 2);
v___x_1341_ = lean_box(0);
v___x_1342_ = l_Lean_Name_str___override(v___x_1341_, v_str_1340_);
v_it_1330_ = v_pre_1339_;
v_out_1331_ = v___x_1342_;
goto v___jp_1329_;
}
case 2:
{
lean_object* v_pre_1343_; lean_object* v_i_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; 
v_pre_1343_ = lean_ctor_get(v_inner_1324_, 0);
lean_inc(v_pre_1343_);
v_i_1344_ = lean_ctor_get(v_inner_1324_, 1);
lean_inc(v_i_1344_);
lean_dec_ref_known(v_inner_1324_, 2);
v___x_1345_ = lean_box(0);
v___x_1346_ = l_Lean_Name_num___override(v___x_1345_, v_i_1344_);
v_it_1330_ = v_pre_1343_;
v_out_1331_ = v___x_1346_;
goto v___jp_1329_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_del_object(v___x_1326_);
lean_dec(v_inner_1324_);
lean_dec(v_countdown_1323_);
return v_b_1322_;
}
v___jp_1329_:
{
lean_object* v___x_1332_; lean_object* v___x_1334_; 
v___x_1332_ = lean_nat_sub(v_countdown_1323_, v___x_1328_);
lean_dec(v_countdown_1323_);
if (v_isShared_1327_ == 0)
{
lean_ctor_set(v___x_1326_, 1, v_it_1330_);
lean_ctor_set(v___x_1326_, 0, v___x_1332_);
v___x_1334_ = v___x_1326_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v___x_1332_);
lean_ctor_set(v_reuseFailAlloc_1337_, 1, v_it_1330_);
v___x_1334_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
lean_object* v___x_1335_; 
v___x_1335_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1335_, 0, v_out_1331_);
lean_ctor_set(v___x_1335_, 1, v_b_1322_);
v_a_1321_ = v___x_1334_;
v_b_1322_ = v___x_1335_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps(lean_object* v_n_1348_, lean_object* v_nFields_x3f_1349_){
_start:
{
if (lean_obj_tag(v_nFields_x3f_1349_) == 1)
{
lean_object* v_val_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
v_val_1350_ = lean_ctor_get(v_nFields_x3f_1349_, 0);
lean_inc_n(v_val_1350_, 2);
lean_dec_ref_known(v_nFields_x3f_1349_, 1);
v___x_1351_ = l_Lean_Name_dropLastComponents(v_n_1348_, v_val_1350_);
v___x_1352_ = l_Lean_Name_revIter(v_n_1348_);
lean_dec(v_n_1348_);
v___x_1353_ = lean_unsigned_to_nat(1u);
v___x_1354_ = lean_nat_add(v_val_1350_, v___x_1353_);
lean_dec(v_val_1350_);
v___x_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1354_);
lean_ctor_set(v___x_1355_, 1, v___x_1352_);
v___x_1356_ = lean_box(0);
v___x_1357_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(v___x_1355_, v___x_1356_);
v___x_1358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1358_, 0, v___x_1351_);
lean_ctor_set(v___x_1358_, 1, v___x_1357_);
return v___x_1358_;
}
else
{
lean_object* v___x_1359_; 
lean_dec(v_nFields_x3f_1349_);
v___x_1359_ = l_Lean_Name_components(v_n_1348_);
return v___x_1359_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0(lean_object* v_inst_1360_, lean_object* v_R_1361_, lean_object* v_a_1362_, lean_object* v_b_1363_){
_start:
{
lean_object* v___x_1364_; 
v___x_1364_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(v_a_1362_, v_b_1363_);
return v___x_1364_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_identComponents_x3f_spec__3(lean_object* v_msg_1365_){
_start:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; 
v___x_1366_ = lean_box(0);
v___x_1367_ = lean_panic_fn_borrowed(v___x_1366_, v_msg_1365_);
return v___x_1367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents_x3f___lam__0(lean_object* v_fst_1368_, lean_object* v_snd_1369_){
_start:
{
lean_object* v___x_1370_; 
v___x_1370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1370_, 0, v_fst_1368_);
lean_ctor_set(v___x_1370_, 1, v_snd_1369_);
return v___x_1370_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2(lean_object* v_x_1371_, lean_object* v_x_1372_){
_start:
{
if (!lean_is_scalar(v_x_1372_))
{
lean_object* v_head_1373_; lean_object* v_tail_1374_; lean_object* v_startPos_1375_; lean_object* v_stopPos_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; 
v_head_1373_ = lean_ctor_get(v_x_1372_, 0);
v_tail_1374_ = lean_ctor_get(v_x_1372_, 1);
v_startPos_1375_ = lean_ctor_get(v_head_1373_, 1);
v_stopPos_1376_ = lean_ctor_get(v_head_1373_, 2);
v___x_1377_ = lean_nat_sub(v_stopPos_1376_, v_startPos_1375_);
v___x_1378_ = lean_nat_add(v_x_1371_, v___x_1377_);
lean_dec(v___x_1377_);
lean_dec(v_x_1371_);
v___x_1379_ = lean_unsigned_to_nat(1u);
v___x_1380_ = lean_nat_add(v___x_1378_, v___x_1379_);
lean_dec(v___x_1378_);
v_x_1371_ = v___x_1380_;
v_x_1372_ = v_tail_1374_;
goto _start;
}
else
{
return v_x_1371_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2___boxed(lean_object* v_x_1382_, lean_object* v_x_1383_){
_start:
{
lean_object* v_res_1384_; 
v_res_1384_ = l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2(v_x_1382_, v_x_1383_);
lean_dec(v_x_1383_);
return v_res_1384_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1(lean_object* v_rawVal_1389_, lean_object* v_pos_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_){
_start:
{
if (!lean_is_scalar(v_a_1391_))
{
lean_object* v_head_1394_; lean_object* v_tail_1395_; lean_object* v___x_1397_; uint8_t v_isShared_1398_; uint8_t v_isSharedCheck_1413_; 
v_head_1394_ = lean_ctor_get(v_a_1391_, 0);
v_tail_1395_ = lean_ctor_get(v_a_1391_, 1);
v_isSharedCheck_1413_ = !lean_is_exclusive(v_a_1391_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1397_ = v_a_1391_;
v_isShared_1398_ = v_isSharedCheck_1413_;
goto v_resetjp_1396_;
}
else
{
lean_inc(v_tail_1395_);
lean_inc(v_head_1394_);
lean_dec(v_a_1391_);
v___x_1397_ = lean_box(0);
v_isShared_1398_ = v_isSharedCheck_1413_;
goto v_resetjp_1396_;
}
v_resetjp_1396_:
{
lean_object* v_stopPos_1399_; lean_object* v_startPos_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v_info_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1410_; 
v_stopPos_1399_ = lean_ctor_get(v_head_1394_, 2);
lean_inc(v_stopPos_1399_);
lean_dec(v_head_1394_);
v_startPos_1400_ = lean_ctor_get(v_rawVal_1389_, 1);
v___x_1401_ = lean_nat_sub(v_stopPos_1399_, v_startPos_1400_);
lean_dec(v_stopPos_1399_);
v___x_1402_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___x_1403_ = lean_nat_add(v___x_1401_, v_pos_1390_);
lean_dec(v___x_1401_);
v___x_1404_ = lean_unsigned_to_nat(1u);
v___x_1405_ = lean_nat_add(v___x_1404_, v___x_1403_);
v_info_1406_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_1406_, 0, v___x_1402_);
lean_ctor_set(v_info_1406_, 1, v___x_1403_);
lean_ctor_set(v_info_1406_, 2, v___x_1402_);
lean_ctor_set(v_info_1406_, 3, v___x_1405_);
v___x_1407_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__1));
v___x_1408_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1408_, 0, v_info_1406_);
lean_ctor_set(v___x_1408_, 1, v___x_1407_);
if (v_isShared_1398_ == 0)
{
lean_ctor_set(v___x_1397_, 1, v_a_1392_);
lean_ctor_set(v___x_1397_, 0, v___x_1408_);
v___x_1410_ = v___x_1397_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v___x_1408_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v_a_1392_);
v___x_1410_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
v_a_1391_ = v_tail_1395_;
v_a_1392_ = v___x_1410_;
goto _start;
}
}
}
else
{
lean_object* v___x_1393_; 
v___x_1393_ = l_List_reverse___redArg(v_a_1392_);
return v___x_1393_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___boxed(lean_object* v_rawVal_1414_, lean_object* v_pos_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_){
_start:
{
lean_object* v_res_1418_; 
v_res_1418_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1(v_rawVal_1414_, v_pos_1415_, v_a_1416_, v_a_1417_);
lean_dec(v_pos_1415_);
lean_dec_ref(v_rawVal_1414_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0(lean_object* v_rawVal_1419_, lean_object* v_pos_1420_, lean_object* v_trailing_1421_, lean_object* v_leading_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_){
_start:
{
if (!lean_is_scalar(v_a_1423_))
{
lean_object* v_head_1426_; lean_object* v_snd_1427_; lean_object* v_tail_1428_; lean_object* v___x_1430_; uint8_t v_isShared_1431_; uint8_t v_isSharedCheck_1458_; 
v_head_1426_ = lean_ctor_get(v_a_1423_, 0);
lean_inc(v_head_1426_);
v_snd_1427_ = lean_ctor_get(v_head_1426_, 1);
lean_inc(v_snd_1427_);
v_tail_1428_ = lean_ctor_get(v_a_1423_, 1);
v_isSharedCheck_1458_ = !lean_is_exclusive(v_a_1423_);
if (v_isSharedCheck_1458_ == 0)
{
lean_object* v_unused_1459_; 
v_unused_1459_ = lean_ctor_get(v_a_1423_, 0);
lean_dec(v_unused_1459_);
v___x_1430_ = v_a_1423_;
v_isShared_1431_ = v_isSharedCheck_1458_;
goto v_resetjp_1429_;
}
else
{
lean_inc(v_tail_1428_);
lean_dec(v_a_1423_);
v___x_1430_ = lean_box(0);
v_isShared_1431_ = v_isSharedCheck_1458_;
goto v_resetjp_1429_;
}
v_resetjp_1429_:
{
lean_object* v_fst_1432_; lean_object* v_startPos_1433_; lean_object* v_stopPos_1434_; lean_object* v_startPos_1435_; lean_object* v_stopPos_1436_; lean_object* v_off_1437_; lean_object* v___y_1439_; lean_object* v___y_1440_; lean_object* v___y_1452_; lean_object* v___x_1455_; uint8_t v_decide_1456_; 
v_fst_1432_ = lean_ctor_get(v_head_1426_, 0);
lean_inc(v_fst_1432_);
lean_dec(v_head_1426_);
v_startPos_1433_ = lean_ctor_get(v_snd_1427_, 1);
v_stopPos_1434_ = lean_ctor_get(v_snd_1427_, 2);
v_startPos_1435_ = lean_ctor_get(v_rawVal_1419_, 1);
v_stopPos_1436_ = lean_ctor_get(v_rawVal_1419_, 2);
v_off_1437_ = lean_nat_sub(v_startPos_1433_, v_startPos_1435_);
v___x_1455_ = lean_unsigned_to_nat(0u);
v_decide_1456_ = lean_nat_dec_eq(v_off_1437_, v___x_1455_);
if (v_decide_1456_ == 0)
{
lean_object* v___x_1457_; 
v___x_1457_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___y_1452_ = v___x_1457_;
goto v___jp_1451_;
}
else
{
lean_inc_ref(v_leading_1422_);
v___y_1452_ = v_leading_1422_;
goto v___jp_1451_;
}
v___jp_1438_:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v_info_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1448_; 
v___x_1441_ = lean_nat_add(v_off_1437_, v_pos_1420_);
lean_dec(v_off_1437_);
v___x_1442_ = lean_nat_sub(v_stopPos_1434_, v_startPos_1433_);
v___x_1443_ = lean_nat_add(v___x_1442_, v___x_1441_);
lean_dec(v___x_1442_);
v_info_1444_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_1444_, 0, v___y_1439_);
lean_ctor_set(v_info_1444_, 1, v___x_1441_);
lean_ctor_set(v_info_1444_, 2, v___y_1440_);
lean_ctor_set(v_info_1444_, 3, v___x_1443_);
v___x_1445_ = lean_box(0);
v___x_1446_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1446_, 0, v_info_1444_);
lean_ctor_set(v___x_1446_, 1, v_snd_1427_);
lean_ctor_set(v___x_1446_, 2, v_fst_1432_);
lean_ctor_set(v___x_1446_, 3, v___x_1445_);
if (v_isShared_1431_ == 0)
{
lean_ctor_set(v___x_1430_, 1, v_a_1424_);
lean_ctor_set(v___x_1430_, 0, v___x_1446_);
v___x_1448_ = v___x_1430_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1450_; 
v_reuseFailAlloc_1450_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1450_, 0, v___x_1446_);
lean_ctor_set(v_reuseFailAlloc_1450_, 1, v_a_1424_);
v___x_1448_ = v_reuseFailAlloc_1450_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
v_a_1423_ = v_tail_1428_;
v_a_1424_ = v___x_1448_;
goto _start;
}
}
v___jp_1451_:
{
uint8_t v_decide_1453_; 
v_decide_1453_ = lean_nat_dec_eq(v_stopPos_1434_, v_stopPos_1436_);
if (v_decide_1453_ == 0)
{
lean_object* v___x_1454_; 
v___x_1454_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___y_1439_ = v___y_1452_;
v___y_1440_ = v___x_1454_;
goto v___jp_1438_;
}
else
{
lean_inc_ref(v_trailing_1421_);
v___y_1439_ = v___y_1452_;
v___y_1440_ = v_trailing_1421_;
goto v___jp_1438_;
}
}
}
}
else
{
lean_object* v___x_1425_; 
lean_dec_ref(v_leading_1422_);
lean_dec_ref(v_trailing_1421_);
v___x_1425_ = l_List_reverse___redArg(v_a_1424_);
return v___x_1425_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0___boxed(lean_object* v_rawVal_1460_, lean_object* v_pos_1461_, lean_object* v_trailing_1462_, lean_object* v_leading_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_){
_start:
{
lean_object* v_res_1466_; 
v_res_1466_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0(v_rawVal_1460_, v_pos_1461_, v_trailing_1462_, v_leading_1463_, v_a_1464_, v_a_1465_);
lean_dec(v_pos_1461_);
lean_dec_ref(v_rawVal_1460_);
return v_res_1466_;
}
}
static lean_object* _init_l_Lean_Syntax_identComponents_x3f___closed__6(void){
_start:
{
lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1475_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__5));
v___x_1476_ = lean_unsigned_to_nat(9u);
v___x_1477_ = lean_unsigned_to_nat(359u);
v___x_1478_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__4));
v___x_1479_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__3));
v___x_1480_ = l_mkPanicMessageWithDecl(v___x_1479_, v___x_1478_, v___x_1477_, v___x_1476_, v___x_1475_);
return v___x_1480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents_x3f(lean_object* v_stx_1481_, lean_object* v_nFields_x3f_1482_){
_start:
{
if (lean_obj_tag(v_stx_1481_) == 3)
{
lean_object* v_info_1483_; 
v_info_1483_ = lean_ctor_get(v_stx_1481_, 0);
lean_inc(v_info_1483_);
if (lean_obj_tag(v_info_1483_) == 0)
{
lean_object* v_rawVal_1484_; lean_object* v_val_1485_; lean_object* v_leading_1486_; lean_object* v_pos_1487_; lean_object* v_trailing_1488_; lean_object* v_rawComps_1489_; uint8_t v___x_1490_; 
v_rawVal_1484_ = lean_ctor_get(v_stx_1481_, 1);
lean_inc_ref_n(v_rawVal_1484_, 2);
v_val_1485_ = lean_ctor_get(v_stx_1481_, 2);
lean_inc(v_val_1485_);
lean_dec_ref_known(v_stx_1481_, 4);
v_leading_1486_ = lean_ctor_get(v_info_1483_, 0);
lean_inc_ref(v_leading_1486_);
v_pos_1487_ = lean_ctor_get(v_info_1483_, 1);
lean_inc(v_pos_1487_);
v_trailing_1488_ = lean_ctor_get(v_info_1483_, 2);
lean_inc_ref(v_trailing_1488_);
lean_dec_ref_known(v_info_1483_, 4);
v_rawComps_1489_ = l_Lean_Syntax_splitNameLit(v_rawVal_1484_);
v___x_1490_ = l_List_isEmpty___redArg(v_rawComps_1489_);
if (v___x_1490_ == 0)
{
lean_object* v___f_1491_; lean_object* v_val_1492_; lean_object* v_nameComps_1493_; lean_object* v___y_1495_; 
v___f_1491_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__0));
v_val_1492_ = l_Lean_Name_eraseMacroScopes(v_val_1485_);
lean_dec(v_val_1485_);
lean_inc(v_nFields_x3f_1482_);
v_nameComps_1493_ = l___private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps(v_val_1492_, v_nFields_x3f_1482_);
if (lean_obj_tag(v_nFields_x3f_1482_) == 1)
{
lean_object* v_val_1510_; lean_object* v_str_1511_; lean_object* v_startPos_1512_; lean_object* v_stopPos_1513_; lean_object* v___x_1514_; lean_object* v_nPrefix_1515_; lean_object* v___y_1517_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v_prefixSz_1523_; lean_object* v___x_1524_; lean_object* v_prefixSz_1525_; lean_object* v___y_1527_; uint8_t v___x_1532_; 
v_val_1510_ = lean_ctor_get(v_nFields_x3f_1482_, 0);
lean_inc(v_val_1510_);
lean_dec_ref_known(v_nFields_x3f_1482_, 1);
v_str_1511_ = lean_ctor_get(v_rawVal_1484_, 0);
v_startPos_1512_ = lean_ctor_get(v_rawVal_1484_, 1);
v_stopPos_1513_ = lean_ctor_get(v_rawVal_1484_, 2);
v___x_1514_ = l_List_lengthTR___redArg(v_rawComps_1489_);
v_nPrefix_1515_ = lean_nat_sub(v___x_1514_, v_val_1510_);
lean_dec(v_val_1510_);
lean_dec(v___x_1514_);
v___x_1520_ = lean_unsigned_to_nat(0u);
v___x_1521_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__2));
lean_inc(v_nPrefix_1515_);
lean_inc(v_rawComps_1489_);
v___x_1522_ = l___private_Init_Data_List_Impl_0__List_takeTR_go(lean_box(0), v_rawComps_1489_, v_rawComps_1489_, v_nPrefix_1515_, v___x_1521_);
v_prefixSz_1523_ = l_List_foldl___at___00Lean_Syntax_identComponents_x3f_spec__2(v___x_1520_, v___x_1522_);
lean_dec(v___x_1522_);
v___x_1524_ = lean_unsigned_to_nat(1u);
v_prefixSz_1525_ = lean_nat_sub(v_prefixSz_1523_, v___x_1524_);
lean_dec(v_prefixSz_1523_);
v___x_1532_ = lean_nat_dec_le(v_prefixSz_1525_, v___x_1520_);
if (v___x_1532_ == 0)
{
uint8_t v___x_1533_; 
v___x_1533_ = lean_nat_dec_le(v_stopPos_1513_, v_startPos_1512_);
if (v___x_1533_ == 0)
{
lean_inc(v_startPos_1512_);
v___y_1527_ = v_startPos_1512_;
goto v___jp_1526_;
}
else
{
lean_inc(v_stopPos_1513_);
v___y_1527_ = v_stopPos_1513_;
goto v___jp_1526_;
}
}
else
{
lean_object* v___x_1534_; 
lean_dec(v_prefixSz_1525_);
v___x_1534_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1___closed__0));
v___y_1517_ = v___x_1534_;
goto v___jp_1516_;
}
v___jp_1516_:
{
lean_object* v___x_1518_; lean_object* v___x_1519_; 
v___x_1518_ = l_List_drop___redArg(v_nPrefix_1515_, v_rawComps_1489_);
lean_dec(v_rawComps_1489_);
v___x_1519_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1519_, 0, v___y_1517_);
lean_ctor_set(v___x_1519_, 1, v___x_1518_);
v___y_1495_ = v___x_1519_;
goto v___jp_1494_;
}
v___jp_1526_:
{
lean_object* v___x_1528_; uint8_t v___x_1529_; 
v___x_1528_ = lean_nat_add(v_startPos_1512_, v_prefixSz_1525_);
lean_dec(v_prefixSz_1525_);
v___x_1529_ = lean_nat_dec_le(v_stopPos_1513_, v___x_1528_);
if (v___x_1529_ == 0)
{
lean_object* v___x_1530_; 
lean_inc_ref(v_str_1511_);
v___x_1530_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1530_, 0, v_str_1511_);
lean_ctor_set(v___x_1530_, 1, v___y_1527_);
lean_ctor_set(v___x_1530_, 2, v___x_1528_);
v___y_1517_ = v___x_1530_;
goto v___jp_1516_;
}
else
{
lean_object* v___x_1531_; 
lean_dec(v___x_1528_);
lean_inc(v_stopPos_1513_);
lean_inc_ref(v_str_1511_);
v___x_1531_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1531_, 0, v_str_1511_);
lean_ctor_set(v___x_1531_, 1, v___y_1527_);
lean_ctor_set(v___x_1531_, 2, v_stopPos_1513_);
v___y_1517_ = v___x_1531_;
goto v___jp_1516_;
}
}
}
else
{
lean_dec(v_nFields_x3f_1482_);
v___y_1495_ = v_rawComps_1489_;
goto v___jp_1494_;
}
v___jp_1494_:
{
lean_object* v___x_1496_; lean_object* v___x_1497_; uint8_t v___x_1498_; 
v___x_1496_ = l_List_lengthTR___redArg(v_nameComps_1493_);
v___x_1497_ = l_List_lengthTR___redArg(v___y_1495_);
v___x_1498_ = lean_nat_dec_eq(v___x_1496_, v___x_1497_);
lean_dec(v___x_1497_);
lean_dec(v___x_1496_);
if (v___x_1498_ == 0)
{
lean_object* v___x_1499_; 
lean_dec(v___y_1495_);
lean_dec(v_nameComps_1493_);
lean_dec_ref(v_trailing_1488_);
lean_dec(v_pos_1487_);
lean_dec_ref(v_leading_1486_);
lean_dec_ref(v_rawVal_1484_);
v___x_1499_ = lean_box(0);
return v___x_1499_;
}
else
{
lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v_comps_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v_seps_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; 
v___x_1500_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__1));
lean_inc(v___y_1495_);
v___x_1501_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_box(0), lean_box(0), lean_box(0), v___f_1491_, v_nameComps_1493_, v___y_1495_, v___x_1500_);
v___x_1502_ = lean_box(0);
v_comps_1503_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__0(v_rawVal_1484_, v_pos_1487_, v_trailing_1488_, v_leading_1486_, v___x_1501_, v___x_1502_);
v___x_1504_ = lean_array_mk(v___y_1495_);
v___x_1505_ = lean_array_pop(v___x_1504_);
v___x_1506_ = lean_array_to_list(v___x_1505_);
v_seps_1507_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_x3f_spec__1(v_rawVal_1484_, v_pos_1487_, v___x_1506_, v___x_1502_);
lean_dec(v_pos_1487_);
lean_dec_ref(v_rawVal_1484_);
v___x_1508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1508_, 0, v_comps_1503_);
lean_ctor_set(v___x_1508_, 1, v_seps_1507_);
v___x_1509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1509_, 0, v___x_1508_);
return v___x_1509_;
}
}
}
else
{
lean_object* v___x_1535_; 
lean_dec(v_rawComps_1489_);
lean_dec_ref(v_trailing_1488_);
lean_dec(v_pos_1487_);
lean_dec_ref(v_leading_1486_);
lean_dec(v_val_1485_);
lean_dec_ref(v_rawVal_1484_);
lean_dec(v_nFields_x3f_1482_);
v___x_1535_ = lean_box(0);
return v___x_1535_;
}
}
else
{
lean_object* v___x_1536_; 
lean_dec(v_info_1483_);
lean_dec_ref_known(v_stx_1481_, 4);
lean_dec(v_nFields_x3f_1482_);
v___x_1536_ = lean_box(0);
return v___x_1536_;
}
}
else
{
lean_object* v___x_1537_; lean_object* v___x_1538_; 
lean_dec(v_nFields_x3f_1482_);
lean_dec(v_stx_1481_);
v___x_1537_ = lean_obj_once(&l_Lean_Syntax_identComponents_x3f___closed__6, &l_Lean_Syntax_identComponents_x3f___closed__6_once, _init_l_Lean_Syntax_identComponents_x3f___closed__6);
v___x_1538_ = l_panic___at___00Lean_Syntax_identComponents_x3f_spec__3(v___x_1537_);
return v___x_1538_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_identComponents_nameComps(lean_object* v_n_1539_, lean_object* v_nFields_x3f_1540_){
_start:
{
if (lean_obj_tag(v_nFields_x3f_1540_) == 1)
{
lean_object* v_val_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
v_val_1541_ = lean_ctor_get(v_nFields_x3f_1540_, 0);
lean_inc_n(v_val_1541_, 2);
lean_dec_ref_known(v_nFields_x3f_1540_, 1);
v___x_1542_ = l_Lean_Name_dropLastComponents(v_n_1539_, v_val_1541_);
v___x_1543_ = l_Lean_Name_revIter(v_n_1539_);
lean_dec(v_n_1539_);
v___x_1544_ = lean_unsigned_to_nat(1u);
v___x_1545_ = lean_nat_add(v_val_1541_, v___x_1544_);
lean_dec(v_val_1541_);
v___x_1546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1546_, 0, v___x_1545_);
lean_ctor_set(v___x_1546_, 1, v___x_1543_);
v___x_1547_ = lean_box(0);
v___x_1548_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Syntax_0__Lean_Syntax_identComponents_x3f_nameComps_spec__0___redArg(v___x_1546_, v___x_1547_);
v___x_1549_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1542_);
lean_ctor_set(v___x_1549_, 1, v___x_1548_);
return v___x_1549_;
}
else
{
lean_object* v___x_1550_; 
lean_dec(v_nFields_x3f_1540_);
v___x_1550_ = l_Lean_Name_components(v_n_1539_);
return v___x_1550_;
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Syntax_identComponents_spec__1(lean_object* v_msg_1551_){
_start:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = lean_box(0);
v___x_1553_ = lean_panic_fn_borrowed(v___x_1552_, v_msg_1551_);
return v___x_1553_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Syntax_identComponents_spec__0(lean_object* v_info_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_){
_start:
{
if (!lean_is_scalar(v_a_1555_))
{
lean_object* v_head_1558_; lean_object* v_tail_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1574_; 
v_head_1558_ = lean_ctor_get(v_a_1555_, 0);
v_tail_1559_ = lean_ctor_get(v_a_1555_, 1);
v_isSharedCheck_1574_ = !lean_is_exclusive(v_a_1555_);
if (v_isSharedCheck_1574_ == 0)
{
v___x_1561_ = v_a_1555_;
v_isShared_1562_ = v_isSharedCheck_1574_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_tail_1559_);
lean_inc(v_head_1558_);
lean_dec(v_a_1555_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1574_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
uint8_t v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1571_; 
v___x_1563_ = 1;
lean_inc(v_head_1558_);
v___x_1564_ = l_Lean_Name_toString(v_head_1558_, v___x_1563_);
v___x_1565_ = lean_unsigned_to_nat(0u);
v___x_1566_ = lean_string_utf8_byte_size(v___x_1564_);
v___x_1567_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1564_);
lean_ctor_set(v___x_1567_, 1, v___x_1565_);
lean_ctor_set(v___x_1567_, 2, v___x_1566_);
v___x_1568_ = lean_box(0);
lean_inc(v_info_1554_);
v___x_1569_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1569_, 0, v_info_1554_);
lean_ctor_set(v___x_1569_, 1, v___x_1567_);
lean_ctor_set(v___x_1569_, 2, v_head_1558_);
lean_ctor_set(v___x_1569_, 3, v___x_1568_);
if (v_isShared_1562_ == 0)
{
lean_ctor_set(v___x_1561_, 1, v_a_1556_);
lean_ctor_set(v___x_1561_, 0, v___x_1569_);
v___x_1571_ = v___x_1561_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v___x_1569_);
lean_ctor_set(v_reuseFailAlloc_1573_, 1, v_a_1556_);
v___x_1571_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
v_a_1555_ = v_tail_1559_;
v_a_1556_ = v___x_1571_;
goto _start;
}
}
}
else
{
lean_object* v___x_1557_; 
lean_dec(v_info_1554_);
v___x_1557_ = l_List_reverse___redArg(v_a_1556_);
return v___x_1557_;
}
}
}
static lean_object* _init_l_Lean_Syntax_identComponents___closed__1(void){
_start:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1576_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__5));
v___x_1577_ = lean_unsigned_to_nat(9u);
v___x_1578_ = lean_unsigned_to_nat(391u);
v___x_1579_ = ((lean_object*)(l_Lean_Syntax_identComponents___closed__0));
v___x_1580_ = ((lean_object*)(l_Lean_Syntax_identComponents_x3f___closed__3));
v___x_1581_ = l_mkPanicMessageWithDecl(v___x_1580_, v___x_1579_, v___x_1578_, v___x_1577_, v___x_1576_);
return v___x_1581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_identComponents(lean_object* v_stx_1582_, lean_object* v_nFields_x3f_1583_){
_start:
{
if (lean_obj_tag(v_stx_1582_) == 3)
{
lean_object* v_info_1584_; lean_object* v_rawVal_1585_; lean_object* v_val_1586_; lean_object* v_val_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; 
v_info_1584_ = lean_ctor_get(v_stx_1582_, 0);
lean_inc(v_info_1584_);
v_rawVal_1585_ = lean_ctor_get(v_stx_1582_, 1);
v_val_1586_ = lean_ctor_get(v_stx_1582_, 2);
v_val_1587_ = l_Lean_Name_eraseMacroScopes(v_val_1586_);
v___x_1588_ = l_Lean_Name_getNumParts(v_val_1587_);
v___x_1589_ = lean_unsigned_to_nat(1u);
v___x_1590_ = lean_nat_dec_le(v___x_1588_, v___x_1589_);
lean_dec(v___x_1588_);
if (v___x_1590_ == 0)
{
if (lean_obj_tag(v_info_1584_) == 0)
{
lean_object* v___x_1591_; 
lean_inc(v_nFields_x3f_1583_);
v___x_1591_ = l_Lean_Syntax_identComponents_x3f(v_stx_1582_, v_nFields_x3f_1583_);
if (lean_obj_tag(v___x_1591_) == 1)
{
lean_object* v_val_1592_; lean_object* v_fst_1593_; 
lean_dec_ref_known(v_info_1584_, 4);
lean_dec(v_val_1587_);
lean_dec(v_nFields_x3f_1583_);
v_val_1592_ = lean_ctor_get(v___x_1591_, 0);
lean_inc(v_val_1592_);
lean_dec_ref_known(v___x_1591_, 1);
v_fst_1593_ = lean_ctor_get(v_val_1592_, 0);
lean_inc(v_fst_1593_);
lean_dec(v_val_1592_);
return v_fst_1593_;
}
else
{
lean_object* v_nameComps_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; 
lean_dec(v___x_1591_);
v_nameComps_1594_ = l___private_Lean_Syntax_0__Lean_Syntax_identComponents_nameComps(v_val_1587_, v_nFields_x3f_1583_);
v___x_1595_ = lean_box(0);
v___x_1596_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_spec__0(v_info_1584_, v_nameComps_1594_, v___x_1595_);
return v___x_1596_;
}
}
else
{
lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
lean_dec_ref_known(v_stx_1582_, 4);
v___x_1597_ = l___private_Lean_Syntax_0__Lean_Syntax_identComponents_nameComps(v_val_1587_, v_nFields_x3f_1583_);
v___x_1598_ = lean_box(0);
v___x_1599_ = l_List_mapTR_loop___at___00Lean_Syntax_identComponents_spec__0(v_info_1584_, v___x_1597_, v___x_1598_);
return v___x_1599_;
}
}
else
{
lean_object* v___x_1601_; uint8_t v_isShared_1602_; uint8_t v_isSharedCheck_1608_; 
lean_inc_ref(v_rawVal_1585_);
lean_dec(v_nFields_x3f_1583_);
v_isSharedCheck_1608_ = !lean_is_exclusive(v_stx_1582_);
if (v_isSharedCheck_1608_ == 0)
{
lean_object* v_unused_1609_; lean_object* v_unused_1610_; lean_object* v_unused_1611_; lean_object* v_unused_1612_; 
v_unused_1609_ = lean_ctor_get(v_stx_1582_, 3);
lean_dec(v_unused_1609_);
v_unused_1610_ = lean_ctor_get(v_stx_1582_, 2);
lean_dec(v_unused_1610_);
v_unused_1611_ = lean_ctor_get(v_stx_1582_, 1);
lean_dec(v_unused_1611_);
v_unused_1612_ = lean_ctor_get(v_stx_1582_, 0);
lean_dec(v_unused_1612_);
v___x_1601_ = v_stx_1582_;
v_isShared_1602_ = v_isSharedCheck_1608_;
goto v_resetjp_1600_;
}
else
{
lean_dec(v_stx_1582_);
v___x_1601_ = lean_box(0);
v_isShared_1602_ = v_isSharedCheck_1608_;
goto v_resetjp_1600_;
}
v_resetjp_1600_:
{
lean_object* v___x_1603_; lean_object* v___x_1605_; 
v___x_1603_ = lean_box(0);
if (v_isShared_1602_ == 0)
{
lean_ctor_set(v___x_1601_, 3, v___x_1603_);
lean_ctor_set(v___x_1601_, 2, v_val_1587_);
v___x_1605_ = v___x_1601_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1607_; 
v_reuseFailAlloc_1607_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1607_, 0, v_info_1584_);
lean_ctor_set(v_reuseFailAlloc_1607_, 1, v_rawVal_1585_);
lean_ctor_set(v_reuseFailAlloc_1607_, 2, v_val_1587_);
lean_ctor_set(v_reuseFailAlloc_1607_, 3, v___x_1603_);
v___x_1605_ = v_reuseFailAlloc_1607_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
lean_object* v___x_1606_; 
v___x_1606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1605_);
lean_ctor_set(v___x_1606_, 1, v___x_1603_);
return v___x_1606_;
}
}
}
}
else
{
lean_object* v___x_1613_; lean_object* v___x_1614_; 
lean_dec(v_nFields_x3f_1583_);
lean_dec(v_stx_1582_);
v___x_1613_ = lean_obj_once(&l_Lean_Syntax_identComponents___closed__1, &l_Lean_Syntax_identComponents___closed__1_once, _init_l_Lean_Syntax_identComponents___closed__1);
v___x_1614_ = l_panic___at___00Lean_Syntax_identComponents_spec__1(v___x_1613_);
return v___x_1614_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_topDown(lean_object* v_stx_1615_, uint8_t v_firstChoiceOnly_1616_){
_start:
{
lean_object* v___x_1617_; 
v___x_1617_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1617_, 0, v_stx_1615_);
lean_ctor_set_uint8(v___x_1617_, sizeof(void*)*1, v_firstChoiceOnly_1616_);
return v___x_1617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_topDown___boxed(lean_object* v_stx_1618_, lean_object* v_firstChoiceOnly_1619_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1620_; lean_object* v_res_1621_; 
v_firstChoiceOnly_boxed_1620_ = lean_unbox(v_firstChoiceOnly_1619_);
v_res_1621_ = l_Lean_Syntax_topDown(v_stx_1618_, v_firstChoiceOnly_boxed_1620_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__0(lean_object* v_toPure_1622_, lean_object* v_____r_1623_, lean_object* v_b_1624_){
_start:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1625_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1625_, 0, v_b_1624_);
v___x_1626_ = lean_apply_2(v_toPure_1622_, lean_box(0), v___x_1625_);
return v___x_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__1(lean_object* v___f_1627_, lean_object* v_toPure_1628_, lean_object* v_____s_1629_){
_start:
{
lean_object* v_fst_1630_; 
v_fst_1630_ = lean_ctor_get(v_____s_1629_, 0);
if (!lean_is_scalar(v_fst_1630_))
{
lean_object* v_val_1634_; lean_object* v___x_1635_; 
lean_inc_ref(v_fst_1630_);
lean_dec_ref(v_____s_1629_);
lean_dec(v___f_1627_);
v_val_1634_ = lean_ctor_get(v_fst_1630_, 0);
lean_inc(v_val_1634_);
lean_dec_ref_known(v_fst_1630_, 1);
v___x_1635_ = lean_apply_2(v_toPure_1628_, lean_box(0), v_val_1634_);
return v___x_1635_;
}
else
{
lean_object* v_snd_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; 
lean_dec(v_toPure_1628_);
v_snd_1631_ = lean_ctor_get(v_____s_1629_, 1);
lean_inc(v_snd_1631_);
lean_dec_ref(v_____s_1629_);
v___x_1632_ = lean_box(0);
v___x_1633_ = lean_apply_2(v___f_1627_, v___x_1632_, v_snd_1631_);
return v___x_1633_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__2(lean_object* v_snd_1636_, lean_object* v_toPure_1637_, lean_object* v___x_1638_, lean_object* v_____do__lift_1639_){
_start:
{
if (lean_ptr_tag(v_____do__lift_1639_) == 0)
{
lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; 
lean_dec(v___x_1638_);
v___x_1640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1640_, 0, v_____do__lift_1639_);
v___x_1641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1641_, 0, v___x_1640_);
lean_ctor_set(v___x_1641_, 1, v_snd_1636_);
v___x_1642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1641_);
v___x_1643_ = lean_apply_2(v_toPure_1637_, lean_box(0), v___x_1642_);
return v___x_1643_;
}
else
{
lean_object* v_a_1644_; lean_object* v___x_1646_; uint8_t v_isShared_1647_; uint8_t v_isSharedCheck_1653_; 
lean_dec(v_snd_1636_);
v_a_1644_ = lean_ctor_get(v_____do__lift_1639_, 0);
v_isSharedCheck_1653_ = !lean_is_exclusive(v_____do__lift_1639_);
if (v_isSharedCheck_1653_ == 0)
{
v___x_1646_ = v_____do__lift_1639_;
v_isShared_1647_ = v_isSharedCheck_1653_;
goto v_resetjp_1645_;
}
else
{
lean_inc(v_a_1644_);
lean_dec(v_____do__lift_1639_);
v___x_1646_ = lean_box(0);
v_isShared_1647_ = v_isSharedCheck_1653_;
goto v_resetjp_1645_;
}
v_resetjp_1645_:
{
lean_object* v___x_1648_; lean_object* v___x_1650_; 
v___x_1648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1648_, 0, v___x_1638_);
lean_ctor_set(v___x_1648_, 1, v_a_1644_);
if (v_isShared_1647_ == 0)
{
lean_ctor_set(v___x_1646_, 0, v___x_1648_);
v___x_1650_ = v___x_1646_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v___x_1648_);
v___x_1650_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
lean_object* v___x_1651_; 
v___x_1651_ = lean_apply_2(v_toPure_1637_, lean_box(0), v___x_1650_);
return v___x_1651_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3___boxed(lean_object* v_toPure_1654_, lean_object* v___x_1655_, lean_object* v_inst_1656_, lean_object* v_f_1657_, lean_object* v_firstChoiceOnly_1658_, lean_object* v_toBind_1659_, lean_object* v_a_1660_, lean_object* v_x_1661_, lean_object* v___y_1662_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1663_; lean_object* v_res_1664_; 
v_firstChoiceOnly_boxed_1663_ = lean_unbox(v_firstChoiceOnly_1658_);
v_res_1664_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3(v_toPure_1654_, v___x_1655_, v_inst_1656_, v_f_1657_, v_firstChoiceOnly_boxed_1663_, v_toBind_1659_, v_a_1660_, v_x_1661_, v___y_1662_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4(lean_object* v_toPure_1668_, lean_object* v_stx_1669_, lean_object* v_inst_1670_, lean_object* v_f_1671_, uint8_t v_firstChoiceOnly_1672_, lean_object* v_toBind_1673_, lean_object* v___f_1674_, lean_object* v___x_1675_, lean_object* v___f_1676_, lean_object* v_____do__lift_1677_){
_start:
{
if (lean_ptr_tag(v_____do__lift_1677_) == 0)
{
lean_object* v___x_1678_; 
lean_dec(v___f_1676_);
lean_dec(v___f_1674_);
lean_dec(v_toBind_1673_);
lean_dec(v_f_1671_);
lean_dec_ref(v_inst_1670_);
lean_dec(v_stx_1669_);
v___x_1678_ = lean_apply_2(v_toPure_1668_, lean_box(0), v_____do__lift_1677_);
return v___x_1678_;
}
else
{
if (lean_obj_tag(v_stx_1669_) == 1)
{
lean_object* v_a_1679_; lean_object* v_kind_1680_; lean_object* v_args_1681_; 
lean_dec(v___f_1676_);
v_a_1679_ = lean_ctor_get(v_____do__lift_1677_, 0);
lean_inc(v_a_1679_);
lean_dec_ref_known(v_____do__lift_1677_, 1);
v_kind_1680_ = lean_ctor_get(v_stx_1669_, 1);
lean_inc(v_kind_1680_);
v_args_1681_ = lean_ctor_get(v_stx_1669_, 2);
lean_inc_ref(v_args_1681_);
lean_dec_ref_known(v_stx_1669_, 3);
if (v_firstChoiceOnly_1672_ == 0)
{
lean_dec(v_kind_1680_);
goto v___jp_1682_;
}
else
{
lean_object* v___x_1691_; uint8_t v___x_1692_; 
v___x_1691_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1692_ = lean_name_eq(v_kind_1680_, v___x_1691_);
lean_dec(v_kind_1680_);
if (v___x_1692_ == 0)
{
goto v___jp_1682_;
}
else
{
lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; 
lean_dec(v___f_1674_);
lean_dec(v_toBind_1673_);
lean_dec(v_toPure_1668_);
v___x_1693_ = lean_unsigned_to_nat(0u);
v___x_1694_ = lean_array_get(v___x_1675_, v_args_1681_, v___x_1693_);
lean_dec_ref(v_args_1681_);
v___x_1695_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1670_, v_f_1671_, v_firstChoiceOnly_1672_, v___x_1694_, v_a_1679_);
return v___x_1695_;
}
}
v___jp_1682_:
{
lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___f_1685_; lean_object* v___x_1686_; size_t v_sz_1687_; size_t v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; 
v___x_1683_ = lean_box(0);
v___x_1684_ = lean_box(v_firstChoiceOnly_1672_);
lean_inc(v_toBind_1673_);
lean_inc_ref(v_inst_1670_);
v___f_1685_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3___boxed), 9, 6);
lean_closure_set(v___f_1685_, 0, v_toPure_1668_);
lean_closure_set(v___f_1685_, 1, v___x_1683_);
lean_closure_set(v___f_1685_, 2, v_inst_1670_);
lean_closure_set(v___f_1685_, 3, v_f_1671_);
lean_closure_set(v___f_1685_, 4, v___x_1684_);
lean_closure_set(v___f_1685_, 5, v_toBind_1673_);
v___x_1686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1686_, 0, v___x_1683_);
lean_ctor_set(v___x_1686_, 1, v_a_1679_);
v_sz_1687_ = lean_array_size(v_args_1681_);
v___x_1688_ = ((size_t)0ULL);
v___x_1689_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1670_, v_args_1681_, v___f_1685_, v_sz_1687_, v___x_1688_, v___x_1686_);
v___x_1690_ = lean_apply_4(v_toBind_1673_, lean_box(0), lean_box(0), v___x_1689_, v___f_1674_);
return v___x_1690_;
}
}
else
{
lean_object* v_a_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
lean_dec(v___f_1674_);
lean_dec(v_toBind_1673_);
lean_dec(v_f_1671_);
lean_dec_ref(v_inst_1670_);
lean_dec(v_stx_1669_);
lean_dec(v_toPure_1668_);
v_a_1696_ = lean_ctor_get(v_____do__lift_1677_, 0);
lean_inc(v_a_1696_);
lean_dec_ref_known(v_____do__lift_1677_, 1);
v___x_1697_ = lean_box(0);
v___x_1698_ = lean_apply_2(v___f_1676_, v___x_1697_, v_a_1696_);
return v___x_1698_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___boxed(lean_object* v_toPure_1699_, lean_object* v_stx_1700_, lean_object* v_inst_1701_, lean_object* v_f_1702_, lean_object* v_firstChoiceOnly_1703_, lean_object* v_toBind_1704_, lean_object* v___f_1705_, lean_object* v___x_1706_, lean_object* v___f_1707_, lean_object* v_____do__lift_1708_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1709_; lean_object* v_res_1710_; 
v_firstChoiceOnly_boxed_1709_ = lean_unbox(v_firstChoiceOnly_1703_);
v_res_1710_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4(v_toPure_1699_, v_stx_1700_, v_inst_1701_, v_f_1702_, v_firstChoiceOnly_boxed_1709_, v_toBind_1704_, v___f_1705_, v___x_1706_, v___f_1707_, v_____do__lift_1708_);
lean_dec(v___x_1706_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(lean_object* v_inst_1711_, lean_object* v_f_1712_, uint8_t v_firstChoiceOnly_1713_, lean_object* v_stx_1714_, lean_object* v_b_1715_){
_start:
{
lean_object* v_toApplicative_1716_; lean_object* v_toBind_1717_; lean_object* v_toPure_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___f_1721_; lean_object* v___f_1722_; lean_object* v___x_1723_; lean_object* v___f_1724_; lean_object* v___x_1725_; 
v_toApplicative_1716_ = lean_ctor_get(v_inst_1711_, 0);
v_toBind_1717_ = lean_ctor_get(v_inst_1711_, 1);
lean_inc_n(v_toBind_1717_, 2);
v_toPure_1718_ = lean_ctor_get(v_toApplicative_1716_, 1);
lean_inc_n(v_toPure_1718_, 3);
v___x_1719_ = lean_box(0);
lean_inc(v_f_1712_);
lean_inc(v_stx_1714_);
v___x_1720_ = lean_apply_2(v_f_1712_, v_stx_1714_, v_b_1715_);
v___f_1721_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1721_, 0, v_toPure_1718_);
lean_inc_ref(v___f_1721_);
v___f_1722_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1722_, 0, v___f_1721_);
lean_closure_set(v___f_1722_, 1, v_toPure_1718_);
v___x_1723_ = lean_box(v_firstChoiceOnly_1713_);
v___f_1724_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___boxed), 10, 9);
lean_closure_set(v___f_1724_, 0, v_toPure_1718_);
lean_closure_set(v___f_1724_, 1, v_stx_1714_);
lean_closure_set(v___f_1724_, 2, v_inst_1711_);
lean_closure_set(v___f_1724_, 3, v_f_1712_);
lean_closure_set(v___f_1724_, 4, v___x_1723_);
lean_closure_set(v___f_1724_, 5, v_toBind_1717_);
lean_closure_set(v___f_1724_, 6, v___f_1722_);
lean_closure_set(v___f_1724_, 7, v___x_1719_);
lean_closure_set(v___f_1724_, 8, v___f_1721_);
v___x_1725_ = lean_apply_4(v_toBind_1717_, lean_box(0), lean_box(0), v___x_1720_, v___f_1724_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__3(lean_object* v_toPure_1726_, lean_object* v___x_1727_, lean_object* v_inst_1728_, lean_object* v_f_1729_, uint8_t v_firstChoiceOnly_1730_, lean_object* v_toBind_1731_, lean_object* v_a_1732_, lean_object* v_x_1733_, lean_object* v___y_1734_){
_start:
{
lean_object* v_snd_1735_; lean_object* v___f_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; 
v_snd_1735_ = lean_ctor_get(v___y_1734_, 1);
lean_inc_n(v_snd_1735_, 2);
lean_dec_ref(v___y_1734_);
v___f_1736_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1736_, 0, v_snd_1735_);
lean_closure_set(v___f_1736_, 1, v_toPure_1726_);
lean_closure_set(v___f_1736_, 2, v___x_1727_);
v___x_1737_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1728_, v_f_1729_, v_firstChoiceOnly_1730_, v_a_1732_, v_snd_1735_);
v___x_1738_ = lean_apply_4(v_toBind_1731_, lean_box(0), lean_box(0), v___x_1737_, v___f_1736_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___boxed(lean_object* v_inst_1739_, lean_object* v_f_1740_, lean_object* v_firstChoiceOnly_1741_, lean_object* v_stx_1742_, lean_object* v_b_1743_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1744_; lean_object* v_res_1745_; 
v_firstChoiceOnly_boxed_1744_ = lean_unbox(v_firstChoiceOnly_1741_);
v_res_1745_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1739_, v_f_1740_, v_firstChoiceOnly_boxed_1744_, v_stx_1742_, v_b_1743_);
return v_res_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop(lean_object* v_m_1746_, lean_object* v_inst_1747_, lean_object* v_00_u03b2_1748_, lean_object* v_f_1749_, uint8_t v_firstChoiceOnly_1750_, lean_object* v_stx_1751_, lean_object* v_b_1752_, lean_object* v_inst_1753_){
_start:
{
lean_object* v___x_1754_; 
v___x_1754_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1747_, v_f_1749_, v_firstChoiceOnly_1750_, v_stx_1751_, v_b_1752_);
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___boxed(lean_object* v_m_1755_, lean_object* v_inst_1756_, lean_object* v_00_u03b2_1757_, lean_object* v_f_1758_, lean_object* v_firstChoiceOnly_1759_, lean_object* v_stx_1760_, lean_object* v_b_1761_, lean_object* v_inst_1762_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1763_; lean_object* v_res_1764_; 
v_firstChoiceOnly_boxed_1763_ = lean_unbox(v_firstChoiceOnly_1759_);
v_res_1764_ = l_Lean_Syntax_instForInTopDownOfMonad_loop(v_m_1755_, v_inst_1756_, v_00_u03b2_1757_, v_f_1758_, v_firstChoiceOnly_boxed_1763_, v_stx_1760_, v_b_1761_, v_inst_1762_);
lean_dec(v_inst_1762_);
return v_res_1764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__0(lean_object* v_toPure_1765_, lean_object* v_____do__lift_1766_){
_start:
{
lean_object* v_a_1767_; lean_object* v___x_1768_; 
v_a_1767_ = lean_ctor_get(v_____do__lift_1766_, 0);
lean_inc(v_a_1767_);
lean_dec_ref(v_____do__lift_1766_);
v___x_1768_ = lean_apply_2(v_toPure_1765_, lean_box(0), v_a_1767_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__1(lean_object* v_inst_1769_, lean_object* v_toBind_1770_, lean_object* v___f_1771_, lean_object* v_00_u03b2_1772_, lean_object* v_x_1773_, lean_object* v_init_1774_, lean_object* v_f_1775_){
_start:
{
uint8_t v_firstChoiceOnly_1776_; lean_object* v_stx_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
v_firstChoiceOnly_1776_ = lean_ctor_get_uint8(v_x_1773_, sizeof(void*)*1);
v_stx_1777_ = lean_ctor_get(v_x_1773_, 0);
lean_inc(v_stx_1777_);
lean_dec_ref(v_x_1773_);
v___x_1778_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg(v_inst_1769_, v_f_1775_, v_firstChoiceOnly_1776_, v_stx_1777_, v_init_1774_);
v___x_1779_ = lean_apply_4(v_toBind_1770_, lean_box(0), lean_box(0), v___x_1778_, v___f_1771_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad___redArg(lean_object* v_inst_1780_){
_start:
{
lean_object* v_toApplicative_1781_; lean_object* v_toBind_1782_; lean_object* v_toPure_1783_; lean_object* v___f_1784_; lean_object* v___f_1785_; 
v_toApplicative_1781_ = lean_ctor_get(v_inst_1780_, 0);
v_toBind_1782_ = lean_ctor_get(v_inst_1780_, 1);
lean_inc(v_toBind_1782_);
v_toPure_1783_ = lean_ctor_get(v_toApplicative_1781_, 1);
lean_inc(v_toPure_1783_);
v___f_1784_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1784_, 0, v_toPure_1783_);
v___f_1785_ = lean_alloc_closure((void*)(l_Lean_Syntax_instForInTopDownOfMonad___redArg___lam__1), 7, 3);
lean_closure_set(v___f_1785_, 0, v_inst_1780_);
lean_closure_set(v___f_1785_, 1, v_toBind_1782_);
lean_closure_set(v___f_1785_, 2, v___f_1784_);
return v___f_1785_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad(lean_object* v_m_1786_, lean_object* v_inst_1787_){
_start:
{
lean_object* v___x_1788_; 
v___x_1788_ = l_Lean_Syntax_instForInTopDownOfMonad___redArg(v_inst_1787_);
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(lean_object* v_info_1790_, lean_object* v_val_1791_){
_start:
{
if (lean_obj_tag(v_info_1790_) == 0)
{
lean_object* v_leading_1792_; lean_object* v_trailing_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; 
v_leading_1792_ = lean_ctor_get(v_info_1790_, 0);
lean_inc_ref(v_leading_1792_);
v_trailing_1793_ = lean_ctor_get(v_info_1790_, 2);
lean_inc_ref(v_trailing_1793_);
lean_dec_ref_known(v_info_1790_, 4);
v___x_1794_ = lean_substring_tostring(v_leading_1792_);
v___x_1795_ = lean_string_append(v___x_1794_, v_val_1791_);
v___x_1796_ = lean_substring_tostring(v_trailing_1793_);
v___x_1797_ = lean_string_append(v___x_1795_, v___x_1796_);
lean_dec_ref(v___x_1796_);
return v___x_1797_;
}
else
{
lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; 
lean_dec(v_info_1790_);
v___x_1798_ = ((lean_object*)(l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf___closed__0));
v___x_1799_ = lean_string_append(v___x_1798_, v_val_1791_);
v___x_1800_ = lean_string_append(v___x_1799_, v___x_1798_);
return v___x_1800_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf___boxed(lean_object* v_info_1801_, lean_object* v_val_1802_){
_start:
{
lean_object* v_res_1803_; 
v_res_1803_ = l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(v_info_1801_, v_val_1802_);
lean_dec_ref(v_val_1802_);
return v_res_1803_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1(uint8_t v_firstChoiceOnly_1804_, lean_object* v_as_1805_, size_t v_sz_1806_, size_t v_i_1807_, lean_object* v_b_1808_){
_start:
{
uint8_t v___x_1809_; 
v___x_1809_ = lean_usize_dec_lt(v_i_1807_, v_sz_1806_);
if (v___x_1809_ == 0)
{
lean_object* v___x_1810_; 
v___x_1810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1810_, 0, v_b_1808_);
return v___x_1810_;
}
else
{
lean_object* v_snd_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1838_; 
v_snd_1811_ = lean_ctor_get(v_b_1808_, 1);
v_isSharedCheck_1838_ = !lean_is_exclusive(v_b_1808_);
if (v_isSharedCheck_1838_ == 0)
{
lean_object* v_unused_1839_; 
v_unused_1839_ = lean_ctor_get(v_b_1808_, 0);
lean_dec(v_unused_1839_);
v___x_1813_ = v_b_1808_;
v_isShared_1814_ = v_isSharedCheck_1838_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_snd_1811_);
lean_dec(v_b_1808_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1838_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v_a_1815_; lean_object* v___x_1816_; 
v_a_1815_ = lean_array_uget_borrowed(v_as_1805_, v_i_1807_);
lean_inc(v_snd_1811_);
lean_inc(v_a_1815_);
v___x_1816_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(v_firstChoiceOnly_1804_, v_a_1815_, v_snd_1811_);
if (!lean_is_scalar(v___x_1816_))
{
lean_object* v_val_1818_; 
v_val_1818_ = lean_ctor_get(v___x_1816_, 0);
lean_inc(v_val_1818_);
if (lean_obj_tag(v_val_1818_) == 0)
{
lean_object* v___x_1820_; uint8_t v_isShared_1821_; uint8_t v_isSharedCheck_1828_; 
v_isSharedCheck_1828_ = !lean_is_exclusive(v_val_1818_);
if (v_isSharedCheck_1828_ == 0)
{
lean_object* v_unused_1829_; 
v_unused_1829_ = lean_ctor_get(v_val_1818_, 0);
lean_dec(v_unused_1829_);
v___x_1820_ = v_val_1818_;
v_isShared_1821_ = v_isSharedCheck_1828_;
goto v_resetjp_1819_;
}
else
{
lean_dec(v_val_1818_);
v___x_1820_ = lean_box(0);
v_isShared_1821_ = v_isSharedCheck_1828_;
goto v_resetjp_1819_;
}
v_resetjp_1819_:
{
lean_object* v___x_1823_; 
if (v_isShared_1814_ == 0)
{
lean_ctor_set(v___x_1813_, 0, v___x_1816_);
v___x_1823_ = v___x_1813_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1827_; 
v_reuseFailAlloc_1827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1827_, 0, v___x_1816_);
lean_ctor_set(v_reuseFailAlloc_1827_, 1, v_snd_1811_);
v___x_1823_ = v_reuseFailAlloc_1827_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
lean_object* v___x_1825_; 
if (v_isShared_1821_ == 0)
{
lean_ctor_set_tag(v___x_1820_, 1);
lean_ctor_set(v___x_1820_, 0, v___x_1823_);
v___x_1825_ = v___x_1820_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v___x_1823_);
v___x_1825_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
return v___x_1825_;
}
}
}
}
else
{
lean_object* v_a_1830_; lean_object* v___x_1831_; lean_object* v___x_1833_; 
lean_dec_ref_known(v___x_1816_, 1);
lean_dec(v_snd_1811_);
v_a_1830_ = lean_ctor_get(v_val_1818_, 0);
lean_inc(v_a_1830_);
lean_dec_ref_known(v_val_1818_, 1);
v___x_1831_ = lean_box(0);
if (v_isShared_1814_ == 0)
{
lean_ctor_set(v___x_1813_, 1, v_a_1830_);
lean_ctor_set(v___x_1813_, 0, v___x_1831_);
v___x_1833_ = v___x_1813_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v___x_1831_);
lean_ctor_set(v_reuseFailAlloc_1837_, 1, v_a_1830_);
v___x_1833_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
size_t v___x_1834_; size_t v___x_1835_; 
v___x_1834_ = ((size_t)1ULL);
v___x_1835_ = lean_usize_add(v_i_1807_, v___x_1834_);
v_i_1807_ = v___x_1835_;
v_b_1808_ = v___x_1833_;
goto _start;
}
}
}
else
{
lean_object* v___x_1817_; 
lean_del_object(v___x_1813_);
lean_dec(v_snd_1811_);
v___x_1817_ = lean_box(0);
return v___x_1817_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(lean_object* v_val_1840_, lean_object* v_a_1841_, lean_object* v_b_1842_){
_start:
{
lean_object* v_array_1843_; lean_object* v_start_1844_; lean_object* v_stop_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1864_; 
v_array_1843_ = lean_ctor_get(v_a_1841_, 0);
v_start_1844_ = lean_ctor_get(v_a_1841_, 1);
v_stop_1845_ = lean_ctor_get(v_a_1841_, 2);
v_isSharedCheck_1864_ = !lean_is_exclusive(v_a_1841_);
if (v_isSharedCheck_1864_ == 0)
{
v___x_1847_ = v_a_1841_;
v_isShared_1848_ = v_isSharedCheck_1864_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_stop_1845_);
lean_inc(v_start_1844_);
lean_inc(v_array_1843_);
lean_dec(v_a_1841_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1864_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
uint8_t v___x_1849_; 
v___x_1849_ = lean_nat_dec_lt(v_start_1844_, v_stop_1845_);
if (v___x_1849_ == 0)
{
lean_object* v___x_1850_; 
lean_del_object(v___x_1847_);
lean_dec(v_stop_1845_);
lean_dec(v_start_1844_);
lean_dec_ref(v_array_1843_);
v___x_1850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1850_, 0, v_b_1842_);
return v___x_1850_;
}
else
{
lean_object* v___x_1851_; lean_object* v___x_1852_; 
v___x_1851_ = lean_array_fget_borrowed(v_array_1843_, v_start_1844_);
lean_inc(v___x_1851_);
v___x_1852_ = l_Lean_Syntax_reprint(v___x_1851_);
if (!lean_is_scalar(v___x_1852_))
{
lean_object* v_val_1854_; uint8_t v___x_1855_; 
v_val_1854_ = lean_ctor_get(v___x_1852_, 0);
lean_inc(v_val_1854_);
lean_dec_ref_known(v___x_1852_, 1);
v___x_1855_ = lean_string_dec_eq(v_val_1840_, v_val_1854_);
lean_dec(v_val_1854_);
if (v___x_1855_ == 0)
{
lean_object* v___x_1856_; 
lean_del_object(v___x_1847_);
lean_dec(v_stop_1845_);
lean_dec(v_start_1844_);
lean_dec_ref(v_array_1843_);
v___x_1856_ = lean_box(0);
return v___x_1856_;
}
else
{
lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1861_; 
v___x_1857_ = lean_box(0);
v___x_1858_ = lean_unsigned_to_nat(1u);
v___x_1859_ = lean_nat_add(v_start_1844_, v___x_1858_);
lean_dec(v_start_1844_);
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 1, v___x_1859_);
v___x_1861_ = v___x_1847_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1863_; 
v_reuseFailAlloc_1863_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1863_, 0, v_array_1843_);
lean_ctor_set(v_reuseFailAlloc_1863_, 1, v___x_1859_);
lean_ctor_set(v_reuseFailAlloc_1863_, 2, v_stop_1845_);
v___x_1861_ = v_reuseFailAlloc_1863_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
v_a_1841_ = v___x_1861_;
v_b_1842_ = v___x_1857_;
goto _start;
}
}
}
else
{
lean_object* v___x_1853_; 
lean_del_object(v___x_1847_);
lean_dec(v_stop_1845_);
lean_dec(v_start_1844_);
lean_dec_ref(v_array_1843_);
v___x_1853_ = lean_box(0);
return v___x_1853_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(uint8_t v_firstChoiceOnly_1865_, lean_object* v_stx_1866_, lean_object* v_b_1867_){
_start:
{
lean_object* v_b_1869_; lean_object* v___y_1873_; lean_object* v___y_1874_; lean_object* v___x_1883_; lean_object* v_a_1885_; 
v___x_1883_ = lean_box(0);
switch(lean_obj_tag(v_stx_1866_))
{
case 2:
{
lean_object* v_info_1894_; lean_object* v_val_1895_; lean_object* v___x_1896_; lean_object* v_s_1897_; 
v_info_1894_ = lean_ctor_get(v_stx_1866_, 0);
v_val_1895_ = lean_ctor_get(v_stx_1866_, 1);
lean_inc(v_info_1894_);
v___x_1896_ = l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(v_info_1894_, v_val_1895_);
v_s_1897_ = lean_string_append(v_b_1867_, v___x_1896_);
lean_dec_ref(v___x_1896_);
v_a_1885_ = v_s_1897_;
goto v___jp_1884_;
}
case 3:
{
lean_object* v_rawVal_1898_; lean_object* v_info_1899_; lean_object* v_str_1900_; lean_object* v_startPos_1901_; lean_object* v_stopPos_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v_s_1905_; 
v_rawVal_1898_ = lean_ctor_get(v_stx_1866_, 1);
v_info_1899_ = lean_ctor_get(v_stx_1866_, 0);
v_str_1900_ = lean_ctor_get(v_rawVal_1898_, 0);
v_startPos_1901_ = lean_ctor_get(v_rawVal_1898_, 1);
v_stopPos_1902_ = lean_ctor_get(v_rawVal_1898_, 2);
v___x_1903_ = lean_string_utf8_extract(v_str_1900_, v_startPos_1901_, v_stopPos_1902_);
lean_inc(v_info_1899_);
v___x_1904_ = l___private_Lean_Syntax_0__Lean_Syntax_reprint_reprintLeaf(v_info_1899_, v___x_1903_);
lean_dec_ref(v___x_1903_);
v_s_1905_ = lean_string_append(v_b_1867_, v___x_1904_);
lean_dec_ref(v___x_1904_);
v_a_1885_ = v_s_1905_;
goto v___jp_1884_;
}
case 1:
{
lean_object* v_kind_1906_; lean_object* v_args_1907_; lean_object* v___x_1908_; uint8_t v___x_1909_; 
v_kind_1906_ = lean_ctor_get(v_stx_1866_, 1);
v_args_1907_ = lean_ctor_get(v_stx_1866_, 2);
v___x_1908_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1909_ = lean_name_eq(v_kind_1906_, v___x_1908_);
if (v___x_1909_ == 0)
{
v_a_1885_ = v_b_1867_;
goto v___jp_1884_;
}
else
{
lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; 
v___x_1910_ = lean_unsigned_to_nat(0u);
v___x_1911_ = lean_array_get_borrowed(v___x_1883_, v_args_1907_, v___x_1910_);
lean_inc(v___x_1911_);
v___x_1912_ = l_Lean_Syntax_reprint(v___x_1911_);
if (!lean_is_scalar(v___x_1912_))
{
lean_object* v_val_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
v_val_1914_ = lean_ctor_get(v___x_1912_, 0);
lean_inc(v_val_1914_);
lean_dec_ref_known(v___x_1912_, 1);
v___x_1915_ = lean_unsigned_to_nat(1u);
v___x_1916_ = lean_array_get_size(v_args_1907_);
lean_inc_ref(v_args_1907_);
v___x_1917_ = l_Array_toSubarray___redArg(v_args_1907_, v___x_1915_, v___x_1916_);
v___x_1918_ = lean_box(0);
v___x_1919_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(v_val_1914_, v___x_1917_, v___x_1918_);
lean_dec(v_val_1914_);
if (!lean_is_scalar(v___x_1919_))
{
lean_dec_ref_known(v___x_1919_, 1);
v_a_1885_ = v_b_1867_;
goto v___jp_1884_;
}
else
{
lean_object* v___x_1920_; 
lean_dec_ref_known(v_stx_1866_, 3);
lean_dec_ref(v_b_1867_);
v___x_1920_ = lean_box(0);
return v___x_1920_;
}
}
else
{
lean_object* v___x_1913_; 
lean_dec_ref_known(v_stx_1866_, 3);
lean_dec_ref(v_b_1867_);
v___x_1913_ = lean_box(0);
return v___x_1913_;
}
}
}
default: 
{
v_a_1885_ = v_b_1867_;
goto v___jp_1884_;
}
}
v___jp_1868_:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; 
v___x_1870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1870_, 0, v_b_1869_);
v___x_1871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1870_);
return v___x_1871_;
}
v___jp_1872_:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; size_t v_sz_1877_; size_t v___x_1878_; lean_object* v___x_1879_; 
v___x_1875_ = lean_box(0);
v___x_1876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1875_);
lean_ctor_set(v___x_1876_, 1, v___y_1874_);
v_sz_1877_ = lean_array_size(v___y_1873_);
v___x_1878_ = ((size_t)0ULL);
v___x_1879_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1(v_firstChoiceOnly_1865_, v___y_1873_, v_sz_1877_, v___x_1878_, v___x_1876_);
lean_dec_ref(v___y_1873_);
if (!lean_is_scalar(v___x_1879_))
{
lean_object* v_val_1880_; lean_object* v_fst_1881_; 
v_val_1880_ = lean_ctor_get(v___x_1879_, 0);
lean_inc(v_val_1880_);
lean_dec_ref_known(v___x_1879_, 1);
v_fst_1881_ = lean_ctor_get(v_val_1880_, 0);
if (!lean_is_scalar(v_fst_1881_))
{
lean_inc_ref(v_fst_1881_);
lean_dec(v_val_1880_);
return v_fst_1881_;
}
else
{
lean_object* v_snd_1882_; 
v_snd_1882_ = lean_ctor_get(v_val_1880_, 1);
lean_inc(v_snd_1882_);
lean_dec(v_val_1880_);
v_b_1869_ = v_snd_1882_;
goto v___jp_1868_;
}
}
else
{
return v___x_1875_;
}
}
v___jp_1884_:
{
if (lean_obj_tag(v_stx_1866_) == 1)
{
if (v_firstChoiceOnly_1865_ == 0)
{
lean_object* v_args_1886_; 
v_args_1886_ = lean_ctor_get(v_stx_1866_, 2);
lean_inc_ref(v_args_1886_);
lean_dec_ref_known(v_stx_1866_, 3);
v___y_1873_ = v_args_1886_;
v___y_1874_ = v_a_1885_;
goto v___jp_1872_;
}
else
{
lean_object* v_kind_1887_; lean_object* v_args_1888_; lean_object* v___x_1889_; uint8_t v___x_1890_; 
v_kind_1887_ = lean_ctor_get(v_stx_1866_, 1);
lean_inc(v_kind_1887_);
v_args_1888_ = lean_ctor_get(v_stx_1866_, 2);
lean_inc_ref(v_args_1888_);
lean_dec_ref_known(v_stx_1866_, 3);
v___x_1889_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1890_ = lean_name_eq(v_kind_1887_, v___x_1889_);
lean_dec(v_kind_1887_);
if (v___x_1890_ == 0)
{
v___y_1873_ = v_args_1888_;
v___y_1874_ = v_a_1885_;
goto v___jp_1872_;
}
else
{
lean_object* v___x_1891_; lean_object* v___x_1892_; 
v___x_1891_ = lean_unsigned_to_nat(0u);
v___x_1892_ = lean_array_get(v___x_1883_, v_args_1888_, v___x_1891_);
lean_dec_ref(v_args_1888_);
v_stx_1866_ = v___x_1892_;
v_b_1867_ = v_a_1885_;
goto _start;
}
}
}
else
{
lean_dec(v_stx_1866_);
v_b_1869_ = v_a_1885_;
goto v___jp_1868_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_reprint(lean_object* v_stx_1921_){
_start:
{
lean_object* v_s_1922_; uint8_t v___x_1923_; lean_object* v___x_1924_; 
v_s_1922_ = ((lean_object*)(l_Lean_Syntax_getAtomVal___closed__0));
v___x_1923_ = 1;
v___x_1924_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(v___x_1923_, v_stx_1921_, v_s_1922_);
if (!lean_is_scalar(v___x_1924_))
{
lean_object* v_val_1926_; lean_object* v___x_1928_; uint8_t v_isShared_1929_; uint8_t v_isSharedCheck_1934_; 
v_val_1926_ = lean_ctor_get(v___x_1924_, 0);
v_isSharedCheck_1934_ = !lean_is_exclusive(v___x_1924_);
if (v_isSharedCheck_1934_ == 0)
{
v___x_1928_ = v___x_1924_;
v_isShared_1929_ = v_isSharedCheck_1934_;
goto v_resetjp_1927_;
}
else
{
lean_inc(v_val_1926_);
lean_dec(v___x_1924_);
v___x_1928_ = lean_box(0);
v_isShared_1929_ = v_isSharedCheck_1934_;
goto v_resetjp_1927_;
}
v_resetjp_1927_:
{
lean_object* v_a_1930_; lean_object* v___x_1932_; 
v_a_1930_ = lean_ctor_get(v_val_1926_, 0);
lean_inc(v_a_1930_);
lean_dec(v_val_1926_);
if (v_isShared_1929_ == 0)
{
lean_ctor_set(v___x_1928_, 0, v_a_1930_);
v___x_1932_ = v___x_1928_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v_a_1930_);
v___x_1932_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
return v___x_1932_;
}
}
}
else
{
lean_object* v___x_1925_; 
v___x_1925_ = lean_box(0);
return v___x_1925_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg___boxed(lean_object* v_val_1935_, lean_object* v_a_1936_, lean_object* v_b_1937_){
_start:
{
lean_object* v_res_1938_; 
v_res_1938_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(v_val_1935_, v_a_1936_, v_b_1937_);
lean_dec_ref(v_val_1935_);
return v_res_1938_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1___boxed(lean_object* v_firstChoiceOnly_1939_, lean_object* v_as_1940_, lean_object* v_sz_1941_, lean_object* v_i_1942_, lean_object* v_b_1943_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1944_; size_t v_sz_boxed_1945_; size_t v_i_boxed_1946_; lean_object* v_res_1947_; 
v_firstChoiceOnly_boxed_1944_ = lean_unbox(v_firstChoiceOnly_1939_);
v_sz_boxed_1945_ = lean_unbox_usize(v_sz_1941_);
lean_dec(v_sz_1941_);
v_i_boxed_1946_ = lean_unbox_usize(v_i_1942_);
lean_dec(v_i_1942_);
v_res_1947_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1_spec__1(v_firstChoiceOnly_boxed_1944_, v_as_1940_, v_sz_boxed_1945_, v_i_boxed_1946_, v_b_1943_);
lean_dec_ref(v_as_1940_);
return v_res_1947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1___boxed(lean_object* v_firstChoiceOnly_1948_, lean_object* v_stx_1949_, lean_object* v_b_1950_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_1951_; lean_object* v_res_1952_; 
v_firstChoiceOnly_boxed_1951_ = lean_unbox(v_firstChoiceOnly_1948_);
v_res_1952_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_reprint_spec__1(v_firstChoiceOnly_boxed_1951_, v_stx_1949_, v_b_1950_);
return v_res_1952_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0(lean_object* v_val_1953_, lean_object* v_inst_1954_, lean_object* v_R_1955_, lean_object* v_a_1956_, lean_object* v_b_1957_, lean_object* v_c_1958_){
_start:
{
lean_object* v___x_1959_; 
v___x_1959_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___redArg(v_val_1953_, v_a_1956_, v_b_1957_);
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0___boxed(lean_object* v_val_1960_, lean_object* v_inst_1961_, lean_object* v_R_1962_, lean_object* v_a_1963_, lean_object* v_b_1964_, lean_object* v_c_1965_){
_start:
{
lean_object* v_res_1966_; 
v_res_1966_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Syntax_reprint_spec__0(v_val_1960_, v_inst_1961_, v_R_1962_, v_a_1963_, v_b_1964_, v_c_1965_);
lean_dec_ref(v_val_1960_);
return v_res_1966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(uint8_t v_firstChoiceOnly_1975_, lean_object* v_stx_1976_){
_start:
{
lean_object* v___x_1977_; uint8_t v___x_1978_; 
v___x_1977_ = lean_box(0);
v___x_1978_ = l_Lean_Syntax_isMissing(v_stx_1976_);
if (v___x_1978_ == 0)
{
if (lean_obj_tag(v_stx_1976_) == 1)
{
lean_object* v_kind_1979_; lean_object* v_args_1980_; 
v_kind_1979_ = lean_ctor_get(v_stx_1976_, 1);
v_args_1980_ = lean_ctor_get(v_stx_1976_, 2);
if (v_firstChoiceOnly_1975_ == 0)
{
goto v___jp_1981_;
}
else
{
lean_object* v___x_1990_; uint8_t v___x_1991_; 
v___x_1990_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
v___x_1991_ = lean_name_eq(v_kind_1979_, v___x_1990_);
if (v___x_1991_ == 0)
{
goto v___jp_1981_;
}
else
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; 
v___x_1992_ = lean_box(0);
v___x_1993_ = lean_unsigned_to_nat(0u);
v___x_1994_ = lean_array_get_borrowed(v___x_1992_, v_args_1980_, v___x_1993_);
v_stx_1976_ = v___x_1994_;
goto _start;
}
}
v___jp_1981_:
{
lean_object* v___x_1982_; size_t v_sz_1983_; size_t v___x_1984_; lean_object* v___x_1985_; lean_object* v_fst_1986_; 
v___x_1982_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__1));
v_sz_1983_ = lean_array_size(v_args_1980_);
v___x_1984_ = ((size_t)0ULL);
v___x_1985_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0(v_firstChoiceOnly_1975_, v_args_1980_, v_sz_1983_, v___x_1984_, v___x_1982_);
v_fst_1986_ = lean_ctor_get(v___x_1985_, 0);
if (!lean_is_scalar(v_fst_1986_))
{
lean_object* v_val_1989_; 
lean_inc_ref(v_fst_1986_);
lean_dec_ref(v___x_1985_);
v_val_1989_ = lean_ctor_get(v_fst_1986_, 0);
lean_inc(v_val_1989_);
lean_dec_ref_known(v_fst_1986_, 1);
return v_val_1989_;
}
else
{
lean_object* v_snd_1987_; lean_object* v___x_1988_; 
v_snd_1987_ = lean_ctor_get(v___x_1985_, 1);
lean_inc(v_snd_1987_);
lean_dec_ref(v___x_1985_);
v___x_1988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1988_, 0, v_snd_1987_);
return v___x_1988_;
}
}
}
else
{
lean_object* v___x_1996_; 
v___x_1996_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___closed__2));
return v___x_1996_;
}
}
else
{
lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; 
v___x_1997_ = lean_box(v___x_1978_);
v___x_1998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1998_, 0, v___x_1997_);
v___x_1999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1999_, 0, v___x_1998_);
lean_ctor_set(v___x_1999_, 1, v___x_1977_);
v___x_2000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2000_, 0, v___x_1999_);
return v___x_2000_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0(uint8_t v_firstChoiceOnly_2001_, lean_object* v_as_2002_, size_t v_sz_2003_, size_t v_i_2004_, lean_object* v_b_2005_){
_start:
{
uint8_t v___x_2006_; 
v___x_2006_ = lean_usize_dec_lt(v_i_2004_, v_sz_2003_);
if (v___x_2006_ == 0)
{
return v_b_2005_;
}
else
{
lean_object* v_snd_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2025_; 
v_snd_2007_ = lean_ctor_get(v_b_2005_, 1);
v_isSharedCheck_2025_ = !lean_is_exclusive(v_b_2005_);
if (v_isSharedCheck_2025_ == 0)
{
lean_object* v_unused_2026_; 
v_unused_2026_ = lean_ctor_get(v_b_2005_, 0);
lean_dec(v_unused_2026_);
v___x_2009_ = v_b_2005_;
v_isShared_2010_ = v_isSharedCheck_2025_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_snd_2007_);
lean_dec(v_b_2005_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2025_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v_a_2011_; lean_object* v___x_2012_; 
v_a_2011_ = lean_array_uget_borrowed(v_as_2002_, v_i_2004_);
v___x_2012_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v_firstChoiceOnly_2001_, v_a_2011_);
if (lean_ptr_tag(v___x_2012_) == 0)
{
lean_object* v___x_2013_; lean_object* v___x_2015_; 
v___x_2013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2013_, 0, v___x_2012_);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 0, v___x_2013_);
v___x_2015_ = v___x_2009_;
goto v_reusejp_2014_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v___x_2013_);
lean_ctor_set(v_reuseFailAlloc_2016_, 1, v_snd_2007_);
v___x_2015_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2014_;
}
v_reusejp_2014_:
{
return v___x_2015_;
}
}
else
{
lean_object* v_a_2017_; lean_object* v___x_2018_; lean_object* v___x_2020_; 
lean_dec(v_snd_2007_);
v_a_2017_ = lean_ctor_get(v___x_2012_, 0);
lean_inc(v_a_2017_);
lean_dec_ref_known(v___x_2012_, 1);
v___x_2018_ = lean_box(0);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 1, v_a_2017_);
lean_ctor_set(v___x_2009_, 0, v___x_2018_);
v___x_2020_ = v___x_2009_;
goto v_reusejp_2019_;
}
else
{
lean_object* v_reuseFailAlloc_2024_; 
v_reuseFailAlloc_2024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2024_, 0, v___x_2018_);
lean_ctor_set(v_reuseFailAlloc_2024_, 1, v_a_2017_);
v___x_2020_ = v_reuseFailAlloc_2024_;
goto v_reusejp_2019_;
}
v_reusejp_2019_:
{
size_t v___x_2021_; size_t v___x_2022_; 
v___x_2021_ = ((size_t)1ULL);
v___x_2022_ = lean_usize_add(v_i_2004_, v___x_2021_);
v_i_2004_ = v___x_2022_;
v_b_2005_ = v___x_2020_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0___boxed(lean_object* v_firstChoiceOnly_2027_, lean_object* v_as_2028_, lean_object* v_sz_2029_, lean_object* v_i_2030_, lean_object* v_b_2031_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_2032_; size_t v_sz_boxed_2033_; size_t v_i_boxed_2034_; lean_object* v_res_2035_; 
v_firstChoiceOnly_boxed_2032_ = lean_unbox(v_firstChoiceOnly_2027_);
v_sz_boxed_2033_ = lean_unbox_usize(v_sz_2029_);
lean_dec(v_sz_2029_);
v_i_boxed_2034_ = lean_unbox_usize(v_i_2030_);
lean_dec(v_i_2030_);
v_res_2035_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0_spec__0(v_firstChoiceOnly_boxed_2032_, v_as_2028_, v_sz_boxed_2033_, v_i_boxed_2034_, v_b_2031_);
lean_dec_ref(v_as_2028_);
return v_res_2035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg___boxed(lean_object* v_firstChoiceOnly_2036_, lean_object* v_stx_2037_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_2038_; lean_object* v_res_2039_; 
v_firstChoiceOnly_boxed_2038_ = lean_unbox(v_firstChoiceOnly_2036_);
v_res_2039_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v_firstChoiceOnly_boxed_2038_, v_stx_2037_);
lean_dec(v_stx_2037_);
return v_res_2039_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_hasMissing(lean_object* v_stx_2040_){
_start:
{
uint8_t v___x_2041_; lean_object* v___y_2043_; lean_object* v___x_2047_; lean_object* v_a_2048_; 
v___x_2041_ = 0;
v___x_2047_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v___x_2041_, v_stx_2040_);
v_a_2048_ = lean_ctor_get(v___x_2047_, 0);
lean_inc(v_a_2048_);
lean_dec_ref(v___x_2047_);
v___y_2043_ = v_a_2048_;
goto v___jp_2042_;
v___jp_2042_:
{
lean_object* v_fst_2044_; 
v_fst_2044_ = lean_ctor_get(v___y_2043_, 0);
lean_inc(v_fst_2044_);
lean_dec_ref(v___y_2043_);
if (!lean_is_scalar(v_fst_2044_))
{
lean_object* v_val_2045_; uint8_t v___x_2046_; 
v_val_2045_ = lean_ctor_get(v_fst_2044_, 0);
lean_inc(v_val_2045_);
lean_dec_ref_known(v_fst_2044_, 1);
v___x_2046_ = lean_unbox(v_val_2045_);
lean_dec(v_val_2045_);
return v___x_2046_;
}
else
{
return v___x_2041_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_hasMissing___boxed(lean_object* v_stx_2049_){
_start:
{
uint8_t v_res_2050_; lean_object* v_r_2051_; 
v_res_2050_ = l_Lean_Syntax_hasMissing(v_stx_2049_);
lean_dec(v_stx_2049_);
v_r_2051_ = lean_box(v_res_2050_);
return v_r_2051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0(uint8_t v_firstChoiceOnly_2052_, lean_object* v_stx_2053_, lean_object* v_b_2054_){
_start:
{
lean_object* v___x_2055_; 
v___x_2055_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___redArg(v_firstChoiceOnly_2052_, v_stx_2053_);
return v___x_2055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0___boxed(lean_object* v_firstChoiceOnly_2056_, lean_object* v_stx_2057_, lean_object* v_b_2058_){
_start:
{
uint8_t v_firstChoiceOnly_boxed_2059_; lean_object* v_res_2060_; 
v_firstChoiceOnly_boxed_2059_ = lean_unbox(v_firstChoiceOnly_2056_);
v_res_2060_ = l_Lean_Syntax_instForInTopDownOfMonad_loop___at___00Lean_Syntax_hasMissing_spec__0(v_firstChoiceOnly_boxed_2059_, v_stx_2057_, v_b_2058_);
lean_dec_ref(v_b_2058_);
lean_dec(v_stx_2057_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRange_x3f(lean_object* v_stx_2061_, uint8_t v_canonicalOnly_2062_){
_start:
{
lean_object* v___x_2063_; 
v___x_2063_ = l_Lean_Syntax_getPos_x3f(v_stx_2061_, v_canonicalOnly_2062_);
if (lean_obj_tag(v___x_2063_) == 1)
{
lean_object* v_val_2064_; lean_object* v___x_2065_; 
v_val_2064_ = lean_ctor_get(v___x_2063_, 0);
lean_inc(v_val_2064_);
lean_dec_ref_known(v___x_2063_, 1);
v___x_2065_ = l_Lean_Syntax_getTailPos_x3f(v_stx_2061_, v_canonicalOnly_2062_);
if (lean_obj_tag(v___x_2065_) == 1)
{
lean_object* v_val_2066_; lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2074_; 
v_val_2066_ = lean_ctor_get(v___x_2065_, 0);
v_isSharedCheck_2074_ = !lean_is_exclusive(v___x_2065_);
if (v_isSharedCheck_2074_ == 0)
{
v___x_2068_ = v___x_2065_;
v_isShared_2069_ = v_isSharedCheck_2074_;
goto v_resetjp_2067_;
}
else
{
lean_inc(v_val_2066_);
lean_dec(v___x_2065_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2074_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v___x_2070_; lean_object* v___x_2072_; 
v___x_2070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2070_, 0, v_val_2064_);
lean_ctor_set(v___x_2070_, 1, v_val_2066_);
if (v_isShared_2069_ == 0)
{
lean_ctor_set(v___x_2068_, 0, v___x_2070_);
v___x_2072_ = v___x_2068_;
goto v_reusejp_2071_;
}
else
{
lean_object* v_reuseFailAlloc_2073_; 
v_reuseFailAlloc_2073_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2073_, 0, v___x_2070_);
v___x_2072_ = v_reuseFailAlloc_2073_;
goto v_reusejp_2071_;
}
v_reusejp_2071_:
{
return v___x_2072_;
}
}
}
else
{
lean_object* v___x_2075_; 
lean_dec(v___x_2065_);
lean_dec(v_val_2064_);
v___x_2075_ = lean_box(0);
return v___x_2075_;
}
}
else
{
lean_object* v___x_2076_; 
lean_dec(v___x_2063_);
v___x_2076_ = lean_box(0);
return v___x_2076_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRange_x3f___boxed(lean_object* v_stx_2077_, lean_object* v_canonicalOnly_2078_){
_start:
{
uint8_t v_canonicalOnly_boxed_2079_; lean_object* v_res_2080_; 
v_canonicalOnly_boxed_2079_ = lean_unbox(v_canonicalOnly_2078_);
v_res_2080_ = l_Lean_Syntax_getRange_x3f(v_stx_2077_, v_canonicalOnly_boxed_2079_);
lean_dec(v_stx_2077_);
return v_res_2080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRangeWithTrailing_x3f(lean_object* v_stx_2081_, uint8_t v_canonicalOnly_2082_){
_start:
{
lean_object* v___x_2083_; 
v___x_2083_ = l_Lean_Syntax_getPos_x3f(v_stx_2081_, v_canonicalOnly_2082_);
if (!lean_is_scalar(v___x_2083_))
{
lean_object* v_val_2085_; lean_object* v___x_2086_; 
v_val_2085_ = lean_ctor_get(v___x_2083_, 0);
lean_inc(v_val_2085_);
lean_dec_ref_known(v___x_2083_, 1);
v___x_2086_ = l_Lean_Syntax_getTrailingTailPos_x3f(v_stx_2081_, v_canonicalOnly_2082_);
if (!lean_is_scalar(v___x_2086_))
{
lean_object* v_val_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2096_; 
v_val_2088_ = lean_ctor_get(v___x_2086_, 0);
v_isSharedCheck_2096_ = !lean_is_exclusive(v___x_2086_);
if (v_isSharedCheck_2096_ == 0)
{
v___x_2090_ = v___x_2086_;
v_isShared_2091_ = v_isSharedCheck_2096_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_val_2088_);
lean_dec(v___x_2086_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2096_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___x_2092_; lean_object* v___x_2094_; 
v___x_2092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2092_, 0, v_val_2085_);
lean_ctor_set(v___x_2092_, 1, v_val_2088_);
if (v_isShared_2091_ == 0)
{
lean_ctor_set(v___x_2090_, 0, v___x_2092_);
v___x_2094_ = v___x_2090_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v___x_2092_);
v___x_2094_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
return v___x_2094_;
}
}
}
else
{
lean_object* v___x_2087_; 
lean_dec(v_val_2085_);
v___x_2087_ = lean_box(0);
return v___x_2087_;
}
}
else
{
lean_object* v___x_2084_; 
v___x_2084_ = lean_box(0);
return v___x_2084_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getRangeWithTrailing_x3f___boxed(lean_object* v_stx_2097_, lean_object* v_canonicalOnly_2098_){
_start:
{
uint8_t v_canonicalOnly_boxed_2099_; lean_object* v_res_2100_; 
v_canonicalOnly_boxed_2099_ = lean_unbox(v_canonicalOnly_2098_);
v_res_2100_ = l_Lean_Syntax_getRangeWithTrailing_x3f(v_stx_2097_, v_canonicalOnly_boxed_2099_);
lean_dec(v_stx_2097_);
return v_res_2100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ofRange(lean_object* v_range_2101_, uint8_t v_canonical_2102_){
_start:
{
lean_object* v_start_2103_; lean_object* v_stop_2104_; lean_object* v___x_2106_; uint8_t v_isShared_2107_; uint8_t v_isSharedCheck_2113_; 
v_start_2103_ = lean_ctor_get(v_range_2101_, 0);
v_stop_2104_ = lean_ctor_get(v_range_2101_, 1);
v_isSharedCheck_2113_ = !lean_is_exclusive(v_range_2101_);
if (v_isSharedCheck_2113_ == 0)
{
v___x_2106_ = v_range_2101_;
v_isShared_2107_ = v_isSharedCheck_2113_;
goto v_resetjp_2105_;
}
else
{
lean_inc(v_stop_2104_);
lean_inc(v_start_2103_);
lean_dec(v_range_2101_);
v___x_2106_ = lean_box(0);
v_isShared_2107_ = v_isSharedCheck_2113_;
goto v_resetjp_2105_;
}
v_resetjp_2105_:
{
lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2111_; 
v___x_2108_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_2108_, 0, v_start_2103_);
lean_ctor_set(v___x_2108_, 1, v_stop_2104_);
lean_ctor_set_uint8(v___x_2108_, sizeof(void*)*2, v_canonical_2102_);
v___x_2109_ = ((lean_object*)(l_Lean_Syntax_getAtomVal___closed__0));
if (v_isShared_2107_ == 0)
{
lean_ctor_set_tag(v___x_2106_, 2);
lean_ctor_set(v___x_2106_, 1, v___x_2109_);
lean_ctor_set(v___x_2106_, 0, v___x_2108_);
v___x_2111_ = v___x_2106_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v___x_2108_);
lean_ctor_set(v_reuseFailAlloc_2112_, 1, v___x_2109_);
v___x_2111_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
return v___x_2111_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_ofRange___boxed(lean_object* v_range_2114_, lean_object* v_canonical_2115_){
_start:
{
uint8_t v_canonical_boxed_2116_; lean_object* v_res_2117_; 
v_canonical_boxed_2116_ = lean_unbox(v_canonical_2115_);
v_res_2117_ = l_Lean_Syntax_ofRange(v_range_2114_, v_canonical_boxed_2116_);
return v_res_2117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_fromSyntax(lean_object* v_stx_2120_){
_start:
{
lean_object* v___x_2121_; lean_object* v___x_2122_; 
v___x_2121_ = ((lean_object*)(l_Lean_Syntax_Traverser_fromSyntax___closed__0));
v___x_2122_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2122_, 0, v_stx_2120_);
lean_ctor_set(v___x_2122_, 1, v___x_2121_);
lean_ctor_set(v___x_2122_, 2, v___x_2121_);
return v___x_2122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_setCur(lean_object* v_t_2123_, lean_object* v_stx_2124_){
_start:
{
lean_object* v_parents_2125_; lean_object* v_idxs_2126_; lean_object* v___x_2128_; uint8_t v_isShared_2129_; uint8_t v_isSharedCheck_2133_; 
v_parents_2125_ = lean_ctor_get(v_t_2123_, 1);
v_idxs_2126_ = lean_ctor_get(v_t_2123_, 2);
v_isSharedCheck_2133_ = !lean_is_exclusive(v_t_2123_);
if (v_isSharedCheck_2133_ == 0)
{
lean_object* v_unused_2134_; 
v_unused_2134_ = lean_ctor_get(v_t_2123_, 0);
lean_dec(v_unused_2134_);
v___x_2128_ = v_t_2123_;
v_isShared_2129_ = v_isSharedCheck_2133_;
goto v_resetjp_2127_;
}
else
{
lean_inc(v_idxs_2126_);
lean_inc(v_parents_2125_);
lean_dec(v_t_2123_);
v___x_2128_ = lean_box(0);
v_isShared_2129_ = v_isSharedCheck_2133_;
goto v_resetjp_2127_;
}
v_resetjp_2127_:
{
lean_object* v___x_2131_; 
if (v_isShared_2129_ == 0)
{
lean_ctor_set(v___x_2128_, 0, v_stx_2124_);
v___x_2131_ = v___x_2128_;
goto v_reusejp_2130_;
}
else
{
lean_object* v_reuseFailAlloc_2132_; 
v_reuseFailAlloc_2132_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2132_, 0, v_stx_2124_);
lean_ctor_set(v_reuseFailAlloc_2132_, 1, v_parents_2125_);
lean_ctor_set(v_reuseFailAlloc_2132_, 2, v_idxs_2126_);
v___x_2131_ = v_reuseFailAlloc_2132_;
goto v_reusejp_2130_;
}
v_reusejp_2130_:
{
return v___x_2131_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_down(lean_object* v_t_2135_, lean_object* v_idx_2136_){
_start:
{
lean_object* v_cur_2137_; lean_object* v_parents_2138_; lean_object* v_idxs_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2159_; 
v_cur_2137_ = lean_ctor_get(v_t_2135_, 0);
v_parents_2138_ = lean_ctor_get(v_t_2135_, 1);
v_idxs_2139_ = lean_ctor_get(v_t_2135_, 2);
v_isSharedCheck_2159_ = !lean_is_exclusive(v_t_2135_);
if (v_isSharedCheck_2159_ == 0)
{
v___x_2141_ = v_t_2135_;
v_isShared_2142_ = v_isSharedCheck_2159_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_idxs_2139_);
lean_inc(v_parents_2138_);
lean_inc(v_cur_2137_);
lean_dec(v_t_2135_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2159_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
lean_object* v___x_2143_; uint8_t v___x_2144_; 
v___x_2143_ = l_Lean_Syntax_getNumArgs(v_cur_2137_);
v___x_2144_ = lean_nat_dec_lt(v_idx_2136_, v___x_2143_);
lean_dec(v___x_2143_);
if (v___x_2144_ == 0)
{
lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2149_; 
v___x_2145_ = lean_box(0);
v___x_2146_ = lean_array_push(v_parents_2138_, v_cur_2137_);
v___x_2147_ = lean_array_push(v_idxs_2139_, v_idx_2136_);
if (v_isShared_2142_ == 0)
{
lean_ctor_set(v___x_2141_, 2, v___x_2147_);
lean_ctor_set(v___x_2141_, 1, v___x_2146_);
lean_ctor_set(v___x_2141_, 0, v___x_2145_);
v___x_2149_ = v___x_2141_;
goto v_reusejp_2148_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v___x_2145_);
lean_ctor_set(v_reuseFailAlloc_2150_, 1, v___x_2146_);
lean_ctor_set(v_reuseFailAlloc_2150_, 2, v___x_2147_);
v___x_2149_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2148_;
}
v_reusejp_2148_:
{
return v___x_2149_;
}
}
else
{
lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2157_; 
v___x_2151_ = l_Lean_Syntax_getArg(v_cur_2137_, v_idx_2136_);
v___x_2152_ = lean_box(0);
v___x_2153_ = l_Lean_Syntax_setArg(v_cur_2137_, v_idx_2136_, v___x_2152_);
v___x_2154_ = lean_array_push(v_parents_2138_, v___x_2153_);
v___x_2155_ = lean_array_push(v_idxs_2139_, v_idx_2136_);
if (v_isShared_2142_ == 0)
{
lean_ctor_set(v___x_2141_, 2, v___x_2155_);
lean_ctor_set(v___x_2141_, 1, v___x_2154_);
lean_ctor_set(v___x_2141_, 0, v___x_2151_);
v___x_2157_ = v___x_2141_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v___x_2151_);
lean_ctor_set(v_reuseFailAlloc_2158_, 1, v___x_2154_);
lean_ctor_set(v_reuseFailAlloc_2158_, 2, v___x_2155_);
v___x_2157_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
return v___x_2157_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_up(lean_object* v_t_2160_){
_start:
{
lean_object* v_cur_2161_; lean_object* v_parents_2162_; lean_object* v_idxs_2163_; lean_object* v___y_2165_; lean_object* v___x_2169_; lean_object* v___x_2170_; uint8_t v___x_2171_; 
v_cur_2161_ = lean_ctor_get(v_t_2160_, 0);
v_parents_2162_ = lean_ctor_get(v_t_2160_, 1);
v_idxs_2163_ = lean_ctor_get(v_t_2160_, 2);
v___x_2169_ = lean_unsigned_to_nat(0u);
v___x_2170_ = lean_array_get_size(v_parents_2162_);
v___x_2171_ = lean_nat_dec_lt(v___x_2169_, v___x_2170_);
if (v___x_2171_ == 0)
{
return v_t_2160_;
}
else
{
lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; uint8_t v___x_2180_; 
lean_inc_ref(v_idxs_2163_);
lean_inc_ref(v_parents_2162_);
lean_inc(v_cur_2161_);
lean_dec_ref(v_t_2160_);
v___x_2172_ = lean_box(0);
v___x_2173_ = lean_array_get_size(v_idxs_2163_);
v___x_2174_ = lean_unsigned_to_nat(1u);
v___x_2175_ = lean_nat_sub(v___x_2173_, v___x_2174_);
v___x_2176_ = lean_array_get_borrowed(v___x_2169_, v_idxs_2163_, v___x_2175_);
lean_dec(v___x_2175_);
v___x_2177_ = lean_nat_sub(v___x_2170_, v___x_2174_);
v___x_2178_ = lean_array_get_borrowed(v___x_2172_, v_parents_2162_, v___x_2177_);
lean_dec(v___x_2177_);
v___x_2179_ = l_Lean_Syntax_getNumArgs(v___x_2178_);
v___x_2180_ = lean_nat_dec_lt(v___x_2176_, v___x_2179_);
lean_dec(v___x_2179_);
if (v___x_2180_ == 0)
{
lean_dec(v_cur_2161_);
lean_inc(v___x_2178_);
v___y_2165_ = v___x_2178_;
goto v___jp_2164_;
}
else
{
lean_object* v___x_2181_; 
lean_inc(v___x_2178_);
v___x_2181_ = l_Lean_Syntax_setArg(v___x_2178_, v___x_2176_, v_cur_2161_);
v___y_2165_ = v___x_2181_;
goto v___jp_2164_;
}
}
v___jp_2164_:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; 
v___x_2166_ = lean_array_pop(v_parents_2162_);
v___x_2167_ = lean_array_pop(v_idxs_2163_);
v___x_2168_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2168_, 0, v___y_2165_);
lean_ctor_set(v___x_2168_, 1, v___x_2166_);
lean_ctor_set(v___x_2168_, 2, v___x_2167_);
return v___x_2168_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_left(lean_object* v_t_2182_){
_start:
{
lean_object* v_parents_2183_; lean_object* v_idxs_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; uint8_t v___x_2187_; 
v_parents_2183_ = lean_ctor_get(v_t_2182_, 1);
v_idxs_2184_ = lean_ctor_get(v_t_2182_, 2);
v___x_2185_ = lean_unsigned_to_nat(0u);
v___x_2186_ = lean_array_get_size(v_parents_2183_);
v___x_2187_ = lean_nat_dec_lt(v___x_2185_, v___x_2186_);
if (v___x_2187_ == 0)
{
return v_t_2182_;
}
else
{
lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; 
lean_inc_ref(v_idxs_2184_);
v___x_2188_ = l_Lean_Syntax_Traverser_up(v_t_2182_);
v___x_2189_ = lean_array_get_size(v_idxs_2184_);
v___x_2190_ = lean_unsigned_to_nat(1u);
v___x_2191_ = lean_nat_sub(v___x_2189_, v___x_2190_);
v___x_2192_ = lean_array_get(v___x_2185_, v_idxs_2184_, v___x_2191_);
lean_dec(v___x_2191_);
lean_dec_ref(v_idxs_2184_);
v___x_2193_ = lean_nat_sub(v___x_2192_, v___x_2190_);
lean_dec(v___x_2192_);
v___x_2194_ = l_Lean_Syntax_Traverser_down(v___x_2188_, v___x_2193_);
return v___x_2194_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Traverser_right(lean_object* v_t_2195_){
_start:
{
lean_object* v_parents_2196_; lean_object* v_idxs_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; uint8_t v___x_2200_; 
v_parents_2196_ = lean_ctor_get(v_t_2195_, 1);
v_idxs_2197_ = lean_ctor_get(v_t_2195_, 2);
v___x_2198_ = lean_unsigned_to_nat(0u);
v___x_2199_ = lean_array_get_size(v_parents_2196_);
v___x_2200_ = lean_nat_dec_lt(v___x_2198_, v___x_2199_);
if (v___x_2200_ == 0)
{
return v_t_2195_;
}
else
{
lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; 
lean_inc_ref(v_idxs_2197_);
v___x_2201_ = l_Lean_Syntax_Traverser_up(v_t_2195_);
v___x_2202_ = lean_array_get_size(v_idxs_2197_);
v___x_2203_ = lean_unsigned_to_nat(1u);
v___x_2204_ = lean_nat_sub(v___x_2202_, v___x_2203_);
v___x_2205_ = lean_array_get(v___x_2198_, v_idxs_2197_, v___x_2204_);
lean_dec(v___x_2204_);
lean_dec_ref(v_idxs_2197_);
v___x_2206_ = lean_nat_add(v___x_2205_, v___x_2203_);
lean_dec(v___x_2205_);
v___x_2207_ = l_Lean_Syntax_Traverser_down(v___x_2201_, v___x_2206_);
return v___x_2207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0(lean_object* v_self_2208_){
_start:
{
lean_object* v_cur_2209_; 
v_cur_2209_ = lean_ctor_get(v_self_2208_, 0);
lean_inc(v_cur_2209_);
return v_cur_2209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0___boxed(lean_object* v_self_2210_){
_start:
{
lean_object* v_res_2211_; 
v_res_2211_ = l_Lean_Syntax_MonadTraverser_getCur___redArg___lam__0(v_self_2210_);
lean_dec_ref(v_self_2210_);
return v_res_2211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___redArg(lean_object* v_inst_2213_, lean_object* v_t_2214_){
_start:
{
lean_object* v_toApplicative_2215_; lean_object* v_toFunctor_2216_; lean_object* v_map_2217_; lean_object* v_get_2218_; lean_object* v___f_2219_; lean_object* v___x_2220_; 
v_toApplicative_2215_ = lean_ctor_get(v_inst_2213_, 0);
lean_inc_ref(v_toApplicative_2215_);
lean_dec_ref(v_inst_2213_);
v_toFunctor_2216_ = lean_ctor_get(v_toApplicative_2215_, 0);
lean_inc_ref(v_toFunctor_2216_);
lean_dec_ref(v_toApplicative_2215_);
v_map_2217_ = lean_ctor_get(v_toFunctor_2216_, 0);
lean_inc(v_map_2217_);
lean_dec_ref(v_toFunctor_2216_);
v_get_2218_ = lean_ctor_get(v_t_2214_, 0);
lean_inc(v_get_2218_);
lean_dec_ref(v_t_2214_);
v___f_2219_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_getCur___redArg___closed__0));
v___x_2220_ = lean_apply_4(v_map_2217_, lean_box(0), lean_box(0), v___f_2219_, v_get_2218_);
return v___x_2220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur(lean_object* v_m_2221_, lean_object* v_inst_2222_, lean_object* v_t_2223_){
_start:
{
lean_object* v___x_2224_; 
v___x_2224_ = l_Lean_Syntax_MonadTraverser_getCur___redArg(v_inst_2222_, v_t_2223_);
return v___x_2224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur___redArg___lam__0(lean_object* v_stx_2225_, lean_object* v_s_2226_){
_start:
{
lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; 
v___x_2227_ = lean_box(0);
v___x_2228_ = l_Lean_Syntax_Traverser_setCur(v_s_2226_, v_stx_2225_);
v___x_2229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2229_, 0, v___x_2227_);
lean_ctor_set(v___x_2229_, 1, v___x_2228_);
return v___x_2229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur___redArg(lean_object* v_t_2230_, lean_object* v_stx_2231_){
_start:
{
lean_object* v_modifyGet_2232_; lean_object* v___f_2233_; lean_object* v___x_2234_; 
v_modifyGet_2232_ = lean_ctor_get(v_t_2230_, 2);
lean_inc(v_modifyGet_2232_);
lean_dec_ref(v_t_2230_);
v___f_2233_ = lean_alloc_closure((void*)(l_Lean_Syntax_MonadTraverser_setCur___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2233_, 0, v_stx_2231_);
v___x_2234_ = lean_apply_2(v_modifyGet_2232_, lean_box(0), v___f_2233_);
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_setCur(lean_object* v_m_2235_, lean_object* v_t_2236_, lean_object* v_stx_2237_){
_start:
{
lean_object* v___x_2238_; 
v___x_2238_ = l_Lean_Syntax_MonadTraverser_setCur___redArg(v_t_2236_, v_stx_2237_);
return v___x_2238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown___redArg___lam__0(lean_object* v_idx_2239_, lean_object* v_s_2240_){
_start:
{
lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
v___x_2241_ = lean_box(0);
v___x_2242_ = l_Lean_Syntax_Traverser_down(v_s_2240_, v_idx_2239_);
v___x_2243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2243_, 0, v___x_2241_);
lean_ctor_set(v___x_2243_, 1, v___x_2242_);
return v___x_2243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown___redArg(lean_object* v_t_2244_, lean_object* v_idx_2245_){
_start:
{
lean_object* v_modifyGet_2246_; lean_object* v___f_2247_; lean_object* v___x_2248_; 
v_modifyGet_2246_ = lean_ctor_get(v_t_2244_, 2);
lean_inc(v_modifyGet_2246_);
lean_dec_ref(v_t_2244_);
v___f_2247_ = lean_alloc_closure((void*)(l_Lean_Syntax_MonadTraverser_goDown___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2247_, 0, v_idx_2245_);
v___x_2248_ = lean_apply_2(v_modifyGet_2246_, lean_box(0), v___f_2247_);
return v___x_2248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goDown(lean_object* v_m_2249_, lean_object* v_t_2250_, lean_object* v_idx_2251_){
_start:
{
lean_object* v___x_2252_; 
v___x_2252_ = l_Lean_Syntax_MonadTraverser_goDown___redArg(v_t_2250_, v_idx_2251_);
return v___x_2252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp___redArg___lam__0(lean_object* v_s_2253_){
_start:
{
lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; 
v___x_2254_ = lean_box(0);
v___x_2255_ = l_Lean_Syntax_Traverser_up(v_s_2253_);
v___x_2256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2256_, 0, v___x_2254_);
lean_ctor_set(v___x_2256_, 1, v___x_2255_);
return v___x_2256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp___redArg(lean_object* v_t_2258_){
_start:
{
lean_object* v_modifyGet_2259_; lean_object* v___f_2260_; lean_object* v___x_2261_; 
v_modifyGet_2259_ = lean_ctor_get(v_t_2258_, 2);
lean_inc(v_modifyGet_2259_);
lean_dec_ref(v_t_2258_);
v___f_2260_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_goUp___redArg___closed__0));
v___x_2261_ = lean_apply_2(v_modifyGet_2259_, lean_box(0), v___f_2260_);
return v___x_2261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goUp(lean_object* v_m_2262_, lean_object* v_t_2263_){
_start:
{
lean_object* v___x_2264_; 
v___x_2264_ = l_Lean_Syntax_MonadTraverser_goUp___redArg(v_t_2263_);
return v___x_2264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___redArg___lam__0(lean_object* v_s_2265_){
_start:
{
lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___x_2266_ = lean_box(0);
v___x_2267_ = l_Lean_Syntax_Traverser_left(v_s_2265_);
v___x_2268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2268_, 0, v___x_2266_);
lean_ctor_set(v___x_2268_, 1, v___x_2267_);
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft___redArg(lean_object* v_t_2270_){
_start:
{
lean_object* v_modifyGet_2271_; lean_object* v___f_2272_; lean_object* v___x_2273_; 
v_modifyGet_2271_ = lean_ctor_get(v_t_2270_, 2);
lean_inc(v_modifyGet_2271_);
lean_dec_ref(v_t_2270_);
v___f_2272_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_goLeft___redArg___closed__0));
v___x_2273_ = lean_apply_2(v_modifyGet_2271_, lean_box(0), v___f_2272_);
return v___x_2273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goLeft(lean_object* v_m_2274_, lean_object* v_t_2275_){
_start:
{
lean_object* v___x_2276_; 
v___x_2276_ = l_Lean_Syntax_MonadTraverser_goLeft___redArg(v_t_2275_);
return v___x_2276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight___redArg___lam__0(lean_object* v_s_2277_){
_start:
{
lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; 
v___x_2278_ = lean_box(0);
v___x_2279_ = l_Lean_Syntax_Traverser_right(v_s_2277_);
v___x_2280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2280_, 0, v___x_2278_);
lean_ctor_set(v___x_2280_, 1, v___x_2279_);
return v___x_2280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight___redArg(lean_object* v_t_2282_){
_start:
{
lean_object* v_modifyGet_2283_; lean_object* v___f_2284_; lean_object* v___x_2285_; 
v_modifyGet_2283_ = lean_ctor_get(v_t_2282_, 2);
lean_inc(v_modifyGet_2283_);
lean_dec_ref(v_t_2282_);
v___f_2284_ = ((lean_object*)(l_Lean_Syntax_MonadTraverser_goRight___redArg___closed__0));
v___x_2285_ = lean_apply_2(v_modifyGet_2283_, lean_box(0), v___f_2284_);
return v___x_2285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_goRight(lean_object* v_m_2286_, lean_object* v_t_2287_){
_start:
{
lean_object* v___x_2288_; 
v___x_2288_ = l_Lean_Syntax_MonadTraverser_goRight___redArg(v_t_2287_);
return v___x_2288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0(lean_object* v_toPure_2289_, lean_object* v_st_2290_){
_start:
{
lean_object* v_idxs_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; uint8_t v___x_2295_; 
v_idxs_2291_ = lean_ctor_get(v_st_2290_, 2);
v___x_2292_ = lean_array_get_size(v_idxs_2291_);
v___x_2293_ = lean_unsigned_to_nat(1u);
v___x_2294_ = lean_nat_sub(v___x_2292_, v___x_2293_);
v___x_2295_ = lean_nat_dec_lt(v___x_2294_, v___x_2292_);
if (v___x_2295_ == 0)
{
lean_object* v___x_2296_; lean_object* v___x_2297_; 
lean_dec(v___x_2294_);
v___x_2296_ = lean_unsigned_to_nat(0u);
v___x_2297_ = lean_apply_2(v_toPure_2289_, lean_box(0), v___x_2296_);
return v___x_2297_;
}
else
{
lean_object* v___x_2298_; lean_object* v___x_2299_; 
v___x_2298_ = lean_array_fget_borrowed(v_idxs_2291_, v___x_2294_);
lean_dec(v___x_2294_);
lean_inc(v___x_2298_);
v___x_2299_ = lean_apply_2(v_toPure_2289_, lean_box(0), v___x_2298_);
return v___x_2299_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0___boxed(lean_object* v_toPure_2300_, lean_object* v_st_2301_){
_start:
{
lean_object* v_res_2302_; 
v_res_2302_ = l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0(v_toPure_2300_, v_st_2301_);
lean_dec_ref(v_st_2301_);
return v_res_2302_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx___redArg(lean_object* v_inst_2303_, lean_object* v_t_2304_){
_start:
{
lean_object* v_toApplicative_2305_; lean_object* v_toBind_2306_; lean_object* v_get_2307_; lean_object* v_toPure_2308_; lean_object* v___f_2309_; lean_object* v___x_2310_; 
v_toApplicative_2305_ = lean_ctor_get(v_inst_2303_, 0);
lean_inc_ref(v_toApplicative_2305_);
v_toBind_2306_ = lean_ctor_get(v_inst_2303_, 1);
lean_inc(v_toBind_2306_);
lean_dec_ref(v_inst_2303_);
v_get_2307_ = lean_ctor_get(v_t_2304_, 0);
lean_inc(v_get_2307_);
lean_dec_ref(v_t_2304_);
v_toPure_2308_ = lean_ctor_get(v_toApplicative_2305_, 1);
lean_inc(v_toPure_2308_);
lean_dec_ref(v_toApplicative_2305_);
v___f_2309_ = lean_alloc_closure((void*)(l_Lean_Syntax_MonadTraverser_getIdx___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2309_, 0, v_toPure_2308_);
v___x_2310_ = lean_apply_4(v_toBind_2306_, lean_box(0), lean_box(0), v_get_2307_, v___f_2309_);
return v___x_2310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getIdx(lean_object* v_m_2311_, lean_object* v_inst_2312_, lean_object* v_t_2313_){
_start:
{
lean_object* v___x_2314_; 
v___x_2314_ = l_Lean_Syntax_MonadTraverser_getIdx___redArg(v_inst_2312_, v_t_2313_);
return v___x_2314_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getIdAt(lean_object* v_n_2315_, lean_object* v_i_2316_){
_start:
{
lean_object* v_args_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; 
v_args_2317_ = lean_ctor_get(v_n_2315_, 2);
v___x_2318_ = lean_box(0);
v___x_2319_ = lean_array_get_borrowed(v___x_2318_, v_args_2317_, v_i_2316_);
v___x_2320_ = l_Lean_Syntax_getId(v___x_2319_);
return v___x_2320_;
}
}
LEAN_EXPORT lean_object* l_Lean_SyntaxNode_getIdAt___boxed(lean_object* v_n_2321_, lean_object* v_i_2322_){
_start:
{
lean_object* v_res_2323_; 
v_res_2323_ = l_Lean_SyntaxNode_getIdAt(v_n_2321_, v_i_2322_);
lean_dec(v_i_2322_);
lean_dec(v_n_2321_);
return v_res_2323_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkListNode(lean_object* v_args_2324_){
_start:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; 
v___x_2325_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2326_ = lean_box(2);
v___x_2327_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2327_, 0, v___x_2326_);
lean_ctor_set(v___x_2327_, 1, v___x_2325_);
lean_ctor_set(v___x_2327_, 2, v_args_2324_);
return v___x_2327_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isQuot(lean_object* v_x_2333_){
_start:
{
if (lean_obj_tag(v_x_2333_) == 1)
{
lean_object* v_kind_2334_; 
v_kind_2334_ = lean_ctor_get(v_x_2333_, 1);
if (lean_obj_tag(v_kind_2334_) == 1)
{
lean_object* v_pre_2335_; lean_object* v_str_2336_; lean_object* v___x_2337_; uint8_t v___x_2338_; 
v_pre_2335_ = lean_ctor_get(v_kind_2334_, 0);
v_str_2336_ = lean_ctor_get(v_kind_2334_, 1);
v___x_2337_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__0));
v___x_2338_ = lean_string_dec_eq(v_str_2336_, v___x_2337_);
if (v___x_2338_ == 0)
{
lean_object* v___x_2339_; uint8_t v___x_2340_; 
v___x_2339_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__1));
v___x_2340_ = lean_string_dec_eq(v_str_2336_, v___x_2339_);
if (v___x_2340_ == 0)
{
return v___x_2340_;
}
else
{
if (lean_obj_tag(v_pre_2335_) == 1)
{
lean_object* v_pre_2341_; 
v_pre_2341_ = lean_ctor_get(v_pre_2335_, 0);
if (lean_obj_tag(v_pre_2341_) == 1)
{
lean_object* v_pre_2342_; 
v_pre_2342_ = lean_ctor_get(v_pre_2341_, 0);
if (lean_obj_tag(v_pre_2342_) == 1)
{
lean_object* v_pre_2343_; 
v_pre_2343_ = lean_ctor_get(v_pre_2342_, 0);
if (lean_obj_tag(v_pre_2343_) == 0)
{
lean_object* v_str_2344_; lean_object* v_str_2345_; lean_object* v_str_2346_; lean_object* v___x_2347_; uint8_t v___x_2348_; 
v_str_2344_ = lean_ctor_get(v_pre_2335_, 1);
v_str_2345_ = lean_ctor_get(v_pre_2341_, 1);
v_str_2346_ = lean_ctor_get(v_pre_2342_, 1);
v___x_2347_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__2));
v___x_2348_ = lean_string_dec_eq(v_str_2346_, v___x_2347_);
if (v___x_2348_ == 0)
{
return v___x_2338_;
}
else
{
lean_object* v___x_2349_; uint8_t v___x_2350_; 
v___x_2349_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__3));
v___x_2350_ = lean_string_dec_eq(v_str_2345_, v___x_2349_);
if (v___x_2350_ == 0)
{
return v___x_2350_;
}
else
{
lean_object* v___x_2351_; uint8_t v___x_2352_; 
v___x_2351_ = ((lean_object*)(l_Lean_Syntax_isQuot___closed__4));
v___x_2352_ = lean_string_dec_eq(v_str_2344_, v___x_2351_);
return v___x_2352_;
}
}
}
else
{
return v___x_2338_;
}
}
else
{
return v___x_2338_;
}
}
else
{
return v___x_2338_;
}
}
else
{
return v___x_2338_;
}
}
}
else
{
return v___x_2338_;
}
}
else
{
uint8_t v___x_2353_; 
v___x_2353_ = 0;
return v___x_2353_;
}
}
else
{
uint8_t v___x_2354_; 
v___x_2354_ = 0;
return v___x_2354_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isQuot___boxed(lean_object* v_x_2355_){
_start:
{
uint8_t v_res_2356_; lean_object* v_r_2357_; 
v_res_2356_ = l_Lean_Syntax_isQuot(v_x_2355_);
lean_dec(v_x_2355_);
v_r_2357_ = lean_box(v_res_2356_);
return v_r_2357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getQuotContent(lean_object* v_stx_2363_){
_start:
{
lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___y_2367_; uint8_t v___x_2373_; 
v___x_2364_ = l_Lean_Syntax_getNumArgs(v_stx_2363_);
v___x_2365_ = lean_unsigned_to_nat(1u);
v___x_2373_ = lean_nat_dec_eq(v___x_2364_, v___x_2365_);
lean_dec(v___x_2364_);
if (v___x_2373_ == 0)
{
v___y_2367_ = v_stx_2363_;
goto v___jp_2366_;
}
else
{
lean_object* v___x_2374_; lean_object* v___x_2375_; 
v___x_2374_ = lean_unsigned_to_nat(0u);
v___x_2375_ = l_Lean_Syntax_getArg(v_stx_2363_, v___x_2374_);
lean_dec(v_stx_2363_);
v___y_2367_ = v___x_2375_;
goto v___jp_2366_;
}
v___jp_2366_:
{
lean_object* v___x_2368_; uint8_t v___x_2369_; 
v___x_2368_ = ((lean_object*)(l_Lean_Syntax_getQuotContent___closed__0));
lean_inc(v___y_2367_);
v___x_2369_ = l_Lean_Syntax_isOfKind(v___y_2367_, v___x_2368_);
if (v___x_2369_ == 0)
{
lean_object* v___x_2370_; 
v___x_2370_ = l_Lean_Syntax_getArg(v___y_2367_, v___x_2365_);
lean_dec(v___y_2367_);
return v___x_2370_;
}
else
{
lean_object* v___x_2371_; lean_object* v___x_2372_; 
v___x_2371_ = lean_unsigned_to_nat(3u);
v___x_2372_ = l_Lean_Syntax_getArg(v___y_2367_, v___x_2371_);
lean_dec(v___y_2367_);
return v___x_2372_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquot(lean_object* v_x_2377_){
_start:
{
if (lean_obj_tag(v_x_2377_) == 1)
{
lean_object* v_kind_2378_; 
v_kind_2378_ = lean_ctor_get(v_x_2377_, 1);
if (lean_obj_tag(v_kind_2378_) == 1)
{
lean_object* v_str_2379_; lean_object* v___x_2380_; uint8_t v___x_2381_; 
v_str_2379_ = lean_ctor_get(v_kind_2378_, 1);
v___x_2380_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2381_ = lean_string_dec_eq(v_str_2379_, v___x_2380_);
return v___x_2381_;
}
else
{
uint8_t v___x_2382_; 
v___x_2382_ = 0;
return v___x_2382_;
}
}
else
{
uint8_t v___x_2383_; 
v___x_2383_ = 0;
return v___x_2383_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquot___boxed(lean_object* v_x_2384_){
_start:
{
uint8_t v_res_2385_; lean_object* v_r_2386_; 
v_res_2385_ = l_Lean_Syntax_isAntiquot(v_x_2384_);
lean_dec(v_x_2384_);
v_r_2386_ = lean_box(v_res_2385_);
return v_r_2386_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0(lean_object* v___x_2387_, uint8_t v___x_2388_, lean_object* v_as_2389_, size_t v_i_2390_, size_t v_stop_2391_){
_start:
{
uint8_t v___x_2392_; 
v___x_2392_ = lean_usize_dec_eq(v_i_2390_, v_stop_2391_);
if (v___x_2392_ == 0)
{
uint8_t v___x_2393_; uint8_t v___y_2395_; lean_object* v___x_2399_; uint8_t v___x_2400_; 
v___x_2393_ = 1;
v___x_2399_ = lean_array_uget_borrowed(v_as_2389_, v_i_2390_);
v___x_2400_ = l_Lean_Syntax_isAntiquot(v___x_2399_);
if (v___x_2400_ == 0)
{
lean_object* v___x_2401_; uint8_t v___x_2402_; 
v___x_2401_ = lean_unsigned_to_nat(0u);
v___x_2402_ = lean_nat_dec_lt(v___x_2401_, v___x_2387_);
v___y_2395_ = v___x_2402_;
goto v___jp_2394_;
}
else
{
v___y_2395_ = v___x_2388_;
goto v___jp_2394_;
}
v___jp_2394_:
{
if (v___y_2395_ == 0)
{
size_t v___x_2396_; size_t v___x_2397_; 
v___x_2396_ = ((size_t)1ULL);
v___x_2397_ = lean_usize_add(v_i_2390_, v___x_2396_);
v_i_2390_ = v___x_2397_;
goto _start;
}
else
{
return v___x_2393_;
}
}
}
else
{
uint8_t v___x_2403_; 
v___x_2403_ = 0;
return v___x_2403_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0___boxed(lean_object* v___x_2404_, lean_object* v___x_2405_, lean_object* v_as_2406_, lean_object* v_i_2407_, lean_object* v_stop_2408_){
_start:
{
uint8_t v___x_246__boxed_2409_; size_t v_i_boxed_2410_; size_t v_stop_boxed_2411_; uint8_t v_res_2412_; lean_object* v_r_2413_; 
v___x_246__boxed_2409_ = lean_unbox(v___x_2405_);
v_i_boxed_2410_ = lean_unbox_usize(v_i_2407_);
lean_dec(v_i_2407_);
v_stop_boxed_2411_ = lean_unbox_usize(v_stop_2408_);
lean_dec(v_stop_2408_);
v_res_2412_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0(v___x_2404_, v___x_246__boxed_2409_, v_as_2406_, v_i_boxed_2410_, v_stop_boxed_2411_);
lean_dec_ref(v_as_2406_);
lean_dec(v___x_2404_);
v_r_2413_ = lean_box(v_res_2412_);
return v_r_2413_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquots(lean_object* v_stx_2414_){
_start:
{
uint8_t v___x_2415_; 
v___x_2415_ = l_Lean_Syntax_isAntiquot(v_stx_2414_);
if (v___x_2415_ == 0)
{
lean_object* v___x_2416_; uint8_t v___x_2417_; 
v___x_2416_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
lean_inc(v_stx_2414_);
v___x_2417_ = l_Lean_Syntax_isOfKind(v_stx_2414_, v___x_2416_);
if (v___x_2417_ == 0)
{
lean_dec(v_stx_2414_);
return v___x_2417_;
}
else
{
lean_object* v___x_2418_; lean_object* v___x_2419_; uint8_t v___x_2420_; 
v___x_2418_ = lean_unsigned_to_nat(0u);
v___x_2419_ = l_Lean_Syntax_getNumArgs(v_stx_2414_);
v___x_2420_ = lean_nat_dec_lt(v___x_2418_, v___x_2419_);
if (v___x_2420_ == 0)
{
lean_dec(v___x_2419_);
lean_dec(v_stx_2414_);
return v___x_2420_;
}
else
{
lean_object* v___x_2421_; lean_object* v___x_2422_; uint8_t v___x_2423_; 
v___x_2421_ = l_Lean_Syntax_getArgs(v_stx_2414_);
lean_dec(v_stx_2414_);
v___x_2422_ = lean_array_get_size(v___x_2421_);
v___x_2423_ = lean_nat_dec_lt(v___x_2418_, v___x_2422_);
if (v___x_2423_ == 0)
{
lean_dec_ref(v___x_2421_);
lean_dec(v___x_2419_);
return v___x_2420_;
}
else
{
if (v___x_2423_ == 0)
{
lean_dec_ref(v___x_2421_);
lean_dec(v___x_2419_);
return v___x_2420_;
}
else
{
size_t v___x_2424_; size_t v___x_2425_; uint8_t v___x_2426_; 
v___x_2424_ = ((size_t)0ULL);
v___x_2425_ = lean_usize_of_nat(v___x_2422_);
v___x_2426_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Syntax_isAntiquots_spec__0(v___x_2419_, v___x_2415_, v___x_2421_, v___x_2424_, v___x_2425_);
lean_dec_ref(v___x_2421_);
lean_dec(v___x_2419_);
if (v___x_2426_ == 0)
{
return v___x_2423_;
}
else
{
return v___x_2415_;
}
}
}
}
}
}
else
{
lean_dec(v_stx_2414_);
return v___x_2415_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquots___boxed(lean_object* v_stx_2427_){
_start:
{
uint8_t v_res_2428_; lean_object* v_r_2429_; 
v_res_2428_ = l_Lean_Syntax_isAntiquots(v_stx_2427_);
v_r_2429_ = lean_box(v_res_2428_);
return v_r_2429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getCanonicalAntiquot(lean_object* v_stx_2430_){
_start:
{
lean_object* v___x_2431_; uint8_t v___x_2432_; 
v___x_2431_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
lean_inc(v_stx_2430_);
v___x_2432_ = l_Lean_Syntax_isOfKind(v_stx_2430_, v___x_2431_);
if (v___x_2432_ == 0)
{
return v_stx_2430_;
}
else
{
lean_object* v___x_2433_; lean_object* v___x_2434_; 
v___x_2433_ = lean_unsigned_to_nat(0u);
v___x_2434_ = l_Lean_Syntax_getArg(v_stx_2430_, v___x_2433_);
lean_dec(v_stx_2430_);
return v___x_2434_;
}
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__1(void){
_start:
{
lean_object* v___x_2436_; lean_object* v___x_2437_; 
v___x_2436_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__0));
v___x_2437_ = l_Lean_mkAtom(v___x_2436_);
return v___x_2437_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__3(void){
_start:
{
lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; 
v___x_2440_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2441_ = lean_unsigned_to_nat(4u);
v___x_2442_ = lean_mk_empty_array_with_capacity(v___x_2441_);
v___x_2443_ = lean_array_push(v___x_2442_, v___x_2440_);
return v___x_2443_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__9(void){
_start:
{
lean_object* v___x_2451_; lean_object* v___x_2452_; 
v___x_2451_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__8));
v___x_2452_ = l_Lean_mkAtom(v___x_2451_);
return v___x_2452_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__10(void){
_start:
{
lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; 
v___x_2453_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__9, &l_Lean_Syntax_mkAntiquotNode___closed__9_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__9);
v___x_2454_ = lean_unsigned_to_nat(2u);
v___x_2455_ = lean_mk_empty_array_with_capacity(v___x_2454_);
v___x_2456_ = lean_array_push(v___x_2455_, v___x_2453_);
return v___x_2456_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__16(void){
_start:
{
lean_object* v___x_2467_; lean_object* v___x_2468_; 
v___x_2467_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__15));
v___x_2468_ = l_Lean_mkAtom(v___x_2467_);
return v___x_2468_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__18(void){
_start:
{
lean_object* v___x_2470_; lean_object* v___x_2471_; 
v___x_2470_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__17));
v___x_2471_ = l_Lean_mkAtom(v___x_2470_);
return v___x_2471_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotNode___closed__19(void){
_start:
{
lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___x_2472_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__16, &l_Lean_Syntax_mkAntiquotNode___closed__16_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__16);
v___x_2473_ = lean_unsigned_to_nat(3u);
v___x_2474_ = lean_mk_empty_array_with_capacity(v___x_2473_);
v___x_2475_ = lean_array_push(v___x_2474_, v___x_2472_);
return v___x_2475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotNode(lean_object* v_kind_2476_, lean_object* v_term_2477_, lean_object* v_nesting_2478_, lean_object* v_name_2479_, uint8_t v_isPseudoKind_2480_){
_start:
{
lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v_nesting_2485_; lean_object* v___y_2487_; lean_object* v___y_2488_; lean_object* v___y_2489_; lean_object* v___y_2499_; lean_object* v___y_2500_; lean_object* v___y_2504_; uint8_t v___x_2512_; 
v___x_2481_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2482_ = lean_mk_array(v_nesting_2478_, v___x_2481_);
v___x_2483_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2484_ = lean_box(2);
v_nesting_2485_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_nesting_2485_, 0, v___x_2484_);
lean_ctor_set(v_nesting_2485_, 1, v___x_2483_);
lean_ctor_set(v_nesting_2485_, 2, v___x_2482_);
v___x_2512_ = l_Lean_Syntax_isIdent(v_term_2477_);
if (v___x_2512_ == 0)
{
lean_object* v___x_2513_; uint8_t v___x_2514_; 
v___x_2513_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__12));
lean_inc(v_term_2477_);
v___x_2514_ = l_Lean_Syntax_isOfKind(v_term_2477_, v___x_2513_);
if (v___x_2514_ == 0)
{
lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; 
v___x_2515_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__14));
v___x_2516_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__18, &l_Lean_Syntax_mkAntiquotNode___closed__18_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__18);
v___x_2517_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__19, &l_Lean_Syntax_mkAntiquotNode___closed__19_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__19);
v___x_2518_ = lean_array_push(v___x_2517_, v_term_2477_);
v___x_2519_ = lean_array_push(v___x_2518_, v___x_2516_);
v___x_2520_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2520_, 0, v___x_2484_);
lean_ctor_set(v___x_2520_, 1, v___x_2515_);
lean_ctor_set(v___x_2520_, 2, v___x_2519_);
v___y_2504_ = v___x_2520_;
goto v___jp_2503_;
}
else
{
lean_object* v___x_2521_; lean_object* v___x_2522_; 
v___x_2521_ = lean_unsigned_to_nat(0u);
v___x_2522_ = l_Lean_Syntax_getArg(v_term_2477_, v___x_2521_);
lean_dec(v_term_2477_);
v___y_2504_ = v___x_2522_;
goto v___jp_2503_;
}
}
else
{
v___y_2504_ = v_term_2477_;
goto v___jp_2503_;
}
v___jp_2486_:
{
lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; 
lean_inc(v___y_2489_);
v___x_2490_ = l_Lean_Name_append(v_kind_2476_, v___y_2489_);
v___x_2491_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__2));
v___x_2492_ = l_Lean_Name_append(v___x_2490_, v___x_2491_);
v___x_2493_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__3, &l_Lean_Syntax_mkAntiquotNode___closed__3_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__3);
v___x_2494_ = lean_array_push(v___x_2493_, v_nesting_2485_);
v___x_2495_ = lean_array_push(v___x_2494_, v___y_2487_);
v___x_2496_ = lean_array_push(v___x_2495_, v___y_2488_);
v___x_2497_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2497_, 0, v___x_2484_);
lean_ctor_set(v___x_2497_, 1, v___x_2492_);
lean_ctor_set(v___x_2497_, 2, v___x_2496_);
return v___x_2497_;
}
v___jp_2498_:
{
if (v_isPseudoKind_2480_ == 0)
{
lean_object* v___x_2501_; 
v___x_2501_ = lean_box(0);
v___y_2487_ = v___y_2499_;
v___y_2488_ = v___y_2500_;
v___y_2489_ = v___x_2501_;
goto v___jp_2486_;
}
else
{
lean_object* v___x_2502_; 
v___x_2502_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__5));
v___y_2487_ = v___y_2499_;
v___y_2488_ = v___y_2500_;
v___y_2489_ = v___x_2502_;
goto v___jp_2486_;
}
}
v___jp_2503_:
{
if (!lean_is_scalar(v_name_2479_))
{
lean_object* v_val_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; 
v_val_2506_ = lean_ctor_get(v_name_2479_, 0);
lean_inc(v_val_2506_);
lean_dec_ref_known(v_name_2479_, 1);
v___x_2507_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__7));
v___x_2508_ = l_Lean_mkAtom(v_val_2506_);
v___x_2509_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__10, &l_Lean_Syntax_mkAntiquotNode___closed__10_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__10);
v___x_2510_ = lean_array_push(v___x_2509_, v___x_2508_);
v___x_2511_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2484_);
lean_ctor_set(v___x_2511_, 1, v___x_2507_);
lean_ctor_set(v___x_2511_, 2, v___x_2510_);
v___y_2499_ = v___y_2504_;
v___y_2500_ = v___x_2511_;
goto v___jp_2498_;
}
else
{
lean_object* v___x_2505_; 
v___x_2505_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__3));
v___y_2499_ = v___y_2504_;
v___y_2500_ = v___x_2505_;
goto v___jp_2498_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotNode___boxed(lean_object* v_kind_2523_, lean_object* v_term_2524_, lean_object* v_nesting_2525_, lean_object* v_name_2526_, lean_object* v_isPseudoKind_2527_){
_start:
{
uint8_t v_isPseudoKind_boxed_2528_; lean_object* v_res_2529_; 
v_isPseudoKind_boxed_2528_ = lean_unbox(v_isPseudoKind_2527_);
v_res_2529_ = l_Lean_Syntax_mkAntiquotNode(v_kind_2523_, v_term_2524_, v_nesting_2525_, v_name_2526_, v_isPseudoKind_boxed_2528_);
return v_res_2529_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isEscapedAntiquot(lean_object* v_stx_2530_){
_start:
{
lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; uint8_t v___x_2536_; 
v___x_2531_ = lean_unsigned_to_nat(1u);
v___x_2532_ = l_Lean_Syntax_getArg(v_stx_2530_, v___x_2531_);
v___x_2533_ = l_Lean_Syntax_getArgs(v___x_2532_);
lean_dec(v___x_2532_);
v___x_2534_ = lean_array_get_size(v___x_2533_);
lean_dec_ref(v___x_2533_);
v___x_2535_ = lean_unsigned_to_nat(0u);
v___x_2536_ = lean_nat_dec_eq(v___x_2534_, v___x_2535_);
if (v___x_2536_ == 0)
{
uint8_t v___x_2537_; 
v___x_2537_ = 1;
return v___x_2537_;
}
else
{
uint8_t v___x_2538_; 
v___x_2538_ = 0;
return v___x_2538_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isEscapedAntiquot___boxed(lean_object* v_stx_2539_){
_start:
{
uint8_t v_res_2540_; lean_object* v_r_2541_; 
v_res_2540_ = l_Lean_Syntax_isEscapedAntiquot(v_stx_2539_);
lean_dec(v_stx_2539_);
v_r_2541_ = lean_box(v_res_2540_);
return v_r_2541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_unescapeAntiquot(lean_object* v_stx_2542_){
_start:
{
uint8_t v___x_2543_; 
v___x_2543_ = l_Lean_Syntax_isAntiquot(v_stx_2542_);
if (v___x_2543_ == 0)
{
return v_stx_2542_;
}
else
{
lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2544_ = lean_unsigned_to_nat(1u);
v___x_2545_ = l_Lean_Syntax_getArg(v_stx_2542_, v___x_2544_);
v___x_2546_ = l_Lean_Syntax_getArgs(v___x_2545_);
lean_dec(v___x_2545_);
v___x_2547_ = lean_array_pop(v___x_2546_);
v___x_2548_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2549_ = lean_box(2);
v___x_2550_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2550_, 0, v___x_2549_);
lean_ctor_set(v___x_2550_, 1, v___x_2548_);
lean_ctor_set(v___x_2550_, 2, v___x_2547_);
v___x_2551_ = l_Lean_Syntax_setArg(v_stx_2542_, v___x_2544_, v___x_2550_);
return v___x_2551_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotTerm(lean_object* v_stx_2552_){
_start:
{
lean_object* v___y_2554_; uint8_t v___x_2565_; 
v___x_2565_ = l_Lean_Syntax_isAntiquot(v_stx_2552_);
if (v___x_2565_ == 0)
{
lean_object* v___x_2566_; lean_object* v___x_2567_; 
v___x_2566_ = lean_unsigned_to_nat(3u);
v___x_2567_ = l_Lean_Syntax_getArg(v_stx_2552_, v___x_2566_);
v___y_2554_ = v___x_2567_;
goto v___jp_2553_;
}
else
{
lean_object* v___x_2568_; lean_object* v___x_2569_; 
v___x_2568_ = lean_unsigned_to_nat(2u);
v___x_2569_ = l_Lean_Syntax_getArg(v_stx_2552_, v___x_2568_);
v___y_2554_ = v___x_2569_;
goto v___jp_2553_;
}
v___jp_2553_:
{
uint8_t v___x_2555_; 
v___x_2555_ = l_Lean_Syntax_isIdent(v___y_2554_);
if (v___x_2555_ == 0)
{
uint8_t v___x_2556_; 
v___x_2556_ = l_Lean_Syntax_isAtom(v___y_2554_);
if (v___x_2556_ == 0)
{
lean_object* v___x_2557_; lean_object* v___x_2558_; 
v___x_2557_ = lean_unsigned_to_nat(1u);
v___x_2558_ = l_Lean_Syntax_getArg(v___y_2554_, v___x_2557_);
lean_dec(v___y_2554_);
return v___x_2558_;
}
else
{
lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; 
v___x_2559_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__12));
v___x_2560_ = lean_unsigned_to_nat(1u);
v___x_2561_ = lean_mk_empty_array_with_capacity(v___x_2560_);
v___x_2562_ = lean_array_push(v___x_2561_, v___y_2554_);
v___x_2563_ = lean_box(2);
v___x_2564_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2564_, 0, v___x_2563_);
lean_ctor_set(v___x_2564_, 1, v___x_2559_);
lean_ctor_set(v___x_2564_, 2, v___x_2562_);
return v___x_2564_;
}
}
else
{
return v___y_2554_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotTerm___boxed(lean_object* v_stx_2570_){
_start:
{
lean_object* v_res_2571_; 
v_res_2571_ = l_Lean_Syntax_getAntiquotTerm(v_stx_2570_);
lean_dec(v_stx_2570_);
return v_res_2571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKind_x3f(lean_object* v_x_2572_){
_start:
{
if (lean_obj_tag(v_x_2572_) == 1)
{
lean_object* v_kind_2573_; 
v_kind_2573_ = lean_ctor_get(v_x_2572_, 1);
if (lean_obj_tag(v_kind_2573_) == 1)
{
lean_object* v_pre_2574_; lean_object* v_str_2575_; 
v_pre_2574_ = lean_ctor_get(v_kind_2573_, 0);
v_str_2575_ = lean_ctor_get(v_kind_2573_, 1);
if (lean_obj_tag(v_pre_2574_) == 1)
{
lean_object* v_pre_2581_; lean_object* v_str_2582_; lean_object* v___x_2583_; uint8_t v___x_2584_; 
v_pre_2581_ = lean_ctor_get(v_pre_2574_, 0);
v_str_2582_ = lean_ctor_get(v_pre_2574_, 1);
v___x_2583_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotNode___closed__4));
v___x_2584_ = lean_string_dec_eq(v_str_2582_, v___x_2583_);
if (v___x_2584_ == 0)
{
lean_object* v___x_2585_; uint8_t v___x_2586_; 
v___x_2585_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2586_ = lean_string_dec_eq(v_str_2575_, v___x_2585_);
if (v___x_2586_ == 0)
{
lean_object* v___x_2587_; 
v___x_2587_ = lean_box(0);
return v___x_2587_;
}
else
{
goto v___jp_2576_;
}
}
else
{
lean_object* v___x_2588_; uint8_t v___x_2589_; 
v___x_2588_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2589_ = lean_string_dec_eq(v_str_2575_, v___x_2588_);
if (v___x_2589_ == 0)
{
lean_object* v___x_2590_; 
v___x_2590_ = lean_box(0);
return v___x_2590_;
}
else
{
lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; 
v___x_2591_ = lean_box(v___x_2589_);
lean_inc(v_pre_2581_);
v___x_2592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2592_, 0, v_pre_2581_);
lean_ctor_set(v___x_2592_, 1, v___x_2591_);
v___x_2593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2593_, 0, v___x_2592_);
return v___x_2593_;
}
}
}
else
{
lean_object* v___x_2594_; uint8_t v___x_2595_; 
v___x_2594_ = ((lean_object*)(l_Lean_Syntax_isAntiquot___closed__0));
v___x_2595_ = lean_string_dec_eq(v_str_2575_, v___x_2594_);
if (v___x_2595_ == 0)
{
lean_object* v___x_2596_; 
v___x_2596_ = lean_box(0);
return v___x_2596_;
}
else
{
goto v___jp_2576_;
}
}
v___jp_2576_:
{
uint8_t v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2577_ = 0;
v___x_2578_ = lean_box(v___x_2577_);
lean_inc(v_pre_2574_);
v___x_2579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2579_, 0, v_pre_2574_);
lean_ctor_set(v___x_2579_, 1, v___x_2578_);
v___x_2580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2580_, 0, v___x_2579_);
return v___x_2580_;
}
}
else
{
lean_object* v___x_2597_; 
v___x_2597_ = lean_box(0);
return v___x_2597_;
}
}
else
{
lean_object* v___x_2598_; 
v___x_2598_ = lean_box(0);
return v___x_2598_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKind_x3f___boxed(lean_object* v_x_2599_){
_start:
{
lean_object* v_res_2600_; 
v_res_2600_ = l_Lean_Syntax_antiquotKind_x3f(v_x_2599_);
lean_dec(v_x_2599_);
return v_res_2600_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(lean_object* v_as_2601_, size_t v_i_2602_, size_t v_stop_2603_, lean_object* v_b_2604_){
_start:
{
lean_object* v___y_2606_; uint8_t v___x_2610_; 
v___x_2610_ = lean_usize_dec_eq(v_i_2602_, v_stop_2603_);
if (v___x_2610_ == 0)
{
lean_object* v___x_2611_; lean_object* v___x_2612_; 
v___x_2611_ = lean_array_uget_borrowed(v_as_2601_, v_i_2602_);
v___x_2612_ = l_Lean_Syntax_antiquotKind_x3f(v___x_2611_);
if (!lean_is_scalar(v___x_2612_))
{
lean_object* v_val_2613_; lean_object* v___x_2614_; 
v_val_2613_ = lean_ctor_get(v___x_2612_, 0);
lean_inc(v_val_2613_);
lean_dec_ref_known(v___x_2612_, 1);
v___x_2614_ = lean_array_push(v_b_2604_, v_val_2613_);
v___y_2606_ = v___x_2614_;
goto v___jp_2605_;
}
else
{
v___y_2606_ = v_b_2604_;
goto v___jp_2605_;
}
}
else
{
return v_b_2604_;
}
v___jp_2605_:
{
size_t v___x_2607_; size_t v___x_2608_; 
v___x_2607_ = ((size_t)1ULL);
v___x_2608_ = lean_usize_add(v_i_2602_, v___x_2607_);
v_i_2602_ = v___x_2608_;
v_b_2604_ = v___y_2606_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0___boxed(lean_object* v_as_2615_, lean_object* v_i_2616_, lean_object* v_stop_2617_, lean_object* v_b_2618_){
_start:
{
size_t v_i_boxed_2619_; size_t v_stop_boxed_2620_; lean_object* v_res_2621_; 
v_i_boxed_2619_ = lean_unbox_usize(v_i_2616_);
lean_dec(v_i_2616_);
v_stop_boxed_2620_ = lean_unbox_usize(v_stop_2617_);
lean_dec(v_stop_2617_);
v_res_2621_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(v_as_2615_, v_i_boxed_2619_, v_stop_boxed_2620_, v_b_2618_);
lean_dec_ref(v_as_2615_);
return v_res_2621_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0(lean_object* v_as_2624_, lean_object* v_start_2625_, lean_object* v_stop_2626_){
_start:
{
lean_object* v___x_2627_; uint8_t v___x_2628_; 
v___x_2627_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0___closed__0));
v___x_2628_ = lean_nat_dec_lt(v_start_2625_, v_stop_2626_);
if (v___x_2628_ == 0)
{
return v___x_2627_;
}
else
{
lean_object* v___x_2629_; uint8_t v___x_2630_; 
v___x_2629_ = lean_array_get_size(v_as_2624_);
v___x_2630_ = lean_nat_dec_le(v_stop_2626_, v___x_2629_);
if (v___x_2630_ == 0)
{
uint8_t v___x_2631_; 
v___x_2631_ = lean_nat_dec_lt(v_start_2625_, v___x_2629_);
if (v___x_2631_ == 0)
{
return v___x_2627_;
}
else
{
size_t v___x_2632_; size_t v___x_2633_; lean_object* v___x_2634_; 
v___x_2632_ = lean_usize_of_nat(v_start_2625_);
v___x_2633_ = lean_usize_of_nat(v___x_2629_);
v___x_2634_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(v_as_2624_, v___x_2632_, v___x_2633_, v___x_2627_);
return v___x_2634_;
}
}
else
{
size_t v___x_2635_; size_t v___x_2636_; lean_object* v___x_2637_; 
v___x_2635_ = lean_usize_of_nat(v_start_2625_);
v___x_2636_ = lean_usize_of_nat(v_stop_2626_);
v___x_2637_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0_spec__0(v_as_2624_, v___x_2635_, v___x_2636_, v___x_2627_);
return v___x_2637_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0___boxed(lean_object* v_as_2638_, lean_object* v_start_2639_, lean_object* v_stop_2640_){
_start:
{
lean_object* v_res_2641_; 
v_res_2641_ = l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0(v_as_2638_, v_start_2639_, v_stop_2640_);
lean_dec(v_stop_2640_);
lean_dec(v_start_2639_);
lean_dec_ref(v_as_2638_);
return v_res_2641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotKinds(lean_object* v_stx_2642_){
_start:
{
lean_object* v___x_2643_; uint8_t v___x_2644_; 
v___x_2643_ = ((lean_object*)(l_Lean_Syntax_instForInTopDownOfMonad_loop___redArg___lam__4___closed__1));
lean_inc(v_stx_2642_);
v___x_2644_ = l_Lean_Syntax_isOfKind(v_stx_2642_, v___x_2643_);
if (v___x_2644_ == 0)
{
lean_object* v___x_2645_; 
v___x_2645_ = l_Lean_Syntax_antiquotKind_x3f(v_stx_2642_);
lean_dec(v_stx_2642_);
if (!lean_is_scalar(v___x_2645_))
{
lean_object* v_val_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; 
v_val_2647_ = lean_ctor_get(v___x_2645_, 0);
lean_inc(v_val_2647_);
lean_dec_ref_known(v___x_2645_, 1);
v___x_2648_ = lean_box(0);
v___x_2649_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2649_, 0, v_val_2647_);
lean_ctor_set(v___x_2649_, 1, v___x_2648_);
return v___x_2649_;
}
else
{
lean_object* v___x_2646_; 
v___x_2646_ = lean_box(0);
return v___x_2646_;
}
}
else
{
lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; 
v___x_2650_ = l_Lean_Syntax_getArgs(v_stx_2642_);
lean_dec(v_stx_2642_);
v___x_2651_ = lean_unsigned_to_nat(0u);
v___x_2652_ = lean_array_get_size(v___x_2650_);
v___x_2653_ = l_Array_filterMapM___at___00Lean_Syntax_antiquotKinds_spec__0(v___x_2650_, v___x_2651_, v___x_2652_);
lean_dec_ref(v___x_2650_);
v___x_2654_ = lean_array_to_list(v___x_2653_);
return v___x_2654_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSpliceKind_x3f(lean_object* v_x_2656_){
_start:
{
if (lean_obj_tag(v_x_2656_) == 1)
{
lean_object* v_kind_2657_; 
v_kind_2657_ = lean_ctor_get(v_x_2656_, 1);
if (lean_obj_tag(v_kind_2657_) == 1)
{
lean_object* v_pre_2658_; lean_object* v_str_2659_; lean_object* v___x_2660_; uint8_t v___x_2661_; 
v_pre_2658_ = lean_ctor_get(v_kind_2657_, 0);
v_str_2659_ = lean_ctor_get(v_kind_2657_, 1);
v___x_2660_ = ((lean_object*)(l_Lean_Syntax_antiquotSpliceKind_x3f___closed__0));
v___x_2661_ = lean_string_dec_eq(v_str_2659_, v___x_2660_);
if (v___x_2661_ == 0)
{
lean_object* v___x_2662_; 
v___x_2662_ = lean_box(0);
return v___x_2662_;
}
else
{
lean_object* v___x_2663_; 
lean_inc(v_pre_2658_);
v___x_2663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2663_, 0, v_pre_2658_);
return v___x_2663_;
}
}
else
{
lean_object* v___x_2664_; 
v___x_2664_ = lean_box(0);
return v___x_2664_;
}
}
else
{
lean_object* v___x_2665_; 
v___x_2665_ = lean_box(0);
return v___x_2665_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSpliceKind_x3f___boxed(lean_object* v_x_2666_){
_start:
{
lean_object* v_res_2667_; 
v_res_2667_ = l_Lean_Syntax_antiquotSpliceKind_x3f(v_x_2666_);
lean_dec(v_x_2666_);
return v_res_2667_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquotSplice(lean_object* v_stx_2668_){
_start:
{
lean_object* v___x_2669_; 
v___x_2669_ = l_Lean_Syntax_antiquotSpliceKind_x3f(v_stx_2668_);
if (!lean_is_scalar(v___x_2669_))
{
uint8_t v___x_2671_; 
lean_dec_ref_known(v___x_2669_, 1);
v___x_2671_ = 1;
return v___x_2671_;
}
else
{
uint8_t v___x_2670_; 
v___x_2670_ = 0;
return v___x_2670_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquotSplice___boxed(lean_object* v_stx_2672_){
_start:
{
uint8_t v_res_2673_; lean_object* v_r_2674_; 
v_res_2673_ = l_Lean_Syntax_isAntiquotSplice(v_stx_2672_);
lean_dec(v_stx_2672_);
v_r_2674_ = lean_box(v_res_2673_);
return v_r_2674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceContents(lean_object* v_stx_2675_){
_start:
{
lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; 
v___x_2676_ = lean_unsigned_to_nat(3u);
v___x_2677_ = l_Lean_Syntax_getArg(v_stx_2675_, v___x_2676_);
v___x_2678_ = l_Lean_Syntax_getArgs(v___x_2677_);
lean_dec(v___x_2677_);
return v___x_2678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceContents___boxed(lean_object* v_stx_2679_){
_start:
{
lean_object* v_res_2680_; 
v_res_2680_ = l_Lean_Syntax_getAntiquotSpliceContents(v_stx_2679_);
lean_dec(v_stx_2679_);
return v_res_2680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceSuffix(lean_object* v_stx_2681_){
_start:
{
uint8_t v___x_2682_; 
v___x_2682_ = l_Lean_Syntax_isAntiquotSplice(v_stx_2681_);
if (v___x_2682_ == 0)
{
lean_object* v___x_2683_; lean_object* v___x_2684_; 
v___x_2683_ = lean_unsigned_to_nat(1u);
v___x_2684_ = l_Lean_Syntax_getArg(v_stx_2681_, v___x_2683_);
return v___x_2684_;
}
else
{
lean_object* v___x_2685_; lean_object* v___x_2686_; 
v___x_2685_ = lean_unsigned_to_nat(5u);
v___x_2686_ = l_Lean_Syntax_getArg(v_stx_2681_, v___x_2685_);
return v___x_2686_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSpliceSuffix___boxed(lean_object* v_stx_2687_){
_start:
{
lean_object* v_res_2688_; 
v_res_2688_ = l_Lean_Syntax_getAntiquotSpliceSuffix(v_stx_2687_);
lean_dec(v_stx_2687_);
return v_res_2688_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__3(void){
_start:
{
lean_object* v___x_2693_; lean_object* v___x_2694_; 
v___x_2693_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSpliceNode___closed__2));
v___x_2694_ = l_Lean_mkAtom(v___x_2693_);
return v___x_2694_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__5(void){
_start:
{
lean_object* v___x_2696_; lean_object* v___x_2697_; 
v___x_2696_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSpliceNode___closed__4));
v___x_2697_ = l_Lean_mkAtom(v___x_2696_);
return v___x_2697_;
}
}
static lean_object* _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__6(void){
_start:
{
lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; 
v___x_2698_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2699_ = lean_unsigned_to_nat(6u);
v___x_2700_ = lean_mk_empty_array_with_capacity(v___x_2699_);
v___x_2701_ = lean_array_push(v___x_2700_, v___x_2698_);
return v___x_2701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotSpliceNode(lean_object* v_kind_2702_, lean_object* v_contents_2703_, lean_object* v_suffix_2704_, lean_object* v_nesting_2705_){
_start:
{
lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v_nesting_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; 
v___x_2706_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotNode___closed__1, &l_Lean_Syntax_mkAntiquotNode___closed__1_once, _init_l_Lean_Syntax_mkAntiquotNode___closed__1);
v___x_2707_ = lean_mk_array(v_nesting_2705_, v___x_2706_);
v___x_2708_ = ((lean_object*)(l_Lean_Syntax_asNode___closed__2));
v___x_2709_ = lean_box(2);
v_nesting_2710_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_nesting_2710_, 0, v___x_2709_);
lean_ctor_set(v_nesting_2710_, 1, v___x_2708_);
lean_ctor_set(v_nesting_2710_, 2, v___x_2707_);
v___x_2711_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSpliceNode___closed__1));
v___x_2712_ = l_Lean_Name_append(v_kind_2702_, v___x_2711_);
v___x_2713_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotSpliceNode___closed__3, &l_Lean_Syntax_mkAntiquotSpliceNode___closed__3_once, _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__3);
v___x_2714_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2714_, 0, v___x_2709_);
lean_ctor_set(v___x_2714_, 1, v___x_2708_);
lean_ctor_set(v___x_2714_, 2, v_contents_2703_);
v___x_2715_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotSpliceNode___closed__5, &l_Lean_Syntax_mkAntiquotSpliceNode___closed__5_once, _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__5);
v___x_2716_ = l_Lean_mkAtom(v_suffix_2704_);
v___x_2717_ = lean_obj_once(&l_Lean_Syntax_mkAntiquotSpliceNode___closed__6, &l_Lean_Syntax_mkAntiquotSpliceNode___closed__6_once, _init_l_Lean_Syntax_mkAntiquotSpliceNode___closed__6);
v___x_2718_ = lean_array_push(v___x_2717_, v_nesting_2710_);
v___x_2719_ = lean_array_push(v___x_2718_, v___x_2713_);
v___x_2720_ = lean_array_push(v___x_2719_, v___x_2714_);
v___x_2721_ = lean_array_push(v___x_2720_, v___x_2715_);
v___x_2722_ = lean_array_push(v___x_2721_, v___x_2716_);
v___x_2723_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2723_, 0, v___x_2709_);
lean_ctor_set(v___x_2723_, 1, v___x_2712_);
lean_ctor_set(v___x_2723_, 2, v___x_2722_);
return v___x_2723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSuffixSplice_x3f(lean_object* v_x_2725_){
_start:
{
if (lean_obj_tag(v_x_2725_) == 1)
{
lean_object* v_kind_2726_; 
v_kind_2726_ = lean_ctor_get(v_x_2725_, 1);
if (lean_obj_tag(v_kind_2726_) == 1)
{
lean_object* v_pre_2727_; lean_object* v_str_2728_; lean_object* v___x_2729_; uint8_t v___x_2730_; 
v_pre_2727_ = lean_ctor_get(v_kind_2726_, 0);
v_str_2728_ = lean_ctor_get(v_kind_2726_, 1);
v___x_2729_ = ((lean_object*)(l_Lean_Syntax_antiquotSuffixSplice_x3f___closed__0));
v___x_2730_ = lean_string_dec_eq(v_str_2728_, v___x_2729_);
if (v___x_2730_ == 0)
{
lean_object* v___x_2731_; 
v___x_2731_ = lean_box(0);
return v___x_2731_;
}
else
{
lean_object* v___x_2732_; 
lean_inc(v_pre_2727_);
v___x_2732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2732_, 0, v_pre_2727_);
return v___x_2732_;
}
}
else
{
lean_object* v___x_2733_; 
v___x_2733_ = lean_box(0);
return v___x_2733_;
}
}
else
{
lean_object* v___x_2734_; 
v___x_2734_ = lean_box(0);
return v___x_2734_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_antiquotSuffixSplice_x3f___boxed(lean_object* v_x_2735_){
_start:
{
lean_object* v_res_2736_; 
v_res_2736_ = l_Lean_Syntax_antiquotSuffixSplice_x3f(v_x_2735_);
lean_dec(v_x_2735_);
return v_res_2736_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAntiquotSuffixSplice(lean_object* v_stx_2737_){
_start:
{
lean_object* v___x_2738_; 
v___x_2738_ = l_Lean_Syntax_antiquotSuffixSplice_x3f(v_stx_2737_);
if (!lean_is_scalar(v___x_2738_))
{
uint8_t v___x_2740_; 
lean_dec_ref_known(v___x_2738_, 1);
v___x_2740_ = 1;
return v___x_2740_;
}
else
{
uint8_t v___x_2739_; 
v___x_2739_ = 0;
return v___x_2739_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAntiquotSuffixSplice___boxed(lean_object* v_stx_2741_){
_start:
{
uint8_t v_res_2742_; lean_object* v_r_2743_; 
v_res_2742_ = l_Lean_Syntax_isAntiquotSuffixSplice(v_stx_2741_);
lean_dec(v_stx_2741_);
v_r_2743_ = lean_box(v_res_2742_);
return v_r_2743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSuffixSpliceInner(lean_object* v_stx_2744_){
_start:
{
lean_object* v___x_2745_; lean_object* v___x_2746_; 
v___x_2745_ = lean_unsigned_to_nat(0u);
v___x_2746_ = l_Lean_Syntax_getArg(v_stx_2744_, v___x_2745_);
return v___x_2746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_getAntiquotSuffixSpliceInner___boxed(lean_object* v_stx_2747_){
_start:
{
lean_object* v_res_2748_; 
v_res_2748_ = l_Lean_Syntax_getAntiquotSuffixSpliceInner(v_stx_2747_);
lean_dec(v_stx_2747_);
return v_res_2748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_mkAntiquotSuffixSpliceNode(lean_object* v_kind_2751_, lean_object* v_inner_2752_, lean_object* v_suffix_2753_){
_start:
{
lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; 
v___x_2754_ = ((lean_object*)(l_Lean_Syntax_mkAntiquotSuffixSpliceNode___closed__0));
v___x_2755_ = l_Lean_Name_append(v_kind_2751_, v___x_2754_);
v___x_2756_ = l_Lean_mkAtom(v_suffix_2753_);
v___x_2757_ = lean_unsigned_to_nat(2u);
v___x_2758_ = lean_mk_empty_array_with_capacity(v___x_2757_);
v___x_2759_ = lean_array_push(v___x_2758_, v_inner_2752_);
v___x_2760_ = lean_array_push(v___x_2759_, v___x_2756_);
v___x_2761_ = lean_box(2);
v___x_2762_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2762_, 0, v___x_2761_);
lean_ctor_set(v___x_2762_, 1, v___x_2755_);
lean_ctor_set(v___x_2762_, 2, v___x_2760_);
return v___x_2762_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isTokenAntiquot(lean_object* v_stx_2766_){
_start:
{
lean_object* v___x_2767_; uint8_t v___x_2768_; 
v___x_2767_ = ((lean_object*)(l_Lean_Syntax_isTokenAntiquot___closed__1));
v___x_2768_ = l_Lean_Syntax_isOfKind(v_stx_2766_, v___x_2767_);
return v___x_2768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isTokenAntiquot___boxed(lean_object* v_stx_2769_){
_start:
{
uint8_t v_res_2770_; lean_object* v_r_2771_; 
v_res_2770_ = l_Lean_Syntax_isTokenAntiquot(v_stx_2769_);
v_r_2771_ = lean_box(v_res_2770_);
return v_r_2771_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_isAnyAntiquot(lean_object* v_stx_2772_){
_start:
{
uint8_t v___x_2773_; 
v___x_2773_ = l_Lean_Syntax_isAntiquot(v_stx_2772_);
if (v___x_2773_ == 0)
{
uint8_t v___x_2774_; 
v___x_2774_ = l_Lean_Syntax_isAntiquotSplice(v_stx_2772_);
if (v___x_2774_ == 0)
{
uint8_t v___x_2775_; 
v___x_2775_ = l_Lean_Syntax_isAntiquotSuffixSplice(v_stx_2772_);
if (v___x_2775_ == 0)
{
uint8_t v___x_2776_; 
v___x_2776_ = l_Lean_Syntax_isTokenAntiquot(v_stx_2772_);
return v___x_2776_;
}
else
{
lean_dec(v_stx_2772_);
return v___x_2775_;
}
}
else
{
lean_dec(v_stx_2772_);
return v___x_2774_;
}
}
else
{
lean_dec(v_stx_2772_);
return v___x_2773_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_isAnyAntiquot___boxed(lean_object* v_stx_2777_){
_start:
{
uint8_t v_res_2778_; lean_object* v_r_2779_; 
v_res_2778_ = l_Lean_Syntax_isAnyAntiquot(v_stx_2777_);
v_r_2779_ = lean_box(v_res_2778_);
return v_r_2779_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(lean_object* v_upperBound_2783_, lean_object* v_stx_2784_, lean_object* v_visit_2785_, lean_object* v_stack_2786_, lean_object* v_accept_2787_, lean_object* v_a_2788_, lean_object* v_b_2789_){
_start:
{
lean_object* v_a_2791_; uint8_t v___x_2795_; 
v___x_2795_ = lean_nat_dec_lt(v_a_2788_, v_upperBound_2783_);
if (v___x_2795_ == 0)
{
lean_dec(v_a_2788_);
lean_dec_ref(v_accept_2787_);
lean_dec(v_stack_2786_);
lean_dec_ref(v_visit_2785_);
lean_dec(v_stx_2784_);
lean_inc_ref(v_b_2789_);
return v_b_2789_;
}
else
{
lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; uint8_t v___x_2800_; 
v___x_2796_ = lean_box(0);
v___x_2797_ = ((lean_object*)(l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go___closed__0));
v___x_2798_ = l_Lean_Syntax_getArg(v_stx_2784_, v_a_2788_);
lean_inc_ref(v_visit_2785_);
lean_inc(v___x_2798_);
v___x_2799_ = lean_apply_1(v_visit_2785_, v___x_2798_);
v___x_2800_ = lean_unbox(v___x_2799_);
if (v___x_2800_ == 0)
{
lean_dec(v___x_2798_);
v_a_2791_ = v___x_2797_;
goto v___jp_2790_;
}
else
{
lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; 
lean_inc(v_a_2788_);
lean_inc(v_stx_2784_);
v___x_2801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2801_, 0, v_stx_2784_);
lean_ctor_set(v___x_2801_, 1, v_a_2788_);
lean_inc(v_stack_2786_);
v___x_2802_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2802_, 0, v___x_2801_);
lean_ctor_set(v___x_2802_, 1, v_stack_2786_);
lean_inc_ref(v_accept_2787_);
lean_inc_ref(v_visit_2785_);
v___x_2803_ = l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go(v_visit_2785_, v_accept_2787_, v___x_2802_, v___x_2798_);
if (lean_obj_tag(v___x_2803_) == 1)
{
lean_object* v___x_2804_; lean_object* v___x_2805_; 
lean_dec(v_a_2788_);
lean_dec_ref(v_accept_2787_);
lean_dec(v_stack_2786_);
lean_dec_ref(v_visit_2785_);
lean_dec(v_stx_2784_);
v___x_2804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2804_, 0, v___x_2803_);
v___x_2805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2805_, 0, v___x_2804_);
lean_ctor_set(v___x_2805_, 1, v___x_2796_);
return v___x_2805_;
}
else
{
lean_dec(v___x_2803_);
v_a_2791_ = v___x_2797_;
goto v___jp_2790_;
}
}
}
v___jp_2790_:
{
lean_object* v___x_2792_; lean_object* v___x_2793_; 
v___x_2792_ = lean_unsigned_to_nat(1u);
v___x_2793_ = lean_nat_add(v_a_2788_, v___x_2792_);
lean_dec(v_a_2788_);
v_a_2788_ = v___x_2793_;
v_b_2789_ = v_a_2791_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go(lean_object* v_visit_2806_, lean_object* v_accept_2807_, lean_object* v_stack_2808_, lean_object* v_stx_2809_){
_start:
{
lean_object* v___x_2810_; uint8_t v___x_2811_; 
lean_inc_ref(v_accept_2807_);
lean_inc(v_stx_2809_);
v___x_2810_ = lean_apply_1(v_accept_2807_, v_stx_2809_);
v___x_2811_ = lean_unbox(v___x_2810_);
if (v___x_2811_ == 0)
{
lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v_fst_2817_; 
v___x_2812_ = l_Lean_Syntax_getNumArgs(v_stx_2809_);
v___x_2813_ = lean_unsigned_to_nat(0u);
v___x_2814_ = lean_box(0);
v___x_2815_ = ((lean_object*)(l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go___closed__0));
v___x_2816_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(v___x_2812_, v_stx_2809_, v_visit_2806_, v_stack_2808_, v_accept_2807_, v___x_2813_, v___x_2815_);
lean_dec(v___x_2812_);
v_fst_2817_ = lean_ctor_get(v___x_2816_, 0);
lean_inc(v_fst_2817_);
lean_dec_ref(v___x_2816_);
if (!lean_is_scalar(v_fst_2817_))
{
lean_object* v_val_2818_; 
v_val_2818_ = lean_ctor_get(v_fst_2817_, 0);
lean_inc(v_val_2818_);
lean_dec_ref_known(v_fst_2817_, 1);
return v_val_2818_;
}
else
{
return v___x_2814_;
}
}
else
{
lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; 
lean_dec_ref(v_accept_2807_);
lean_dec_ref(v_visit_2806_);
v___x_2819_ = lean_unsigned_to_nat(0u);
v___x_2820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2820_, 0, v_stx_2809_);
lean_ctor_set(v___x_2820_, 1, v___x_2819_);
v___x_2821_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2821_, 0, v___x_2820_);
lean_ctor_set(v___x_2821_, 1, v_stack_2808_);
v___x_2822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2822_, 0, v___x_2821_);
return v___x_2822_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg___boxed(lean_object* v_upperBound_2823_, lean_object* v_stx_2824_, lean_object* v_visit_2825_, lean_object* v_stack_2826_, lean_object* v_accept_2827_, lean_object* v_a_2828_, lean_object* v_b_2829_){
_start:
{
lean_object* v_res_2830_; 
v_res_2830_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(v_upperBound_2823_, v_stx_2824_, v_visit_2825_, v_stack_2826_, v_accept_2827_, v_a_2828_, v_b_2829_);
lean_dec_ref(v_b_2829_);
lean_dec(v_upperBound_2823_);
return v_res_2830_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0(lean_object* v_upperBound_2831_, lean_object* v_stx_2832_, lean_object* v_visit_2833_, lean_object* v_stack_2834_, lean_object* v_accept_2835_, lean_object* v_inst_2836_, lean_object* v_R_2837_, lean_object* v_a_2838_, lean_object* v_b_2839_, lean_object* v_c_2840_){
_start:
{
lean_object* v___x_2841_; 
v___x_2841_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___redArg(v_upperBound_2831_, v_stx_2832_, v_visit_2833_, v_stack_2834_, v_accept_2835_, v_a_2838_, v_b_2839_);
return v___x_2841_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0___boxed(lean_object* v_upperBound_2842_, lean_object* v_stx_2843_, lean_object* v_visit_2844_, lean_object* v_stack_2845_, lean_object* v_accept_2846_, lean_object* v_inst_2847_, lean_object* v_R_2848_, lean_object* v_a_2849_, lean_object* v_b_2850_, lean_object* v_c_2851_){
_start:
{
lean_object* v_res_2852_; 
v_res_2852_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go_spec__0(v_upperBound_2842_, v_stx_2843_, v_visit_2844_, v_stack_2845_, v_accept_2846_, v_inst_2847_, v_R_2848_, v_a_2849_, v_b_2850_, v_c_2851_);
lean_dec_ref(v_b_2850_);
lean_dec(v_upperBound_2842_);
return v_res_2852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_findStack_x3f(lean_object* v_root_2853_, lean_object* v_visit_2854_, lean_object* v_accept_2855_){
_start:
{
lean_object* v___x_2856_; uint8_t v___x_2857_; 
lean_inc_ref(v_visit_2854_);
lean_inc(v_root_2853_);
v___x_2856_ = lean_apply_1(v_visit_2854_, v_root_2853_);
v___x_2857_ = lean_unbox(v___x_2856_);
if (v___x_2857_ == 0)
{
lean_object* v___x_2858_; 
lean_dec_ref(v_accept_2855_);
lean_dec_ref(v_visit_2854_);
lean_dec(v_root_2853_);
v___x_2858_ = lean_box(0);
return v___x_2858_;
}
else
{
lean_object* v___x_2859_; lean_object* v___x_2860_; 
v___x_2859_ = lean_box(0);
v___x_2860_ = l___private_Lean_Syntax_0__Lean_Syntax_findStack_x3f_go(v_visit_2854_, v_accept_2855_, v___x_2859_, v_root_2853_);
return v___x_2860_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_Stack_matches___lam__0(uint8_t v___x_2861_, lean_object* v_x_2862_, lean_object* v_p_2863_){
_start:
{
if (!lean_is_scalar(v_p_2863_))
{
lean_object* v_fst_2864_; lean_object* v_val_2865_; uint8_t v___x_2866_; 
v_fst_2864_ = lean_ctor_get(v_x_2862_, 0);
lean_inc(v_fst_2864_);
lean_dec_ref(v_x_2862_);
v_val_2865_ = lean_ctor_get(v_p_2863_, 0);
v___x_2866_ = l_Lean_Syntax_isOfKind(v_fst_2864_, v_val_2865_);
return v___x_2866_;
}
else
{
lean_dec_ref(v_x_2862_);
return v___x_2861_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Stack_matches___lam__0___boxed(lean_object* v___x_2867_, lean_object* v_x_2868_, lean_object* v_p_2869_){
_start:
{
uint8_t v___x_123__boxed_2870_; uint8_t v_res_2871_; lean_object* v_r_2872_; 
v___x_123__boxed_2870_ = lean_unbox(v___x_2867_);
v_res_2871_ = l_Lean_Syntax_Stack_matches___lam__0(v___x_123__boxed_2870_, v_x_2868_, v_p_2869_);
lean_dec(v_p_2869_);
v_r_2872_ = lean_box(v_res_2871_);
return v_r_2872_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Lean_Syntax_Stack_matches_spec__0(lean_object* v_x_2873_){
_start:
{
if (!lean_is_scalar(v_x_2873_))
{
lean_object* v_head_2875_; uint8_t v___x_2876_; 
v_head_2875_ = lean_ctor_get(v_x_2873_, 0);
v___x_2876_ = lean_unbox(v_head_2875_);
if (v___x_2876_ == 0)
{
uint8_t v___x_2877_; 
v___x_2877_ = lean_unbox(v_head_2875_);
return v___x_2877_;
}
else
{
lean_object* v_tail_2878_; 
v_tail_2878_ = lean_ctor_get(v_x_2873_, 1);
v_x_2873_ = v_tail_2878_;
goto _start;
}
}
else
{
uint8_t v___x_2874_; 
v___x_2874_ = 1;
return v___x_2874_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Lean_Syntax_Stack_matches_spec__0___boxed(lean_object* v_x_2880_){
_start:
{
uint8_t v_res_2881_; lean_object* v_r_2882_; 
v_res_2881_ = l_List_all___at___00Lean_Syntax_Stack_matches_spec__0(v_x_2880_);
lean_dec(v_x_2880_);
v_r_2882_ = lean_box(v_res_2881_);
return v_r_2882_;
}
}
LEAN_EXPORT uint8_t l_Lean_Syntax_Stack_matches(lean_object* v_stack_2885_, lean_object* v_pattern_2886_){
_start:
{
lean_object* v___x_2887_; lean_object* v___x_2888_; uint8_t v___x_2889_; 
v___x_2887_ = l_List_lengthTR___redArg(v_pattern_2886_);
v___x_2888_ = l_List_lengthTR___redArg(v_stack_2885_);
v___x_2889_ = lean_nat_dec_le(v___x_2887_, v___x_2888_);
lean_dec(v___x_2888_);
lean_dec(v___x_2887_);
if (v___x_2889_ == 0)
{
lean_dec(v_pattern_2886_);
lean_dec(v_stack_2885_);
return v___x_2889_;
}
else
{
lean_object* v___x_2890_; lean_object* v___f_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; uint8_t v___x_2894_; 
v___x_2890_ = lean_box(v___x_2889_);
v___f_2891_ = lean_alloc_closure((void*)(l_Lean_Syntax_Stack_matches___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2891_, 0, v___x_2890_);
v___x_2892_ = ((lean_object*)(l_Lean_Syntax_Stack_matches___closed__0));
v___x_2893_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_box(0), lean_box(0), lean_box(0), v___f_2891_, v_stack_2885_, v_pattern_2886_, v___x_2892_);
v___x_2894_ = l_List_all___at___00Lean_Syntax_Stack_matches_spec__0(v___x_2893_);
lean_dec(v___x_2893_);
return v___x_2894_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_Stack_matches___boxed(lean_object* v_stack_2895_, lean_object* v_pattern_2896_){
_start:
{
uint8_t v_res_2897_; lean_object* v_r_2898_; 
v_res_2897_ = l_Lean_Syntax_Stack_matches(v_stack_2895_, v_pattern_2896_);
v_r_2898_ = lean_box(v_res_2897_);
return v_r_2898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_addTrailing_x3f(lean_object* v_stx_2899_, lean_object* v_trailing_2900_){
_start:
{
lean_object* v___x_2901_; 
v___x_2901_ = l_Lean_Syntax_getTailInfo_x3f(v_stx_2899_);
if (lean_obj_tag(v___x_2901_) == 1)
{
lean_object* v_val_2902_; lean_object* v___x_2904_; uint8_t v_isShared_2905_; uint8_t v_isSharedCheck_2937_; 
v_val_2902_ = lean_ctor_get(v___x_2901_, 0);
v_isSharedCheck_2937_ = !lean_is_exclusive(v___x_2901_);
if (v_isSharedCheck_2937_ == 0)
{
v___x_2904_ = v___x_2901_;
v_isShared_2905_ = v_isSharedCheck_2937_;
goto v_resetjp_2903_;
}
else
{
lean_inc(v_val_2902_);
lean_dec(v___x_2901_);
v___x_2904_ = lean_box(0);
v_isShared_2905_ = v_isSharedCheck_2937_;
goto v_resetjp_2903_;
}
v_resetjp_2903_:
{
if (lean_obj_tag(v_val_2902_) == 0)
{
lean_object* v_trailing_2906_; lean_object* v_leading_2907_; lean_object* v_pos_2908_; lean_object* v_endPos_2909_; lean_object* v___x_2911_; uint8_t v_isShared_2912_; uint8_t v_isSharedCheck_2935_; 
v_trailing_2906_ = lean_ctor_get(v_val_2902_, 2);
v_leading_2907_ = lean_ctor_get(v_val_2902_, 0);
v_pos_2908_ = lean_ctor_get(v_val_2902_, 1);
v_endPos_2909_ = lean_ctor_get(v_val_2902_, 3);
v_isSharedCheck_2935_ = !lean_is_exclusive(v_val_2902_);
if (v_isSharedCheck_2935_ == 0)
{
v___x_2911_ = v_val_2902_;
v_isShared_2912_ = v_isSharedCheck_2935_;
goto v_resetjp_2910_;
}
else
{
lean_inc(v_endPos_2909_);
lean_inc(v_trailing_2906_);
lean_inc(v_pos_2908_);
lean_inc(v_leading_2907_);
lean_dec(v_val_2902_);
v___x_2911_ = lean_box(0);
v_isShared_2912_ = v_isSharedCheck_2935_;
goto v_resetjp_2910_;
}
v_resetjp_2910_:
{
lean_object* v_str_2913_; lean_object* v_startPos_2914_; lean_object* v_stopPos_2915_; lean_object* v_startPos_2916_; lean_object* v_stopPos_2917_; lean_object* v___x_2919_; uint8_t v_isShared_2920_; uint8_t v_isSharedCheck_2933_; 
v_str_2913_ = lean_ctor_get(v_trailing_2906_, 0);
lean_inc_ref(v_str_2913_);
v_startPos_2914_ = lean_ctor_get(v_trailing_2906_, 1);
lean_inc(v_startPos_2914_);
v_stopPos_2915_ = lean_ctor_get(v_trailing_2906_, 2);
lean_inc(v_stopPos_2915_);
lean_dec_ref(v_trailing_2906_);
v_startPos_2916_ = lean_ctor_get(v_trailing_2900_, 1);
v_stopPos_2917_ = lean_ctor_get(v_trailing_2900_, 2);
v_isSharedCheck_2933_ = !lean_is_exclusive(v_trailing_2900_);
if (v_isSharedCheck_2933_ == 0)
{
lean_object* v_unused_2934_; 
v_unused_2934_ = lean_ctor_get(v_trailing_2900_, 0);
lean_dec(v_unused_2934_);
v___x_2919_ = v_trailing_2900_;
v_isShared_2920_ = v_isSharedCheck_2933_;
goto v_resetjp_2918_;
}
else
{
lean_inc(v_stopPos_2917_);
lean_inc(v_startPos_2916_);
lean_dec(v_trailing_2900_);
v___x_2919_ = lean_box(0);
v_isShared_2920_ = v_isSharedCheck_2933_;
goto v_resetjp_2918_;
}
v_resetjp_2918_:
{
uint8_t v_decide_2921_; 
v_decide_2921_ = lean_nat_dec_eq(v_stopPos_2915_, v_startPos_2916_);
lean_dec(v_startPos_2916_);
lean_dec(v_stopPos_2915_);
if (v_decide_2921_ == 0)
{
lean_object* v___x_2922_; 
lean_del_object(v___x_2919_);
lean_dec(v_stopPos_2917_);
lean_dec(v_startPos_2914_);
lean_dec_ref(v_str_2913_);
lean_del_object(v___x_2911_);
lean_dec(v_endPos_2909_);
lean_dec(v_pos_2908_);
lean_dec_ref(v_leading_2907_);
lean_del_object(v___x_2904_);
lean_dec(v_stx_2899_);
v___x_2922_ = lean_box(0);
return v___x_2922_;
}
else
{
lean_object* v_trailing_2924_; 
if (v_isShared_2920_ == 0)
{
lean_ctor_set(v___x_2919_, 1, v_startPos_2914_);
lean_ctor_set(v___x_2919_, 0, v_str_2913_);
v_trailing_2924_ = v___x_2919_;
goto v_reusejp_2923_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v_str_2913_);
lean_ctor_set(v_reuseFailAlloc_2932_, 1, v_startPos_2914_);
lean_ctor_set(v_reuseFailAlloc_2932_, 2, v_stopPos_2917_);
v_trailing_2924_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2923_;
}
v_reusejp_2923_:
{
lean_object* v___x_2926_; 
if (v_isShared_2912_ == 0)
{
lean_ctor_set(v___x_2911_, 2, v_trailing_2924_);
v___x_2926_ = v___x_2911_;
goto v_reusejp_2925_;
}
else
{
lean_object* v_reuseFailAlloc_2931_; 
v_reuseFailAlloc_2931_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2931_, 0, v_leading_2907_);
lean_ctor_set(v_reuseFailAlloc_2931_, 1, v_pos_2908_);
lean_ctor_set(v_reuseFailAlloc_2931_, 2, v_trailing_2924_);
lean_ctor_set(v_reuseFailAlloc_2931_, 3, v_endPos_2909_);
v___x_2926_ = v_reuseFailAlloc_2931_;
goto v_reusejp_2925_;
}
v_reusejp_2925_:
{
lean_object* v___x_2927_; lean_object* v___x_2929_; 
v___x_2927_ = l_Lean_Syntax_setTailInfo(v_stx_2899_, v___x_2926_);
if (v_isShared_2905_ == 0)
{
lean_ctor_set(v___x_2904_, 0, v___x_2927_);
v___x_2929_ = v___x_2904_;
goto v_reusejp_2928_;
}
else
{
lean_object* v_reuseFailAlloc_2930_; 
v_reuseFailAlloc_2930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2930_, 0, v___x_2927_);
v___x_2929_ = v_reuseFailAlloc_2930_;
goto v_reusejp_2928_;
}
v_reusejp_2928_:
{
return v___x_2929_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2936_; 
lean_del_object(v___x_2904_);
lean_dec(v_val_2902_);
lean_dec_ref(v_trailing_2900_);
lean_dec(v_stx_2899_);
v___x_2936_ = lean_box(0);
return v___x_2936_;
}
}
}
else
{
lean_object* v___x_2938_; 
lean_dec(v___x_2901_);
lean_dec_ref(v_trailing_2900_);
lean_dec(v_stx_2899_);
v___x_2938_ = lean_box(0);
return v___x_2938_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_addTrailing(lean_object* v_stx_2939_, lean_object* v_trailing_2940_){
_start:
{
lean_object* v___x_2941_; 
lean_inc(v_stx_2939_);
v___x_2941_ = l_Lean_Syntax_addTrailing_x3f(v_stx_2939_, v_trailing_2940_);
if (!lean_is_scalar(v___x_2941_))
{
lean_object* v_val_2942_; 
lean_dec(v_stx_2939_);
v_val_2942_ = lean_ctor_get(v___x_2941_, 0);
lean_inc(v_val_2942_);
lean_dec_ref_known(v___x_2941_, 1);
return v_val_2942_;
}
else
{
return v_stx_2939_;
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
