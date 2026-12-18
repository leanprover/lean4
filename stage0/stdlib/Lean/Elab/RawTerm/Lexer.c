// Lean compiler output
// Module: Lean.Elab.RawTerm.Lexer
// Imports: public import Init.Data.ByteArray.Basic public import Init.Meta.Defs public import Init.Data.String.PosRaw import Init.While import Init.Data.String.Basic import Init.Data.String.Search import Init.Data.ToString.Macro import Init.Data.List.Impl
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
lean_object* l_ByteArray_extract(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_validate_utf8(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_string_from_utf8_unchecked(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t l_Lean_isLetterLike(uint32_t);
uint8_t l_Lean_isSubScriptAlnum(uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_uint8_to_nat(uint8_t);
lean_object* lean_nat_land(lean_object*, lean_object*);
lean_object* lean_nat_lor(lean_object*, lean_object*);
uint32_t l_Char_ofNat(lean_object*);
lean_object* lean_nat_shiftl(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_byte_array_fget(lean_object*, lean_object*);
uint8_t lean_uint8_dec_lt(uint8_t, uint8_t);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_toNatImpl_x21(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
uint8_t lean_uint8_of_nat(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
extern lean_object* l_ByteArray_empty;
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_byteAt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_byteAt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeAt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeAt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isDigitB(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isDigitB___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isIdFirst(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isIdFirst___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isIdRest(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isIdRest___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEol(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEol___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEnd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEnd___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_skipWs___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_skipWs___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_skipWs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_skipWs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_rest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_rest___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_digits(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_digits___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanComponent(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanComponent___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanName_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanName_loop___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanName___boxed(lean_object*, lean_object*);
static const lean_string_object l_panic___at___00Lean_Elab_RawTerm_substr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_panic___at___00Lean_Elab_RawTerm_substr_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_Elab_RawTerm_substr_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_RawTerm_substr_spec__0(lean_object*);
static const lean_string_object l_Lean_Elab_RawTerm_substr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Init.Data.String.Basic"};
static const lean_object* l_Lean_Elab_RawTerm_substr___closed__0 = (const lean_object*)&l_Lean_Elab_RawTerm_substr___closed__0_value;
static const lean_string_object l_Lean_Elab_RawTerm_substr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "String.fromUTF8!"};
static const lean_object* l_Lean_Elab_RawTerm_substr___closed__1 = (const lean_object*)&l_Lean_Elab_RawTerm_substr___closed__1_value;
static const lean_string_object l_Lean_Elab_RawTerm_substr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid UTF-8 string"};
static const lean_object* l_Lean_Elab_RawTerm_substr___closed__2 = (const lean_object*)&l_Lean_Elab_RawTerm_substr___closed__2_value;
static lean_once_cell_t l_Lean_Elab_RawTerm_substr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_RawTerm_substr___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_substr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_substr___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_mkNameOf_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_mkNameOf_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_mkNameOf(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_mkNameOf___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_isTokAtFrom_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_isTokAtFrom_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isTokAtFrom(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isTokAtFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isTokAt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isTokAt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isKwAt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isKwAt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isUnderscoreAt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isUnderscoreAt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanNameAt_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanNameAt_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_metaNameAt_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_metaNameAt_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_paren_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_paren_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_paren_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_paren_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_brace_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_brace_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_brace_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_brace_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_bracket_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_bracket_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_bracket_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_bracket_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_strict_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_strict_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_strict_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_strict_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__0 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__0_value;
static const lean_string_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__1 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__1_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__0_value),((lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__1_value)}};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__2 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__2_value;
static const lean_string_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__3 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__3_value;
static const lean_string_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__4 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__4_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__3_value),((lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__4_value)}};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__5 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__5_value;
static const lean_string_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__6 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__6_value;
static const lean_string_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__7 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__7_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__6_value),((lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__7_value)}};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__8 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__8_value;
static const lean_string_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⦃"};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__9 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__9_value;
static const lean_string_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⦄"};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__10 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__10_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__9_value),((lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__10_value)}};
static const lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__11 = (const lean_object*)&l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___boxed(lean_object*);
static const lean_ctor_object l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__0 = (const lean_object*)&l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__1 = (const lean_object*)&l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__2 = (const lean_object*)&l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__2_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__3 = (const lean_object*)&l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_binderBracketAt_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_binderBracketAt_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_hexDigit_x3f(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_hexDigit_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeEscape___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeEscape___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_RawTerm_decodeEscape_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_RawTerm_decodeEscape_spec__1___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0___closed__0;
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_RawTerm_decodeEscape___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "invalid escape sequence: `"};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__0 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__0_value;
static const lean_string_object l_Lean_Elab_RawTerm_decodeEscape___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "` is not a Unicode scalar value"};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__1 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__1_value;
static const lean_string_object l_Lean_Elab_RawTerm_decodeEscape___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 73, .m_capacity = 73, .m_length = 72, .m_data = "invalid escape sequence: `\\x` must be followed by two hexadecimal digits"};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__2 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__2_value;
static const lean_string_object l_Lean_Elab_RawTerm_decodeEscape___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "invalid escape sequence, expected one of `\\n`, `\\t`, `\\r`, `\\\\`, `\\\"`, `\\'`, `\\xHH`"};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__3 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__3_value;
static const lean_string_object l_Lean_Elab_RawTerm_decodeEscape___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ", `\\uHHHH`"};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__4 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__4_value;
static const lean_string_object l_Lean_Elab_RawTerm_decodeEscape___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "invalid escape sequence: byte array literals have no `\\u` escapes, use `\\x`"};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__5 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__5_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_decodeEscape___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__6 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__6_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_decodeEscape___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__6_value)}};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__7 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__7_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_decodeEscape___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__7_value)}};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__8 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__8_value;
static const lean_ctor_object l_Lean_Elab_RawTerm_decodeEscape___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__8_value)}};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__9 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__9_value;
static const lean_array_object l_Lean_Elab_RawTerm_decodeEscape___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__10 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__10_value;
static const lean_string_object l_Lean_Elab_RawTerm_decodeEscape___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "invalid escape sequence: `\\u` must be followed by four hexadecimal digits"};
static const lean_object* l_Lean_Elab_RawTerm_decodeEscape___closed__11 = (const lean_object*)&l_Lean_Elab_RawTerm_decodeEscape___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeEscape(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeEscape___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unterminated string literal"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 97, .m_capacity = 97, .m_length = 92, .m_data = "the raw term ends at the first `⟧`, also inside string literals; write `⟧` as `\\u27e7` there"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__1_value)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanStrLit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanStrLit___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "non-ASCII character in byte array literal, use `\\x` escapes"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "unterminated byte array literal"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanByteArrayLit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanByteArrayLit___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_byteAt(lean_object* v_inp_1_, lean_object* v_i_2_){
_start:
{
lean_object* v___x_3_; uint8_t v___x_4_; 
v___x_3_ = lean_byte_array_size(v_inp_1_);
v___x_4_ = lean_nat_dec_lt(v_i_2_, v___x_3_);
if (v___x_4_ == 0)
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
else
{
uint8_t v___x_6_; 
v___x_6_ = lean_byte_array_fget(v_inp_1_, v_i_2_);
return v___x_6_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_byteAt___boxed(lean_object* v_inp_7_, lean_object* v_i_8_){
_start:
{
uint8_t v_res_9_; lean_object* v_r_10_; 
v_res_9_ = l_Lean_Elab_RawTerm_byteAt(v_inp_7_, v_i_8_);
lean_dec(v_i_8_);
lean_dec_ref(v_inp_7_);
v_r_10_ = lean_box(v_res_9_);
return v_r_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeAt(lean_object* v_inp_11_, lean_object* v_i_12_){
_start:
{
lean_object* v___y_14_; lean_object* v___y_15_; uint8_t v___y_16_; lean_object* v___y_25_; lean_object* v___y_26_; uint8_t v___y_27_; lean_object* v___y_40_; uint8_t v___y_41_; lean_object* v___y_55_; lean_object* v___y_56_; uint8_t v___y_57_; lean_object* v___y_66_; uint8_t v___y_67_; lean_object* v___y_81_; uint8_t v___y_82_; uint8_t v___y_92_; lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_137_ = lean_byte_array_size(v_inp_11_);
v___x_138_ = lean_nat_dec_lt(v_i_12_, v___x_137_);
if (v___x_138_ == 0)
{
uint8_t v___x_139_; 
v___x_139_ = 0;
v___y_92_ = v___x_139_;
goto v___jp_91_;
}
else
{
uint8_t v___x_140_; 
v___x_140_ = lean_byte_array_fget(v_inp_11_, v_i_12_);
v___y_92_ = v___x_140_;
goto v___jp_91_;
}
v___jp_13_:
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v_c_19_; uint32_t v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_17_ = lean_uint8_to_nat(v___y_16_);
v___x_18_ = lean_nat_land(v___x_17_, v___y_15_);
v_c_19_ = lean_nat_lor(v___y_14_, v___x_18_);
lean_dec(v___x_18_);
lean_dec(v___y_14_);
v___x_20_ = l_Char_ofNat(v_c_19_);
lean_dec(v_c_19_);
v___x_21_ = lean_unsigned_to_nat(4u);
v___x_22_ = lean_box_uint32(v___x_20_);
v___x_23_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_23_, 0, v___x_22_);
lean_ctor_set(v___x_23_, 1, v___x_21_);
return v___x_23_;
}
v___jp_24_:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; uint8_t v___x_36_; 
v___x_28_ = lean_uint8_to_nat(v___y_27_);
v___x_29_ = lean_nat_land(v___x_28_, v___y_25_);
v___x_30_ = lean_unsigned_to_nat(6u);
v___x_31_ = lean_nat_shiftl(v___x_29_, v___x_30_);
lean_dec(v___x_29_);
v___x_32_ = lean_nat_lor(v___y_26_, v___x_31_);
lean_dec(v___x_31_);
lean_dec(v___y_26_);
v___x_33_ = lean_unsigned_to_nat(3u);
v___x_34_ = lean_nat_add(v_i_12_, v___x_33_);
v___x_35_ = lean_byte_array_size(v_inp_11_);
v___x_36_ = lean_nat_dec_lt(v___x_34_, v___x_35_);
if (v___x_36_ == 0)
{
uint8_t v___x_37_; 
lean_dec(v___x_34_);
v___x_37_ = 0;
v___y_14_ = v___x_32_;
v___y_15_ = v___y_25_;
v___y_16_ = v___x_37_;
goto v___jp_13_;
}
else
{
uint8_t v___x_38_; 
v___x_38_ = lean_byte_array_fget(v_inp_11_, v___x_34_);
lean_dec(v___x_34_);
v___y_14_ = v___x_32_;
v___y_15_ = v___y_25_;
v___y_16_ = v___x_38_;
goto v___jp_13_;
}
}
v___jp_39_:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; uint8_t v___x_51_; 
v___x_42_ = lean_uint8_to_nat(v___y_41_);
v___x_43_ = lean_unsigned_to_nat(63u);
v___x_44_ = lean_nat_land(v___x_42_, v___x_43_);
v___x_45_ = lean_unsigned_to_nat(12u);
v___x_46_ = lean_nat_shiftl(v___x_44_, v___x_45_);
lean_dec(v___x_44_);
v___x_47_ = lean_nat_lor(v___y_40_, v___x_46_);
lean_dec(v___x_46_);
lean_dec(v___y_40_);
v___x_48_ = lean_unsigned_to_nat(2u);
v___x_49_ = lean_nat_add(v_i_12_, v___x_48_);
v___x_50_ = lean_byte_array_size(v_inp_11_);
v___x_51_ = lean_nat_dec_lt(v___x_49_, v___x_50_);
if (v___x_51_ == 0)
{
uint8_t v___x_52_; 
lean_dec(v___x_49_);
v___x_52_ = 0;
v___y_25_ = v___x_43_;
v___y_26_ = v___x_47_;
v___y_27_ = v___x_52_;
goto v___jp_24_;
}
else
{
uint8_t v___x_53_; 
v___x_53_ = lean_byte_array_fget(v_inp_11_, v___x_49_);
lean_dec(v___x_49_);
v___y_25_ = v___x_43_;
v___y_26_ = v___x_47_;
v___y_27_ = v___x_53_;
goto v___jp_24_;
}
}
v___jp_54_:
{
lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v_c_60_; uint32_t v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_58_ = lean_uint8_to_nat(v___y_57_);
v___x_59_ = lean_nat_land(v___x_58_, v___y_55_);
v_c_60_ = lean_nat_lor(v___y_56_, v___x_59_);
lean_dec(v___x_59_);
lean_dec(v___y_56_);
v___x_61_ = l_Char_ofNat(v_c_60_);
lean_dec(v_c_60_);
v___x_62_ = lean_unsigned_to_nat(3u);
v___x_63_ = lean_box_uint32(v___x_61_);
v___x_64_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
lean_ctor_set(v___x_64_, 1, v___x_62_);
return v___x_64_;
}
v___jp_65_:
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; uint8_t v___x_77_; 
v___x_68_ = lean_uint8_to_nat(v___y_67_);
v___x_69_ = lean_unsigned_to_nat(63u);
v___x_70_ = lean_nat_land(v___x_68_, v___x_69_);
v___x_71_ = lean_unsigned_to_nat(6u);
v___x_72_ = lean_nat_shiftl(v___x_70_, v___x_71_);
lean_dec(v___x_70_);
v___x_73_ = lean_nat_lor(v___y_66_, v___x_72_);
lean_dec(v___x_72_);
lean_dec(v___y_66_);
v___x_74_ = lean_unsigned_to_nat(2u);
v___x_75_ = lean_nat_add(v_i_12_, v___x_74_);
v___x_76_ = lean_byte_array_size(v_inp_11_);
v___x_77_ = lean_nat_dec_lt(v___x_75_, v___x_76_);
if (v___x_77_ == 0)
{
uint8_t v___x_78_; 
lean_dec(v___x_75_);
v___x_78_ = 0;
v___y_55_ = v___x_69_;
v___y_56_ = v___x_73_;
v___y_57_ = v___x_78_;
goto v___jp_54_;
}
else
{
uint8_t v___x_79_; 
v___x_79_ = lean_byte_array_fget(v_inp_11_, v___x_75_);
lean_dec(v___x_75_);
v___y_55_ = v___x_69_;
v___y_56_ = v___x_73_;
v___y_57_ = v___x_79_;
goto v___jp_54_;
}
}
v___jp_80_:
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v_c_86_; uint32_t v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_83_ = lean_uint8_to_nat(v___y_82_);
v___x_84_ = lean_unsigned_to_nat(63u);
v___x_85_ = lean_nat_land(v___x_83_, v___x_84_);
v_c_86_ = lean_nat_lor(v___y_81_, v___x_85_);
lean_dec(v___x_85_);
lean_dec(v___y_81_);
v___x_87_ = l_Char_ofNat(v_c_86_);
lean_dec(v_c_86_);
v___x_88_ = lean_unsigned_to_nat(2u);
v___x_89_ = lean_box_uint32(v___x_87_);
v___x_90_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
lean_ctor_set(v___x_90_, 1, v___x_88_);
return v___x_90_;
}
v___jp_91_:
{
uint8_t v___x_93_; uint8_t v___x_94_; 
v___x_93_ = 128;
v___x_94_ = lean_uint8_dec_lt(v___y_92_, v___x_93_);
if (v___x_94_ == 0)
{
uint8_t v___x_95_; uint8_t v___x_96_; 
v___x_95_ = 224;
v___x_96_ = lean_uint8_dec_lt(v___y_92_, v___x_95_);
if (v___x_96_ == 0)
{
uint8_t v___x_97_; uint8_t v___x_98_; 
v___x_97_ = 240;
v___x_98_ = lean_uint8_dec_lt(v___y_92_, v___x_97_);
if (v___x_98_ == 0)
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v___x_107_; 
v___x_99_ = lean_uint8_to_nat(v___y_92_);
v___x_100_ = lean_unsigned_to_nat(7u);
v___x_101_ = lean_nat_land(v___x_99_, v___x_100_);
v___x_102_ = lean_unsigned_to_nat(18u);
v___x_103_ = lean_nat_shiftl(v___x_101_, v___x_102_);
lean_dec(v___x_101_);
v___x_104_ = lean_unsigned_to_nat(1u);
v___x_105_ = lean_nat_add(v_i_12_, v___x_104_);
v___x_106_ = lean_byte_array_size(v_inp_11_);
v___x_107_ = lean_nat_dec_lt(v___x_105_, v___x_106_);
if (v___x_107_ == 0)
{
uint8_t v___x_108_; 
lean_dec(v___x_105_);
v___x_108_ = 0;
v___y_40_ = v___x_103_;
v___y_41_ = v___x_108_;
goto v___jp_39_;
}
else
{
uint8_t v___x_109_; 
v___x_109_ = lean_byte_array_fget(v_inp_11_, v___x_105_);
lean_dec(v___x_105_);
v___y_40_ = v___x_103_;
v___y_41_ = v___x_109_;
goto v___jp_39_;
}
}
else
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; 
v___x_110_ = lean_uint8_to_nat(v___y_92_);
v___x_111_ = lean_unsigned_to_nat(15u);
v___x_112_ = lean_nat_land(v___x_110_, v___x_111_);
v___x_113_ = lean_unsigned_to_nat(12u);
v___x_114_ = lean_nat_shiftl(v___x_112_, v___x_113_);
lean_dec(v___x_112_);
v___x_115_ = lean_unsigned_to_nat(1u);
v___x_116_ = lean_nat_add(v_i_12_, v___x_115_);
v___x_117_ = lean_byte_array_size(v_inp_11_);
v___x_118_ = lean_nat_dec_lt(v___x_116_, v___x_117_);
if (v___x_118_ == 0)
{
uint8_t v___x_119_; 
lean_dec(v___x_116_);
v___x_119_ = 0;
v___y_66_ = v___x_114_;
v___y_67_ = v___x_119_;
goto v___jp_65_;
}
else
{
uint8_t v___x_120_; 
v___x_120_ = lean_byte_array_fget(v_inp_11_, v___x_116_);
lean_dec(v___x_116_);
v___y_66_ = v___x_114_;
v___y_67_ = v___x_120_;
goto v___jp_65_;
}
}
}
else
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_121_ = lean_uint8_to_nat(v___y_92_);
v___x_122_ = lean_unsigned_to_nat(31u);
v___x_123_ = lean_nat_land(v___x_121_, v___x_122_);
v___x_124_ = lean_unsigned_to_nat(6u);
v___x_125_ = lean_nat_shiftl(v___x_123_, v___x_124_);
lean_dec(v___x_123_);
v___x_126_ = lean_unsigned_to_nat(1u);
v___x_127_ = lean_nat_add(v_i_12_, v___x_126_);
v___x_128_ = lean_byte_array_size(v_inp_11_);
v___x_129_ = lean_nat_dec_lt(v___x_127_, v___x_128_);
if (v___x_129_ == 0)
{
uint8_t v___x_130_; 
lean_dec(v___x_127_);
v___x_130_ = 0;
v___y_81_ = v___x_125_;
v___y_82_ = v___x_130_;
goto v___jp_80_;
}
else
{
uint8_t v___x_131_; 
v___x_131_ = lean_byte_array_fget(v_inp_11_, v___x_127_);
lean_dec(v___x_127_);
v___y_81_ = v___x_125_;
v___y_82_ = v___x_131_;
goto v___jp_80_;
}
}
}
else
{
lean_object* v___x_132_; uint32_t v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_132_ = lean_uint8_to_nat(v___y_92_);
v___x_133_ = l_Char_ofNat(v___x_132_);
v___x_134_ = lean_unsigned_to_nat(1u);
v___x_135_ = lean_box_uint32(v___x_133_);
v___x_136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_136_, 0, v___x_135_);
lean_ctor_set(v___x_136_, 1, v___x_134_);
return v___x_136_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeAt___boxed(lean_object* v_inp_141_, lean_object* v_i_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_Lean_Elab_RawTerm_decodeAt(v_inp_141_, v_i_142_);
lean_dec(v_i_142_);
lean_dec_ref(v_inp_141_);
return v_res_143_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isDigitB(uint8_t v_b_144_){
_start:
{
uint8_t v___x_145_; uint8_t v___x_146_; 
v___x_145_ = 48;
v___x_146_ = lean_uint8_dec_le(v___x_145_, v_b_144_);
if (v___x_146_ == 0)
{
return v___x_146_;
}
else
{
uint8_t v___x_147_; uint8_t v___x_148_; 
v___x_147_ = 57;
v___x_148_ = lean_uint8_dec_le(v_b_144_, v___x_147_);
return v___x_148_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isDigitB___boxed(lean_object* v_b_149_){
_start:
{
uint8_t v_b_boxed_150_; uint8_t v_res_151_; lean_object* v_r_152_; 
v_b_boxed_150_ = lean_unbox(v_b_149_);
v_res_151_ = l_Lean_Elab_RawTerm_isDigitB(v_b_boxed_150_);
v_r_152_ = lean_box(v_res_151_);
return v_r_152_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isIdFirst(uint32_t v_c_153_){
_start:
{
uint32_t v___x_163_; uint8_t v___x_164_; 
v___x_163_ = 65;
v___x_164_ = lean_uint32_dec_le(v___x_163_, v_c_153_);
if (v___x_164_ == 0)
{
goto v___jp_158_;
}
else
{
uint32_t v___x_165_; uint8_t v___x_166_; 
v___x_165_ = 90;
v___x_166_ = lean_uint32_dec_le(v_c_153_, v___x_165_);
if (v___x_166_ == 0)
{
goto v___jp_158_;
}
else
{
return v___x_166_;
}
}
v___jp_154_:
{
uint32_t v___x_155_; uint8_t v___x_156_; 
v___x_155_ = 95;
v___x_156_ = lean_uint32_dec_eq(v_c_153_, v___x_155_);
if (v___x_156_ == 0)
{
uint8_t v___x_157_; 
v___x_157_ = l_Lean_isLetterLike(v_c_153_);
return v___x_157_;
}
else
{
return v___x_156_;
}
}
v___jp_158_:
{
uint32_t v___x_159_; uint8_t v___x_160_; 
v___x_159_ = 97;
v___x_160_ = lean_uint32_dec_le(v___x_159_, v_c_153_);
if (v___x_160_ == 0)
{
goto v___jp_154_;
}
else
{
uint32_t v___x_161_; uint8_t v___x_162_; 
v___x_161_ = 122;
v___x_162_ = lean_uint32_dec_le(v_c_153_, v___x_161_);
if (v___x_162_ == 0)
{
goto v___jp_154_;
}
else
{
return v___x_162_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isIdFirst___boxed(lean_object* v_c_167_){
_start:
{
uint32_t v_c_boxed_168_; uint8_t v_res_169_; lean_object* v_r_170_; 
v_c_boxed_168_ = lean_unbox_uint32(v_c_167_);
lean_dec(v_c_167_);
v_res_169_ = l_Lean_Elab_RawTerm_isIdFirst(v_c_boxed_168_);
v_r_170_ = lean_box(v_res_169_);
return v_r_170_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isIdRest(uint32_t v_c_171_){
_start:
{
uint32_t v___x_193_; uint8_t v___x_194_; 
v___x_193_ = 65;
v___x_194_ = lean_uint32_dec_le(v___x_193_, v_c_171_);
if (v___x_194_ == 0)
{
goto v___jp_188_;
}
else
{
uint32_t v___x_195_; uint8_t v___x_196_; 
v___x_195_ = 90;
v___x_196_ = lean_uint32_dec_le(v_c_171_, v___x_195_);
if (v___x_196_ == 0)
{
goto v___jp_188_;
}
else
{
return v___x_196_;
}
}
v___jp_172_:
{
uint32_t v___x_173_; uint8_t v___x_174_; 
v___x_173_ = 95;
v___x_174_ = lean_uint32_dec_eq(v_c_171_, v___x_173_);
if (v___x_174_ == 0)
{
uint32_t v___x_175_; uint8_t v___x_176_; 
v___x_175_ = 39;
v___x_176_ = lean_uint32_dec_eq(v_c_171_, v___x_175_);
if (v___x_176_ == 0)
{
uint32_t v___x_177_; uint8_t v___x_178_; 
v___x_177_ = 33;
v___x_178_ = lean_uint32_dec_eq(v_c_171_, v___x_177_);
if (v___x_178_ == 0)
{
uint32_t v___x_179_; uint8_t v___x_180_; 
v___x_179_ = 63;
v___x_180_ = lean_uint32_dec_eq(v_c_171_, v___x_179_);
if (v___x_180_ == 0)
{
uint8_t v___x_181_; 
v___x_181_ = l_Lean_isLetterLike(v_c_171_);
if (v___x_181_ == 0)
{
uint8_t v___x_182_; 
v___x_182_ = l_Lean_isSubScriptAlnum(v_c_171_);
return v___x_182_;
}
else
{
return v___x_181_;
}
}
else
{
return v___x_180_;
}
}
else
{
return v___x_178_;
}
}
else
{
return v___x_176_;
}
}
else
{
return v___x_174_;
}
}
v___jp_183_:
{
uint32_t v___x_184_; uint8_t v___x_185_; 
v___x_184_ = 48;
v___x_185_ = lean_uint32_dec_le(v___x_184_, v_c_171_);
if (v___x_185_ == 0)
{
goto v___jp_172_;
}
else
{
uint32_t v___x_186_; uint8_t v___x_187_; 
v___x_186_ = 57;
v___x_187_ = lean_uint32_dec_le(v_c_171_, v___x_186_);
if (v___x_187_ == 0)
{
goto v___jp_172_;
}
else
{
return v___x_187_;
}
}
}
v___jp_188_:
{
uint32_t v___x_189_; uint8_t v___x_190_; 
v___x_189_ = 97;
v___x_190_ = lean_uint32_dec_le(v___x_189_, v_c_171_);
if (v___x_190_ == 0)
{
goto v___jp_183_;
}
else
{
uint32_t v___x_191_; uint8_t v___x_192_; 
v___x_191_ = 122;
v___x_192_ = lean_uint32_dec_le(v_c_171_, v___x_191_);
if (v___x_192_ == 0)
{
goto v___jp_183_;
}
else
{
return v___x_192_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isIdRest___boxed(lean_object* v_c_197_){
_start:
{
uint32_t v_c_boxed_198_; uint8_t v_res_199_; lean_object* v_r_200_; 
v_c_boxed_198_ = lean_unbox_uint32(v_c_197_);
lean_dec(v_c_197_);
v_res_199_ = l_Lean_Elab_RawTerm_isIdRest(v_c_boxed_198_);
v_r_200_ = lean_box(v_res_199_);
return v_r_200_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEol(lean_object* v_inp_201_, lean_object* v_i_202_){
_start:
{
uint8_t v___y_204_; lean_object* v___x_212_; uint8_t v___x_213_; 
v___x_212_ = lean_byte_array_size(v_inp_201_);
v___x_213_ = lean_nat_dec_le(v___x_212_, v_i_202_);
if (v___x_213_ == 0)
{
uint8_t v___x_214_; 
v___x_214_ = lean_nat_dec_lt(v_i_202_, v___x_212_);
if (v___x_214_ == 0)
{
uint8_t v___x_215_; 
v___x_215_ = 0;
v___y_204_ = v___x_215_;
goto v___jp_203_;
}
else
{
uint8_t v___x_216_; 
v___x_216_ = lean_byte_array_fget(v_inp_201_, v_i_202_);
v___y_204_ = v___x_216_;
goto v___jp_203_;
}
}
else
{
return v_i_202_;
}
v___jp_203_:
{
uint8_t v___x_205_; uint8_t v___x_206_; 
v___x_205_ = 10;
v___x_206_ = lean_uint8_dec_eq(v___y_204_, v___x_205_);
if (v___x_206_ == 0)
{
lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_207_ = lean_unsigned_to_nat(1u);
v___x_208_ = lean_nat_add(v_i_202_, v___x_207_);
lean_dec(v_i_202_);
v_i_202_ = v___x_208_;
goto _start;
}
else
{
lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_210_ = lean_unsigned_to_nat(1u);
v___x_211_ = lean_nat_add(v_i_202_, v___x_210_);
lean_dec(v_i_202_);
return v___x_211_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEol___boxed(lean_object* v_inp_217_, lean_object* v_i_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEol(v_inp_217_, v_i_218_);
lean_dec_ref(v_inp_217_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEnd(lean_object* v_inp_220_, lean_object* v_i_221_){
_start:
{
uint8_t v___y_227_; lean_object* v___x_232_; uint8_t v___y_234_; uint8_t v___x_242_; 
v___x_232_ = lean_byte_array_size(v_inp_220_);
v___x_242_ = lean_nat_dec_le(v___x_232_, v_i_221_);
if (v___x_242_ == 0)
{
uint8_t v___x_243_; 
v___x_243_ = lean_nat_dec_lt(v_i_221_, v___x_232_);
if (v___x_243_ == 0)
{
uint8_t v___x_244_; 
v___x_244_ = 0;
v___y_234_ = v___x_244_;
goto v___jp_233_;
}
else
{
uint8_t v___x_245_; 
v___x_245_ = lean_byte_array_fget(v_inp_220_, v_i_221_);
v___y_234_ = v___x_245_;
goto v___jp_233_;
}
}
else
{
return v_i_221_;
}
v___jp_222_:
{
lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_223_ = lean_unsigned_to_nat(1u);
v___x_224_ = lean_nat_add(v_i_221_, v___x_223_);
lean_dec(v_i_221_);
v_i_221_ = v___x_224_;
goto _start;
}
v___jp_226_:
{
uint8_t v___x_228_; uint8_t v___x_229_; 
v___x_228_ = 47;
v___x_229_ = lean_uint8_dec_eq(v___y_227_, v___x_228_);
if (v___x_229_ == 0)
{
goto v___jp_222_;
}
else
{
lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_230_ = lean_unsigned_to_nat(2u);
v___x_231_ = lean_nat_add(v_i_221_, v___x_230_);
lean_dec(v_i_221_);
return v___x_231_;
}
}
v___jp_233_:
{
uint8_t v___x_235_; uint8_t v___x_236_; 
v___x_235_ = 45;
v___x_236_ = lean_uint8_dec_eq(v___y_234_, v___x_235_);
if (v___x_236_ == 0)
{
goto v___jp_222_;
}
else
{
lean_object* v___x_237_; lean_object* v___x_238_; uint8_t v___x_239_; 
v___x_237_ = lean_unsigned_to_nat(1u);
v___x_238_ = lean_nat_add(v_i_221_, v___x_237_);
v___x_239_ = lean_nat_dec_lt(v___x_238_, v___x_232_);
if (v___x_239_ == 0)
{
uint8_t v___x_240_; 
lean_dec(v___x_238_);
v___x_240_ = 0;
v___y_227_ = v___x_240_;
goto v___jp_226_;
}
else
{
uint8_t v___x_241_; 
v___x_241_ = lean_byte_array_fget(v_inp_220_, v___x_238_);
lean_dec(v___x_238_);
v___y_227_ = v___x_241_;
goto v___jp_226_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEnd___boxed(lean_object* v_inp_246_, lean_object* v_i_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEnd(v_inp_246_, v_i_247_);
lean_dec_ref(v_inp_246_);
return v_res_248_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_skipWs___lam__0(lean_object* v_i_249_, lean_object* v_inp_250_, lean_object* v_00___251_){
_start:
{
uint8_t v___y_253_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_256_ = lean_unsigned_to_nat(1u);
v___x_257_ = lean_nat_add(v_i_249_, v___x_256_);
v___x_258_ = lean_byte_array_size(v_inp_250_);
v___x_259_ = lean_nat_dec_lt(v___x_257_, v___x_258_);
if (v___x_259_ == 0)
{
uint8_t v___x_260_; 
lean_dec(v___x_257_);
v___x_260_ = 0;
v___y_253_ = v___x_260_;
goto v___jp_252_;
}
else
{
uint8_t v___x_261_; 
v___x_261_ = lean_byte_array_fget(v_inp_250_, v___x_257_);
lean_dec(v___x_257_);
v___y_253_ = v___x_261_;
goto v___jp_252_;
}
v___jp_252_:
{
uint8_t v___x_254_; uint8_t v___x_255_; 
v___x_254_ = 45;
v___x_255_ = lean_uint8_dec_eq(v___y_253_, v___x_254_);
return v___x_255_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_skipWs___lam__0___boxed(lean_object* v_i_262_, lean_object* v_inp_263_, lean_object* v_00___264_){
_start:
{
uint8_t v_res_265_; lean_object* v_r_266_; 
v_res_265_ = l_Lean_Elab_RawTerm_skipWs___lam__0(v_i_262_, v_inp_263_, v_00___264_);
lean_dec_ref(v_inp_263_);
lean_dec(v_i_262_);
v_r_266_ = lean_box(v_res_265_);
return v_r_266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_skipWs(lean_object* v_inp_267_, lean_object* v_i_268_){
_start:
{
uint8_t v___y_274_; uint8_t v___y_284_; lean_object* v___x_301_; uint8_t v___x_302_; 
v___x_301_ = lean_byte_array_size(v_inp_267_);
v___x_302_ = lean_nat_dec_lt(v_i_268_, v___x_301_);
if (v___x_302_ == 0)
{
uint8_t v___x_303_; 
v___x_303_ = 0;
v___y_284_ = v___x_303_;
goto v___jp_283_;
}
else
{
uint8_t v___x_304_; 
v___x_304_ = lean_byte_array_fget(v_inp_267_, v_i_268_);
v___y_284_ = v___x_304_;
goto v___jp_283_;
}
v___jp_269_:
{
lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_270_ = lean_unsigned_to_nat(1u);
v___x_271_ = lean_nat_add(v_i_268_, v___x_270_);
lean_dec(v_i_268_);
v_i_268_ = v___x_271_;
goto _start;
}
v___jp_273_:
{
uint8_t v___x_275_; uint8_t v___x_276_; 
v___x_275_ = 47;
v___x_276_ = lean_uint8_dec_eq(v___y_274_, v___x_275_);
if (v___x_276_ == 0)
{
return v_i_268_;
}
else
{
lean_object* v___x_277_; uint8_t v___x_278_; 
v___x_277_ = lean_box(0);
v___x_278_ = l_Lean_Elab_RawTerm_skipWs___lam__0(v_i_268_, v_inp_267_, v___x_277_);
if (v___x_278_ == 0)
{
return v_i_268_;
}
else
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_279_ = lean_unsigned_to_nat(2u);
v___x_280_ = lean_nat_add(v_i_268_, v___x_279_);
lean_dec(v_i_268_);
v___x_281_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEnd(v_inp_267_, v___x_280_);
v_i_268_ = v___x_281_;
goto _start;
}
}
}
v___jp_283_:
{
uint8_t v___x_285_; uint8_t v___x_286_; 
v___x_285_ = 32;
v___x_286_ = lean_uint8_dec_eq(v___y_284_, v___x_285_);
if (v___x_286_ == 0)
{
uint8_t v___x_287_; uint8_t v___x_288_; 
v___x_287_ = 10;
v___x_288_ = lean_uint8_dec_eq(v___y_284_, v___x_287_);
if (v___x_288_ == 0)
{
uint8_t v___x_289_; uint8_t v___x_290_; 
v___x_289_ = 9;
v___x_290_ = lean_uint8_dec_eq(v___y_284_, v___x_289_);
if (v___x_290_ == 0)
{
uint8_t v___x_291_; uint8_t v___x_292_; 
v___x_291_ = 13;
v___x_292_ = lean_uint8_dec_eq(v___y_284_, v___x_291_);
if (v___x_292_ == 0)
{
uint8_t v___x_293_; uint8_t v___x_294_; 
v___x_293_ = 45;
v___x_294_ = lean_uint8_dec_eq(v___y_284_, v___x_293_);
if (v___x_294_ == 0)
{
v___y_274_ = v___y_284_;
goto v___jp_273_;
}
else
{
lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_295_ = lean_box(0);
v___x_296_ = l_Lean_Elab_RawTerm_skipWs___lam__0(v_i_268_, v_inp_267_, v___x_295_);
if (v___x_296_ == 0)
{
v___y_274_ = v___y_284_;
goto v___jp_273_;
}
else
{
lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_297_ = lean_unsigned_to_nat(2u);
v___x_298_ = lean_nat_add(v_i_268_, v___x_297_);
lean_dec(v_i_268_);
v___x_299_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_skipWs_toEol(v_inp_267_, v___x_298_);
v_i_268_ = v___x_299_;
goto _start;
}
}
}
else
{
goto v___jp_269_;
}
}
else
{
goto v___jp_269_;
}
}
else
{
goto v___jp_269_;
}
}
else
{
goto v___jp_269_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_skipWs___boxed(lean_object* v_inp_305_, lean_object* v_i_306_){
_start:
{
lean_object* v_res_307_; 
v_res_307_ = l_Lean_Elab_RawTerm_skipWs(v_inp_305_, v_i_306_);
lean_dec_ref(v_inp_305_);
return v_res_307_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_rest(lean_object* v_inp_308_, lean_object* v_j_309_){
_start:
{
lean_object* v___y_315_; uint32_t v___y_319_; lean_object* v___y_320_; uint32_t v___y_332_; lean_object* v___y_333_; uint32_t v___y_339_; lean_object* v___y_340_; uint32_t v_fst_346_; lean_object* v_snd_347_; lean_object* v___y_353_; lean_object* v___y_354_; uint8_t v___y_355_; lean_object* v___y_362_; lean_object* v___y_363_; uint8_t v___y_364_; lean_object* v___y_377_; uint8_t v___y_378_; lean_object* v___y_392_; lean_object* v___y_393_; uint8_t v___y_394_; lean_object* v___y_401_; uint8_t v___y_402_; lean_object* v___y_416_; uint8_t v___y_417_; uint8_t v___y_425_; uint8_t v___y_469_; uint8_t v___y_470_; uint8_t v___y_474_; uint8_t v___y_475_; uint8_t v___y_476_; uint8_t v___y_480_; uint8_t v___y_481_; uint8_t v___y_482_; uint8_t v___y_486_; uint8_t v___y_487_; uint8_t v___y_491_; uint8_t v___y_492_; uint8_t v___y_493_; uint8_t v___y_495_; uint8_t v___y_496_; uint8_t v___y_502_; uint8_t v___y_503_; uint8_t v___y_509_; lean_object* v___x_520_; uint8_t v___x_521_; 
v___x_520_ = lean_byte_array_size(v_inp_308_);
v___x_521_ = lean_nat_dec_lt(v_j_309_, v___x_520_);
if (v___x_521_ == 0)
{
uint8_t v___x_522_; 
v___x_522_ = 0;
v___y_509_ = v___x_522_;
goto v___jp_508_;
}
else
{
uint8_t v___x_523_; 
v___x_523_ = lean_byte_array_fget(v_inp_308_, v_j_309_);
v___y_509_ = v___x_523_;
goto v___jp_508_;
}
v___jp_310_:
{
lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_311_ = lean_unsigned_to_nat(1u);
v___x_312_ = lean_nat_add(v_j_309_, v___x_311_);
lean_dec(v_j_309_);
v_j_309_ = v___x_312_;
goto _start;
}
v___jp_314_:
{
lean_object* v___x_316_; 
v___x_316_ = lean_nat_add(v_j_309_, v___y_315_);
lean_dec(v_j_309_);
v_j_309_ = v___x_316_;
goto _start;
}
v___jp_318_:
{
uint32_t v___x_321_; uint8_t v___x_322_; 
v___x_321_ = 95;
v___x_322_ = lean_uint32_dec_eq(v___y_319_, v___x_321_);
if (v___x_322_ == 0)
{
uint32_t v___x_323_; uint8_t v___x_324_; 
v___x_323_ = 39;
v___x_324_ = lean_uint32_dec_eq(v___y_319_, v___x_323_);
if (v___x_324_ == 0)
{
uint32_t v___x_325_; uint8_t v___x_326_; 
v___x_325_ = 33;
v___x_326_ = lean_uint32_dec_eq(v___y_319_, v___x_325_);
if (v___x_326_ == 0)
{
uint32_t v___x_327_; uint8_t v___x_328_; 
v___x_327_ = 63;
v___x_328_ = lean_uint32_dec_eq(v___y_319_, v___x_327_);
if (v___x_328_ == 0)
{
uint8_t v___x_329_; 
v___x_329_ = l_Lean_isLetterLike(v___y_319_);
if (v___x_329_ == 0)
{
uint8_t v___x_330_; 
v___x_330_ = l_Lean_isSubScriptAlnum(v___y_319_);
if (v___x_330_ == 0)
{
return v_j_309_;
}
else
{
v___y_315_ = v___y_320_;
goto v___jp_314_;
}
}
else
{
v___y_315_ = v___y_320_;
goto v___jp_314_;
}
}
else
{
v___y_315_ = v___y_320_;
goto v___jp_314_;
}
}
else
{
v___y_315_ = v___y_320_;
goto v___jp_314_;
}
}
else
{
v___y_315_ = v___y_320_;
goto v___jp_314_;
}
}
else
{
v___y_315_ = v___y_320_;
goto v___jp_314_;
}
}
v___jp_331_:
{
uint32_t v___x_334_; uint8_t v___x_335_; 
v___x_334_ = 48;
v___x_335_ = lean_uint32_dec_le(v___x_334_, v___y_332_);
if (v___x_335_ == 0)
{
v___y_319_ = v___y_332_;
v___y_320_ = v___y_333_;
goto v___jp_318_;
}
else
{
uint32_t v___x_336_; uint8_t v___x_337_; 
v___x_336_ = 57;
v___x_337_ = lean_uint32_dec_le(v___y_332_, v___x_336_);
if (v___x_337_ == 0)
{
v___y_319_ = v___y_332_;
v___y_320_ = v___y_333_;
goto v___jp_318_;
}
else
{
v___y_315_ = v___y_333_;
goto v___jp_314_;
}
}
}
v___jp_338_:
{
uint32_t v___x_341_; uint8_t v___x_342_; 
v___x_341_ = 97;
v___x_342_ = lean_uint32_dec_le(v___x_341_, v___y_339_);
if (v___x_342_ == 0)
{
v___y_332_ = v___y_339_;
v___y_333_ = v___y_340_;
goto v___jp_331_;
}
else
{
uint32_t v___x_343_; uint8_t v___x_344_; 
v___x_343_ = 122;
v___x_344_ = lean_uint32_dec_le(v___y_339_, v___x_343_);
if (v___x_344_ == 0)
{
v___y_332_ = v___y_339_;
v___y_333_ = v___y_340_;
goto v___jp_331_;
}
else
{
v___y_315_ = v___y_340_;
goto v___jp_314_;
}
}
}
v___jp_345_:
{
uint32_t v___x_348_; uint8_t v___x_349_; 
v___x_348_ = 65;
v___x_349_ = lean_uint32_dec_le(v___x_348_, v_fst_346_);
if (v___x_349_ == 0)
{
v___y_339_ = v_fst_346_;
v___y_340_ = v_snd_347_;
goto v___jp_338_;
}
else
{
uint32_t v___x_350_; uint8_t v___x_351_; 
v___x_350_ = 90;
v___x_351_ = lean_uint32_dec_le(v_fst_346_, v___x_350_);
if (v___x_351_ == 0)
{
v___y_339_ = v_fst_346_;
v___y_340_ = v_snd_347_;
goto v___jp_338_;
}
else
{
v___y_315_ = v_snd_347_;
goto v___jp_314_;
}
}
}
v___jp_352_:
{
lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v_c_358_; uint32_t v___x_359_; lean_object* v___x_360_; 
v___x_356_ = lean_uint8_to_nat(v___y_355_);
v___x_357_ = lean_nat_land(v___x_356_, v___y_353_);
v_c_358_ = lean_nat_lor(v___y_354_, v___x_357_);
lean_dec(v___x_357_);
lean_dec(v___y_354_);
v___x_359_ = l_Char_ofNat(v_c_358_);
lean_dec(v_c_358_);
v___x_360_ = lean_unsigned_to_nat(4u);
v_fst_346_ = v___x_359_;
v_snd_347_ = v___x_360_;
goto v___jp_345_;
}
v___jp_361_:
{
lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; uint8_t v___x_373_; 
v___x_365_ = lean_uint8_to_nat(v___y_364_);
v___x_366_ = lean_nat_land(v___x_365_, v___y_362_);
v___x_367_ = lean_unsigned_to_nat(6u);
v___x_368_ = lean_nat_shiftl(v___x_366_, v___x_367_);
lean_dec(v___x_366_);
v___x_369_ = lean_nat_lor(v___y_363_, v___x_368_);
lean_dec(v___x_368_);
lean_dec(v___y_363_);
v___x_370_ = lean_unsigned_to_nat(3u);
v___x_371_ = lean_nat_add(v_j_309_, v___x_370_);
v___x_372_ = lean_byte_array_size(v_inp_308_);
v___x_373_ = lean_nat_dec_lt(v___x_371_, v___x_372_);
if (v___x_373_ == 0)
{
uint8_t v___x_374_; 
lean_dec(v___x_371_);
v___x_374_ = 0;
v___y_353_ = v___y_362_;
v___y_354_ = v___x_369_;
v___y_355_ = v___x_374_;
goto v___jp_352_;
}
else
{
uint8_t v___x_375_; 
v___x_375_ = lean_byte_array_fget(v_inp_308_, v___x_371_);
lean_dec(v___x_371_);
v___y_353_ = v___y_362_;
v___y_354_ = v___x_369_;
v___y_355_ = v___x_375_;
goto v___jp_352_;
}
}
v___jp_376_:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; uint8_t v___x_388_; 
v___x_379_ = lean_uint8_to_nat(v___y_378_);
v___x_380_ = lean_unsigned_to_nat(63u);
v___x_381_ = lean_nat_land(v___x_379_, v___x_380_);
v___x_382_ = lean_unsigned_to_nat(12u);
v___x_383_ = lean_nat_shiftl(v___x_381_, v___x_382_);
lean_dec(v___x_381_);
v___x_384_ = lean_nat_lor(v___y_377_, v___x_383_);
lean_dec(v___x_383_);
lean_dec(v___y_377_);
v___x_385_ = lean_unsigned_to_nat(2u);
v___x_386_ = lean_nat_add(v_j_309_, v___x_385_);
v___x_387_ = lean_byte_array_size(v_inp_308_);
v___x_388_ = lean_nat_dec_lt(v___x_386_, v___x_387_);
if (v___x_388_ == 0)
{
uint8_t v___x_389_; 
lean_dec(v___x_386_);
v___x_389_ = 0;
v___y_362_ = v___x_380_;
v___y_363_ = v___x_384_;
v___y_364_ = v___x_389_;
goto v___jp_361_;
}
else
{
uint8_t v___x_390_; 
v___x_390_ = lean_byte_array_fget(v_inp_308_, v___x_386_);
lean_dec(v___x_386_);
v___y_362_ = v___x_380_;
v___y_363_ = v___x_384_;
v___y_364_ = v___x_390_;
goto v___jp_361_;
}
}
v___jp_391_:
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v_c_397_; uint32_t v___x_398_; lean_object* v___x_399_; 
v___x_395_ = lean_uint8_to_nat(v___y_394_);
v___x_396_ = lean_nat_land(v___x_395_, v___y_393_);
v_c_397_ = lean_nat_lor(v___y_392_, v___x_396_);
lean_dec(v___x_396_);
lean_dec(v___y_392_);
v___x_398_ = l_Char_ofNat(v_c_397_);
lean_dec(v_c_397_);
v___x_399_ = lean_unsigned_to_nat(3u);
v_fst_346_ = v___x_398_;
v_snd_347_ = v___x_399_;
goto v___jp_345_;
}
v___jp_400_:
{
lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; uint8_t v___x_412_; 
v___x_403_ = lean_uint8_to_nat(v___y_402_);
v___x_404_ = lean_unsigned_to_nat(63u);
v___x_405_ = lean_nat_land(v___x_403_, v___x_404_);
v___x_406_ = lean_unsigned_to_nat(6u);
v___x_407_ = lean_nat_shiftl(v___x_405_, v___x_406_);
lean_dec(v___x_405_);
v___x_408_ = lean_nat_lor(v___y_401_, v___x_407_);
lean_dec(v___x_407_);
lean_dec(v___y_401_);
v___x_409_ = lean_unsigned_to_nat(2u);
v___x_410_ = lean_nat_add(v_j_309_, v___x_409_);
v___x_411_ = lean_byte_array_size(v_inp_308_);
v___x_412_ = lean_nat_dec_lt(v___x_410_, v___x_411_);
if (v___x_412_ == 0)
{
uint8_t v___x_413_; 
lean_dec(v___x_410_);
v___x_413_ = 0;
v___y_392_ = v___x_408_;
v___y_393_ = v___x_404_;
v___y_394_ = v___x_413_;
goto v___jp_391_;
}
else
{
uint8_t v___x_414_; 
v___x_414_ = lean_byte_array_fget(v_inp_308_, v___x_410_);
lean_dec(v___x_410_);
v___y_392_ = v___x_408_;
v___y_393_ = v___x_404_;
v___y_394_ = v___x_414_;
goto v___jp_391_;
}
}
v___jp_415_:
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v_c_421_; uint32_t v___x_422_; lean_object* v___x_423_; 
v___x_418_ = lean_uint8_to_nat(v___y_417_);
v___x_419_ = lean_unsigned_to_nat(63u);
v___x_420_ = lean_nat_land(v___x_418_, v___x_419_);
v_c_421_ = lean_nat_lor(v___y_416_, v___x_420_);
lean_dec(v___x_420_);
lean_dec(v___y_416_);
v___x_422_ = l_Char_ofNat(v_c_421_);
lean_dec(v_c_421_);
v___x_423_ = lean_unsigned_to_nat(2u);
v_fst_346_ = v___x_422_;
v_snd_347_ = v___x_423_;
goto v___jp_345_;
}
v___jp_424_:
{
uint8_t v___x_426_; uint8_t v___x_427_; 
v___x_426_ = 128;
v___x_427_ = lean_uint8_dec_lt(v___y_425_, v___x_426_);
if (v___x_427_ == 0)
{
uint8_t v___x_428_; uint8_t v___x_429_; 
v___x_428_ = 224;
v___x_429_ = lean_uint8_dec_lt(v___y_425_, v___x_428_);
if (v___x_429_ == 0)
{
uint8_t v___x_430_; uint8_t v___x_431_; 
v___x_430_ = 240;
v___x_431_ = lean_uint8_dec_lt(v___y_425_, v___x_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; uint8_t v___x_440_; 
v___x_432_ = lean_uint8_to_nat(v___y_425_);
v___x_433_ = lean_unsigned_to_nat(7u);
v___x_434_ = lean_nat_land(v___x_432_, v___x_433_);
v___x_435_ = lean_unsigned_to_nat(18u);
v___x_436_ = lean_nat_shiftl(v___x_434_, v___x_435_);
lean_dec(v___x_434_);
v___x_437_ = lean_unsigned_to_nat(1u);
v___x_438_ = lean_nat_add(v_j_309_, v___x_437_);
v___x_439_ = lean_byte_array_size(v_inp_308_);
v___x_440_ = lean_nat_dec_lt(v___x_438_, v___x_439_);
if (v___x_440_ == 0)
{
uint8_t v___x_441_; 
lean_dec(v___x_438_);
v___x_441_ = 0;
v___y_377_ = v___x_436_;
v___y_378_ = v___x_441_;
goto v___jp_376_;
}
else
{
uint8_t v___x_442_; 
v___x_442_ = lean_byte_array_fget(v_inp_308_, v___x_438_);
lean_dec(v___x_438_);
v___y_377_ = v___x_436_;
v___y_378_ = v___x_442_;
goto v___jp_376_;
}
}
else
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_443_ = lean_uint8_to_nat(v___y_425_);
v___x_444_ = lean_unsigned_to_nat(15u);
v___x_445_ = lean_nat_land(v___x_443_, v___x_444_);
v___x_446_ = lean_unsigned_to_nat(12u);
v___x_447_ = lean_nat_shiftl(v___x_445_, v___x_446_);
lean_dec(v___x_445_);
v___x_448_ = lean_unsigned_to_nat(1u);
v___x_449_ = lean_nat_add(v_j_309_, v___x_448_);
v___x_450_ = lean_byte_array_size(v_inp_308_);
v___x_451_ = lean_nat_dec_lt(v___x_449_, v___x_450_);
if (v___x_451_ == 0)
{
uint8_t v___x_452_; 
lean_dec(v___x_449_);
v___x_452_ = 0;
v___y_401_ = v___x_447_;
v___y_402_ = v___x_452_;
goto v___jp_400_;
}
else
{
uint8_t v___x_453_; 
v___x_453_ = lean_byte_array_fget(v_inp_308_, v___x_449_);
lean_dec(v___x_449_);
v___y_401_ = v___x_447_;
v___y_402_ = v___x_453_;
goto v___jp_400_;
}
}
}
else
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; uint8_t v___x_462_; 
v___x_454_ = lean_uint8_to_nat(v___y_425_);
v___x_455_ = lean_unsigned_to_nat(31u);
v___x_456_ = lean_nat_land(v___x_454_, v___x_455_);
v___x_457_ = lean_unsigned_to_nat(6u);
v___x_458_ = lean_nat_shiftl(v___x_456_, v___x_457_);
lean_dec(v___x_456_);
v___x_459_ = lean_unsigned_to_nat(1u);
v___x_460_ = lean_nat_add(v_j_309_, v___x_459_);
v___x_461_ = lean_byte_array_size(v_inp_308_);
v___x_462_ = lean_nat_dec_lt(v___x_460_, v___x_461_);
if (v___x_462_ == 0)
{
uint8_t v___x_463_; 
lean_dec(v___x_460_);
v___x_463_ = 0;
v___y_416_ = v___x_458_;
v___y_417_ = v___x_463_;
goto v___jp_415_;
}
else
{
uint8_t v___x_464_; 
v___x_464_ = lean_byte_array_fget(v_inp_308_, v___x_460_);
lean_dec(v___x_460_);
v___y_416_ = v___x_458_;
v___y_417_ = v___x_464_;
goto v___jp_415_;
}
}
}
else
{
lean_object* v___x_465_; uint32_t v___x_466_; lean_object* v___x_467_; 
v___x_465_ = lean_uint8_to_nat(v___y_425_);
v___x_466_ = l_Char_ofNat(v___x_465_);
v___x_467_ = lean_unsigned_to_nat(1u);
v_fst_346_ = v___x_466_;
v_snd_347_ = v___x_467_;
goto v___jp_345_;
}
}
v___jp_468_:
{
if (v___y_470_ == 0)
{
uint8_t v___x_471_; uint8_t v___x_472_; 
v___x_471_ = 63;
v___x_472_ = lean_uint8_dec_eq(v___y_469_, v___x_471_);
if (v___x_472_ == 0)
{
return v_j_309_;
}
else
{
goto v___jp_310_;
}
}
else
{
goto v___jp_310_;
}
}
v___jp_473_:
{
if (v___y_476_ == 0)
{
uint8_t v___x_477_; uint8_t v___x_478_; 
v___x_477_ = 33;
v___x_478_ = lean_uint8_dec_eq(v___y_474_, v___x_477_);
v___y_469_ = v___y_474_;
v___y_470_ = v___x_478_;
goto v___jp_468_;
}
else
{
v___y_469_ = v___y_474_;
v___y_470_ = v___y_475_;
goto v___jp_468_;
}
}
v___jp_479_:
{
if (v___y_482_ == 0)
{
uint8_t v___x_483_; uint8_t v___x_484_; 
v___x_483_ = 39;
v___x_484_ = lean_uint8_dec_eq(v___y_480_, v___x_483_);
v___y_474_ = v___y_480_;
v___y_475_ = v___y_481_;
v___y_476_ = v___x_484_;
goto v___jp_473_;
}
else
{
v___y_474_ = v___y_480_;
v___y_475_ = v___y_481_;
v___y_476_ = v___y_481_;
goto v___jp_473_;
}
}
v___jp_485_:
{
uint8_t v___x_488_; uint8_t v___x_489_; 
v___x_488_ = 95;
v___x_489_ = lean_uint8_dec_eq(v___y_486_, v___x_488_);
v___y_480_ = v___y_486_;
v___y_481_ = v___y_487_;
v___y_482_ = v___x_489_;
goto v___jp_479_;
}
v___jp_490_:
{
if (v___y_493_ == 0)
{
v___y_486_ = v___y_491_;
v___y_487_ = v___y_492_;
goto v___jp_485_;
}
else
{
v___y_480_ = v___y_491_;
v___y_481_ = v___y_492_;
v___y_482_ = v___y_492_;
goto v___jp_479_;
}
}
v___jp_494_:
{
uint8_t v___x_497_; uint8_t v___x_498_; 
v___x_497_ = 48;
v___x_498_ = lean_uint8_dec_le(v___x_497_, v___y_495_);
if (v___x_498_ == 0)
{
v___y_486_ = v___y_495_;
v___y_487_ = v___y_496_;
goto v___jp_485_;
}
else
{
uint8_t v___x_499_; uint8_t v___x_500_; 
v___x_499_ = 57;
v___x_500_ = lean_uint8_dec_le(v___y_495_, v___x_499_);
v___y_491_ = v___y_495_;
v___y_492_ = v___y_496_;
v___y_493_ = v___x_500_;
goto v___jp_490_;
}
}
v___jp_501_:
{
uint8_t v___x_504_; uint8_t v___x_505_; 
v___x_504_ = 65;
v___x_505_ = lean_uint8_dec_le(v___x_504_, v___y_502_);
if (v___x_505_ == 0)
{
v___y_495_ = v___y_502_;
v___y_496_ = v___y_503_;
goto v___jp_494_;
}
else
{
uint8_t v___x_506_; uint8_t v___x_507_; 
v___x_506_ = 90;
v___x_507_ = lean_uint8_dec_le(v___y_502_, v___x_506_);
if (v___x_507_ == 0)
{
v___y_495_ = v___y_502_;
v___y_496_ = v___y_503_;
goto v___jp_494_;
}
else
{
v___y_491_ = v___y_502_;
v___y_492_ = v___y_503_;
v___y_493_ = v___y_503_;
goto v___jp_490_;
}
}
}
v___jp_508_:
{
uint8_t v___x_510_; uint8_t v___x_511_; 
v___x_510_ = 128;
v___x_511_ = lean_uint8_dec_lt(v___y_509_, v___x_510_);
if (v___x_511_ == 0)
{
lean_object* v___x_512_; uint8_t v___x_513_; 
v___x_512_ = lean_byte_array_size(v_inp_308_);
v___x_513_ = lean_nat_dec_lt(v_j_309_, v___x_512_);
if (v___x_513_ == 0)
{
uint8_t v___x_514_; 
v___x_514_ = 0;
v___y_425_ = v___x_514_;
goto v___jp_424_;
}
else
{
uint8_t v___x_515_; 
v___x_515_ = lean_byte_array_fget(v_inp_308_, v_j_309_);
v___y_425_ = v___x_515_;
goto v___jp_424_;
}
}
else
{
uint8_t v___x_516_; uint8_t v___x_517_; 
v___x_516_ = 97;
v___x_517_ = lean_uint8_dec_le(v___x_516_, v___y_509_);
if (v___x_517_ == 0)
{
v___y_502_ = v___y_509_;
v___y_503_ = v___x_511_;
goto v___jp_501_;
}
else
{
uint8_t v___x_518_; uint8_t v___x_519_; 
v___x_518_ = 122;
v___x_519_ = lean_uint8_dec_le(v___y_509_, v___x_518_);
if (v___x_519_ == 0)
{
v___y_502_ = v___y_509_;
v___y_503_ = v___x_511_;
goto v___jp_501_;
}
else
{
goto v___jp_310_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_rest___boxed(lean_object* v_inp_524_, lean_object* v_j_525_){
_start:
{
lean_object* v_res_526_; 
v_res_526_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_rest(v_inp_524_, v_j_525_);
lean_dec_ref(v_inp_524_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_digits(lean_object* v_inp_527_, lean_object* v_j_528_){
_start:
{
uint8_t v___y_530_; lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_538_ = lean_byte_array_size(v_inp_527_);
v___x_539_ = lean_nat_dec_lt(v_j_528_, v___x_538_);
if (v___x_539_ == 0)
{
uint8_t v___x_540_; 
v___x_540_ = 0;
v___y_530_ = v___x_540_;
goto v___jp_529_;
}
else
{
uint8_t v___x_541_; 
v___x_541_ = lean_byte_array_fget(v_inp_527_, v_j_528_);
v___y_530_ = v___x_541_;
goto v___jp_529_;
}
v___jp_529_:
{
uint8_t v___x_531_; uint8_t v___x_532_; 
v___x_531_ = 48;
v___x_532_ = lean_uint8_dec_le(v___x_531_, v___y_530_);
if (v___x_532_ == 0)
{
return v_j_528_;
}
else
{
uint8_t v___x_533_; uint8_t v___x_534_; 
v___x_533_ = 57;
v___x_534_ = lean_uint8_dec_le(v___y_530_, v___x_533_);
if (v___x_534_ == 0)
{
return v_j_528_;
}
else
{
lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_535_ = lean_unsigned_to_nat(1u);
v___x_536_ = lean_nat_add(v_j_528_, v___x_535_);
lean_dec(v_j_528_);
v_j_528_ = v___x_536_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_digits___boxed(lean_object* v_inp_542_, lean_object* v_j_543_){
_start:
{
lean_object* v_res_544_; 
v_res_544_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_digits(v_inp_542_, v_j_543_);
lean_dec_ref(v_inp_542_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_go(lean_object* v_inp_545_, lean_object* v_j_546_){
_start:
{
uint8_t v___y_552_; lean_object* v___x_557_; uint8_t v___y_559_; uint8_t v___x_567_; 
v___x_557_ = lean_byte_array_size(v_inp_545_);
v___x_567_ = lean_nat_dec_le(v___x_557_, v_j_546_);
if (v___x_567_ == 0)
{
uint8_t v___x_568_; 
v___x_568_ = lean_nat_dec_lt(v_j_546_, v___x_557_);
if (v___x_568_ == 0)
{
uint8_t v___x_569_; 
v___x_569_ = 0;
v___y_559_ = v___x_569_;
goto v___jp_558_;
}
else
{
uint8_t v___x_570_; 
v___x_570_ = lean_byte_array_fget(v_inp_545_, v_j_546_);
v___y_559_ = v___x_570_;
goto v___jp_558_;
}
}
else
{
return v_j_546_;
}
v___jp_547_:
{
lean_object* v___x_548_; lean_object* v___x_549_; 
v___x_548_ = lean_unsigned_to_nat(1u);
v___x_549_ = lean_nat_add(v_j_546_, v___x_548_);
lean_dec(v_j_546_);
v_j_546_ = v___x_549_;
goto _start;
}
v___jp_551_:
{
uint8_t v___x_553_; uint8_t v___x_554_; 
v___x_553_ = 187;
v___x_554_ = lean_uint8_dec_eq(v___y_552_, v___x_553_);
if (v___x_554_ == 0)
{
goto v___jp_547_;
}
else
{
lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_555_ = lean_unsigned_to_nat(2u);
v___x_556_ = lean_nat_add(v_j_546_, v___x_555_);
lean_dec(v_j_546_);
return v___x_556_;
}
}
v___jp_558_:
{
uint8_t v___x_560_; uint8_t v___x_561_; 
v___x_560_ = 194;
v___x_561_ = lean_uint8_dec_eq(v___y_559_, v___x_560_);
if (v___x_561_ == 0)
{
goto v___jp_547_;
}
else
{
lean_object* v___x_562_; lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_562_ = lean_unsigned_to_nat(1u);
v___x_563_ = lean_nat_add(v_j_546_, v___x_562_);
v___x_564_ = lean_nat_dec_lt(v___x_563_, v___x_557_);
if (v___x_564_ == 0)
{
uint8_t v___x_565_; 
lean_dec(v___x_563_);
v___x_565_ = 0;
v___y_552_ = v___x_565_;
goto v___jp_551_;
}
else
{
uint8_t v___x_566_; 
v___x_566_ = lean_byte_array_fget(v_inp_545_, v___x_563_);
lean_dec(v___x_563_);
v___y_552_ = v___x_566_;
goto v___jp_551_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_go___boxed(lean_object* v_inp_571_, lean_object* v_j_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_go(v_inp_571_, v_j_572_);
lean_dec_ref(v_inp_571_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanComponent(lean_object* v_inp_574_, lean_object* v_i_575_, uint8_t v_allowNum_576_){
_start:
{
lean_object* v___y_578_; uint8_t v___y_579_; uint32_t v___y_583_; lean_object* v___y_584_; uint8_t v___y_585_; uint32_t v___y_590_; lean_object* v___y_591_; uint8_t v___y_592_; uint8_t v___y_598_; uint8_t v___y_599_; uint32_t v_fst_600_; lean_object* v_snd_601_; uint8_t v___y_609_; lean_object* v___y_610_; uint8_t v___y_611_; lean_object* v___y_612_; uint8_t v___y_613_; uint8_t v___y_620_; lean_object* v___y_621_; uint8_t v___y_622_; lean_object* v___y_623_; uint8_t v___y_624_; uint8_t v___y_637_; lean_object* v___y_638_; uint8_t v___y_639_; uint8_t v___y_640_; uint8_t v___y_654_; lean_object* v___y_655_; uint8_t v___y_656_; lean_object* v___y_657_; uint8_t v___y_658_; uint8_t v___y_665_; uint8_t v___y_666_; lean_object* v___y_667_; uint8_t v___y_668_; uint8_t v___y_682_; lean_object* v___y_683_; uint8_t v___y_684_; uint8_t v___y_685_; uint8_t v___y_693_; uint8_t v___y_694_; uint8_t v___y_695_; uint8_t v___y_739_; uint8_t v___y_740_; uint8_t v___y_746_; uint8_t v___y_753_; uint8_t v___y_754_; uint8_t v___y_761_; lean_object* v___x_770_; uint8_t v___x_771_; 
v___x_770_ = lean_byte_array_size(v_inp_574_);
v___x_771_ = lean_nat_dec_lt(v_i_575_, v___x_770_);
if (v___x_771_ == 0)
{
uint8_t v___x_772_; 
v___x_772_ = 0;
v___y_761_ = v___x_772_;
goto v___jp_760_;
}
else
{
uint8_t v___x_773_; 
v___x_773_ = lean_byte_array_fget(v_inp_574_, v_i_575_);
v___y_761_ = v___x_773_;
goto v___jp_760_;
}
v___jp_577_:
{
if (v___y_579_ == 0)
{
lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_580_ = lean_nat_add(v_i_575_, v___y_578_);
lean_dec(v_i_575_);
v___x_581_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_rest(v_inp_574_, v___x_580_);
return v___x_581_;
}
else
{
return v_i_575_;
}
}
v___jp_582_:
{
uint32_t v___x_586_; uint8_t v___x_587_; 
v___x_586_ = 95;
v___x_587_ = lean_uint32_dec_eq(v___y_583_, v___x_586_);
if (v___x_587_ == 0)
{
uint8_t v___x_588_; 
v___x_588_ = l_Lean_isLetterLike(v___y_583_);
if (v___x_588_ == 0)
{
return v_i_575_;
}
else
{
v___y_578_ = v___y_584_;
v___y_579_ = v___y_585_;
goto v___jp_577_;
}
}
else
{
v___y_578_ = v___y_584_;
v___y_579_ = v___y_585_;
goto v___jp_577_;
}
}
v___jp_589_:
{
uint32_t v___x_593_; uint8_t v___x_594_; 
v___x_593_ = 97;
v___x_594_ = lean_uint32_dec_le(v___x_593_, v___y_590_);
if (v___x_594_ == 0)
{
v___y_583_ = v___y_590_;
v___y_584_ = v___y_591_;
v___y_585_ = v___y_592_;
goto v___jp_582_;
}
else
{
uint32_t v___x_595_; uint8_t v___x_596_; 
v___x_595_ = 122;
v___x_596_ = lean_uint32_dec_le(v___y_590_, v___x_595_);
if (v___x_596_ == 0)
{
v___y_583_ = v___y_590_;
v___y_584_ = v___y_591_;
v___y_585_ = v___y_592_;
goto v___jp_582_;
}
else
{
v___y_578_ = v___y_591_;
v___y_579_ = v___y_592_;
goto v___jp_577_;
}
}
}
v___jp_597_:
{
uint8_t v___x_602_; uint8_t v___x_603_; 
v___x_602_ = 0;
v___x_603_ = lean_uint8_dec_eq(v___y_599_, v___x_602_);
if (v___x_603_ == 0)
{
uint32_t v___x_604_; uint8_t v___x_605_; 
v___x_604_ = 65;
v___x_605_ = lean_uint32_dec_le(v___x_604_, v_fst_600_);
if (v___x_605_ == 0)
{
v___y_590_ = v_fst_600_;
v___y_591_ = v_snd_601_;
v___y_592_ = v___y_598_;
goto v___jp_589_;
}
else
{
uint32_t v___x_606_; uint8_t v___x_607_; 
v___x_606_ = 90;
v___x_607_ = lean_uint32_dec_le(v_fst_600_, v___x_606_);
if (v___x_607_ == 0)
{
v___y_590_ = v_fst_600_;
v___y_591_ = v_snd_601_;
v___y_592_ = v___y_598_;
goto v___jp_589_;
}
else
{
v___y_578_ = v_snd_601_;
v___y_579_ = v___y_598_;
goto v___jp_577_;
}
}
}
else
{
return v_i_575_;
}
}
v___jp_608_:
{
lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v_c_616_; uint32_t v___x_617_; lean_object* v___x_618_; 
v___x_614_ = lean_uint8_to_nat(v___y_613_);
v___x_615_ = lean_nat_land(v___x_614_, v___y_610_);
v_c_616_ = lean_nat_lor(v___y_612_, v___x_615_);
lean_dec(v___x_615_);
lean_dec(v___y_612_);
v___x_617_ = l_Char_ofNat(v_c_616_);
lean_dec(v_c_616_);
v___x_618_ = lean_unsigned_to_nat(4u);
v___y_598_ = v___y_609_;
v___y_599_ = v___y_611_;
v_fst_600_ = v___x_617_;
v_snd_601_ = v___x_618_;
goto v___jp_597_;
}
v___jp_619_:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; uint8_t v___x_633_; 
v___x_625_ = lean_uint8_to_nat(v___y_624_);
v___x_626_ = lean_nat_land(v___x_625_, v___y_621_);
v___x_627_ = lean_unsigned_to_nat(6u);
v___x_628_ = lean_nat_shiftl(v___x_626_, v___x_627_);
lean_dec(v___x_626_);
v___x_629_ = lean_nat_lor(v___y_623_, v___x_628_);
lean_dec(v___x_628_);
lean_dec(v___y_623_);
v___x_630_ = lean_unsigned_to_nat(3u);
v___x_631_ = lean_nat_add(v_i_575_, v___x_630_);
v___x_632_ = lean_byte_array_size(v_inp_574_);
v___x_633_ = lean_nat_dec_lt(v___x_631_, v___x_632_);
if (v___x_633_ == 0)
{
uint8_t v___x_634_; 
lean_dec(v___x_631_);
v___x_634_ = 0;
v___y_609_ = v___y_620_;
v___y_610_ = v___y_621_;
v___y_611_ = v___y_622_;
v___y_612_ = v___x_629_;
v___y_613_ = v___x_634_;
goto v___jp_608_;
}
else
{
uint8_t v___x_635_; 
v___x_635_ = lean_byte_array_fget(v_inp_574_, v___x_631_);
lean_dec(v___x_631_);
v___y_609_ = v___y_620_;
v___y_610_ = v___y_621_;
v___y_611_ = v___y_622_;
v___y_612_ = v___x_629_;
v___y_613_ = v___x_635_;
goto v___jp_608_;
}
}
v___jp_636_:
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; uint8_t v___x_650_; 
v___x_641_ = lean_uint8_to_nat(v___y_640_);
v___x_642_ = lean_unsigned_to_nat(63u);
v___x_643_ = lean_nat_land(v___x_641_, v___x_642_);
v___x_644_ = lean_unsigned_to_nat(12u);
v___x_645_ = lean_nat_shiftl(v___x_643_, v___x_644_);
lean_dec(v___x_643_);
v___x_646_ = lean_nat_lor(v___y_638_, v___x_645_);
lean_dec(v___x_645_);
lean_dec(v___y_638_);
v___x_647_ = lean_unsigned_to_nat(2u);
v___x_648_ = lean_nat_add(v_i_575_, v___x_647_);
v___x_649_ = lean_byte_array_size(v_inp_574_);
v___x_650_ = lean_nat_dec_lt(v___x_648_, v___x_649_);
if (v___x_650_ == 0)
{
uint8_t v___x_651_; 
lean_dec(v___x_648_);
v___x_651_ = 0;
v___y_620_ = v___y_637_;
v___y_621_ = v___x_642_;
v___y_622_ = v___y_639_;
v___y_623_ = v___x_646_;
v___y_624_ = v___x_651_;
goto v___jp_619_;
}
else
{
uint8_t v___x_652_; 
v___x_652_ = lean_byte_array_fget(v_inp_574_, v___x_648_);
lean_dec(v___x_648_);
v___y_620_ = v___y_637_;
v___y_621_ = v___x_642_;
v___y_622_ = v___y_639_;
v___y_623_ = v___x_646_;
v___y_624_ = v___x_652_;
goto v___jp_619_;
}
}
v___jp_653_:
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v_c_661_; uint32_t v___x_662_; lean_object* v___x_663_; 
v___x_659_ = lean_uint8_to_nat(v___y_658_);
v___x_660_ = lean_nat_land(v___x_659_, v___y_657_);
v_c_661_ = lean_nat_lor(v___y_655_, v___x_660_);
lean_dec(v___x_660_);
lean_dec(v___y_655_);
v___x_662_ = l_Char_ofNat(v_c_661_);
lean_dec(v_c_661_);
v___x_663_ = lean_unsigned_to_nat(3u);
v___y_598_ = v___y_654_;
v___y_599_ = v___y_656_;
v_fst_600_ = v___x_662_;
v_snd_601_ = v___x_663_;
goto v___jp_597_;
}
v___jp_664_:
{
lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v___x_669_ = lean_uint8_to_nat(v___y_668_);
v___x_670_ = lean_unsigned_to_nat(63u);
v___x_671_ = lean_nat_land(v___x_669_, v___x_670_);
v___x_672_ = lean_unsigned_to_nat(6u);
v___x_673_ = lean_nat_shiftl(v___x_671_, v___x_672_);
lean_dec(v___x_671_);
v___x_674_ = lean_nat_lor(v___y_667_, v___x_673_);
lean_dec(v___x_673_);
lean_dec(v___y_667_);
v___x_675_ = lean_unsigned_to_nat(2u);
v___x_676_ = lean_nat_add(v_i_575_, v___x_675_);
v___x_677_ = lean_byte_array_size(v_inp_574_);
v___x_678_ = lean_nat_dec_lt(v___x_676_, v___x_677_);
if (v___x_678_ == 0)
{
uint8_t v___x_679_; 
lean_dec(v___x_676_);
v___x_679_ = 0;
v___y_654_ = v___y_665_;
v___y_655_ = v___x_674_;
v___y_656_ = v___y_666_;
v___y_657_ = v___x_670_;
v___y_658_ = v___x_679_;
goto v___jp_653_;
}
else
{
uint8_t v___x_680_; 
v___x_680_ = lean_byte_array_fget(v_inp_574_, v___x_676_);
lean_dec(v___x_676_);
v___y_654_ = v___y_665_;
v___y_655_ = v___x_674_;
v___y_656_ = v___y_666_;
v___y_657_ = v___x_670_;
v___y_658_ = v___x_680_;
goto v___jp_653_;
}
}
v___jp_681_:
{
lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v_c_689_; uint32_t v___x_690_; lean_object* v___x_691_; 
v___x_686_ = lean_uint8_to_nat(v___y_685_);
v___x_687_ = lean_unsigned_to_nat(63u);
v___x_688_ = lean_nat_land(v___x_686_, v___x_687_);
v_c_689_ = lean_nat_lor(v___y_683_, v___x_688_);
lean_dec(v___x_688_);
lean_dec(v___y_683_);
v___x_690_ = l_Char_ofNat(v_c_689_);
lean_dec(v_c_689_);
v___x_691_ = lean_unsigned_to_nat(2u);
v___y_598_ = v___y_682_;
v___y_599_ = v___y_684_;
v_fst_600_ = v___x_690_;
v_snd_601_ = v___x_691_;
goto v___jp_597_;
}
v___jp_692_:
{
uint8_t v___x_696_; uint8_t v___x_697_; 
v___x_696_ = 128;
v___x_697_ = lean_uint8_dec_lt(v___y_695_, v___x_696_);
if (v___x_697_ == 0)
{
uint8_t v___x_698_; uint8_t v___x_699_; 
v___x_698_ = 224;
v___x_699_ = lean_uint8_dec_lt(v___y_695_, v___x_698_);
if (v___x_699_ == 0)
{
uint8_t v___x_700_; uint8_t v___x_701_; 
v___x_700_ = 240;
v___x_701_ = lean_uint8_dec_lt(v___y_695_, v___x_700_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; uint8_t v___x_710_; 
v___x_702_ = lean_uint8_to_nat(v___y_695_);
v___x_703_ = lean_unsigned_to_nat(7u);
v___x_704_ = lean_nat_land(v___x_702_, v___x_703_);
v___x_705_ = lean_unsigned_to_nat(18u);
v___x_706_ = lean_nat_shiftl(v___x_704_, v___x_705_);
lean_dec(v___x_704_);
v___x_707_ = lean_unsigned_to_nat(1u);
v___x_708_ = lean_nat_add(v_i_575_, v___x_707_);
v___x_709_ = lean_byte_array_size(v_inp_574_);
v___x_710_ = lean_nat_dec_lt(v___x_708_, v___x_709_);
if (v___x_710_ == 0)
{
uint8_t v___x_711_; 
lean_dec(v___x_708_);
v___x_711_ = 0;
v___y_637_ = v___y_693_;
v___y_638_ = v___x_706_;
v___y_639_ = v___y_694_;
v___y_640_ = v___x_711_;
goto v___jp_636_;
}
else
{
uint8_t v___x_712_; 
v___x_712_ = lean_byte_array_fget(v_inp_574_, v___x_708_);
lean_dec(v___x_708_);
v___y_637_ = v___y_693_;
v___y_638_ = v___x_706_;
v___y_639_ = v___y_694_;
v___y_640_ = v___x_712_;
goto v___jp_636_;
}
}
else
{
lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; uint8_t v___x_721_; 
v___x_713_ = lean_uint8_to_nat(v___y_695_);
v___x_714_ = lean_unsigned_to_nat(15u);
v___x_715_ = lean_nat_land(v___x_713_, v___x_714_);
v___x_716_ = lean_unsigned_to_nat(12u);
v___x_717_ = lean_nat_shiftl(v___x_715_, v___x_716_);
lean_dec(v___x_715_);
v___x_718_ = lean_unsigned_to_nat(1u);
v___x_719_ = lean_nat_add(v_i_575_, v___x_718_);
v___x_720_ = lean_byte_array_size(v_inp_574_);
v___x_721_ = lean_nat_dec_lt(v___x_719_, v___x_720_);
if (v___x_721_ == 0)
{
uint8_t v___x_722_; 
lean_dec(v___x_719_);
v___x_722_ = 0;
v___y_665_ = v___y_693_;
v___y_666_ = v___y_694_;
v___y_667_ = v___x_717_;
v___y_668_ = v___x_722_;
goto v___jp_664_;
}
else
{
uint8_t v___x_723_; 
v___x_723_ = lean_byte_array_fget(v_inp_574_, v___x_719_);
lean_dec(v___x_719_);
v___y_665_ = v___y_693_;
v___y_666_ = v___y_694_;
v___y_667_ = v___x_717_;
v___y_668_ = v___x_723_;
goto v___jp_664_;
}
}
}
else
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_724_ = lean_uint8_to_nat(v___y_695_);
v___x_725_ = lean_unsigned_to_nat(31u);
v___x_726_ = lean_nat_land(v___x_724_, v___x_725_);
v___x_727_ = lean_unsigned_to_nat(6u);
v___x_728_ = lean_nat_shiftl(v___x_726_, v___x_727_);
lean_dec(v___x_726_);
v___x_729_ = lean_unsigned_to_nat(1u);
v___x_730_ = lean_nat_add(v_i_575_, v___x_729_);
v___x_731_ = lean_byte_array_size(v_inp_574_);
v___x_732_ = lean_nat_dec_lt(v___x_730_, v___x_731_);
if (v___x_732_ == 0)
{
uint8_t v___x_733_; 
lean_dec(v___x_730_);
v___x_733_ = 0;
v___y_682_ = v___y_693_;
v___y_683_ = v___x_728_;
v___y_684_ = v___y_694_;
v___y_685_ = v___x_733_;
goto v___jp_681_;
}
else
{
uint8_t v___x_734_; 
v___x_734_ = lean_byte_array_fget(v_inp_574_, v___x_730_);
lean_dec(v___x_730_);
v___y_682_ = v___y_693_;
v___y_683_ = v___x_728_;
v___y_684_ = v___y_694_;
v___y_685_ = v___x_734_;
goto v___jp_681_;
}
}
}
else
{
lean_object* v___x_735_; uint32_t v___x_736_; lean_object* v___x_737_; 
v___x_735_ = lean_uint8_to_nat(v___y_695_);
v___x_736_ = l_Char_ofNat(v___x_735_);
v___x_737_ = lean_unsigned_to_nat(1u);
v___y_598_ = v___y_693_;
v___y_599_ = v___y_694_;
v_fst_600_ = v___x_736_;
v_snd_601_ = v___x_737_;
goto v___jp_597_;
}
}
v___jp_738_:
{
lean_object* v___x_741_; uint8_t v___x_742_; 
v___x_741_ = lean_byte_array_size(v_inp_574_);
v___x_742_ = lean_nat_dec_lt(v_i_575_, v___x_741_);
if (v___x_742_ == 0)
{
uint8_t v___x_743_; 
v___x_743_ = 0;
v___y_693_ = v___y_740_;
v___y_694_ = v___y_739_;
v___y_695_ = v___x_743_;
goto v___jp_692_;
}
else
{
uint8_t v___x_744_; 
v___x_744_ = lean_byte_array_fget(v_inp_574_, v_i_575_);
v___y_693_ = v___y_740_;
v___y_694_ = v___y_739_;
v___y_695_ = v___x_744_;
goto v___jp_692_;
}
}
v___jp_745_:
{
uint8_t v___x_747_; uint8_t v___x_748_; 
v___x_747_ = 48;
v___x_748_ = lean_uint8_dec_le(v___x_747_, v___y_746_);
if (v___x_748_ == 0)
{
v___y_739_ = v___y_746_;
v___y_740_ = v___x_748_;
goto v___jp_738_;
}
else
{
uint8_t v___x_749_; uint8_t v___x_750_; 
v___x_749_ = 57;
v___x_750_ = lean_uint8_dec_le(v___y_746_, v___x_749_);
if (v___x_750_ == 0)
{
v___y_739_ = v___y_746_;
v___y_740_ = v___x_750_;
goto v___jp_738_;
}
else
{
if (v_allowNum_576_ == 0)
{
return v_i_575_;
}
else
{
lean_object* v___x_751_; 
v___x_751_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_digits(v_inp_574_, v_i_575_);
return v___x_751_;
}
}
}
}
v___jp_752_:
{
uint8_t v___x_755_; uint8_t v___x_756_; 
v___x_755_ = 171;
v___x_756_ = lean_uint8_dec_eq(v___y_754_, v___x_755_);
if (v___x_756_ == 0)
{
v___y_746_ = v___y_753_;
goto v___jp_745_;
}
else
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_757_ = lean_unsigned_to_nat(2u);
v___x_758_ = lean_nat_add(v_i_575_, v___x_757_);
lean_dec(v_i_575_);
v___x_759_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanComponent_go(v_inp_574_, v___x_758_);
return v___x_759_;
}
}
v___jp_760_:
{
uint8_t v___x_762_; uint8_t v___x_763_; 
v___x_762_ = 194;
v___x_763_ = lean_uint8_dec_eq(v___y_761_, v___x_762_);
if (v___x_763_ == 0)
{
v___y_746_ = v___y_761_;
goto v___jp_745_;
}
else
{
lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; uint8_t v___x_767_; 
v___x_764_ = lean_unsigned_to_nat(1u);
v___x_765_ = lean_nat_add(v_i_575_, v___x_764_);
v___x_766_ = lean_byte_array_size(v_inp_574_);
v___x_767_ = lean_nat_dec_lt(v___x_765_, v___x_766_);
if (v___x_767_ == 0)
{
uint8_t v___x_768_; 
lean_dec(v___x_765_);
v___x_768_ = 0;
v___y_753_ = v___y_761_;
v___y_754_ = v___x_768_;
goto v___jp_752_;
}
else
{
uint8_t v___x_769_; 
v___x_769_ = lean_byte_array_fget(v_inp_574_, v___x_765_);
lean_dec(v___x_765_);
v___y_753_ = v___y_761_;
v___y_754_ = v___x_769_;
goto v___jp_752_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanComponent___boxed(lean_object* v_inp_774_, lean_object* v_i_775_, lean_object* v_allowNum_776_){
_start:
{
uint8_t v_allowNum_boxed_777_; lean_object* v_res_778_; 
v_allowNum_boxed_777_ = lean_unbox(v_allowNum_776_);
v_res_778_ = l_Lean_Elab_RawTerm_scanComponent(v_inp_774_, v_i_775_, v_allowNum_boxed_777_);
lean_dec_ref(v_inp_774_);
return v_res_778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanName_loop(lean_object* v_inp_779_, lean_object* v_e_780_){
_start:
{
uint8_t v___y_782_; lean_object* v___x_790_; uint8_t v___x_791_; 
v___x_790_ = lean_byte_array_size(v_inp_779_);
v___x_791_ = lean_nat_dec_lt(v_e_780_, v___x_790_);
if (v___x_791_ == 0)
{
uint8_t v___x_792_; 
v___x_792_ = 0;
v___y_782_ = v___x_792_;
goto v___jp_781_;
}
else
{
uint8_t v___x_793_; 
v___x_793_ = lean_byte_array_fget(v_inp_779_, v_e_780_);
v___y_782_ = v___x_793_;
goto v___jp_781_;
}
v___jp_781_:
{
uint8_t v___x_783_; uint8_t v___x_784_; 
v___x_783_ = 46;
v___x_784_ = lean_uint8_dec_eq(v___y_782_, v___x_783_);
if (v___x_784_ == 0)
{
return v_e_780_;
}
else
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v_e_x27_787_; uint8_t v___x_788_; 
v___x_785_ = lean_unsigned_to_nat(1u);
v___x_786_ = lean_nat_add(v_e_780_, v___x_785_);
lean_inc(v___x_786_);
v_e_x27_787_ = l_Lean_Elab_RawTerm_scanComponent(v_inp_779_, v___x_786_, v___x_784_);
v___x_788_ = lean_nat_dec_eq(v_e_x27_787_, v___x_786_);
lean_dec(v___x_786_);
if (v___x_788_ == 0)
{
lean_dec(v_e_780_);
v_e_780_ = v_e_x27_787_;
goto _start;
}
else
{
lean_dec(v_e_x27_787_);
return v_e_780_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanName_loop___boxed(lean_object* v_inp_794_, lean_object* v_e_795_){
_start:
{
lean_object* v_res_796_; 
v_res_796_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanName_loop(v_inp_794_, v_e_795_);
lean_dec_ref(v_inp_794_);
return v_res_796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanName(lean_object* v_inp_797_, lean_object* v_i_798_){
_start:
{
uint8_t v___x_799_; lean_object* v_e_800_; uint8_t v___x_801_; 
v___x_799_ = 0;
lean_inc(v_i_798_);
v_e_800_ = l_Lean_Elab_RawTerm_scanComponent(v_inp_797_, v_i_798_, v___x_799_);
v___x_801_ = lean_nat_dec_eq(v_e_800_, v_i_798_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; 
lean_dec(v_i_798_);
v___x_802_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_scanName_loop(v_inp_797_, v_e_800_);
return v___x_802_;
}
else
{
lean_dec(v_e_800_);
return v_i_798_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanName___boxed(lean_object* v_inp_803_, lean_object* v_i_804_){
_start:
{
lean_object* v_res_805_; 
v_res_805_ = l_Lean_Elab_RawTerm_scanName(v_inp_803_, v_i_804_);
lean_dec_ref(v_inp_803_);
return v_res_805_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_RawTerm_substr_spec__0(lean_object* v_msg_807_){
_start:
{
lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_808_ = ((lean_object*)(l_panic___at___00Lean_Elab_RawTerm_substr_spec__0___closed__0));
v___x_809_ = lean_panic_fn_borrowed(v___x_808_, v_msg_807_);
return v___x_809_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_substr___closed__3(void){
_start:
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; 
v___x_813_ = ((lean_object*)(l_Lean_Elab_RawTerm_substr___closed__2));
v___x_814_ = lean_unsigned_to_nat(46u);
v___x_815_ = lean_unsigned_to_nat(193u);
v___x_816_ = ((lean_object*)(l_Lean_Elab_RawTerm_substr___closed__1));
v___x_817_ = ((lean_object*)(l_Lean_Elab_RawTerm_substr___closed__0));
v___x_818_ = l_mkPanicMessageWithDecl(v___x_817_, v___x_816_, v___x_815_, v___x_814_, v___x_813_);
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_substr(lean_object* v_inp_819_, lean_object* v_s_820_, lean_object* v_e_821_){
_start:
{
lean_object* v___x_822_; uint8_t v___x_823_; 
v___x_822_ = l_ByteArray_extract(v_inp_819_, v_s_820_, v_e_821_);
v___x_823_ = lean_string_validate_utf8(v___x_822_);
if (v___x_823_ == 0)
{
lean_object* v___x_824_; lean_object* v___x_825_; 
lean_dec_ref(v___x_822_);
v___x_824_ = lean_obj_once(&l_Lean_Elab_RawTerm_substr___closed__3, &l_Lean_Elab_RawTerm_substr___closed__3_once, _init_l_Lean_Elab_RawTerm_substr___closed__3);
v___x_825_ = l_panic___at___00Lean_Elab_RawTerm_substr_spec__0(v___x_824_);
return v___x_825_;
}
else
{
lean_object* v___x_826_; 
v___x_826_ = lean_string_from_utf8_unchecked(v___x_822_);
return v___x_826_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_substr___boxed(lean_object* v_inp_827_, lean_object* v_s_828_, lean_object* v_e_829_){
_start:
{
lean_object* v_res_830_; 
v_res_830_ = l_Lean_Elab_RawTerm_substr(v_inp_827_, v_s_828_, v_e_829_);
lean_dec(v_e_829_);
lean_dec(v_s_828_);
lean_dec_ref(v_inp_827_);
return v_res_830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_mkNameOf_go(lean_object* v_inp_831_, lean_object* v_e_832_, lean_object* v_acc_833_, lean_object* v_i_834_){
_start:
{
uint8_t v___x_835_; lean_object* v_ce_836_; lean_object* v___y_838_; uint8_t v___y_847_; lean_object* v___x_865_; uint8_t v___x_866_; 
v___x_835_ = 1;
lean_inc(v_i_834_);
v_ce_836_ = l_Lean_Elab_RawTerm_scanComponent(v_inp_831_, v_i_834_, v___x_835_);
v___x_865_ = lean_byte_array_size(v_inp_831_);
v___x_866_ = lean_nat_dec_lt(v_i_834_, v___x_865_);
if (v___x_866_ == 0)
{
uint8_t v___x_867_; 
v___x_867_ = 0;
v___y_847_ = v___x_867_;
goto v___jp_846_;
}
else
{
uint8_t v___x_868_; 
v___x_868_ = lean_byte_array_fget(v_inp_831_, v_i_834_);
v___y_847_ = v___x_868_;
goto v___jp_846_;
}
v___jp_837_:
{
uint8_t v___x_839_; 
v___x_839_ = lean_nat_dec_lt(v_ce_836_, v_e_832_);
if (v___x_839_ == 0)
{
lean_dec(v_ce_836_);
return v___y_838_;
}
else
{
lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_840_ = lean_unsigned_to_nat(1u);
v___x_841_ = lean_nat_add(v_ce_836_, v___x_840_);
lean_dec(v_ce_836_);
v_acc_833_ = v___y_838_;
v_i_834_ = v___x_841_;
goto _start;
}
}
v___jp_843_:
{
lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_844_ = l_Lean_Elab_RawTerm_substr(v_inp_831_, v_i_834_, v_ce_836_);
lean_dec(v_i_834_);
v___x_845_ = l_Lean_Name_str___override(v_acc_833_, v___x_844_);
v___y_838_ = v___x_845_;
goto v___jp_837_;
}
v___jp_846_:
{
uint8_t v___x_848_; uint8_t v___x_849_; 
v___x_848_ = 194;
v___x_849_ = lean_uint8_dec_eq(v___y_847_, v___x_848_);
if (v___x_849_ == 0)
{
uint8_t v___x_850_; uint8_t v___x_851_; 
v___x_850_ = 48;
v___x_851_ = lean_uint8_dec_le(v___x_850_, v___y_847_);
if (v___x_851_ == 0)
{
goto v___jp_843_;
}
else
{
uint8_t v___x_852_; uint8_t v___x_853_; 
v___x_852_ = 57;
v___x_853_ = lean_uint8_dec_le(v___y_847_, v___x_852_);
if (v___x_853_ == 0)
{
goto v___jp_843_;
}
else
{
lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_854_ = l_Lean_Elab_RawTerm_substr(v_inp_831_, v_i_834_, v_ce_836_);
lean_dec(v_i_834_);
v___x_855_ = lean_unsigned_to_nat(0u);
v___x_856_ = lean_string_utf8_byte_size(v___x_854_);
v___x_857_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_857_, 0, v___x_854_);
lean_ctor_set(v___x_857_, 1, v___x_855_);
lean_ctor_set(v___x_857_, 2, v___x_856_);
v___x_858_ = l_String_Slice_toNatImpl_x21(v___x_857_);
v___x_859_ = l_Lean_Name_num___override(v_acc_833_, v___x_858_);
v___y_838_ = v___x_859_;
goto v___jp_837_;
}
}
}
else
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_860_ = lean_unsigned_to_nat(2u);
v___x_861_ = lean_nat_add(v_i_834_, v___x_860_);
lean_dec(v_i_834_);
v___x_862_ = lean_nat_sub(v_ce_836_, v___x_860_);
v___x_863_ = l_Lean_Elab_RawTerm_substr(v_inp_831_, v___x_861_, v___x_862_);
lean_dec(v___x_862_);
lean_dec(v___x_861_);
v___x_864_ = l_Lean_Name_str___override(v_acc_833_, v___x_863_);
v___y_838_ = v___x_864_;
goto v___jp_837_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_mkNameOf_go___boxed(lean_object* v_inp_869_, lean_object* v_e_870_, lean_object* v_acc_871_, lean_object* v_i_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_mkNameOf_go(v_inp_869_, v_e_870_, v_acc_871_, v_i_872_);
lean_dec(v_e_870_);
lean_dec_ref(v_inp_869_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_mkNameOf(lean_object* v_inp_874_, lean_object* v_s_875_, lean_object* v_e_876_){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_877_ = lean_box(0);
v___x_878_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_mkNameOf_go(v_inp_874_, v_e_876_, v___x_877_, v_s_875_);
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_mkNameOf___boxed(lean_object* v_inp_879_, lean_object* v_s_880_, lean_object* v_e_881_){
_start:
{
lean_object* v_res_882_; 
v_res_882_ = l_Lean_Elab_RawTerm_mkNameOf(v_inp_879_, v_s_880_, v_e_881_);
lean_dec(v_e_881_);
lean_dec_ref(v_inp_879_);
return v_res_882_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_isTokAtFrom_go(lean_object* v_inp_883_, lean_object* v_p_884_, lean_object* v_tok_885_, lean_object* v_i_886_){
_start:
{
uint8_t v___y_888_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; uint8_t v___x_897_; 
v___x_894_ = lean_string_utf8_byte_size(v_tok_885_);
v___x_895_ = lean_unsigned_to_nat(1u);
v___x_896_ = lean_nat_add(v_i_886_, v___x_895_);
v___x_897_ = lean_nat_dec_le(v___x_896_, v___x_894_);
lean_dec(v___x_896_);
if (v___x_897_ == 0)
{
uint8_t v___x_898_; 
lean_dec(v_i_886_);
v___x_898_ = 1;
return v___x_898_;
}
else
{
lean_object* v___x_899_; lean_object* v___x_900_; uint8_t v___x_901_; 
v___x_899_ = lean_nat_add(v_p_884_, v_i_886_);
v___x_900_ = lean_byte_array_size(v_inp_883_);
v___x_901_ = lean_nat_dec_lt(v___x_899_, v___x_900_);
if (v___x_901_ == 0)
{
uint8_t v___x_902_; 
lean_dec(v___x_899_);
v___x_902_ = 0;
v___y_888_ = v___x_902_;
goto v___jp_887_;
}
else
{
uint8_t v___x_903_; 
v___x_903_ = lean_byte_array_fget(v_inp_883_, v___x_899_);
lean_dec(v___x_899_);
v___y_888_ = v___x_903_;
goto v___jp_887_;
}
}
v___jp_887_:
{
uint8_t v___x_889_; uint8_t v___x_890_; 
lean_inc(v_i_886_);
v___x_889_ = lean_string_get_byte_fast(v_tok_885_, v_i_886_);
v___x_890_ = lean_uint8_dec_eq(v___y_888_, v___x_889_);
if (v___x_890_ == 0)
{
lean_dec(v_i_886_);
return v___x_890_;
}
else
{
lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_891_ = lean_unsigned_to_nat(1u);
v___x_892_ = lean_nat_add(v_i_886_, v___x_891_);
lean_dec(v_i_886_);
v_i_886_ = v___x_892_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_isTokAtFrom_go___boxed(lean_object* v_inp_904_, lean_object* v_p_905_, lean_object* v_tok_906_, lean_object* v_i_907_){
_start:
{
uint8_t v_res_908_; lean_object* v_r_909_; 
v_res_908_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_isTokAtFrom_go(v_inp_904_, v_p_905_, v_tok_906_, v_i_907_);
lean_dec_ref(v_tok_906_);
lean_dec(v_p_905_);
lean_dec_ref(v_inp_904_);
v_r_909_ = lean_box(v_res_908_);
return v_r_909_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isTokAtFrom(lean_object* v_inp_910_, lean_object* v_p_911_, lean_object* v_tok_912_, lean_object* v_i_913_){
_start:
{
uint8_t v___x_914_; 
v___x_914_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_isTokAtFrom_go(v_inp_910_, v_p_911_, v_tok_912_, v_i_913_);
return v___x_914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isTokAtFrom___boxed(lean_object* v_inp_915_, lean_object* v_p_916_, lean_object* v_tok_917_, lean_object* v_i_918_){
_start:
{
uint8_t v_res_919_; lean_object* v_r_920_; 
v_res_919_ = l_Lean_Elab_RawTerm_isTokAtFrom(v_inp_915_, v_p_916_, v_tok_917_, v_i_918_);
lean_dec_ref(v_tok_917_);
lean_dec(v_p_916_);
lean_dec_ref(v_inp_915_);
v_r_920_ = lean_box(v_res_919_);
return v_r_920_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isTokAt(lean_object* v_inp_921_, lean_object* v_p_922_, lean_object* v_tok_923_){
_start:
{
lean_object* v___x_924_; lean_object* v___x_925_; uint8_t v___x_926_; 
v___x_924_ = lean_string_utf8_byte_size(v_tok_923_);
v___x_925_ = lean_unsigned_to_nat(1u);
v___x_926_ = lean_nat_dec_le(v___x_925_, v___x_924_);
if (v___x_926_ == 0)
{
uint8_t v___x_927_; 
v___x_927_ = 1;
return v___x_927_;
}
else
{
lean_object* v___x_928_; uint8_t v___y_930_; lean_object* v___x_934_; uint8_t v___x_935_; 
v___x_928_ = lean_unsigned_to_nat(0u);
v___x_934_ = lean_byte_array_size(v_inp_921_);
v___x_935_ = lean_nat_dec_lt(v_p_922_, v___x_934_);
if (v___x_935_ == 0)
{
uint8_t v___x_936_; 
v___x_936_ = 0;
v___y_930_ = v___x_936_;
goto v___jp_929_;
}
else
{
uint8_t v___x_937_; 
v___x_937_ = lean_byte_array_fget(v_inp_921_, v_p_922_);
v___y_930_ = v___x_937_;
goto v___jp_929_;
}
v___jp_929_:
{
uint8_t v___x_931_; uint8_t v___x_932_; 
v___x_931_ = lean_string_get_byte_fast(v_tok_923_, v___x_928_);
v___x_932_ = lean_uint8_dec_eq(v___y_930_, v___x_931_);
if (v___x_932_ == 0)
{
return v___x_932_;
}
else
{
uint8_t v___x_933_; 
v___x_933_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_isTokAtFrom_go(v_inp_921_, v_p_922_, v_tok_923_, v___x_925_);
return v___x_933_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isTokAt___boxed(lean_object* v_inp_938_, lean_object* v_p_939_, lean_object* v_tok_940_){
_start:
{
uint8_t v_res_941_; lean_object* v_r_942_; 
v_res_941_ = l_Lean_Elab_RawTerm_isTokAt(v_inp_938_, v_p_939_, v_tok_940_);
lean_dec_ref(v_tok_940_);
lean_dec(v_p_939_);
lean_dec_ref(v_inp_938_);
v_r_942_ = lean_box(v_res_941_);
return v_r_942_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isKwAt(lean_object* v_inp_943_, lean_object* v_p_944_, lean_object* v_kw_945_){
_start:
{
uint8_t v___y_947_; lean_object* v___y_948_; uint8_t v___y_967_; lean_object* v___y_968_; uint8_t v___y_976_; lean_object* v___y_977_; uint8_t v___y_985_; lean_object* v_fst_986_; lean_object* v___y_994_; uint8_t v___y_995_; lean_object* v___y_996_; uint8_t v___y_997_; uint8_t v___y_1004_; lean_object* v___y_1005_; lean_object* v___y_1006_; uint8_t v___y_1007_; lean_object* v___y_1008_; uint8_t v___y_1009_; uint8_t v___y_1021_; lean_object* v___y_1022_; uint8_t v___y_1023_; lean_object* v___y_1024_; uint8_t v___y_1025_; lean_object* v___y_1038_; uint8_t v___y_1039_; lean_object* v___y_1040_; uint8_t v___y_1041_; uint8_t v___y_1048_; lean_object* v___y_1049_; uint8_t v___y_1050_; lean_object* v___y_1051_; uint8_t v___y_1052_; uint8_t v___y_1065_; lean_object* v___y_1066_; uint8_t v___y_1067_; uint8_t v___y_1075_; lean_object* v___y_1076_; uint8_t v___y_1077_; uint8_t v___y_1078_; lean_object* v___y_1119_; uint8_t v___y_1120_; lean_object* v___x_1136_; lean_object* v___x_1137_; uint8_t v___x_1138_; 
v___x_1136_ = lean_string_utf8_byte_size(v_kw_945_);
v___x_1137_ = lean_unsigned_to_nat(1u);
v___x_1138_ = lean_nat_dec_le(v___x_1137_, v___x_1136_);
if (v___x_1138_ == 0)
{
goto v___jp_1129_;
}
else
{
lean_object* v___x_1139_; uint8_t v___y_1141_; lean_object* v___x_1145_; uint8_t v___x_1146_; 
v___x_1139_ = lean_unsigned_to_nat(0u);
v___x_1145_ = lean_byte_array_size(v_inp_943_);
v___x_1146_ = lean_nat_dec_lt(v_p_944_, v___x_1145_);
if (v___x_1146_ == 0)
{
uint8_t v___x_1147_; 
v___x_1147_ = 0;
v___y_1141_ = v___x_1147_;
goto v___jp_1140_;
}
else
{
uint8_t v___x_1148_; 
v___x_1148_ = lean_byte_array_fget(v_inp_943_, v_p_944_);
v___y_1141_ = v___x_1148_;
goto v___jp_1140_;
}
v___jp_1140_:
{
uint8_t v___x_1142_; uint8_t v___x_1143_; 
v___x_1142_ = lean_string_get_byte_fast(v_kw_945_, v___x_1139_);
v___x_1143_ = lean_uint8_dec_eq(v___y_1141_, v___x_1142_);
if (v___x_1143_ == 0)
{
return v___x_1143_;
}
else
{
uint8_t v___x_1144_; 
v___x_1144_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_isTokAtFrom_go(v_inp_943_, v_p_944_, v_kw_945_, v___x_1137_);
if (v___x_1144_ == 0)
{
return v___x_1144_;
}
else
{
goto v___jp_1129_;
}
}
}
}
v___jp_946_:
{
uint32_t v___x_949_; uint32_t v___x_950_; uint8_t v___x_951_; 
v___x_949_ = 95;
v___x_950_ = lean_unbox_uint32(v___y_948_);
v___x_951_ = lean_uint32_dec_eq(v___x_950_, v___x_949_);
if (v___x_951_ == 0)
{
uint32_t v___x_952_; uint32_t v___x_953_; uint8_t v___x_954_; 
v___x_952_ = 39;
v___x_953_ = lean_unbox_uint32(v___y_948_);
v___x_954_ = lean_uint32_dec_eq(v___x_953_, v___x_952_);
if (v___x_954_ == 0)
{
uint32_t v___x_955_; uint32_t v___x_956_; uint8_t v___x_957_; 
v___x_955_ = 33;
v___x_956_ = lean_unbox_uint32(v___y_948_);
v___x_957_ = lean_uint32_dec_eq(v___x_956_, v___x_955_);
if (v___x_957_ == 0)
{
uint32_t v___x_958_; uint32_t v___x_959_; uint8_t v___x_960_; 
v___x_958_ = 63;
v___x_959_ = lean_unbox_uint32(v___y_948_);
v___x_960_ = lean_uint32_dec_eq(v___x_959_, v___x_958_);
if (v___x_960_ == 0)
{
uint32_t v___x_961_; uint8_t v___x_962_; 
v___x_961_ = lean_unbox_uint32(v___y_948_);
v___x_962_ = l_Lean_isLetterLike(v___x_961_);
if (v___x_962_ == 0)
{
uint32_t v___x_963_; uint8_t v___x_964_; 
v___x_963_ = lean_unbox_uint32(v___y_948_);
lean_dec(v___y_948_);
v___x_964_ = l_Lean_isSubScriptAlnum(v___x_963_);
if (v___x_964_ == 0)
{
uint8_t v___x_965_; 
v___x_965_ = 1;
return v___x_965_;
}
else
{
return v___y_947_;
}
}
else
{
lean_dec(v___y_948_);
return v___y_947_;
}
}
else
{
lean_dec(v___y_948_);
return v___y_947_;
}
}
else
{
lean_dec(v___y_948_);
return v___y_947_;
}
}
else
{
lean_dec(v___y_948_);
return v___y_947_;
}
}
else
{
lean_dec(v___y_948_);
return v___y_947_;
}
}
v___jp_966_:
{
uint32_t v___x_969_; uint32_t v___x_970_; uint8_t v___x_971_; 
v___x_969_ = 48;
v___x_970_ = lean_unbox_uint32(v___y_968_);
v___x_971_ = lean_uint32_dec_le(v___x_969_, v___x_970_);
if (v___x_971_ == 0)
{
v___y_947_ = v___y_967_;
v___y_948_ = v___y_968_;
goto v___jp_946_;
}
else
{
uint32_t v___x_972_; uint32_t v___x_973_; uint8_t v___x_974_; 
v___x_972_ = 57;
v___x_973_ = lean_unbox_uint32(v___y_968_);
v___x_974_ = lean_uint32_dec_le(v___x_973_, v___x_972_);
if (v___x_974_ == 0)
{
v___y_947_ = v___y_967_;
v___y_948_ = v___y_968_;
goto v___jp_946_;
}
else
{
lean_dec(v___y_968_);
return v___y_967_;
}
}
}
v___jp_975_:
{
uint32_t v___x_978_; uint32_t v___x_979_; uint8_t v___x_980_; 
v___x_978_ = 97;
v___x_979_ = lean_unbox_uint32(v___y_977_);
v___x_980_ = lean_uint32_dec_le(v___x_978_, v___x_979_);
if (v___x_980_ == 0)
{
v___y_967_ = v___y_976_;
v___y_968_ = v___y_977_;
goto v___jp_966_;
}
else
{
uint32_t v___x_981_; uint32_t v___x_982_; uint8_t v___x_983_; 
v___x_981_ = 122;
v___x_982_ = lean_unbox_uint32(v___y_977_);
v___x_983_ = lean_uint32_dec_le(v___x_982_, v___x_981_);
if (v___x_983_ == 0)
{
v___y_967_ = v___y_976_;
v___y_968_ = v___y_977_;
goto v___jp_966_;
}
else
{
lean_dec(v___y_977_);
return v___y_976_;
}
}
}
v___jp_984_:
{
uint32_t v___x_987_; uint32_t v___x_988_; uint8_t v___x_989_; 
v___x_987_ = 65;
v___x_988_ = lean_unbox_uint32(v_fst_986_);
v___x_989_ = lean_uint32_dec_le(v___x_987_, v___x_988_);
if (v___x_989_ == 0)
{
v___y_976_ = v___y_985_;
v___y_977_ = v_fst_986_;
goto v___jp_975_;
}
else
{
uint32_t v___x_990_; uint32_t v___x_991_; uint8_t v___x_992_; 
v___x_990_ = 90;
v___x_991_ = lean_unbox_uint32(v_fst_986_);
v___x_992_ = lean_uint32_dec_le(v___x_991_, v___x_990_);
if (v___x_992_ == 0)
{
v___y_976_ = v___y_985_;
v___y_977_ = v_fst_986_;
goto v___jp_975_;
}
else
{
lean_dec(v_fst_986_);
return v___y_985_;
}
}
}
v___jp_993_:
{
lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v_c_1000_; uint32_t v___x_1001_; lean_object* v___x_1002_; 
v___x_998_ = lean_uint8_to_nat(v___y_997_);
v___x_999_ = lean_nat_land(v___x_998_, v___y_994_);
v_c_1000_ = lean_nat_lor(v___y_996_, v___x_999_);
lean_dec(v___x_999_);
lean_dec(v___y_996_);
v___x_1001_ = l_Char_ofNat(v_c_1000_);
lean_dec(v_c_1000_);
v___x_1002_ = lean_box_uint32(v___x_1001_);
v___y_985_ = v___y_995_;
v_fst_986_ = v___x_1002_;
goto v___jp_984_;
}
v___jp_1003_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; uint8_t v___x_1018_; 
v___x_1010_ = lean_uint8_to_nat(v___y_1009_);
v___x_1011_ = lean_nat_land(v___x_1010_, v___y_1006_);
v___x_1012_ = lean_unsigned_to_nat(6u);
v___x_1013_ = lean_nat_shiftl(v___x_1011_, v___x_1012_);
lean_dec(v___x_1011_);
v___x_1014_ = lean_nat_lor(v___y_1008_, v___x_1013_);
lean_dec(v___x_1013_);
lean_dec(v___y_1008_);
v___x_1015_ = lean_unsigned_to_nat(3u);
v___x_1016_ = lean_nat_add(v___y_1005_, v___x_1015_);
lean_dec(v___y_1005_);
v___x_1017_ = lean_byte_array_size(v_inp_943_);
v___x_1018_ = lean_nat_dec_lt(v___x_1016_, v___x_1017_);
if (v___x_1018_ == 0)
{
lean_dec(v___x_1016_);
v___y_994_ = v___y_1006_;
v___y_995_ = v___y_1007_;
v___y_996_ = v___x_1014_;
v___y_997_ = v___y_1004_;
goto v___jp_993_;
}
else
{
uint8_t v___x_1019_; 
v___x_1019_ = lean_byte_array_fget(v_inp_943_, v___x_1016_);
lean_dec(v___x_1016_);
v___y_994_ = v___y_1006_;
v___y_995_ = v___y_1007_;
v___y_996_ = v___x_1014_;
v___y_997_ = v___x_1019_;
goto v___jp_993_;
}
}
v___jp_1020_:
{
lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; 
v___x_1026_ = lean_uint8_to_nat(v___y_1025_);
v___x_1027_ = lean_unsigned_to_nat(63u);
v___x_1028_ = lean_nat_land(v___x_1026_, v___x_1027_);
v___x_1029_ = lean_unsigned_to_nat(12u);
v___x_1030_ = lean_nat_shiftl(v___x_1028_, v___x_1029_);
lean_dec(v___x_1028_);
v___x_1031_ = lean_nat_lor(v___y_1024_, v___x_1030_);
lean_dec(v___x_1030_);
lean_dec(v___y_1024_);
v___x_1032_ = lean_unsigned_to_nat(2u);
v___x_1033_ = lean_nat_add(v___y_1022_, v___x_1032_);
v___x_1034_ = lean_byte_array_size(v_inp_943_);
v___x_1035_ = lean_nat_dec_lt(v___x_1033_, v___x_1034_);
if (v___x_1035_ == 0)
{
lean_dec(v___x_1033_);
v___y_1004_ = v___y_1021_;
v___y_1005_ = v___y_1022_;
v___y_1006_ = v___x_1027_;
v___y_1007_ = v___y_1023_;
v___y_1008_ = v___x_1031_;
v___y_1009_ = v___y_1021_;
goto v___jp_1003_;
}
else
{
uint8_t v___x_1036_; 
v___x_1036_ = lean_byte_array_fget(v_inp_943_, v___x_1033_);
lean_dec(v___x_1033_);
v___y_1004_ = v___y_1021_;
v___y_1005_ = v___y_1022_;
v___y_1006_ = v___x_1027_;
v___y_1007_ = v___y_1023_;
v___y_1008_ = v___x_1031_;
v___y_1009_ = v___x_1036_;
goto v___jp_1003_;
}
}
v___jp_1037_:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v_c_1044_; uint32_t v___x_1045_; lean_object* v___x_1046_; 
v___x_1042_ = lean_uint8_to_nat(v___y_1041_);
v___x_1043_ = lean_nat_land(v___x_1042_, v___y_1038_);
v_c_1044_ = lean_nat_lor(v___y_1040_, v___x_1043_);
lean_dec(v___x_1043_);
lean_dec(v___y_1040_);
v___x_1045_ = l_Char_ofNat(v_c_1044_);
lean_dec(v_c_1044_);
v___x_1046_ = lean_box_uint32(v___x_1045_);
v___y_985_ = v___y_1039_;
v_fst_986_ = v___x_1046_;
goto v___jp_984_;
}
v___jp_1047_:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; uint8_t v___x_1062_; 
v___x_1053_ = lean_uint8_to_nat(v___y_1052_);
v___x_1054_ = lean_unsigned_to_nat(63u);
v___x_1055_ = lean_nat_land(v___x_1053_, v___x_1054_);
v___x_1056_ = lean_unsigned_to_nat(6u);
v___x_1057_ = lean_nat_shiftl(v___x_1055_, v___x_1056_);
lean_dec(v___x_1055_);
v___x_1058_ = lean_nat_lor(v___y_1051_, v___x_1057_);
lean_dec(v___x_1057_);
lean_dec(v___y_1051_);
v___x_1059_ = lean_unsigned_to_nat(2u);
v___x_1060_ = lean_nat_add(v___y_1049_, v___x_1059_);
lean_dec(v___y_1049_);
v___x_1061_ = lean_byte_array_size(v_inp_943_);
v___x_1062_ = lean_nat_dec_lt(v___x_1060_, v___x_1061_);
if (v___x_1062_ == 0)
{
lean_dec(v___x_1060_);
v___y_1038_ = v___x_1054_;
v___y_1039_ = v___y_1050_;
v___y_1040_ = v___x_1058_;
v___y_1041_ = v___y_1048_;
goto v___jp_1037_;
}
else
{
uint8_t v___x_1063_; 
v___x_1063_ = lean_byte_array_fget(v_inp_943_, v___x_1060_);
lean_dec(v___x_1060_);
v___y_1038_ = v___x_1054_;
v___y_1039_ = v___y_1050_;
v___y_1040_ = v___x_1058_;
v___y_1041_ = v___x_1063_;
goto v___jp_1037_;
}
}
v___jp_1064_:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v_c_1071_; uint32_t v___x_1072_; lean_object* v___x_1073_; 
v___x_1068_ = lean_uint8_to_nat(v___y_1067_);
v___x_1069_ = lean_unsigned_to_nat(63u);
v___x_1070_ = lean_nat_land(v___x_1068_, v___x_1069_);
v_c_1071_ = lean_nat_lor(v___y_1066_, v___x_1070_);
lean_dec(v___x_1070_);
lean_dec(v___y_1066_);
v___x_1072_ = l_Char_ofNat(v_c_1071_);
lean_dec(v_c_1071_);
v___x_1073_ = lean_box_uint32(v___x_1072_);
v___y_985_ = v___y_1065_;
v_fst_986_ = v___x_1073_;
goto v___jp_984_;
}
v___jp_1074_:
{
uint8_t v___x_1079_; uint8_t v___x_1080_; 
v___x_1079_ = 128;
v___x_1080_ = lean_uint8_dec_lt(v___y_1078_, v___x_1079_);
if (v___x_1080_ == 0)
{
uint8_t v___x_1081_; uint8_t v___x_1082_; 
v___x_1081_ = 224;
v___x_1082_ = lean_uint8_dec_lt(v___y_1078_, v___x_1081_);
if (v___x_1082_ == 0)
{
uint8_t v___x_1083_; uint8_t v___x_1084_; 
v___x_1083_ = 240;
v___x_1084_ = lean_uint8_dec_lt(v___y_1078_, v___x_1083_);
if (v___x_1084_ == 0)
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; uint8_t v___x_1093_; 
v___x_1085_ = lean_uint8_to_nat(v___y_1078_);
v___x_1086_ = lean_unsigned_to_nat(7u);
v___x_1087_ = lean_nat_land(v___x_1085_, v___x_1086_);
v___x_1088_ = lean_unsigned_to_nat(18u);
v___x_1089_ = lean_nat_shiftl(v___x_1087_, v___x_1088_);
lean_dec(v___x_1087_);
v___x_1090_ = lean_unsigned_to_nat(1u);
v___x_1091_ = lean_nat_add(v___y_1076_, v___x_1090_);
v___x_1092_ = lean_byte_array_size(v_inp_943_);
v___x_1093_ = lean_nat_dec_lt(v___x_1091_, v___x_1092_);
if (v___x_1093_ == 0)
{
lean_dec(v___x_1091_);
v___y_1021_ = v___y_1075_;
v___y_1022_ = v___y_1076_;
v___y_1023_ = v___y_1077_;
v___y_1024_ = v___x_1089_;
v___y_1025_ = v___y_1075_;
goto v___jp_1020_;
}
else
{
uint8_t v___x_1094_; 
v___x_1094_ = lean_byte_array_fget(v_inp_943_, v___x_1091_);
lean_dec(v___x_1091_);
v___y_1021_ = v___y_1075_;
v___y_1022_ = v___y_1076_;
v___y_1023_ = v___y_1077_;
v___y_1024_ = v___x_1089_;
v___y_1025_ = v___x_1094_;
goto v___jp_1020_;
}
}
else
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v___x_1095_ = lean_uint8_to_nat(v___y_1078_);
v___x_1096_ = lean_unsigned_to_nat(15u);
v___x_1097_ = lean_nat_land(v___x_1095_, v___x_1096_);
v___x_1098_ = lean_unsigned_to_nat(12u);
v___x_1099_ = lean_nat_shiftl(v___x_1097_, v___x_1098_);
lean_dec(v___x_1097_);
v___x_1100_ = lean_unsigned_to_nat(1u);
v___x_1101_ = lean_nat_add(v___y_1076_, v___x_1100_);
v___x_1102_ = lean_byte_array_size(v_inp_943_);
v___x_1103_ = lean_nat_dec_lt(v___x_1101_, v___x_1102_);
if (v___x_1103_ == 0)
{
lean_dec(v___x_1101_);
v___y_1048_ = v___y_1075_;
v___y_1049_ = v___y_1076_;
v___y_1050_ = v___y_1077_;
v___y_1051_ = v___x_1099_;
v___y_1052_ = v___y_1075_;
goto v___jp_1047_;
}
else
{
uint8_t v___x_1104_; 
v___x_1104_ = lean_byte_array_fget(v_inp_943_, v___x_1101_);
lean_dec(v___x_1101_);
v___y_1048_ = v___y_1075_;
v___y_1049_ = v___y_1076_;
v___y_1050_ = v___y_1077_;
v___y_1051_ = v___x_1099_;
v___y_1052_ = v___x_1104_;
goto v___jp_1047_;
}
}
}
else
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v___x_1113_; 
v___x_1105_ = lean_uint8_to_nat(v___y_1078_);
v___x_1106_ = lean_unsigned_to_nat(31u);
v___x_1107_ = lean_nat_land(v___x_1105_, v___x_1106_);
v___x_1108_ = lean_unsigned_to_nat(6u);
v___x_1109_ = lean_nat_shiftl(v___x_1107_, v___x_1108_);
lean_dec(v___x_1107_);
v___x_1110_ = lean_unsigned_to_nat(1u);
v___x_1111_ = lean_nat_add(v___y_1076_, v___x_1110_);
lean_dec(v___y_1076_);
v___x_1112_ = lean_byte_array_size(v_inp_943_);
v___x_1113_ = lean_nat_dec_lt(v___x_1111_, v___x_1112_);
if (v___x_1113_ == 0)
{
lean_dec(v___x_1111_);
v___y_1065_ = v___y_1077_;
v___y_1066_ = v___x_1109_;
v___y_1067_ = v___y_1075_;
goto v___jp_1064_;
}
else
{
uint8_t v___x_1114_; 
v___x_1114_ = lean_byte_array_fget(v_inp_943_, v___x_1111_);
lean_dec(v___x_1111_);
v___y_1065_ = v___y_1077_;
v___y_1066_ = v___x_1109_;
v___y_1067_ = v___x_1114_;
goto v___jp_1064_;
}
}
}
else
{
lean_object* v___x_1115_; uint32_t v___x_1116_; lean_object* v___x_1117_; 
lean_dec(v___y_1076_);
v___x_1115_ = lean_uint8_to_nat(v___y_1078_);
v___x_1116_ = l_Char_ofNat(v___x_1115_);
v___x_1117_ = lean_box_uint32(v___x_1116_);
v___y_985_ = v___y_1077_;
v_fst_986_ = v___x_1117_;
goto v___jp_984_;
}
}
v___jp_1118_:
{
uint8_t v___x_1121_; uint8_t v___x_1122_; 
v___x_1121_ = 46;
v___x_1122_ = lean_uint8_dec_eq(v___y_1120_, v___x_1121_);
if (v___x_1122_ == 0)
{
uint8_t v___x_1123_; uint8_t v___x_1124_; 
v___x_1123_ = 0;
v___x_1124_ = lean_uint8_dec_eq(v___y_1120_, v___x_1123_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; uint8_t v___x_1126_; 
v___x_1125_ = lean_byte_array_size(v_inp_943_);
v___x_1126_ = lean_nat_dec_lt(v___y_1119_, v___x_1125_);
if (v___x_1126_ == 0)
{
v___y_1075_ = v___x_1123_;
v___y_1076_ = v___y_1119_;
v___y_1077_ = v___x_1124_;
v___y_1078_ = v___x_1123_;
goto v___jp_1074_;
}
else
{
uint8_t v___x_1127_; 
v___x_1127_ = lean_byte_array_fget(v_inp_943_, v___y_1119_);
v___y_1075_ = v___x_1123_;
v___y_1076_ = v___y_1119_;
v___y_1077_ = v___x_1124_;
v___y_1078_ = v___x_1127_;
goto v___jp_1074_;
}
}
else
{
lean_dec(v___y_1119_);
return v___x_1124_;
}
}
else
{
uint8_t v___x_1128_; 
lean_dec(v___y_1119_);
v___x_1128_ = 0;
return v___x_1128_;
}
}
v___jp_1129_:
{
lean_object* v___x_1130_; lean_object* v_q_1131_; lean_object* v___x_1132_; uint8_t v___x_1133_; 
v___x_1130_ = lean_string_utf8_byte_size(v_kw_945_);
v_q_1131_ = lean_nat_add(v_p_944_, v___x_1130_);
v___x_1132_ = lean_byte_array_size(v_inp_943_);
v___x_1133_ = lean_nat_dec_lt(v_q_1131_, v___x_1132_);
if (v___x_1133_ == 0)
{
uint8_t v___x_1134_; 
v___x_1134_ = 0;
v___y_1119_ = v_q_1131_;
v___y_1120_ = v___x_1134_;
goto v___jp_1118_;
}
else
{
uint8_t v___x_1135_; 
v___x_1135_ = lean_byte_array_fget(v_inp_943_, v_q_1131_);
v___y_1119_ = v_q_1131_;
v___y_1120_ = v___x_1135_;
goto v___jp_1118_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isKwAt___boxed(lean_object* v_inp_1149_, lean_object* v_p_1150_, lean_object* v_kw_1151_){
_start:
{
uint8_t v_res_1152_; lean_object* v_r_1153_; 
v_res_1152_ = l_Lean_Elab_RawTerm_isKwAt(v_inp_1149_, v_p_1150_, v_kw_1151_);
lean_dec_ref(v_kw_1151_);
lean_dec(v_p_1150_);
lean_dec_ref(v_inp_1149_);
v_r_1153_ = lean_box(v_res_1152_);
return v_r_1153_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_RawTerm_isUnderscoreAt(lean_object* v_inp_1154_, lean_object* v_p_1155_){
_start:
{
lean_object* v___y_1157_; uint8_t v___y_1158_; lean_object* v___y_1177_; uint8_t v___y_1178_; lean_object* v___y_1187_; uint8_t v___y_1188_; uint8_t v___y_1197_; lean_object* v_fst_1198_; lean_object* v___y_1207_; lean_object* v___y_1208_; uint8_t v___y_1209_; uint8_t v___y_1210_; lean_object* v___y_1217_; lean_object* v___y_1218_; lean_object* v___y_1219_; uint8_t v___y_1220_; uint8_t v___y_1221_; lean_object* v___y_1234_; lean_object* v___y_1235_; uint8_t v___y_1236_; uint8_t v___y_1237_; lean_object* v___y_1251_; lean_object* v___y_1252_; uint8_t v___y_1253_; uint8_t v___y_1254_; lean_object* v___y_1261_; lean_object* v___y_1262_; uint8_t v___y_1263_; uint8_t v___y_1264_; lean_object* v___y_1278_; uint8_t v___y_1279_; uint8_t v___y_1280_; lean_object* v___y_1288_; lean_object* v___y_1289_; uint8_t v___y_1290_; uint8_t v___y_1291_; uint8_t v___y_1332_; lean_object* v___x_1341_; uint8_t v___x_1342_; 
v___x_1341_ = lean_byte_array_size(v_inp_1154_);
v___x_1342_ = lean_nat_dec_lt(v_p_1155_, v___x_1341_);
if (v___x_1342_ == 0)
{
uint8_t v___x_1343_; 
v___x_1343_ = 0;
v___y_1332_ = v___x_1343_;
goto v___jp_1331_;
}
else
{
uint8_t v___x_1344_; 
v___x_1344_ = lean_byte_array_fget(v_inp_1154_, v_p_1155_);
v___y_1332_ = v___x_1344_;
goto v___jp_1331_;
}
v___jp_1156_:
{
uint32_t v___x_1159_; uint32_t v___x_1160_; uint8_t v___x_1161_; 
v___x_1159_ = 95;
v___x_1160_ = lean_unbox_uint32(v___y_1157_);
v___x_1161_ = lean_uint32_dec_eq(v___x_1160_, v___x_1159_);
if (v___x_1161_ == 0)
{
uint32_t v___x_1162_; uint32_t v___x_1163_; uint8_t v___x_1164_; 
v___x_1162_ = 39;
v___x_1163_ = lean_unbox_uint32(v___y_1157_);
v___x_1164_ = lean_uint32_dec_eq(v___x_1163_, v___x_1162_);
if (v___x_1164_ == 0)
{
uint32_t v___x_1165_; uint32_t v___x_1166_; uint8_t v___x_1167_; 
v___x_1165_ = 33;
v___x_1166_ = lean_unbox_uint32(v___y_1157_);
v___x_1167_ = lean_uint32_dec_eq(v___x_1166_, v___x_1165_);
if (v___x_1167_ == 0)
{
uint32_t v___x_1168_; uint32_t v___x_1169_; uint8_t v___x_1170_; 
v___x_1168_ = 63;
v___x_1169_ = lean_unbox_uint32(v___y_1157_);
v___x_1170_ = lean_uint32_dec_eq(v___x_1169_, v___x_1168_);
if (v___x_1170_ == 0)
{
uint32_t v___x_1171_; uint8_t v___x_1172_; 
v___x_1171_ = lean_unbox_uint32(v___y_1157_);
v___x_1172_ = l_Lean_isLetterLike(v___x_1171_);
if (v___x_1172_ == 0)
{
uint32_t v___x_1173_; uint8_t v___x_1174_; 
v___x_1173_ = lean_unbox_uint32(v___y_1157_);
lean_dec(v___y_1157_);
v___x_1174_ = l_Lean_isSubScriptAlnum(v___x_1173_);
if (v___x_1174_ == 0)
{
return v___y_1158_;
}
else
{
return v___x_1172_;
}
}
else
{
lean_dec(v___y_1157_);
return v___x_1170_;
}
}
else
{
lean_dec(v___y_1157_);
return v___x_1167_;
}
}
else
{
lean_dec(v___y_1157_);
return v___x_1164_;
}
}
else
{
lean_dec(v___y_1157_);
return v___x_1161_;
}
}
else
{
uint8_t v___x_1175_; 
lean_dec(v___y_1157_);
v___x_1175_ = 0;
return v___x_1175_;
}
}
v___jp_1176_:
{
uint32_t v___x_1179_; uint32_t v___x_1180_; uint8_t v___x_1181_; 
v___x_1179_ = 48;
v___x_1180_ = lean_unbox_uint32(v___y_1177_);
v___x_1181_ = lean_uint32_dec_le(v___x_1179_, v___x_1180_);
if (v___x_1181_ == 0)
{
v___y_1157_ = v___y_1177_;
v___y_1158_ = v___y_1178_;
goto v___jp_1156_;
}
else
{
uint32_t v___x_1182_; uint32_t v___x_1183_; uint8_t v___x_1184_; 
v___x_1182_ = 57;
v___x_1183_ = lean_unbox_uint32(v___y_1177_);
v___x_1184_ = lean_uint32_dec_le(v___x_1183_, v___x_1182_);
if (v___x_1184_ == 0)
{
v___y_1157_ = v___y_1177_;
v___y_1158_ = v___y_1178_;
goto v___jp_1156_;
}
else
{
uint8_t v___x_1185_; 
lean_dec(v___y_1177_);
v___x_1185_ = 0;
return v___x_1185_;
}
}
}
v___jp_1186_:
{
uint32_t v___x_1189_; uint32_t v___x_1190_; uint8_t v___x_1191_; 
v___x_1189_ = 97;
v___x_1190_ = lean_unbox_uint32(v___y_1187_);
v___x_1191_ = lean_uint32_dec_le(v___x_1189_, v___x_1190_);
if (v___x_1191_ == 0)
{
v___y_1177_ = v___y_1187_;
v___y_1178_ = v___y_1188_;
goto v___jp_1176_;
}
else
{
uint32_t v___x_1192_; uint32_t v___x_1193_; uint8_t v___x_1194_; 
v___x_1192_ = 122;
v___x_1193_ = lean_unbox_uint32(v___y_1187_);
v___x_1194_ = lean_uint32_dec_le(v___x_1193_, v___x_1192_);
if (v___x_1194_ == 0)
{
v___y_1177_ = v___y_1187_;
v___y_1178_ = v___y_1188_;
goto v___jp_1176_;
}
else
{
uint8_t v___x_1195_; 
lean_dec(v___y_1187_);
v___x_1195_ = 0;
return v___x_1195_;
}
}
}
v___jp_1196_:
{
uint32_t v___x_1199_; uint32_t v___x_1200_; uint8_t v___x_1201_; 
v___x_1199_ = 65;
v___x_1200_ = lean_unbox_uint32(v_fst_1198_);
v___x_1201_ = lean_uint32_dec_le(v___x_1199_, v___x_1200_);
if (v___x_1201_ == 0)
{
v___y_1187_ = v_fst_1198_;
v___y_1188_ = v___y_1197_;
goto v___jp_1186_;
}
else
{
uint32_t v___x_1202_; uint32_t v___x_1203_; uint8_t v___x_1204_; 
v___x_1202_ = 90;
v___x_1203_ = lean_unbox_uint32(v_fst_1198_);
v___x_1204_ = lean_uint32_dec_le(v___x_1203_, v___x_1202_);
if (v___x_1204_ == 0)
{
v___y_1187_ = v_fst_1198_;
v___y_1188_ = v___y_1197_;
goto v___jp_1186_;
}
else
{
uint8_t v___x_1205_; 
lean_dec(v_fst_1198_);
v___x_1205_ = 0;
return v___x_1205_;
}
}
}
v___jp_1206_:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v_c_1213_; uint32_t v___x_1214_; lean_object* v___x_1215_; 
v___x_1211_ = lean_uint8_to_nat(v___y_1210_);
v___x_1212_ = lean_nat_land(v___x_1211_, v___y_1208_);
v_c_1213_ = lean_nat_lor(v___y_1207_, v___x_1212_);
lean_dec(v___x_1212_);
lean_dec(v___y_1207_);
v___x_1214_ = l_Char_ofNat(v_c_1213_);
lean_dec(v_c_1213_);
v___x_1215_ = lean_box_uint32(v___x_1214_);
v___y_1197_ = v___y_1209_;
v_fst_1198_ = v___x_1215_;
goto v___jp_1196_;
}
v___jp_1216_:
{
lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; uint8_t v___x_1230_; 
v___x_1222_ = lean_uint8_to_nat(v___y_1221_);
v___x_1223_ = lean_nat_land(v___x_1222_, v___y_1218_);
v___x_1224_ = lean_unsigned_to_nat(6u);
v___x_1225_ = lean_nat_shiftl(v___x_1223_, v___x_1224_);
lean_dec(v___x_1223_);
v___x_1226_ = lean_nat_lor(v___y_1217_, v___x_1225_);
lean_dec(v___x_1225_);
lean_dec(v___y_1217_);
v___x_1227_ = lean_unsigned_to_nat(3u);
v___x_1228_ = lean_nat_add(v___y_1219_, v___x_1227_);
lean_dec(v___y_1219_);
v___x_1229_ = lean_byte_array_size(v_inp_1154_);
v___x_1230_ = lean_nat_dec_lt(v___x_1228_, v___x_1229_);
if (v___x_1230_ == 0)
{
uint8_t v___x_1231_; 
lean_dec(v___x_1228_);
v___x_1231_ = 0;
v___y_1207_ = v___x_1226_;
v___y_1208_ = v___y_1218_;
v___y_1209_ = v___y_1220_;
v___y_1210_ = v___x_1231_;
goto v___jp_1206_;
}
else
{
uint8_t v___x_1232_; 
v___x_1232_ = lean_byte_array_fget(v_inp_1154_, v___x_1228_);
lean_dec(v___x_1228_);
v___y_1207_ = v___x_1226_;
v___y_1208_ = v___y_1218_;
v___y_1209_ = v___y_1220_;
v___y_1210_ = v___x_1232_;
goto v___jp_1206_;
}
}
v___jp_1233_:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; uint8_t v___x_1247_; 
v___x_1238_ = lean_uint8_to_nat(v___y_1237_);
v___x_1239_ = lean_unsigned_to_nat(63u);
v___x_1240_ = lean_nat_land(v___x_1238_, v___x_1239_);
v___x_1241_ = lean_unsigned_to_nat(12u);
v___x_1242_ = lean_nat_shiftl(v___x_1240_, v___x_1241_);
lean_dec(v___x_1240_);
v___x_1243_ = lean_nat_lor(v___y_1234_, v___x_1242_);
lean_dec(v___x_1242_);
lean_dec(v___y_1234_);
v___x_1244_ = lean_unsigned_to_nat(2u);
v___x_1245_ = lean_nat_add(v___y_1235_, v___x_1244_);
v___x_1246_ = lean_byte_array_size(v_inp_1154_);
v___x_1247_ = lean_nat_dec_lt(v___x_1245_, v___x_1246_);
if (v___x_1247_ == 0)
{
uint8_t v___x_1248_; 
lean_dec(v___x_1245_);
v___x_1248_ = 0;
v___y_1217_ = v___x_1243_;
v___y_1218_ = v___x_1239_;
v___y_1219_ = v___y_1235_;
v___y_1220_ = v___y_1236_;
v___y_1221_ = v___x_1248_;
goto v___jp_1216_;
}
else
{
uint8_t v___x_1249_; 
v___x_1249_ = lean_byte_array_fget(v_inp_1154_, v___x_1245_);
lean_dec(v___x_1245_);
v___y_1217_ = v___x_1243_;
v___y_1218_ = v___x_1239_;
v___y_1219_ = v___y_1235_;
v___y_1220_ = v___y_1236_;
v___y_1221_ = v___x_1249_;
goto v___jp_1216_;
}
}
v___jp_1250_:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v_c_1257_; uint32_t v___x_1258_; lean_object* v___x_1259_; 
v___x_1255_ = lean_uint8_to_nat(v___y_1254_);
v___x_1256_ = lean_nat_land(v___x_1255_, v___y_1252_);
v_c_1257_ = lean_nat_lor(v___y_1251_, v___x_1256_);
lean_dec(v___x_1256_);
lean_dec(v___y_1251_);
v___x_1258_ = l_Char_ofNat(v_c_1257_);
lean_dec(v_c_1257_);
v___x_1259_ = lean_box_uint32(v___x_1258_);
v___y_1197_ = v___y_1253_;
v_fst_1198_ = v___x_1259_;
goto v___jp_1196_;
}
v___jp_1260_:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; uint8_t v___x_1274_; 
v___x_1265_ = lean_uint8_to_nat(v___y_1264_);
v___x_1266_ = lean_unsigned_to_nat(63u);
v___x_1267_ = lean_nat_land(v___x_1265_, v___x_1266_);
v___x_1268_ = lean_unsigned_to_nat(6u);
v___x_1269_ = lean_nat_shiftl(v___x_1267_, v___x_1268_);
lean_dec(v___x_1267_);
v___x_1270_ = lean_nat_lor(v___y_1261_, v___x_1269_);
lean_dec(v___x_1269_);
lean_dec(v___y_1261_);
v___x_1271_ = lean_unsigned_to_nat(2u);
v___x_1272_ = lean_nat_add(v___y_1262_, v___x_1271_);
lean_dec(v___y_1262_);
v___x_1273_ = lean_byte_array_size(v_inp_1154_);
v___x_1274_ = lean_nat_dec_lt(v___x_1272_, v___x_1273_);
if (v___x_1274_ == 0)
{
uint8_t v___x_1275_; 
lean_dec(v___x_1272_);
v___x_1275_ = 0;
v___y_1251_ = v___x_1270_;
v___y_1252_ = v___x_1266_;
v___y_1253_ = v___y_1263_;
v___y_1254_ = v___x_1275_;
goto v___jp_1250_;
}
else
{
uint8_t v___x_1276_; 
v___x_1276_ = lean_byte_array_fget(v_inp_1154_, v___x_1272_);
lean_dec(v___x_1272_);
v___y_1251_ = v___x_1270_;
v___y_1252_ = v___x_1266_;
v___y_1253_ = v___y_1263_;
v___y_1254_ = v___x_1276_;
goto v___jp_1250_;
}
}
v___jp_1277_:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v_c_1284_; uint32_t v___x_1285_; lean_object* v___x_1286_; 
v___x_1281_ = lean_uint8_to_nat(v___y_1280_);
v___x_1282_ = lean_unsigned_to_nat(63u);
v___x_1283_ = lean_nat_land(v___x_1281_, v___x_1282_);
v_c_1284_ = lean_nat_lor(v___y_1278_, v___x_1283_);
lean_dec(v___x_1283_);
lean_dec(v___y_1278_);
v___x_1285_ = l_Char_ofNat(v_c_1284_);
lean_dec(v_c_1284_);
v___x_1286_ = lean_box_uint32(v___x_1285_);
v___y_1197_ = v___y_1279_;
v_fst_1198_ = v___x_1286_;
goto v___jp_1196_;
}
v___jp_1287_:
{
uint8_t v___x_1292_; uint8_t v___x_1293_; 
v___x_1292_ = 128;
v___x_1293_ = lean_uint8_dec_lt(v___y_1291_, v___x_1292_);
if (v___x_1293_ == 0)
{
uint8_t v___x_1294_; uint8_t v___x_1295_; 
v___x_1294_ = 224;
v___x_1295_ = lean_uint8_dec_lt(v___y_1291_, v___x_1294_);
if (v___x_1295_ == 0)
{
uint8_t v___x_1296_; uint8_t v___x_1297_; 
v___x_1296_ = 240;
v___x_1297_ = lean_uint8_dec_lt(v___y_1291_, v___x_1296_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; uint8_t v___x_1305_; 
v___x_1298_ = lean_uint8_to_nat(v___y_1291_);
v___x_1299_ = lean_unsigned_to_nat(7u);
v___x_1300_ = lean_nat_land(v___x_1298_, v___x_1299_);
v___x_1301_ = lean_unsigned_to_nat(18u);
v___x_1302_ = lean_nat_shiftl(v___x_1300_, v___x_1301_);
lean_dec(v___x_1300_);
v___x_1303_ = lean_nat_add(v___y_1289_, v___y_1288_);
v___x_1304_ = lean_byte_array_size(v_inp_1154_);
v___x_1305_ = lean_nat_dec_lt(v___x_1303_, v___x_1304_);
if (v___x_1305_ == 0)
{
uint8_t v___x_1306_; 
lean_dec(v___x_1303_);
v___x_1306_ = 0;
v___y_1234_ = v___x_1302_;
v___y_1235_ = v___y_1289_;
v___y_1236_ = v___y_1290_;
v___y_1237_ = v___x_1306_;
goto v___jp_1233_;
}
else
{
uint8_t v___x_1307_; 
v___x_1307_ = lean_byte_array_fget(v_inp_1154_, v___x_1303_);
lean_dec(v___x_1303_);
v___y_1234_ = v___x_1302_;
v___y_1235_ = v___y_1289_;
v___y_1236_ = v___y_1290_;
v___y_1237_ = v___x_1307_;
goto v___jp_1233_;
}
}
else
{
lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; uint8_t v___x_1315_; 
v___x_1308_ = lean_uint8_to_nat(v___y_1291_);
v___x_1309_ = lean_unsigned_to_nat(15u);
v___x_1310_ = lean_nat_land(v___x_1308_, v___x_1309_);
v___x_1311_ = lean_unsigned_to_nat(12u);
v___x_1312_ = lean_nat_shiftl(v___x_1310_, v___x_1311_);
lean_dec(v___x_1310_);
v___x_1313_ = lean_nat_add(v___y_1289_, v___y_1288_);
v___x_1314_ = lean_byte_array_size(v_inp_1154_);
v___x_1315_ = lean_nat_dec_lt(v___x_1313_, v___x_1314_);
if (v___x_1315_ == 0)
{
uint8_t v___x_1316_; 
lean_dec(v___x_1313_);
v___x_1316_ = 0;
v___y_1261_ = v___x_1312_;
v___y_1262_ = v___y_1289_;
v___y_1263_ = v___y_1290_;
v___y_1264_ = v___x_1316_;
goto v___jp_1260_;
}
else
{
uint8_t v___x_1317_; 
v___x_1317_ = lean_byte_array_fget(v_inp_1154_, v___x_1313_);
lean_dec(v___x_1313_);
v___y_1261_ = v___x_1312_;
v___y_1262_ = v___y_1289_;
v___y_1263_ = v___y_1290_;
v___y_1264_ = v___x_1317_;
goto v___jp_1260_;
}
}
}
else
{
lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; uint8_t v___x_1325_; 
v___x_1318_ = lean_uint8_to_nat(v___y_1291_);
v___x_1319_ = lean_unsigned_to_nat(31u);
v___x_1320_ = lean_nat_land(v___x_1318_, v___x_1319_);
v___x_1321_ = lean_unsigned_to_nat(6u);
v___x_1322_ = lean_nat_shiftl(v___x_1320_, v___x_1321_);
lean_dec(v___x_1320_);
v___x_1323_ = lean_nat_add(v___y_1289_, v___y_1288_);
lean_dec(v___y_1289_);
v___x_1324_ = lean_byte_array_size(v_inp_1154_);
v___x_1325_ = lean_nat_dec_lt(v___x_1323_, v___x_1324_);
if (v___x_1325_ == 0)
{
uint8_t v___x_1326_; 
lean_dec(v___x_1323_);
v___x_1326_ = 0;
v___y_1278_ = v___x_1322_;
v___y_1279_ = v___y_1290_;
v___y_1280_ = v___x_1326_;
goto v___jp_1277_;
}
else
{
uint8_t v___x_1327_; 
v___x_1327_ = lean_byte_array_fget(v_inp_1154_, v___x_1323_);
lean_dec(v___x_1323_);
v___y_1278_ = v___x_1322_;
v___y_1279_ = v___y_1290_;
v___y_1280_ = v___x_1327_;
goto v___jp_1277_;
}
}
}
else
{
lean_object* v___x_1328_; uint32_t v___x_1329_; lean_object* v___x_1330_; 
lean_dec(v___y_1289_);
v___x_1328_ = lean_uint8_to_nat(v___y_1291_);
v___x_1329_ = l_Char_ofNat(v___x_1328_);
v___x_1330_ = lean_box_uint32(v___x_1329_);
v___y_1197_ = v___y_1290_;
v_fst_1198_ = v___x_1330_;
goto v___jp_1196_;
}
}
v___jp_1331_:
{
uint8_t v___x_1333_; uint8_t v___x_1334_; 
v___x_1333_ = 95;
v___x_1334_ = lean_uint8_dec_eq(v___y_1332_, v___x_1333_);
if (v___x_1334_ == 0)
{
return v___x_1334_;
}
else
{
lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; uint8_t v___x_1338_; 
v___x_1335_ = lean_unsigned_to_nat(1u);
v___x_1336_ = lean_nat_add(v_p_1155_, v___x_1335_);
v___x_1337_ = lean_byte_array_size(v_inp_1154_);
v___x_1338_ = lean_nat_dec_lt(v___x_1336_, v___x_1337_);
if (v___x_1338_ == 0)
{
uint8_t v___x_1339_; 
v___x_1339_ = 0;
v___y_1288_ = v___x_1335_;
v___y_1289_ = v___x_1336_;
v___y_1290_ = v___x_1334_;
v___y_1291_ = v___x_1339_;
goto v___jp_1287_;
}
else
{
uint8_t v___x_1340_; 
v___x_1340_ = lean_byte_array_fget(v_inp_1154_, v___x_1336_);
v___y_1288_ = v___x_1335_;
v___y_1289_ = v___x_1336_;
v___y_1290_ = v___x_1334_;
v___y_1291_ = v___x_1340_;
goto v___jp_1287_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_isUnderscoreAt___boxed(lean_object* v_inp_1345_, lean_object* v_p_1346_){
_start:
{
uint8_t v_res_1347_; lean_object* v_r_1348_; 
v_res_1347_ = l_Lean_Elab_RawTerm_isUnderscoreAt(v_inp_1345_, v_p_1346_);
lean_dec(v_p_1346_);
lean_dec_ref(v_inp_1345_);
v_r_1348_ = lean_box(v_res_1347_);
return v_r_1348_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0___redArg(lean_object* v_inp_1349_, lean_object* v_a_1350_){
_start:
{
lean_object* v_fst_1351_; lean_object* v_snd_1352_; lean_object* v___x_1354_; uint8_t v_isShared_1355_; uint8_t v_isSharedCheck_1383_; 
v_fst_1351_ = lean_ctor_get(v_a_1350_, 0);
v_snd_1352_ = lean_ctor_get(v_a_1350_, 1);
v_isSharedCheck_1383_ = !lean_is_exclusive(v_a_1350_);
if (v_isSharedCheck_1383_ == 0)
{
v___x_1354_ = v_a_1350_;
v_isShared_1355_ = v_isSharedCheck_1383_;
goto v_resetjp_1353_;
}
else
{
lean_inc(v_snd_1352_);
lean_inc(v_fst_1351_);
lean_dec(v_a_1350_);
v___x_1354_ = lean_box(0);
v_isShared_1355_ = v_isSharedCheck_1383_;
goto v_resetjp_1353_;
}
v_resetjp_1353_:
{
uint8_t v___y_1357_; lean_object* v___x_1379_; uint8_t v___x_1380_; 
v___x_1379_ = lean_byte_array_size(v_inp_1349_);
v___x_1380_ = lean_nat_dec_lt(v_fst_1351_, v___x_1379_);
if (v___x_1380_ == 0)
{
uint8_t v___x_1381_; 
v___x_1381_ = 0;
v___y_1357_ = v___x_1381_;
goto v___jp_1356_;
}
else
{
uint8_t v___x_1382_; 
v___x_1382_ = lean_byte_array_fget(v_inp_1349_, v_fst_1351_);
v___y_1357_ = v___x_1382_;
goto v___jp_1356_;
}
v___jp_1356_:
{
uint8_t v___x_1358_; uint8_t v___x_1359_; 
v___x_1358_ = 48;
v___x_1359_ = lean_uint8_dec_le(v___x_1358_, v___y_1357_);
if (v___x_1359_ == 0)
{
lean_object* v___x_1361_; 
if (v_isShared_1355_ == 0)
{
v___x_1361_ = v___x_1354_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v_fst_1351_);
lean_ctor_set(v_reuseFailAlloc_1362_, 1, v_snd_1352_);
v___x_1361_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
return v___x_1361_;
}
}
else
{
uint8_t v___x_1363_; uint8_t v___x_1364_; 
v___x_1363_ = 57;
v___x_1364_ = lean_uint8_dec_le(v___y_1357_, v___x_1363_);
if (v___x_1364_ == 0)
{
lean_object* v___x_1366_; 
if (v_isShared_1355_ == 0)
{
v___x_1366_ = v___x_1354_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v_fst_1351_);
lean_ctor_set(v_reuseFailAlloc_1367_, 1, v_snd_1352_);
v___x_1366_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
return v___x_1366_;
}
}
else
{
lean_object* v___x_1368_; lean_object* v___x_1369_; uint8_t v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1376_; 
v___x_1368_ = lean_unsigned_to_nat(10u);
v___x_1369_ = lean_nat_mul(v_snd_1352_, v___x_1368_);
lean_dec(v_snd_1352_);
v___x_1370_ = lean_uint8_sub(v___y_1357_, v___x_1358_);
v___x_1371_ = lean_uint8_to_nat(v___x_1370_);
v___x_1372_ = lean_nat_add(v___x_1369_, v___x_1371_);
lean_dec(v___x_1369_);
v___x_1373_ = lean_unsigned_to_nat(1u);
v___x_1374_ = lean_nat_add(v_fst_1351_, v___x_1373_);
lean_dec(v_fst_1351_);
if (v_isShared_1355_ == 0)
{
lean_ctor_set(v___x_1354_, 1, v___x_1372_);
lean_ctor_set(v___x_1354_, 0, v___x_1374_);
v___x_1376_ = v___x_1354_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v___x_1374_);
lean_ctor_set(v_reuseFailAlloc_1378_, 1, v___x_1372_);
v___x_1376_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
v_a_1350_ = v___x_1376_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0___redArg___boxed(lean_object* v_inp_1384_, lean_object* v_a_1385_){
_start:
{
lean_object* v_res_1386_; 
v_res_1386_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0___redArg(v_inp_1384_, v_a_1385_);
lean_dec_ref(v_inp_1384_);
return v_res_1386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanNat(lean_object* v_inp_1387_, lean_object* v_p_1388_){
_start:
{
lean_object* v_n_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v_fst_1392_; lean_object* v_snd_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1403_; 
v_n_1389_ = lean_unsigned_to_nat(0u);
lean_inc(v_p_1388_);
v___x_1390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1390_, 0, v_p_1388_);
lean_ctor_set(v___x_1390_, 1, v_n_1389_);
v___x_1391_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0___redArg(v_inp_1387_, v___x_1390_);
v_fst_1392_ = lean_ctor_get(v___x_1391_, 0);
v_snd_1393_ = lean_ctor_get(v___x_1391_, 1);
v_isSharedCheck_1403_ = !lean_is_exclusive(v___x_1391_);
if (v_isSharedCheck_1403_ == 0)
{
v___x_1395_ = v___x_1391_;
v_isShared_1396_ = v_isSharedCheck_1403_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_snd_1393_);
lean_inc(v_fst_1392_);
lean_dec(v___x_1391_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1403_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
uint8_t v___x_1397_; 
v___x_1397_ = lean_nat_dec_eq(v_fst_1392_, v_p_1388_);
lean_dec(v_p_1388_);
if (v___x_1397_ == 0)
{
lean_object* v___x_1399_; 
if (v_isShared_1396_ == 0)
{
lean_ctor_set(v___x_1395_, 1, v_fst_1392_);
lean_ctor_set(v___x_1395_, 0, v_snd_1393_);
v___x_1399_ = v___x_1395_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v_snd_1393_);
lean_ctor_set(v_reuseFailAlloc_1401_, 1, v_fst_1392_);
v___x_1399_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
lean_object* v___x_1400_; 
v___x_1400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1399_);
return v___x_1400_;
}
}
else
{
lean_object* v___x_1402_; 
lean_del_object(v___x_1395_);
lean_dec(v_snd_1393_);
lean_dec(v_fst_1392_);
v___x_1402_ = lean_box(0);
return v___x_1402_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanNat___boxed(lean_object* v_inp_1404_, lean_object* v_p_1405_){
_start:
{
lean_object* v_res_1406_; 
v_res_1406_ = l_Lean_Elab_RawTerm_scanNat(v_inp_1404_, v_p_1405_);
lean_dec_ref(v_inp_1404_);
return v_res_1406_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0(lean_object* v_inp_1407_, lean_object* v_inst_1408_, lean_object* v_a_1409_){
_start:
{
lean_object* v___x_1410_; 
v___x_1410_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0___redArg(v_inp_1407_, v_a_1409_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0___boxed(lean_object* v_inp_1411_, lean_object* v_inst_1412_, lean_object* v_a_1413_){
_start:
{
lean_object* v_res_1414_; 
v_res_1414_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanNat_spec__0(v_inp_1411_, v_inst_1412_, v_a_1413_);
lean_dec_ref(v_inp_1411_);
return v_res_1414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanNameAt_x3f(lean_object* v_inp_1415_, lean_object* v_p_1416_){
_start:
{
lean_object* v_e_1417_; uint8_t v___x_1418_; 
lean_inc(v_p_1416_);
v_e_1417_ = l_Lean_Elab_RawTerm_scanName(v_inp_1415_, v_p_1416_);
v___x_1418_ = lean_nat_dec_eq(v_e_1417_, v_p_1416_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; 
v___x_1419_ = l_Lean_Elab_RawTerm_mkNameOf(v_inp_1415_, v_p_1416_, v_e_1417_);
v___x_1420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1420_, 0, v___x_1419_);
lean_ctor_set(v___x_1420_, 1, v_e_1417_);
v___x_1421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1420_);
return v___x_1421_;
}
else
{
lean_object* v___x_1422_; 
lean_dec(v_e_1417_);
lean_dec(v_p_1416_);
v___x_1422_ = lean_box(0);
return v___x_1422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanNameAt_x3f___boxed(lean_object* v_inp_1423_, lean_object* v_p_1424_){
_start:
{
lean_object* v_res_1425_; 
v_res_1425_ = l_Lean_Elab_RawTerm_scanNameAt_x3f(v_inp_1423_, v_p_1424_);
lean_dec_ref(v_inp_1423_);
return v_res_1425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_metaNameAt_x3f(lean_object* v_inp_1426_, lean_object* v_p_1427_){
_start:
{
uint8_t v___y_1429_; lean_object* v___x_1446_; uint8_t v___x_1447_; 
v___x_1446_ = lean_byte_array_size(v_inp_1426_);
v___x_1447_ = lean_nat_dec_lt(v_p_1427_, v___x_1446_);
if (v___x_1447_ == 0)
{
uint8_t v___x_1448_; 
v___x_1448_ = 0;
v___y_1429_ = v___x_1448_;
goto v___jp_1428_;
}
else
{
uint8_t v___x_1449_; 
v___x_1449_ = lean_byte_array_fget(v_inp_1426_, v_p_1427_);
v___y_1429_ = v___x_1449_;
goto v___jp_1428_;
}
v___jp_1428_:
{
uint8_t v___x_1430_; uint8_t v___x_1431_; 
v___x_1430_ = 36;
v___x_1431_ = lean_uint8_dec_eq(v___y_1429_, v___x_1430_);
if (v___x_1431_ == 0)
{
lean_object* v___x_1432_; 
v___x_1432_ = lean_box(0);
return v___x_1432_;
}
else
{
lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
v___x_1433_ = lean_unsigned_to_nat(1u);
v___x_1434_ = lean_nat_add(v_p_1427_, v___x_1433_);
v___x_1435_ = l_Lean_Elab_RawTerm_scanNameAt_x3f(v_inp_1426_, v___x_1434_);
if (lean_obj_tag(v___x_1435_) == 0)
{
lean_object* v___x_1436_; 
v___x_1436_ = lean_box(0);
return v___x_1436_;
}
else
{
lean_object* v_val_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1445_; 
v_val_1437_ = lean_ctor_get(v___x_1435_, 0);
v_isSharedCheck_1445_ = !lean_is_exclusive(v___x_1435_);
if (v_isSharedCheck_1445_ == 0)
{
v___x_1439_ = v___x_1435_;
v_isShared_1440_ = v_isSharedCheck_1445_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_val_1437_);
lean_dec(v___x_1435_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1445_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v_val_1441_; lean_object* v___x_1443_; 
v_val_1441_ = lean_ctor_get(v_val_1437_, 0);
lean_inc(v_val_1441_);
lean_dec(v_val_1437_);
if (v_isShared_1440_ == 0)
{
lean_ctor_set(v___x_1439_, 0, v_val_1441_);
v___x_1443_ = v___x_1439_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v_val_1441_);
v___x_1443_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
return v___x_1443_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_metaNameAt_x3f___boxed(lean_object* v_inp_1450_, lean_object* v_p_1451_){
_start:
{
lean_object* v_res_1452_; 
v_res_1452_ = l_Lean_Elab_RawTerm_metaNameAt_x3f(v_inp_1450_, v_p_1451_);
lean_dec(v_p_1451_);
lean_dec_ref(v_inp_1450_);
return v_res_1452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorIdx___impl(uint8_t v_x_1453_){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1454_ = lean_box(v_x_1453_);
v___x_1455_ = lean_obj_tag_nat(v___x_1454_);
lean_dec(v___x_1454_);
return v___x_1455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorIdx___impl___boxed(lean_object* v_x_1456_){
_start:
{
uint8_t v_x_4__boxed_1457_; lean_object* v_res_1458_; 
v_x_4__boxed_1457_ = lean_unbox(v_x_1456_);
v_res_1458_ = l_Lean_Elab_RawTerm_BinderBracket_ctorIdx___impl(v_x_4__boxed_1457_);
return v_res_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorElim___redArg(lean_object* v_k_1459_){
_start:
{
lean_inc(v_k_1459_);
return v_k_1459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorElim___redArg___boxed(lean_object* v_k_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l_Lean_Elab_RawTerm_BinderBracket_ctorElim___redArg(v_k_1460_);
lean_dec(v_k_1460_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorElim(lean_object* v_motive_1462_, lean_object* v_ctorIdx_1463_, uint8_t v_t_1464_, lean_object* v_h_1465_, lean_object* v_k_1466_){
_start:
{
lean_inc(v_k_1466_);
return v_k_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_ctorElim___boxed(lean_object* v_motive_1467_, lean_object* v_ctorIdx_1468_, lean_object* v_t_1469_, lean_object* v_h_1470_, lean_object* v_k_1471_){
_start:
{
uint8_t v_t_boxed_1472_; lean_object* v_res_1473_; 
v_t_boxed_1472_ = lean_unbox(v_t_1469_);
v_res_1473_ = l_Lean_Elab_RawTerm_BinderBracket_ctorElim(v_motive_1467_, v_ctorIdx_1468_, v_t_boxed_1472_, v_h_1470_, v_k_1471_);
lean_dec(v_k_1471_);
lean_dec(v_ctorIdx_1468_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_paren_elim___redArg(lean_object* v_paren_1474_){
_start:
{
lean_inc(v_paren_1474_);
return v_paren_1474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_paren_elim___redArg___boxed(lean_object* v_paren_1475_){
_start:
{
lean_object* v_res_1476_; 
v_res_1476_ = l_Lean_Elab_RawTerm_BinderBracket_paren_elim___redArg(v_paren_1475_);
lean_dec(v_paren_1475_);
return v_res_1476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_paren_elim(lean_object* v_motive_1477_, uint8_t v_t_1478_, lean_object* v_h_1479_, lean_object* v_paren_1480_){
_start:
{
lean_inc(v_paren_1480_);
return v_paren_1480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_paren_elim___boxed(lean_object* v_motive_1481_, lean_object* v_t_1482_, lean_object* v_h_1483_, lean_object* v_paren_1484_){
_start:
{
uint8_t v_t_boxed_1485_; lean_object* v_res_1486_; 
v_t_boxed_1485_ = lean_unbox(v_t_1482_);
v_res_1486_ = l_Lean_Elab_RawTerm_BinderBracket_paren_elim(v_motive_1481_, v_t_boxed_1485_, v_h_1483_, v_paren_1484_);
lean_dec(v_paren_1484_);
return v_res_1486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_brace_elim___redArg(lean_object* v_brace_1487_){
_start:
{
lean_inc(v_brace_1487_);
return v_brace_1487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_brace_elim___redArg___boxed(lean_object* v_brace_1488_){
_start:
{
lean_object* v_res_1489_; 
v_res_1489_ = l_Lean_Elab_RawTerm_BinderBracket_brace_elim___redArg(v_brace_1488_);
lean_dec(v_brace_1488_);
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_brace_elim(lean_object* v_motive_1490_, uint8_t v_t_1491_, lean_object* v_h_1492_, lean_object* v_brace_1493_){
_start:
{
lean_inc(v_brace_1493_);
return v_brace_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_brace_elim___boxed(lean_object* v_motive_1494_, lean_object* v_t_1495_, lean_object* v_h_1496_, lean_object* v_brace_1497_){
_start:
{
uint8_t v_t_boxed_1498_; lean_object* v_res_1499_; 
v_t_boxed_1498_ = lean_unbox(v_t_1495_);
v_res_1499_ = l_Lean_Elab_RawTerm_BinderBracket_brace_elim(v_motive_1494_, v_t_boxed_1498_, v_h_1496_, v_brace_1497_);
lean_dec(v_brace_1497_);
return v_res_1499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_bracket_elim___redArg(lean_object* v_bracket_1500_){
_start:
{
lean_inc(v_bracket_1500_);
return v_bracket_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_bracket_elim___redArg___boxed(lean_object* v_bracket_1501_){
_start:
{
lean_object* v_res_1502_; 
v_res_1502_ = l_Lean_Elab_RawTerm_BinderBracket_bracket_elim___redArg(v_bracket_1501_);
lean_dec(v_bracket_1501_);
return v_res_1502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_bracket_elim(lean_object* v_motive_1503_, uint8_t v_t_1504_, lean_object* v_h_1505_, lean_object* v_bracket_1506_){
_start:
{
lean_inc(v_bracket_1506_);
return v_bracket_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_bracket_elim___boxed(lean_object* v_motive_1507_, lean_object* v_t_1508_, lean_object* v_h_1509_, lean_object* v_bracket_1510_){
_start:
{
uint8_t v_t_boxed_1511_; lean_object* v_res_1512_; 
v_t_boxed_1511_ = lean_unbox(v_t_1508_);
v_res_1512_ = l_Lean_Elab_RawTerm_BinderBracket_bracket_elim(v_motive_1507_, v_t_boxed_1511_, v_h_1509_, v_bracket_1510_);
lean_dec(v_bracket_1510_);
return v_res_1512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_strict_elim___redArg(lean_object* v_strict_1513_){
_start:
{
lean_inc(v_strict_1513_);
return v_strict_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_strict_elim___redArg___boxed(lean_object* v_strict_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l_Lean_Elab_RawTerm_BinderBracket_strict_elim___redArg(v_strict_1514_);
lean_dec(v_strict_1514_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_strict_elim(lean_object* v_motive_1516_, uint8_t v_t_1517_, lean_object* v_h_1518_, lean_object* v_strict_1519_){
_start:
{
lean_inc(v_strict_1519_);
return v_strict_1519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_strict_elim___boxed(lean_object* v_motive_1520_, lean_object* v_t_1521_, lean_object* v_h_1522_, lean_object* v_strict_1523_){
_start:
{
uint8_t v_t_boxed_1524_; lean_object* v_res_1525_; 
v_t_boxed_1524_ = lean_unbox(v_t_1521_);
v_res_1525_ = l_Lean_Elab_RawTerm_BinderBracket_strict_elim(v_motive_1520_, v_t_boxed_1524_, v_h_1522_, v_strict_1523_);
lean_dec(v_strict_1523_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens(uint8_t v_x_1546_){
_start:
{
switch(v_x_1546_)
{
case 0:
{
lean_object* v___x_1547_; 
v___x_1547_ = ((lean_object*)(l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__2));
return v___x_1547_;
}
case 1:
{
lean_object* v___x_1548_; 
v___x_1548_ = ((lean_object*)(l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__5));
return v___x_1548_;
}
case 2:
{
lean_object* v___x_1549_; 
v___x_1549_ = ((lean_object*)(l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__8));
return v___x_1549_;
}
default: 
{
lean_object* v___x_1550_; 
v___x_1550_ = ((lean_object*)(l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__11));
return v___x_1550_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_BinderBracket_tokens___boxed(lean_object* v_x_1551_){
_start:
{
uint8_t v_x_88__boxed_1552_; lean_object* v_res_1553_; 
v_x_88__boxed_1552_ = lean_unbox(v_x_1551_);
v_res_1553_ = l_Lean_Elab_RawTerm_BinderBracket_tokens(v_x_88__boxed_1552_);
return v_res_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_binderBracketAt_x3f(lean_object* v_inp_1566_, lean_object* v_p_1567_){
_start:
{
lean_object* v___y_1569_; lean_object* v___y_1570_; lean_object* v___y_1571_; uint8_t v___y_1572_; uint8_t v___y_1580_; lean_object* v___x_1597_; uint8_t v___x_1598_; 
v___x_1597_ = lean_byte_array_size(v_inp_1566_);
v___x_1598_ = lean_nat_dec_lt(v_p_1567_, v___x_1597_);
if (v___x_1598_ == 0)
{
uint8_t v___x_1599_; 
v___x_1599_ = 0;
v___y_1580_ = v___x_1599_;
goto v___jp_1579_;
}
else
{
uint8_t v___x_1600_; 
v___x_1600_ = lean_byte_array_fget(v_inp_1566_, v_p_1567_);
v___y_1580_ = v___x_1600_;
goto v___jp_1579_;
}
v___jp_1568_:
{
uint8_t v___x_1573_; uint8_t v___x_1574_; 
v___x_1573_ = lean_string_get_byte_fast(v___y_1571_, v___y_1570_);
v___x_1574_ = lean_uint8_dec_eq(v___y_1572_, v___x_1573_);
if (v___x_1574_ == 0)
{
lean_object* v___x_1575_; 
lean_dec(v___y_1569_);
v___x_1575_ = lean_box(0);
return v___x_1575_;
}
else
{
uint8_t v___x_1576_; 
v___x_1576_ = l___private_Lean_Elab_RawTerm_Lexer_0__Lean_Elab_RawTerm_isTokAtFrom_go(v_inp_1566_, v_p_1567_, v___y_1571_, v___y_1569_);
if (v___x_1576_ == 0)
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_box(0);
return v___x_1577_;
}
else
{
lean_object* v___x_1578_; 
v___x_1578_ = ((lean_object*)(l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__0));
return v___x_1578_;
}
}
}
v___jp_1579_:
{
uint8_t v___x_1581_; uint8_t v___x_1582_; 
v___x_1581_ = 40;
v___x_1582_ = lean_uint8_dec_eq(v___y_1580_, v___x_1581_);
if (v___x_1582_ == 0)
{
uint8_t v___x_1583_; uint8_t v___x_1584_; 
v___x_1583_ = 123;
v___x_1584_ = lean_uint8_dec_eq(v___y_1580_, v___x_1583_);
if (v___x_1584_ == 0)
{
uint8_t v___x_1585_; uint8_t v___x_1586_; 
v___x_1585_ = 91;
v___x_1586_ = lean_uint8_dec_eq(v___y_1580_, v___x_1585_);
if (v___x_1586_ == 0)
{
lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; uint8_t v___x_1591_; 
v___x_1587_ = ((lean_object*)(l_Lean_Elab_RawTerm_BinderBracket_tokens___closed__9));
v___x_1588_ = lean_unsigned_to_nat(1u);
v___x_1589_ = lean_unsigned_to_nat(0u);
v___x_1590_ = lean_byte_array_size(v_inp_1566_);
v___x_1591_ = lean_nat_dec_lt(v_p_1567_, v___x_1590_);
if (v___x_1591_ == 0)
{
uint8_t v___x_1592_; 
v___x_1592_ = 0;
v___y_1569_ = v___x_1588_;
v___y_1570_ = v___x_1589_;
v___y_1571_ = v___x_1587_;
v___y_1572_ = v___x_1592_;
goto v___jp_1568_;
}
else
{
uint8_t v___x_1593_; 
v___x_1593_ = lean_byte_array_fget(v_inp_1566_, v_p_1567_);
v___y_1569_ = v___x_1588_;
v___y_1570_ = v___x_1589_;
v___y_1571_ = v___x_1587_;
v___y_1572_ = v___x_1593_;
goto v___jp_1568_;
}
}
else
{
lean_object* v___x_1594_; 
v___x_1594_ = ((lean_object*)(l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__1));
return v___x_1594_;
}
}
else
{
lean_object* v___x_1595_; 
v___x_1595_ = ((lean_object*)(l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__2));
return v___x_1595_;
}
}
else
{
lean_object* v___x_1596_; 
v___x_1596_ = ((lean_object*)(l_Lean_Elab_RawTerm_binderBracketAt_x3f___closed__3));
return v___x_1596_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_binderBracketAt_x3f___boxed(lean_object* v_inp_1601_, lean_object* v_p_1602_){
_start:
{
lean_object* v_res_1603_; 
v_res_1603_ = l_Lean_Elab_RawTerm_binderBracketAt_x3f(v_inp_1601_, v_p_1602_);
lean_dec(v_p_1602_);
lean_dec_ref(v_inp_1601_);
return v_res_1603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_hexDigit_x3f(uint8_t v_b_1604_){
_start:
{
uint8_t v___x_1625_; uint8_t v___x_1626_; 
v___x_1625_ = 48;
v___x_1626_ = lean_uint8_dec_le(v___x_1625_, v_b_1604_);
if (v___x_1626_ == 0)
{
goto v___jp_1616_;
}
else
{
uint8_t v___x_1627_; uint8_t v___x_1628_; 
v___x_1627_ = 57;
v___x_1628_ = lean_uint8_dec_le(v_b_1604_, v___x_1627_);
if (v___x_1628_ == 0)
{
goto v___jp_1616_;
}
else
{
uint8_t v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1629_ = lean_uint8_sub(v_b_1604_, v___x_1625_);
v___x_1630_ = lean_uint8_to_nat(v___x_1629_);
v___x_1631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
return v___x_1631_;
}
}
v___jp_1605_:
{
uint8_t v___x_1606_; uint8_t v___x_1607_; 
v___x_1606_ = 65;
v___x_1607_ = lean_uint8_dec_le(v___x_1606_, v_b_1604_);
if (v___x_1607_ == 0)
{
lean_object* v___x_1608_; 
v___x_1608_ = lean_box(0);
return v___x_1608_;
}
else
{
uint8_t v___x_1609_; uint8_t v___x_1610_; 
v___x_1609_ = 70;
v___x_1610_ = lean_uint8_dec_le(v_b_1604_, v___x_1609_);
if (v___x_1610_ == 0)
{
lean_object* v___x_1611_; 
v___x_1611_ = lean_box(0);
return v___x_1611_;
}
else
{
uint8_t v___x_1612_; uint8_t v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1612_ = 55;
v___x_1613_ = lean_uint8_sub(v_b_1604_, v___x_1612_);
v___x_1614_ = lean_uint8_to_nat(v___x_1613_);
v___x_1615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1615_, 0, v___x_1614_);
return v___x_1615_;
}
}
}
v___jp_1616_:
{
uint8_t v___x_1617_; uint8_t v___x_1618_; 
v___x_1617_ = 97;
v___x_1618_ = lean_uint8_dec_le(v___x_1617_, v_b_1604_);
if (v___x_1618_ == 0)
{
goto v___jp_1605_;
}
else
{
uint8_t v___x_1619_; uint8_t v___x_1620_; 
v___x_1619_ = 102;
v___x_1620_ = lean_uint8_dec_le(v_b_1604_, v___x_1619_);
if (v___x_1620_ == 0)
{
goto v___jp_1605_;
}
else
{
uint8_t v___x_1621_; uint8_t v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; 
v___x_1621_ = 87;
v___x_1622_ = lean_uint8_sub(v_b_1604_, v___x_1621_);
v___x_1623_ = lean_uint8_to_nat(v___x_1622_);
v___x_1624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1624_, 0, v___x_1623_);
return v___x_1624_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_hexDigit_x3f___boxed(lean_object* v_b_1632_){
_start:
{
uint8_t v_b_boxed_1633_; lean_object* v_res_1634_; 
v_b_boxed_1633_ = lean_unbox(v_b_1632_);
v_res_1634_ = l_Lean_Elab_RawTerm_hexDigit_x3f(v_b_boxed_1633_);
return v_res_1634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeEscape___lam__0(lean_object* v_i_1635_, lean_object* v_msg_1636_){
_start:
{
lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; 
v___x_1637_ = lean_unsigned_to_nat(1u);
v___x_1638_ = lean_nat_sub(v_i_1635_, v___x_1637_);
v___x_1639_ = lean_box(0);
v___x_1640_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1638_);
lean_ctor_set(v___x_1640_, 1, v_msg_1636_);
lean_ctor_set(v___x_1640_, 2, v___x_1639_);
return v___x_1640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeEscape___lam__0___boxed(lean_object* v_i_1641_, lean_object* v_msg_1642_){
_start:
{
lean_object* v_res_1643_; 
v_res_1643_ = l_Lean_Elab_RawTerm_decodeEscape___lam__0(v_i_1641_, v_msg_1642_);
lean_dec(v_i_1641_);
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_RawTerm_decodeEscape_spec__1(lean_object* v_x_1644_, lean_object* v_x_1645_){
_start:
{
if (lean_obj_tag(v_x_1645_) == 0)
{
return v_x_1644_;
}
else
{
lean_object* v_head_1646_; lean_object* v_tail_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v_head_1646_ = lean_ctor_get(v_x_1645_, 0);
v_tail_1647_ = lean_ctor_get(v_x_1645_, 1);
v___x_1648_ = lean_unsigned_to_nat(16u);
v___x_1649_ = lean_nat_mul(v_x_1644_, v___x_1648_);
lean_dec(v_x_1644_);
v___x_1650_ = lean_nat_add(v___x_1649_, v_head_1646_);
lean_dec(v___x_1649_);
v_x_1644_ = v___x_1650_;
v_x_1645_ = v_tail_1647_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_RawTerm_decodeEscape_spec__1___boxed(lean_object* v_x_1652_, lean_object* v_x_1653_){
_start:
{
lean_object* v_res_1654_; 
v_res_1654_ = l_List_foldl___at___00Lean_Elab_RawTerm_decodeEscape_spec__1(v_x_1652_, v_x_1653_);
lean_dec(v_x_1653_);
return v_res_1654_;
}
}
static lean_object* _init_l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0___closed__0(void){
_start:
{
uint8_t v___x_1655_; lean_object* v___x_1656_; 
v___x_1655_ = 0;
v___x_1656_ = l_Lean_Elab_RawTerm_hexDigit_x3f(v___x_1655_);
return v___x_1656_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0(lean_object* v_i_1657_, lean_object* v_inp_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_){
_start:
{
if (lean_obj_tag(v_a_1659_) == 0)
{
lean_object* v___x_1661_; 
v___x_1661_ = lean_array_to_list(v_a_1660_);
return v___x_1661_;
}
else
{
lean_object* v_head_1662_; lean_object* v_tail_1663_; lean_object* v___y_1665_; lean_object* v___x_1670_; lean_object* v___x_1671_; uint8_t v___x_1672_; 
v_head_1662_ = lean_ctor_get(v_a_1659_, 0);
v_tail_1663_ = lean_ctor_get(v_a_1659_, 1);
v___x_1670_ = lean_nat_add(v_i_1657_, v_head_1662_);
v___x_1671_ = lean_byte_array_size(v_inp_1658_);
v___x_1672_ = lean_nat_dec_lt(v___x_1670_, v___x_1671_);
if (v___x_1672_ == 0)
{
lean_object* v___x_1673_; 
lean_dec(v___x_1670_);
v___x_1673_ = lean_obj_once(&l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0___closed__0, &l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0___closed__0_once, _init_l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0___closed__0);
v___y_1665_ = v___x_1673_;
goto v___jp_1664_;
}
else
{
uint8_t v___x_1674_; lean_object* v___x_1675_; 
v___x_1674_ = lean_byte_array_fget(v_inp_1658_, v___x_1670_);
lean_dec(v___x_1670_);
v___x_1675_ = l_Lean_Elab_RawTerm_hexDigit_x3f(v___x_1674_);
v___y_1665_ = v___x_1675_;
goto v___jp_1664_;
}
v___jp_1664_:
{
if (lean_obj_tag(v___y_1665_) == 0)
{
v_a_1659_ = v_tail_1663_;
goto _start;
}
else
{
lean_object* v_val_1667_; lean_object* v___x_1668_; 
v_val_1667_ = lean_ctor_get(v___y_1665_, 0);
lean_inc(v_val_1667_);
lean_dec_ref_known(v___y_1665_, 1);
v___x_1668_ = lean_array_push(v_a_1660_, v_val_1667_);
v_a_1659_ = v_tail_1663_;
v_a_1660_ = v___x_1668_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0___boxed(lean_object* v_i_1676_, lean_object* v_inp_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_){
_start:
{
lean_object* v_res_1680_; 
v_res_1680_ = l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0(v_i_1676_, v_inp_1677_, v_a_1678_, v_a_1679_);
lean_dec(v_a_1678_);
lean_dec_ref(v_inp_1677_);
lean_dec(v_i_1676_);
return v_res_1680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeEscape(lean_object* v_inp_1702_, lean_object* v_i_1703_, uint8_t v_allowU_1704_){
_start:
{
lean_object* v___y_1706_; uint8_t v___y_1712_; lean_object* v___y_1719_; lean_object* v___y_1731_; lean_object* v___y_1732_; lean_object* v___y_1741_; uint8_t v___y_1742_; uint8_t v___y_1760_; uint8_t v___y_1769_; lean_object* v___x_1831_; uint8_t v___x_1832_; 
v___x_1831_ = lean_byte_array_size(v_inp_1702_);
v___x_1832_ = lean_nat_dec_lt(v_i_1703_, v___x_1831_);
if (v___x_1832_ == 0)
{
uint8_t v___x_1833_; 
v___x_1833_ = 0;
v___y_1769_ = v___x_1833_;
goto v___jp_1768_;
}
else
{
uint8_t v___x_1834_; 
v___x_1834_ = lean_byte_array_fget(v_inp_1702_, v_i_1703_);
v___y_1769_ = v___x_1834_;
goto v___jp_1768_;
}
v___jp_1705_:
{
lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1707_ = lean_unsigned_to_nat(5u);
v___x_1708_ = lean_nat_add(v_i_1703_, v___x_1707_);
v___x_1709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1709_, 0, v___y_1706_);
lean_ctor_set(v___x_1709_, 1, v___x_1708_);
v___x_1710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1709_);
return v___x_1710_;
}
v___jp_1711_:
{
lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; 
v___x_1713_ = lean_uint8_to_nat(v___y_1712_);
v___x_1714_ = lean_unsigned_to_nat(1u);
v___x_1715_ = lean_nat_add(v_i_1703_, v___x_1714_);
v___x_1716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1716_, 0, v___x_1713_);
lean_ctor_set(v___x_1716_, 1, v___x_1715_);
v___x_1717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1717_, 0, v___x_1716_);
return v___x_1717_;
}
v___jp_1718_:
{
lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; 
v___x_1720_ = ((lean_object*)(l_Lean_Elab_RawTerm_decodeEscape___closed__0));
v___x_1721_ = lean_nat_sub(v_i_1703_, v___y_1719_);
v___x_1722_ = lean_unsigned_to_nat(5u);
v___x_1723_ = lean_nat_add(v_i_1703_, v___x_1722_);
v___x_1724_ = l_Lean_Elab_RawTerm_substr(v_inp_1702_, v___x_1721_, v___x_1723_);
lean_dec(v___x_1723_);
lean_dec(v___x_1721_);
v___x_1725_ = lean_string_append(v___x_1720_, v___x_1724_);
lean_dec_ref(v___x_1724_);
v___x_1726_ = ((lean_object*)(l_Lean_Elab_RawTerm_decodeEscape___closed__1));
v___x_1727_ = lean_string_append(v___x_1725_, v___x_1726_);
v___x_1728_ = l_Lean_Elab_RawTerm_decodeEscape___lam__0(v_i_1703_, v___x_1727_);
v___x_1729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
return v___x_1729_;
}
v___jp_1730_:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; 
lean_inc_ref(v___y_1731_);
v___x_1733_ = lean_string_append(v___y_1731_, v___y_1732_);
v___x_1734_ = l_Lean_Elab_RawTerm_decodeEscape___lam__0(v_i_1703_, v___x_1733_);
v___x_1735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1735_, 0, v___x_1734_);
return v___x_1735_;
}
v___jp_1736_:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; 
v___x_1737_ = ((lean_object*)(l_Lean_Elab_RawTerm_decodeEscape___closed__2));
v___x_1738_ = l_Lean_Elab_RawTerm_decodeEscape___lam__0(v_i_1703_, v___x_1737_);
v___x_1739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1739_, 0, v___x_1738_);
return v___x_1739_;
}
v___jp_1740_:
{
if (lean_obj_tag(v___y_1741_) == 0)
{
goto v___jp_1736_;
}
else
{
lean_object* v_val_1743_; lean_object* v___x_1744_; 
v_val_1743_ = lean_ctor_get(v___y_1741_, 0);
lean_inc(v_val_1743_);
lean_dec_ref_known(v___y_1741_, 1);
v___x_1744_ = l_Lean_Elab_RawTerm_hexDigit_x3f(v___y_1742_);
if (lean_obj_tag(v___x_1744_) == 0)
{
lean_dec(v_val_1743_);
goto v___jp_1736_;
}
else
{
lean_object* v_val_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1758_; 
v_val_1745_ = lean_ctor_get(v___x_1744_, 0);
v_isSharedCheck_1758_ = !lean_is_exclusive(v___x_1744_);
if (v_isSharedCheck_1758_ == 0)
{
v___x_1747_ = v___x_1744_;
v_isShared_1748_ = v_isSharedCheck_1758_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_val_1745_);
lean_dec(v___x_1744_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1758_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1756_; 
v___x_1749_ = lean_unsigned_to_nat(16u);
v___x_1750_ = lean_nat_mul(v_val_1743_, v___x_1749_);
lean_dec(v_val_1743_);
v___x_1751_ = lean_nat_add(v___x_1750_, v_val_1745_);
lean_dec(v_val_1745_);
lean_dec(v___x_1750_);
v___x_1752_ = lean_unsigned_to_nat(3u);
v___x_1753_ = lean_nat_add(v_i_1703_, v___x_1752_);
v___x_1754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1754_, 0, v___x_1751_);
lean_ctor_set(v___x_1754_, 1, v___x_1753_);
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 0, v___x_1754_);
v___x_1756_ = v___x_1747_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v___x_1754_);
v___x_1756_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
return v___x_1756_;
}
}
}
}
}
v___jp_1759_:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; uint8_t v___x_1765_; 
v___x_1761_ = l_Lean_Elab_RawTerm_hexDigit_x3f(v___y_1760_);
v___x_1762_ = lean_unsigned_to_nat(2u);
v___x_1763_ = lean_nat_add(v_i_1703_, v___x_1762_);
v___x_1764_ = lean_byte_array_size(v_inp_1702_);
v___x_1765_ = lean_nat_dec_lt(v___x_1763_, v___x_1764_);
if (v___x_1765_ == 0)
{
uint8_t v___x_1766_; 
lean_dec(v___x_1763_);
v___x_1766_ = 0;
v___y_1741_ = v___x_1761_;
v___y_1742_ = v___x_1766_;
goto v___jp_1740_;
}
else
{
uint8_t v___x_1767_; 
v___x_1767_ = lean_byte_array_fget(v_inp_1702_, v___x_1763_);
lean_dec(v___x_1763_);
v___y_1741_ = v___x_1761_;
v___y_1742_ = v___x_1767_;
goto v___jp_1740_;
}
}
v___jp_1768_:
{
uint8_t v___x_1770_; uint8_t v___x_1771_; 
v___x_1770_ = 110;
v___x_1771_ = lean_uint8_dec_eq(v___y_1769_, v___x_1770_);
if (v___x_1771_ == 0)
{
uint8_t v___x_1772_; uint8_t v___x_1773_; 
v___x_1772_ = 116;
v___x_1773_ = lean_uint8_dec_eq(v___y_1769_, v___x_1772_);
if (v___x_1773_ == 0)
{
uint8_t v___x_1774_; uint8_t v___x_1775_; 
v___x_1774_ = 114;
v___x_1775_ = lean_uint8_dec_eq(v___y_1769_, v___x_1774_);
if (v___x_1775_ == 0)
{
uint8_t v___x_1776_; uint8_t v___x_1777_; 
v___x_1776_ = 92;
v___x_1777_ = lean_uint8_dec_eq(v___y_1769_, v___x_1776_);
if (v___x_1777_ == 0)
{
uint8_t v___x_1778_; uint8_t v___x_1779_; 
v___x_1778_ = 34;
v___x_1779_ = lean_uint8_dec_eq(v___y_1769_, v___x_1778_);
if (v___x_1779_ == 0)
{
uint8_t v___x_1780_; uint8_t v___x_1781_; 
v___x_1780_ = 39;
v___x_1781_ = lean_uint8_dec_eq(v___y_1769_, v___x_1780_);
if (v___x_1781_ == 0)
{
uint8_t v___x_1782_; uint8_t v___x_1783_; 
v___x_1782_ = 120;
v___x_1783_ = lean_uint8_dec_eq(v___y_1769_, v___x_1782_);
if (v___x_1783_ == 0)
{
uint8_t v___x_1784_; uint8_t v___x_1785_; 
v___x_1784_ = 117;
v___x_1785_ = lean_uint8_dec_eq(v___y_1769_, v___x_1784_);
if (v___x_1785_ == 0)
{
lean_object* v___x_1786_; 
v___x_1786_ = ((lean_object*)(l_Lean_Elab_RawTerm_decodeEscape___closed__3));
if (v_allowU_1704_ == 0)
{
lean_object* v___x_1787_; 
v___x_1787_ = ((lean_object*)(l_panic___at___00Lean_Elab_RawTerm_substr_spec__0___closed__0));
v___y_1731_ = v___x_1786_;
v___y_1732_ = v___x_1787_;
goto v___jp_1730_;
}
else
{
lean_object* v___x_1788_; 
v___x_1788_ = ((lean_object*)(l_Lean_Elab_RawTerm_decodeEscape___closed__4));
v___y_1731_ = v___x_1786_;
v___y_1732_ = v___x_1788_;
goto v___jp_1730_;
}
}
else
{
if (v_allowU_1704_ == 0)
{
lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
v___x_1789_ = ((lean_object*)(l_Lean_Elab_RawTerm_decodeEscape___closed__5));
v___x_1790_ = l_Lean_Elab_RawTerm_decodeEscape___lam__0(v_i_1703_, v___x_1789_);
v___x_1791_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1790_);
return v___x_1791_;
}
else
{
lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v_ds_1797_; lean_object* v___x_1798_; uint8_t v___x_1799_; 
v___x_1792_ = lean_unsigned_to_nat(1u);
v___x_1793_ = lean_unsigned_to_nat(4u);
v___x_1794_ = ((lean_object*)(l_Lean_Elab_RawTerm_decodeEscape___closed__9));
v___x_1795_ = lean_unsigned_to_nat(0u);
v___x_1796_ = ((lean_object*)(l_Lean_Elab_RawTerm_decodeEscape___closed__10));
v_ds_1797_ = l_List_filterMapTR_go___at___00Lean_Elab_RawTerm_decodeEscape_spec__0(v_i_1703_, v_inp_1702_, v___x_1794_, v___x_1796_);
v___x_1798_ = l_List_lengthTR___redArg(v_ds_1797_);
v___x_1799_ = lean_nat_dec_eq(v___x_1798_, v___x_1793_);
lean_dec(v___x_1798_);
if (v___x_1799_ == 0)
{
lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; 
lean_dec(v_ds_1797_);
v___x_1800_ = ((lean_object*)(l_Lean_Elab_RawTerm_decodeEscape___closed__11));
v___x_1801_ = l_Lean_Elab_RawTerm_decodeEscape___lam__0(v_i_1703_, v___x_1800_);
v___x_1802_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1802_, 0, v___x_1801_);
return v___x_1802_;
}
else
{
lean_object* v_v_1803_; lean_object* v___x_1804_; uint8_t v___x_1805_; 
v_v_1803_ = l_List_foldl___at___00Lean_Elab_RawTerm_decodeEscape_spec__1(v___x_1795_, v_ds_1797_);
lean_dec(v_ds_1797_);
v___x_1804_ = lean_unsigned_to_nat(55296u);
v___x_1805_ = lean_nat_dec_lt(v_v_1803_, v___x_1804_);
if (v___x_1805_ == 0)
{
lean_object* v___x_1806_; uint8_t v___x_1807_; 
v___x_1806_ = lean_unsigned_to_nat(57343u);
v___x_1807_ = lean_nat_dec_lt(v___x_1806_, v_v_1803_);
if (v___x_1807_ == 0)
{
lean_dec(v_v_1803_);
v___y_1719_ = v___x_1792_;
goto v___jp_1718_;
}
else
{
lean_object* v___x_1808_; uint8_t v___x_1809_; 
v___x_1808_ = lean_unsigned_to_nat(1114112u);
v___x_1809_ = lean_nat_dec_lt(v_v_1803_, v___x_1808_);
if (v___x_1809_ == 0)
{
lean_dec(v_v_1803_);
v___y_1719_ = v___x_1792_;
goto v___jp_1718_;
}
else
{
v___y_1706_ = v_v_1803_;
goto v___jp_1705_;
}
}
}
else
{
v___y_1706_ = v_v_1803_;
goto v___jp_1705_;
}
}
}
}
}
else
{
lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; uint8_t v___x_1813_; 
v___x_1810_ = lean_unsigned_to_nat(1u);
v___x_1811_ = lean_nat_add(v_i_1703_, v___x_1810_);
v___x_1812_ = lean_byte_array_size(v_inp_1702_);
v___x_1813_ = lean_nat_dec_lt(v___x_1811_, v___x_1812_);
if (v___x_1813_ == 0)
{
uint8_t v___x_1814_; 
lean_dec(v___x_1811_);
v___x_1814_ = 0;
v___y_1760_ = v___x_1814_;
goto v___jp_1759_;
}
else
{
uint8_t v___x_1815_; 
v___x_1815_ = lean_byte_array_fget(v_inp_1702_, v___x_1811_);
lean_dec(v___x_1811_);
v___y_1760_ = v___x_1815_;
goto v___jp_1759_;
}
}
}
else
{
v___y_1712_ = v___y_1769_;
goto v___jp_1711_;
}
}
else
{
v___y_1712_ = v___y_1769_;
goto v___jp_1711_;
}
}
else
{
v___y_1712_ = v___y_1769_;
goto v___jp_1711_;
}
}
else
{
lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; 
v___x_1816_ = lean_unsigned_to_nat(13u);
v___x_1817_ = lean_unsigned_to_nat(1u);
v___x_1818_ = lean_nat_add(v_i_1703_, v___x_1817_);
v___x_1819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1816_);
lean_ctor_set(v___x_1819_, 1, v___x_1818_);
v___x_1820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1820_, 0, v___x_1819_);
return v___x_1820_;
}
}
else
{
lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; 
v___x_1821_ = lean_unsigned_to_nat(9u);
v___x_1822_ = lean_unsigned_to_nat(1u);
v___x_1823_ = lean_nat_add(v_i_1703_, v___x_1822_);
v___x_1824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1824_, 0, v___x_1821_);
lean_ctor_set(v___x_1824_, 1, v___x_1823_);
v___x_1825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1825_, 0, v___x_1824_);
return v___x_1825_;
}
}
else
{
lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; 
v___x_1826_ = lean_unsigned_to_nat(10u);
v___x_1827_ = lean_unsigned_to_nat(1u);
v___x_1828_ = lean_nat_add(v_i_1703_, v___x_1827_);
v___x_1829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1829_, 0, v___x_1826_);
lean_ctor_set(v___x_1829_, 1, v___x_1828_);
v___x_1830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1830_, 0, v___x_1829_);
return v___x_1830_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_decodeEscape___boxed(lean_object* v_inp_1835_, lean_object* v_i_1836_, lean_object* v_allowU_1837_){
_start:
{
uint8_t v_allowU_boxed_1838_; lean_object* v_res_1839_; 
v_allowU_boxed_1838_ = lean_unbox(v_allowU_1837_);
v_res_1839_ = l_Lean_Elab_RawTerm_decodeEscape(v_inp_1835_, v_i_1836_, v_allowU_boxed_1838_);
lean_dec(v_i_1836_);
lean_dec_ref(v_inp_1835_);
return v_res_1839_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg(lean_object* v_inp_1844_, lean_object* v_start_1845_, lean_object* v_a_1846_){
_start:
{
lean_object* v_fst_1847_; lean_object* v_snd_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_2011_; 
v_fst_1847_ = lean_ctor_get(v_a_1846_, 0);
v_snd_1848_ = lean_ctor_get(v_a_1846_, 1);
v_isSharedCheck_2011_ = !lean_is_exclusive(v_a_1846_);
if (v_isSharedCheck_2011_ == 0)
{
v___x_1850_ = v_a_1846_;
v_isShared_1851_ = v_isSharedCheck_2011_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_snd_1848_);
lean_inc(v_fst_1847_);
lean_dec(v_a_1846_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_2011_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
uint32_t v_fst_1853_; lean_object* v_snd_1854_; lean_object* v___y_1862_; uint8_t v___y_1863_; lean_object* v___y_1871_; lean_object* v___y_1872_; uint8_t v___y_1873_; lean_object* v___y_1880_; lean_object* v___y_1881_; uint8_t v___y_1882_; lean_object* v___x_1888_; lean_object* v___y_1890_; uint8_t v___y_1891_; lean_object* v___y_1904_; lean_object* v___y_1905_; uint8_t v___y_1906_; lean_object* v___y_1918_; uint8_t v___y_1919_; uint8_t v___x_1931_; 
v___x_1888_ = lean_byte_array_size(v_inp_1844_);
v___x_1931_ = lean_nat_dec_le(v___x_1888_, v_fst_1847_);
if (v___x_1931_ == 0)
{
lean_object* v___x_1932_; uint8_t v___y_1934_; uint8_t v___y_1971_; uint8_t v___x_2004_; 
v___x_1932_ = lean_unsigned_to_nat(1u);
v___x_2004_ = lean_nat_dec_lt(v_fst_1847_, v___x_1888_);
if (v___x_2004_ == 0)
{
uint8_t v___x_2005_; 
v___x_2005_ = 0;
v___y_1971_ = v___x_2005_;
goto v___jp_1970_;
}
else
{
uint8_t v___x_2006_; 
v___x_2006_ = lean_byte_array_fget(v_inp_1844_, v_fst_1847_);
v___y_1971_ = v___x_2006_;
goto v___jp_1970_;
}
v___jp_1933_:
{
uint8_t v___x_1935_; uint8_t v___x_1936_; 
v___x_1935_ = 128;
v___x_1936_ = lean_uint8_dec_lt(v___y_1934_, v___x_1935_);
if (v___x_1936_ == 0)
{
uint8_t v___x_1937_; uint8_t v___x_1938_; 
v___x_1937_ = 224;
v___x_1938_ = lean_uint8_dec_lt(v___y_1934_, v___x_1937_);
if (v___x_1938_ == 0)
{
uint8_t v___x_1939_; uint8_t v___x_1940_; 
v___x_1939_ = 240;
v___x_1940_ = lean_uint8_dec_lt(v___y_1934_, v___x_1939_);
if (v___x_1940_ == 0)
{
lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; uint8_t v___x_1947_; 
v___x_1941_ = lean_uint8_to_nat(v___y_1934_);
v___x_1942_ = lean_unsigned_to_nat(7u);
v___x_1943_ = lean_nat_land(v___x_1941_, v___x_1942_);
v___x_1944_ = lean_unsigned_to_nat(18u);
v___x_1945_ = lean_nat_shiftl(v___x_1943_, v___x_1944_);
lean_dec(v___x_1943_);
v___x_1946_ = lean_nat_add(v_fst_1847_, v___x_1932_);
v___x_1947_ = lean_nat_dec_lt(v___x_1946_, v___x_1888_);
if (v___x_1947_ == 0)
{
uint8_t v___x_1948_; 
lean_dec(v___x_1946_);
v___x_1948_ = 0;
v___y_1918_ = v___x_1945_;
v___y_1919_ = v___x_1948_;
goto v___jp_1917_;
}
else
{
uint8_t v___x_1949_; 
v___x_1949_ = lean_byte_array_fget(v_inp_1844_, v___x_1946_);
lean_dec(v___x_1946_);
v___y_1918_ = v___x_1945_;
v___y_1919_ = v___x_1949_;
goto v___jp_1917_;
}
}
else
{
lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; uint8_t v___x_1956_; 
v___x_1950_ = lean_uint8_to_nat(v___y_1934_);
v___x_1951_ = lean_unsigned_to_nat(15u);
v___x_1952_ = lean_nat_land(v___x_1950_, v___x_1951_);
v___x_1953_ = lean_unsigned_to_nat(12u);
v___x_1954_ = lean_nat_shiftl(v___x_1952_, v___x_1953_);
lean_dec(v___x_1952_);
v___x_1955_ = lean_nat_add(v_fst_1847_, v___x_1932_);
v___x_1956_ = lean_nat_dec_lt(v___x_1955_, v___x_1888_);
if (v___x_1956_ == 0)
{
uint8_t v___x_1957_; 
lean_dec(v___x_1955_);
v___x_1957_ = 0;
v___y_1890_ = v___x_1954_;
v___y_1891_ = v___x_1957_;
goto v___jp_1889_;
}
else
{
uint8_t v___x_1958_; 
v___x_1958_ = lean_byte_array_fget(v_inp_1844_, v___x_1955_);
lean_dec(v___x_1955_);
v___y_1890_ = v___x_1954_;
v___y_1891_ = v___x_1958_;
goto v___jp_1889_;
}
}
}
else
{
lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; uint8_t v___x_1965_; 
v___x_1959_ = lean_uint8_to_nat(v___y_1934_);
v___x_1960_ = lean_unsigned_to_nat(31u);
v___x_1961_ = lean_nat_land(v___x_1959_, v___x_1960_);
v___x_1962_ = lean_unsigned_to_nat(6u);
v___x_1963_ = lean_nat_shiftl(v___x_1961_, v___x_1962_);
lean_dec(v___x_1961_);
v___x_1964_ = lean_nat_add(v_fst_1847_, v___x_1932_);
v___x_1965_ = lean_nat_dec_lt(v___x_1964_, v___x_1888_);
if (v___x_1965_ == 0)
{
uint8_t v___x_1966_; 
lean_dec(v___x_1964_);
v___x_1966_ = 0;
v___y_1862_ = v___x_1963_;
v___y_1863_ = v___x_1966_;
goto v___jp_1861_;
}
else
{
uint8_t v___x_1967_; 
v___x_1967_ = lean_byte_array_fget(v_inp_1844_, v___x_1964_);
lean_dec(v___x_1964_);
v___y_1862_ = v___x_1963_;
v___y_1863_ = v___x_1967_;
goto v___jp_1861_;
}
}
}
else
{
lean_object* v___x_1968_; uint32_t v___x_1969_; 
v___x_1968_ = lean_uint8_to_nat(v___y_1934_);
v___x_1969_ = l_Char_ofNat(v___x_1968_);
v_fst_1853_ = v___x_1969_;
v_snd_1854_ = v___x_1932_;
goto v___jp_1852_;
}
}
v___jp_1970_:
{
uint8_t v___x_1972_; uint8_t v___x_1973_; 
v___x_1972_ = 34;
v___x_1973_ = lean_uint8_dec_eq(v___y_1971_, v___x_1972_);
if (v___x_1973_ == 0)
{
uint8_t v___x_1974_; uint8_t v___x_1975_; 
v___x_1974_ = 92;
v___x_1975_ = lean_uint8_dec_eq(v___y_1971_, v___x_1974_);
if (v___x_1975_ == 0)
{
uint8_t v___x_1976_; 
v___x_1976_ = lean_nat_dec_lt(v_fst_1847_, v___x_1888_);
if (v___x_1976_ == 0)
{
uint8_t v___x_1977_; 
v___x_1977_ = 0;
v___y_1934_ = v___x_1977_;
goto v___jp_1933_;
}
else
{
uint8_t v___x_1978_; 
v___x_1978_ = lean_byte_array_fget(v_inp_1844_, v_fst_1847_);
v___y_1934_ = v___x_1978_;
goto v___jp_1933_;
}
}
else
{
lean_object* v___x_1979_; lean_object* v___x_1980_; 
lean_del_object(v___x_1850_);
v___x_1979_ = lean_nat_add(v_fst_1847_, v___x_1932_);
lean_dec(v_fst_1847_);
v___x_1980_ = l_Lean_Elab_RawTerm_decodeEscape(v_inp_1844_, v___x_1979_, v___x_1975_);
lean_dec(v___x_1979_);
if (lean_obj_tag(v___x_1980_) == 0)
{
lean_object* v_a_1981_; lean_object* v___x_1983_; uint8_t v_isShared_1984_; uint8_t v_isSharedCheck_1988_; 
lean_dec(v_snd_1848_);
lean_dec(v_start_1845_);
v_a_1981_ = lean_ctor_get(v___x_1980_, 0);
v_isSharedCheck_1988_ = !lean_is_exclusive(v___x_1980_);
if (v_isSharedCheck_1988_ == 0)
{
v___x_1983_ = v___x_1980_;
v_isShared_1984_ = v_isSharedCheck_1988_;
goto v_resetjp_1982_;
}
else
{
lean_inc(v_a_1981_);
lean_dec(v___x_1980_);
v___x_1983_ = lean_box(0);
v_isShared_1984_ = v_isSharedCheck_1988_;
goto v_resetjp_1982_;
}
v_resetjp_1982_:
{
lean_object* v___x_1986_; 
if (v_isShared_1984_ == 0)
{
v___x_1986_ = v___x_1983_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v_a_1981_);
v___x_1986_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
return v___x_1986_;
}
}
}
else
{
lean_object* v_a_1989_; lean_object* v_val_1990_; lean_object* v_stop_1991_; lean_object* v___x_1993_; uint8_t v_isShared_1994_; uint8_t v_isSharedCheck_2001_; 
v_a_1989_ = lean_ctor_get(v___x_1980_, 0);
lean_inc(v_a_1989_);
lean_dec_ref_known(v___x_1980_, 1);
v_val_1990_ = lean_ctor_get(v_a_1989_, 0);
v_stop_1991_ = lean_ctor_get(v_a_1989_, 1);
v_isSharedCheck_2001_ = !lean_is_exclusive(v_a_1989_);
if (v_isSharedCheck_2001_ == 0)
{
v___x_1993_ = v_a_1989_;
v_isShared_1994_ = v_isSharedCheck_2001_;
goto v_resetjp_1992_;
}
else
{
lean_inc(v_stop_1991_);
lean_inc(v_val_1990_);
lean_dec(v_a_1989_);
v___x_1993_ = lean_box(0);
v_isShared_1994_ = v_isSharedCheck_2001_;
goto v_resetjp_1992_;
}
v_resetjp_1992_:
{
uint32_t v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1998_; 
v___x_1995_ = l_Char_ofNat(v_val_1990_);
lean_dec(v_val_1990_);
v___x_1996_ = lean_string_push(v_snd_1848_, v___x_1995_);
if (v_isShared_1994_ == 0)
{
lean_ctor_set(v___x_1993_, 1, v___x_1996_);
lean_ctor_set(v___x_1993_, 0, v_stop_1991_);
v___x_1998_ = v___x_1993_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v_stop_1991_);
lean_ctor_set(v_reuseFailAlloc_2000_, 1, v___x_1996_);
v___x_1998_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
v_a_1846_ = v___x_1998_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_2002_; lean_object* v___x_2003_; 
lean_del_object(v___x_1850_);
lean_dec(v_start_1845_);
v___x_2002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2002_, 0, v_fst_1847_);
lean_ctor_set(v___x_2002_, 1, v_snd_1848_);
v___x_2003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2003_, 0, v___x_2002_);
return v___x_2003_;
}
}
}
else
{
lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; 
lean_del_object(v___x_1850_);
lean_dec(v_snd_1848_);
lean_dec(v_fst_1847_);
v___x_2007_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__0));
v___x_2008_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___closed__2));
v___x_2009_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2009_, 0, v_start_1845_);
lean_ctor_set(v___x_2009_, 1, v___x_2007_);
lean_ctor_set(v___x_2009_, 2, v___x_2008_);
v___x_2010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2010_, 0, v___x_2009_);
return v___x_2010_;
}
v___jp_1852_:
{
lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1858_; 
v___x_1855_ = lean_string_push(v_snd_1848_, v_fst_1853_);
v___x_1856_ = lean_nat_add(v_fst_1847_, v_snd_1854_);
lean_dec(v_fst_1847_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 1, v___x_1855_);
lean_ctor_set(v___x_1850_, 0, v___x_1856_);
v___x_1858_ = v___x_1850_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v___x_1856_);
lean_ctor_set(v_reuseFailAlloc_1860_, 1, v___x_1855_);
v___x_1858_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
v_a_1846_ = v___x_1858_;
goto _start;
}
}
v___jp_1861_:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v_c_1867_; uint32_t v___x_1868_; lean_object* v___x_1869_; 
v___x_1864_ = lean_uint8_to_nat(v___y_1863_);
v___x_1865_ = lean_unsigned_to_nat(63u);
v___x_1866_ = lean_nat_land(v___x_1864_, v___x_1865_);
v_c_1867_ = lean_nat_lor(v___y_1862_, v___x_1866_);
lean_dec(v___x_1866_);
lean_dec(v___y_1862_);
v___x_1868_ = l_Char_ofNat(v_c_1867_);
lean_dec(v_c_1867_);
v___x_1869_ = lean_unsigned_to_nat(2u);
v_fst_1853_ = v___x_1868_;
v_snd_1854_ = v___x_1869_;
goto v___jp_1852_;
}
v___jp_1870_:
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v_c_1876_; uint32_t v___x_1877_; lean_object* v___x_1878_; 
v___x_1874_ = lean_uint8_to_nat(v___y_1873_);
v___x_1875_ = lean_nat_land(v___x_1874_, v___y_1872_);
v_c_1876_ = lean_nat_lor(v___y_1871_, v___x_1875_);
lean_dec(v___x_1875_);
lean_dec(v___y_1871_);
v___x_1877_ = l_Char_ofNat(v_c_1876_);
lean_dec(v_c_1876_);
v___x_1878_ = lean_unsigned_to_nat(3u);
v_fst_1853_ = v___x_1877_;
v_snd_1854_ = v___x_1878_;
goto v___jp_1852_;
}
v___jp_1879_:
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v_c_1885_; uint32_t v___x_1886_; lean_object* v___x_1887_; 
v___x_1883_ = lean_uint8_to_nat(v___y_1882_);
v___x_1884_ = lean_nat_land(v___x_1883_, v___y_1880_);
v_c_1885_ = lean_nat_lor(v___y_1881_, v___x_1884_);
lean_dec(v___x_1884_);
lean_dec(v___y_1881_);
v___x_1886_ = l_Char_ofNat(v_c_1885_);
lean_dec(v_c_1885_);
v___x_1887_ = lean_unsigned_to_nat(4u);
v_fst_1853_ = v___x_1886_;
v_snd_1854_ = v___x_1887_;
goto v___jp_1852_;
}
v___jp_1889_:
{
lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; uint8_t v___x_1900_; 
v___x_1892_ = lean_uint8_to_nat(v___y_1891_);
v___x_1893_ = lean_unsigned_to_nat(63u);
v___x_1894_ = lean_nat_land(v___x_1892_, v___x_1893_);
v___x_1895_ = lean_unsigned_to_nat(6u);
v___x_1896_ = lean_nat_shiftl(v___x_1894_, v___x_1895_);
lean_dec(v___x_1894_);
v___x_1897_ = lean_nat_lor(v___y_1890_, v___x_1896_);
lean_dec(v___x_1896_);
lean_dec(v___y_1890_);
v___x_1898_ = lean_unsigned_to_nat(2u);
v___x_1899_ = lean_nat_add(v_fst_1847_, v___x_1898_);
v___x_1900_ = lean_nat_dec_lt(v___x_1899_, v___x_1888_);
if (v___x_1900_ == 0)
{
uint8_t v___x_1901_; 
lean_dec(v___x_1899_);
v___x_1901_ = 0;
v___y_1871_ = v___x_1897_;
v___y_1872_ = v___x_1893_;
v___y_1873_ = v___x_1901_;
goto v___jp_1870_;
}
else
{
uint8_t v___x_1902_; 
v___x_1902_ = lean_byte_array_fget(v_inp_1844_, v___x_1899_);
lean_dec(v___x_1899_);
v___y_1871_ = v___x_1897_;
v___y_1872_ = v___x_1893_;
v___y_1873_ = v___x_1902_;
goto v___jp_1870_;
}
}
v___jp_1903_:
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; uint8_t v___x_1914_; 
v___x_1907_ = lean_uint8_to_nat(v___y_1906_);
v___x_1908_ = lean_nat_land(v___x_1907_, v___y_1904_);
v___x_1909_ = lean_unsigned_to_nat(6u);
v___x_1910_ = lean_nat_shiftl(v___x_1908_, v___x_1909_);
lean_dec(v___x_1908_);
v___x_1911_ = lean_nat_lor(v___y_1905_, v___x_1910_);
lean_dec(v___x_1910_);
lean_dec(v___y_1905_);
v___x_1912_ = lean_unsigned_to_nat(3u);
v___x_1913_ = lean_nat_add(v_fst_1847_, v___x_1912_);
v___x_1914_ = lean_nat_dec_lt(v___x_1913_, v___x_1888_);
if (v___x_1914_ == 0)
{
uint8_t v___x_1915_; 
lean_dec(v___x_1913_);
v___x_1915_ = 0;
v___y_1880_ = v___y_1904_;
v___y_1881_ = v___x_1911_;
v___y_1882_ = v___x_1915_;
goto v___jp_1879_;
}
else
{
uint8_t v___x_1916_; 
v___x_1916_ = lean_byte_array_fget(v_inp_1844_, v___x_1913_);
lean_dec(v___x_1913_);
v___y_1880_ = v___y_1904_;
v___y_1881_ = v___x_1911_;
v___y_1882_ = v___x_1916_;
goto v___jp_1879_;
}
}
v___jp_1917_:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; uint8_t v___x_1928_; 
v___x_1920_ = lean_uint8_to_nat(v___y_1919_);
v___x_1921_ = lean_unsigned_to_nat(63u);
v___x_1922_ = lean_nat_land(v___x_1920_, v___x_1921_);
v___x_1923_ = lean_unsigned_to_nat(12u);
v___x_1924_ = lean_nat_shiftl(v___x_1922_, v___x_1923_);
lean_dec(v___x_1922_);
v___x_1925_ = lean_nat_lor(v___y_1918_, v___x_1924_);
lean_dec(v___x_1924_);
lean_dec(v___y_1918_);
v___x_1926_ = lean_unsigned_to_nat(2u);
v___x_1927_ = lean_nat_add(v_fst_1847_, v___x_1926_);
v___x_1928_ = lean_nat_dec_lt(v___x_1927_, v___x_1888_);
if (v___x_1928_ == 0)
{
uint8_t v___x_1929_; 
lean_dec(v___x_1927_);
v___x_1929_ = 0;
v___y_1904_ = v___x_1921_;
v___y_1905_ = v___x_1925_;
v___y_1906_ = v___x_1929_;
goto v___jp_1903_;
}
else
{
uint8_t v___x_1930_; 
v___x_1930_ = lean_byte_array_fget(v_inp_1844_, v___x_1927_);
lean_dec(v___x_1927_);
v___y_1904_ = v___x_1921_;
v___y_1905_ = v___x_1925_;
v___y_1906_ = v___x_1930_;
goto v___jp_1903_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg___boxed(lean_object* v_inp_2012_, lean_object* v_start_2013_, lean_object* v_a_2014_){
_start:
{
lean_object* v_res_2015_; 
v_res_2015_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg(v_inp_2012_, v_start_2013_, v_a_2014_);
lean_dec_ref(v_inp_2012_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanStrLit(lean_object* v_inp_2016_, lean_object* v_start_2017_){
_start:
{
lean_object* v___x_2018_; lean_object* v_i_2019_; lean_object* v_s_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; 
v___x_2018_ = lean_unsigned_to_nat(1u);
v_i_2019_ = lean_nat_add(v_start_2017_, v___x_2018_);
v_s_2020_ = ((lean_object*)(l_panic___at___00Lean_Elab_RawTerm_substr_spec__0___closed__0));
v___x_2021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2021_, 0, v_i_2019_);
lean_ctor_set(v___x_2021_, 1, v_s_2020_);
v___x_2022_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg(v_inp_2016_, v_start_2017_, v___x_2021_);
if (lean_obj_tag(v___x_2022_) == 0)
{
lean_object* v_a_2023_; lean_object* v___x_2025_; uint8_t v_isShared_2026_; uint8_t v_isSharedCheck_2030_; 
v_a_2023_ = lean_ctor_get(v___x_2022_, 0);
v_isSharedCheck_2030_ = !lean_is_exclusive(v___x_2022_);
if (v_isSharedCheck_2030_ == 0)
{
v___x_2025_ = v___x_2022_;
v_isShared_2026_ = v_isSharedCheck_2030_;
goto v_resetjp_2024_;
}
else
{
lean_inc(v_a_2023_);
lean_dec(v___x_2022_);
v___x_2025_ = lean_box(0);
v_isShared_2026_ = v_isSharedCheck_2030_;
goto v_resetjp_2024_;
}
v_resetjp_2024_:
{
lean_object* v___x_2028_; 
if (v_isShared_2026_ == 0)
{
v___x_2028_ = v___x_2025_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v_a_2023_);
v___x_2028_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
return v___x_2028_;
}
}
}
else
{
lean_object* v_a_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2048_; 
v_a_2031_ = lean_ctor_get(v___x_2022_, 0);
v_isSharedCheck_2048_ = !lean_is_exclusive(v___x_2022_);
if (v_isSharedCheck_2048_ == 0)
{
v___x_2033_ = v___x_2022_;
v_isShared_2034_ = v_isSharedCheck_2048_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_a_2031_);
lean_dec(v___x_2022_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2048_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v_fst_2035_; lean_object* v_snd_2036_; lean_object* v___x_2038_; uint8_t v_isShared_2039_; uint8_t v_isSharedCheck_2047_; 
v_fst_2035_ = lean_ctor_get(v_a_2031_, 0);
v_snd_2036_ = lean_ctor_get(v_a_2031_, 1);
v_isSharedCheck_2047_ = !lean_is_exclusive(v_a_2031_);
if (v_isSharedCheck_2047_ == 0)
{
v___x_2038_ = v_a_2031_;
v_isShared_2039_ = v_isSharedCheck_2047_;
goto v_resetjp_2037_;
}
else
{
lean_inc(v_snd_2036_);
lean_inc(v_fst_2035_);
lean_dec(v_a_2031_);
v___x_2038_ = lean_box(0);
v_isShared_2039_ = v_isSharedCheck_2047_;
goto v_resetjp_2037_;
}
v_resetjp_2037_:
{
lean_object* v___x_2040_; lean_object* v___x_2042_; 
v___x_2040_ = lean_nat_add(v_fst_2035_, v___x_2018_);
lean_dec(v_fst_2035_);
if (v_isShared_2039_ == 0)
{
lean_ctor_set(v___x_2038_, 1, v___x_2040_);
lean_ctor_set(v___x_2038_, 0, v_snd_2036_);
v___x_2042_ = v___x_2038_;
goto v_reusejp_2041_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_snd_2036_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v___x_2040_);
v___x_2042_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2041_;
}
v_reusejp_2041_:
{
lean_object* v___x_2044_; 
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 0, v___x_2042_);
v___x_2044_ = v___x_2033_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2045_; 
v_reuseFailAlloc_2045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2045_, 0, v___x_2042_);
v___x_2044_ = v_reuseFailAlloc_2045_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
return v___x_2044_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanStrLit___boxed(lean_object* v_inp_2049_, lean_object* v_start_2050_){
_start:
{
lean_object* v_res_2051_; 
v_res_2051_ = l_Lean_Elab_RawTerm_scanStrLit(v_inp_2049_, v_start_2050_);
lean_dec_ref(v_inp_2049_);
return v_res_2051_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0(lean_object* v_inp_2052_, lean_object* v_start_2053_, lean_object* v_inst_2054_, lean_object* v_a_2055_){
_start:
{
lean_object* v___x_2056_; 
v___x_2056_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___redArg(v_inp_2052_, v_start_2053_, v_a_2055_);
return v___x_2056_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0___boxed(lean_object* v_inp_2057_, lean_object* v_start_2058_, lean_object* v_inst_2059_, lean_object* v_a_2060_){
_start:
{
lean_object* v_res_2061_; 
v_res_2061_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanStrLit_spec__0(v_inp_2057_, v_start_2058_, v_inst_2059_, v_a_2060_);
lean_dec_ref(v_inp_2057_);
return v_res_2061_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg(lean_object* v_inp_2064_, lean_object* v_start_2065_, lean_object* v_a_2066_){
_start:
{
lean_object* v_fst_2067_; lean_object* v_snd_2068_; lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2124_; 
v_fst_2067_ = lean_ctor_get(v_a_2066_, 0);
v_snd_2068_ = lean_ctor_get(v_a_2066_, 1);
v_isSharedCheck_2124_ = !lean_is_exclusive(v_a_2066_);
if (v_isSharedCheck_2124_ == 0)
{
v___x_2070_ = v_a_2066_;
v_isShared_2071_ = v_isSharedCheck_2124_;
goto v_resetjp_2069_;
}
else
{
lean_inc(v_snd_2068_);
lean_inc(v_fst_2067_);
lean_dec(v_a_2066_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2124_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
uint8_t v___y_2073_; lean_object* v___x_2115_; uint8_t v___x_2116_; 
v___x_2115_ = lean_byte_array_size(v_inp_2064_);
v___x_2116_ = lean_nat_dec_le(v___x_2115_, v_fst_2067_);
if (v___x_2116_ == 0)
{
uint8_t v___x_2117_; 
v___x_2117_ = lean_nat_dec_lt(v_fst_2067_, v___x_2115_);
if (v___x_2117_ == 0)
{
uint8_t v___x_2118_; 
v___x_2118_ = 0;
v___y_2073_ = v___x_2118_;
goto v___jp_2072_;
}
else
{
uint8_t v___x_2119_; 
v___x_2119_ = lean_byte_array_fget(v_inp_2064_, v_fst_2067_);
v___y_2073_ = v___x_2119_;
goto v___jp_2072_;
}
}
else
{
lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; 
lean_del_object(v___x_2070_);
lean_dec(v_snd_2068_);
lean_dec(v_fst_2067_);
v___x_2120_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg___closed__1));
v___x_2121_ = lean_box(0);
v___x_2122_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2122_, 0, v_start_2065_);
lean_ctor_set(v___x_2122_, 1, v___x_2120_);
lean_ctor_set(v___x_2122_, 2, v___x_2121_);
v___x_2123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2122_);
return v___x_2123_;
}
v___jp_2072_:
{
uint8_t v___x_2074_; uint8_t v___x_2075_; 
v___x_2074_ = 34;
v___x_2075_ = lean_uint8_dec_eq(v___y_2073_, v___x_2074_);
if (v___x_2075_ == 0)
{
uint8_t v___x_2076_; uint8_t v___x_2077_; 
v___x_2076_ = 92;
v___x_2077_ = lean_uint8_dec_eq(v___y_2073_, v___x_2076_);
if (v___x_2077_ == 0)
{
uint8_t v___x_2078_; uint8_t v___x_2079_; 
v___x_2078_ = 128;
v___x_2079_ = lean_uint8_dec_lt(v___y_2073_, v___x_2078_);
if (v___x_2079_ == 0)
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; 
lean_del_object(v___x_2070_);
lean_dec(v_snd_2068_);
lean_dec(v_start_2065_);
v___x_2080_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg___closed__0));
v___x_2081_ = lean_box(0);
v___x_2082_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2082_, 0, v_fst_2067_);
lean_ctor_set(v___x_2082_, 1, v___x_2080_);
lean_ctor_set(v___x_2082_, 2, v___x_2081_);
v___x_2083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2083_, 0, v___x_2082_);
return v___x_2083_;
}
else
{
lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2088_; 
v___x_2084_ = lean_byte_array_push(v_snd_2068_, v___y_2073_);
v___x_2085_ = lean_unsigned_to_nat(1u);
v___x_2086_ = lean_nat_add(v_fst_2067_, v___x_2085_);
lean_dec(v_fst_2067_);
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 1, v___x_2084_);
lean_ctor_set(v___x_2070_, 0, v___x_2086_);
v___x_2088_ = v___x_2070_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2090_; 
v_reuseFailAlloc_2090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2090_, 0, v___x_2086_);
lean_ctor_set(v_reuseFailAlloc_2090_, 1, v___x_2084_);
v___x_2088_ = v_reuseFailAlloc_2090_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
v_a_2066_ = v___x_2088_;
goto _start;
}
}
}
else
{
lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; 
v___x_2091_ = lean_unsigned_to_nat(1u);
v___x_2092_ = lean_nat_add(v_fst_2067_, v___x_2091_);
lean_dec(v_fst_2067_);
v___x_2093_ = l_Lean_Elab_RawTerm_decodeEscape(v_inp_2064_, v___x_2092_, v___x_2075_);
lean_dec(v___x_2092_);
if (lean_obj_tag(v___x_2093_) == 0)
{
lean_object* v_a_2094_; lean_object* v___x_2096_; uint8_t v_isShared_2097_; uint8_t v_isSharedCheck_2101_; 
lean_del_object(v___x_2070_);
lean_dec(v_snd_2068_);
lean_dec(v_start_2065_);
v_a_2094_ = lean_ctor_get(v___x_2093_, 0);
v_isSharedCheck_2101_ = !lean_is_exclusive(v___x_2093_);
if (v_isSharedCheck_2101_ == 0)
{
v___x_2096_ = v___x_2093_;
v_isShared_2097_ = v_isSharedCheck_2101_;
goto v_resetjp_2095_;
}
else
{
lean_inc(v_a_2094_);
lean_dec(v___x_2093_);
v___x_2096_ = lean_box(0);
v_isShared_2097_ = v_isSharedCheck_2101_;
goto v_resetjp_2095_;
}
v_resetjp_2095_:
{
lean_object* v___x_2099_; 
if (v_isShared_2097_ == 0)
{
v___x_2099_ = v___x_2096_;
goto v_reusejp_2098_;
}
else
{
lean_object* v_reuseFailAlloc_2100_; 
v_reuseFailAlloc_2100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2100_, 0, v_a_2094_);
v___x_2099_ = v_reuseFailAlloc_2100_;
goto v_reusejp_2098_;
}
v_reusejp_2098_:
{
return v___x_2099_;
}
}
}
else
{
lean_object* v_a_2102_; lean_object* v_val_2103_; lean_object* v_stop_2104_; uint8_t v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2108_; 
v_a_2102_ = lean_ctor_get(v___x_2093_, 0);
lean_inc(v_a_2102_);
lean_dec_ref_known(v___x_2093_, 1);
v_val_2103_ = lean_ctor_get(v_a_2102_, 0);
lean_inc(v_val_2103_);
v_stop_2104_ = lean_ctor_get(v_a_2102_, 1);
lean_inc(v_stop_2104_);
lean_dec(v_a_2102_);
v___x_2105_ = lean_uint8_of_nat(v_val_2103_);
lean_dec(v_val_2103_);
v___x_2106_ = lean_byte_array_push(v_snd_2068_, v___x_2105_);
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 1, v___x_2106_);
lean_ctor_set(v___x_2070_, 0, v_stop_2104_);
v___x_2108_ = v___x_2070_;
goto v_reusejp_2107_;
}
else
{
lean_object* v_reuseFailAlloc_2110_; 
v_reuseFailAlloc_2110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2110_, 0, v_stop_2104_);
lean_ctor_set(v_reuseFailAlloc_2110_, 1, v___x_2106_);
v___x_2108_ = v_reuseFailAlloc_2110_;
goto v_reusejp_2107_;
}
v_reusejp_2107_:
{
v_a_2066_ = v___x_2108_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2112_; 
lean_dec(v_start_2065_);
if (v_isShared_2071_ == 0)
{
v___x_2112_ = v___x_2070_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v_fst_2067_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_snd_2068_);
v___x_2112_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
lean_object* v___x_2113_; 
v___x_2113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2113_, 0, v___x_2112_);
return v___x_2113_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg___boxed(lean_object* v_inp_2125_, lean_object* v_start_2126_, lean_object* v_a_2127_){
_start:
{
lean_object* v_res_2128_; 
v_res_2128_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg(v_inp_2125_, v_start_2126_, v_a_2127_);
lean_dec_ref(v_inp_2125_);
return v_res_2128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanByteArrayLit(lean_object* v_inp_2129_, lean_object* v_start_2130_){
_start:
{
lean_object* v___x_2131_; lean_object* v_i_2132_; lean_object* v_bs_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2131_ = lean_unsigned_to_nat(2u);
v_i_2132_ = lean_nat_add(v_start_2130_, v___x_2131_);
v_bs_2133_ = l_ByteArray_empty;
v___x_2134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2134_, 0, v_i_2132_);
lean_ctor_set(v___x_2134_, 1, v_bs_2133_);
v___x_2135_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg(v_inp_2129_, v_start_2130_, v___x_2134_);
if (lean_obj_tag(v___x_2135_) == 0)
{
lean_object* v_a_2136_; lean_object* v___x_2138_; uint8_t v_isShared_2139_; uint8_t v_isSharedCheck_2143_; 
v_a_2136_ = lean_ctor_get(v___x_2135_, 0);
v_isSharedCheck_2143_ = !lean_is_exclusive(v___x_2135_);
if (v_isSharedCheck_2143_ == 0)
{
v___x_2138_ = v___x_2135_;
v_isShared_2139_ = v_isSharedCheck_2143_;
goto v_resetjp_2137_;
}
else
{
lean_inc(v_a_2136_);
lean_dec(v___x_2135_);
v___x_2138_ = lean_box(0);
v_isShared_2139_ = v_isSharedCheck_2143_;
goto v_resetjp_2137_;
}
v_resetjp_2137_:
{
lean_object* v___x_2141_; 
if (v_isShared_2139_ == 0)
{
v___x_2141_ = v___x_2138_;
goto v_reusejp_2140_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v_a_2136_);
v___x_2141_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2140_;
}
v_reusejp_2140_:
{
return v___x_2141_;
}
}
}
else
{
lean_object* v_a_2144_; lean_object* v___x_2146_; uint8_t v_isShared_2147_; uint8_t v_isSharedCheck_2162_; 
v_a_2144_ = lean_ctor_get(v___x_2135_, 0);
v_isSharedCheck_2162_ = !lean_is_exclusive(v___x_2135_);
if (v_isSharedCheck_2162_ == 0)
{
v___x_2146_ = v___x_2135_;
v_isShared_2147_ = v_isSharedCheck_2162_;
goto v_resetjp_2145_;
}
else
{
lean_inc(v_a_2144_);
lean_dec(v___x_2135_);
v___x_2146_ = lean_box(0);
v_isShared_2147_ = v_isSharedCheck_2162_;
goto v_resetjp_2145_;
}
v_resetjp_2145_:
{
lean_object* v_fst_2148_; lean_object* v_snd_2149_; lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2161_; 
v_fst_2148_ = lean_ctor_get(v_a_2144_, 0);
v_snd_2149_ = lean_ctor_get(v_a_2144_, 1);
v_isSharedCheck_2161_ = !lean_is_exclusive(v_a_2144_);
if (v_isSharedCheck_2161_ == 0)
{
v___x_2151_ = v_a_2144_;
v_isShared_2152_ = v_isSharedCheck_2161_;
goto v_resetjp_2150_;
}
else
{
lean_inc(v_snd_2149_);
lean_inc(v_fst_2148_);
lean_dec(v_a_2144_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2161_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2156_; 
v___x_2153_ = lean_unsigned_to_nat(1u);
v___x_2154_ = lean_nat_add(v_fst_2148_, v___x_2153_);
lean_dec(v_fst_2148_);
if (v_isShared_2152_ == 0)
{
lean_ctor_set(v___x_2151_, 1, v___x_2154_);
lean_ctor_set(v___x_2151_, 0, v_snd_2149_);
v___x_2156_ = v___x_2151_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2160_; 
v_reuseFailAlloc_2160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2160_, 0, v_snd_2149_);
lean_ctor_set(v_reuseFailAlloc_2160_, 1, v___x_2154_);
v___x_2156_ = v_reuseFailAlloc_2160_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
lean_object* v___x_2158_; 
if (v_isShared_2147_ == 0)
{
lean_ctor_set(v___x_2146_, 0, v___x_2156_);
v___x_2158_ = v___x_2146_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___x_2156_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_scanByteArrayLit___boxed(lean_object* v_inp_2163_, lean_object* v_start_2164_){
_start:
{
lean_object* v_res_2165_; 
v_res_2165_ = l_Lean_Elab_RawTerm_scanByteArrayLit(v_inp_2163_, v_start_2164_);
lean_dec_ref(v_inp_2163_);
return v_res_2165_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0(lean_object* v_inp_2166_, lean_object* v_start_2167_, lean_object* v_inst_2168_, lean_object* v_a_2169_){
_start:
{
lean_object* v___x_2170_; 
v___x_2170_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___redArg(v_inp_2166_, v_start_2167_, v_a_2169_);
return v___x_2170_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0___boxed(lean_object* v_inp_2171_, lean_object* v_start_2172_, lean_object* v_inst_2173_, lean_object* v_a_2174_){
_start:
{
lean_object* v_res_2175_; 
v_res_2175_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_RawTerm_scanByteArrayLit_spec__0(v_inp_2171_, v_start_2172_, v_inst_2173_, v_a_2174_);
lean_dec_ref(v_inp_2171_);
return v_res_2175_;
}
}
lean_object* runtime_initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Meta_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_PosRaw(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Impl(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_RawTerm_Lexer(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Meta_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_PosRaw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_RawTerm_Lexer(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_ByteArray_Basic(uint8_t builtin);
lean_object* initialize_Init_Meta_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_String_PosRaw(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_Data_List_Impl(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_RawTerm_Lexer(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_ByteArray_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Meta_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_PosRaw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_RawTerm_Lexer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_RawTerm_Lexer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_RawTerm_Lexer(builtin);
}
#ifdef __cplusplus
}
#endif
