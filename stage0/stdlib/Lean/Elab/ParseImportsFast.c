// Lean compiler output
// Module: Lean.Elab.ParseImportsFast
// Imports: public import Lean.Parser.Module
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
uint8_t lean_string_uget_byte_fast(lean_object*, size_t);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint32_t lean_uint8_to_uint32(uint8_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_string_utf8_at_end(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t l_Lean_isLetterLike(uint32_t);
extern uint32_t l_Lean_idBeginEscape;
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
uint8_t l_Lean_isSubScriptAlnum(uint32_t);
uint8_t lean_uint32_to_uint8(uint32_t);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
extern uint32_t l_Lean_idEndEscape;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_instToJsonModuleHeader_toJson(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_get_stdout();
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_IO_FS_readFile(lean_object*);
lean_object* l_Lean_String_toFileMap(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
static const lean_array_object l_Lean_ParseImports_instInhabitedState_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ParseImports_instInhabitedState_default___closed__0 = (const lean_object*)&l_Lean_ParseImports_instInhabitedState_default___closed__0_value;
static const lean_ctor_object l_Lean_ParseImports_instInhabitedState_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_ParseImports_instInhabitedState_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_ParseImports_instInhabitedState_default___closed__1 = (const lean_object*)&l_Lean_ParseImports_instInhabitedState_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_ParseImports_instInhabitedState_default = (const lean_object*)&l_Lean_ParseImports_instInhabitedState_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_ParseImports_instInhabitedState = (const lean_object*)&l_Lean_ParseImports_instInhabitedState_default___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_ParseImports_skip___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_skip___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_skip(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_skip___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_ParseImports_instInhabitedParser_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ParseImports_skip___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
LEAN_EXPORT const lean_object* l_Lean_ParseImports_instInhabitedParser = (const lean_object*)&l_Lean_ParseImports_instInhabitedParser_value;
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_setPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_mkError(lean_object*, lean_object*);
static const lean_string_object l_Lean_ParseImports_State_mkEOIError___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "unexpected end of input"};
static const lean_object* l_Lean_ParseImports_State_mkEOIError___closed__0 = (const lean_object*)&l_Lean_ParseImports_State_mkEOIError___closed__0_value;
static const lean_ctor_object l_Lean_ParseImports_State_mkEOIError___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParseImports_State_mkEOIError___closed__0_value)}};
static const lean_object* l_Lean_ParseImports_State_mkEOIError___closed__1 = (const lean_object*)&l_Lean_ParseImports_State_mkEOIError___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_mkEOIError(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_clearError(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "unterminated comment"};
static const lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi___closed__0 = (const lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi___closed__1 = (const lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_finishCommentBlock(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_finishCommentBlock___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___redArg(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii(lean_object*, lean_object*, size_t, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_takeUntil(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_takeUntil___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ParseImports_takeWhile___lam__0(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_ParseImports_takeWhile___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_takeWhile(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_takeWhile___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_andthen(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_instAndThenParser___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_ParseImports_instAndThenParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ParseImports_instAndThenParser___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ParseImports_instAndThenParser___closed__0 = (const lean_object*)&l_Lean_ParseImports_instAndThenParser___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_ParseImports_instAndThenParser = (const lean_object*)&l_Lean_ParseImports_instAndThenParser___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00Lean_ParseImports_whitespace_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00Lean_ParseImports_whitespace_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ParseImports_whitespace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "tabs are not allowed; please configure your editor to expand them"};
static const lean_object* l_Lean_ParseImports_whitespace___closed__0 = (const lean_object*)&l_Lean_ParseImports_whitespace___closed__0_value;
static const lean_ctor_object l_Lean_ParseImports_whitespace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParseImports_whitespace___closed__0_value)}};
static const lean_object* l_Lean_ParseImports_whitespace___closed__1 = (const lean_object*)&l_Lean_ParseImports_whitespace___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_ParseImports_whitespace(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_whitespace___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1(lean_object*, size_t, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_keywordCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_keywordCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ParseImports_keyword___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_ParseImports_keyword___lam__0___closed__0 = (const lean_object*)&l_Lean_ParseImports_keyword___lam__0___closed__0_value;
static const lean_string_object l_Lean_ParseImports_keyword___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "` expected"};
static const lean_object* l_Lean_ParseImports_keyword___lam__0___closed__1 = (const lean_object*)&l_Lean_ParseImports_keyword___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_ParseImports_keyword___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_keyword___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_keyword(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ParseImports_isIdCont(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_isIdCont___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_pushImport(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ParseImports_isIdRestCold(uint32_t);
LEAN_EXPORT lean_object* l_Lean_ParseImports_isIdRestCold___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_ParseImports_isIdRestFast(uint32_t);
LEAN_EXPORT lean_object* l_Lean_ParseImports_isIdRestFast___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__0(uint8_t, uint32_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1___redArg(uint8_t, uint32_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "expected identifier"};
static const lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__0 = (const lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__1 = (const lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__1_value;
static const lean_string_object l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "unterminated identifier escape"};
static const lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__2 = (const lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__2_value)}};
static const lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__3 = (const lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1(uint8_t, uint32_t, lean_object*, size_t, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3(lean_object*, size_t, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_moduleIdent___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_moduleIdent___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_ParseImports_moduleIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ParseImports_moduleIdent___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ParseImports_moduleIdent___closed__0 = (const lean_object*)&l_Lean_ParseImports_moduleIdent___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_ParseImports_moduleIdent(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_atomic(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ParseImports_manyImports___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "cannot use 'public', 'meta', or 'all' without 'module'"};
static const lean_object* l_Lean_ParseImports_manyImports___closed__0 = (const lean_object*)&l_Lean_ParseImports_manyImports___closed__0_value;
static const lean_ctor_object l_Lean_ParseImports_manyImports___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ParseImports_manyImports___closed__0_value)}};
static const lean_object* l_Lean_ParseImports_manyImports___closed__1 = (const lean_object*)&l_Lean_ParseImports_manyImports___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_ParseImports_manyImports(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setIsModule___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setIsModule___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setIsModule(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setIsModule___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setMeta___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setMeta(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setMeta___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setExported___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setExported(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setExported___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setImportAll___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setImportAll(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_setImportAll___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Init"};
static const lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(152, 102, 12, 179, 200, 220, 30, 26)}};
static const lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "`import` expected"};
static const lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5___closed__0 = (const lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5___closed__1 = (const lean_object*)&l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__0 = (const lean_object*)&l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__0_value;
static const lean_string_object l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__1 = (const lean_object*)&l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__1_value;
static const lean_string_object l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "import"};
static const lean_object* l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__2 = (const lean_object*)&l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__2_value;
static const lean_string_object l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "all"};
static const lean_object* l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__3 = (const lean_object*)&l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ParseImports_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "module"};
static const lean_object* l_Lean_ParseImports_main___closed__0 = (const lean_object*)&l_Lean_ParseImports_main___closed__0_value;
static const lean_string_object l_Lean_ParseImports_main___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "prelude"};
static const lean_object* l_Lean_ParseImports_main___closed__1 = (const lean_object*)&l_Lean_ParseImports_main___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_ParseImports_main(lean_object*, lean_object*);
static const lean_string_object l_Lean_parseImports_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lean_parseImports_x27___closed__0 = (const lean_object*)&l_Lean_parseImports_x27___closed__0_value;
static const lean_string_object l_Lean_parseImports_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_parseImports_x27___closed__1 = (const lean_object*)&l_Lean_parseImports_x27___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_parseImports_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_parseImports_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_instToJsonPrintImportResult_toJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonPrintImportResult_toJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportResult_toJson_spec__1_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportResult_toJson_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_instToJsonPrintImportResult_toJson_spec__1(lean_object*);
static const lean_string_object l_Lean_instToJsonPrintImportResult_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "result"};
static const lean_object* l_Lean_instToJsonPrintImportResult_toJson___closed__0 = (const lean_object*)&l_Lean_instToJsonPrintImportResult_toJson___closed__0_value;
static const lean_string_object l_Lean_instToJsonPrintImportResult_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "errors"};
static const lean_object* l_Lean_instToJsonPrintImportResult_toJson___closed__1 = (const lean_object*)&l_Lean_instToJsonPrintImportResult_toJson___closed__1_value;
static const lean_array_object l_Lean_instToJsonPrintImportResult_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instToJsonPrintImportResult_toJson___closed__2 = (const lean_object*)&l_Lean_instToJsonPrintImportResult_toJson___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonPrintImportResult_toJson(lean_object*);
static const lean_closure_object l_Lean_instToJsonPrintImportResult___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonPrintImportResult_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonPrintImportResult___closed__0 = (const lean_object*)&l_Lean_instToJsonPrintImportResult___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonPrintImportResult = (const lean_object*)&l_Lean_instToJsonPrintImportResult___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportsResult_toJson_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportsResult_toJson_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_instToJsonPrintImportsResult_toJson_spec__0(lean_object*);
static const lean_string_object l_Lean_instToJsonPrintImportsResult_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "imports"};
static const lean_object* l_Lean_instToJsonPrintImportsResult_toJson___closed__0 = (const lean_object*)&l_Lean_instToJsonPrintImportsResult_toJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonPrintImportsResult_toJson(lean_object*);
static const lean_closure_object l_Lean_instToJsonPrintImportsResult___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonPrintImportsResult_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonPrintImportsResult___closed__0 = (const lean_object*)&l_Lean_instToJsonPrintImportsResult___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonPrintImportsResult = (const lean_object*)&l_Lean_instToJsonPrintImportsResult___closed__0_value;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_printImportsJson_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_printImportsJson_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_printImportsJson_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_printImportsJson_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_printImportsJson_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00Lean_printImportsJson_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00Lean_printImportsJson_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00Lean_printImportsJson_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00Lean_printImportsJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_printImportsJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_printImportsJson___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParseImports_skip___redArg(lean_object* v_s_10_){
_start:
{
lean_inc_ref(v_s_10_);
return v_s_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_skip___redArg___boxed(lean_object* v_s_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Lean_ParseImports_skip___redArg(v_s_11_);
lean_dec_ref(v_s_11_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_skip(lean_object* v_x_13_, lean_object* v_s_14_){
_start:
{
lean_inc_ref(v_s_14_);
return v_s_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_skip___boxed(lean_object* v_x_15_, lean_object* v_s_16_){
_start:
{
lean_object* v_res_17_; 
v_res_17_ = l_Lean_ParseImports_skip(v_x_15_, v_s_16_);
lean_dec_ref(v_s_16_);
lean_dec_ref(v_x_15_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_setPos(lean_object* v_s_19_, lean_object* v_pos_20_){
_start:
{
lean_object* v_imports_21_; uint8_t v_badModifier_22_; lean_object* v_error_x3f_23_; uint8_t v_isModule_24_; uint8_t v_isMeta_25_; uint8_t v_isExported_26_; uint8_t v_importAll_27_; lean_object* v___x_29_; uint8_t v_isShared_30_; uint8_t v_isSharedCheck_34_; 
v_imports_21_ = lean_ctor_get(v_s_19_, 0);
v_badModifier_22_ = lean_ctor_get_uint8(v_s_19_, sizeof(void*)*3);
v_error_x3f_23_ = lean_ctor_get(v_s_19_, 2);
v_isModule_24_ = lean_ctor_get_uint8(v_s_19_, sizeof(void*)*3 + 1);
v_isMeta_25_ = lean_ctor_get_uint8(v_s_19_, sizeof(void*)*3 + 2);
v_isExported_26_ = lean_ctor_get_uint8(v_s_19_, sizeof(void*)*3 + 3);
v_importAll_27_ = lean_ctor_get_uint8(v_s_19_, sizeof(void*)*3 + 4);
v_isSharedCheck_34_ = !lean_is_exclusive(v_s_19_);
if (v_isSharedCheck_34_ == 0)
{
lean_object* v_unused_35_; 
v_unused_35_ = lean_ctor_get(v_s_19_, 1);
lean_dec(v_unused_35_);
v___x_29_ = v_s_19_;
v_isShared_30_ = v_isSharedCheck_34_;
goto v_resetjp_28_;
}
else
{
lean_inc(v_error_x3f_23_);
lean_inc(v_imports_21_);
lean_dec(v_s_19_);
v___x_29_ = lean_box(0);
v_isShared_30_ = v_isSharedCheck_34_;
goto v_resetjp_28_;
}
v_resetjp_28_:
{
lean_object* v___x_32_; 
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 1, v_pos_20_);
v___x_32_ = v___x_29_;
goto v_reusejp_31_;
}
else
{
lean_object* v_reuseFailAlloc_33_; 
v_reuseFailAlloc_33_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_33_, 0, v_imports_21_);
lean_ctor_set(v_reuseFailAlloc_33_, 1, v_pos_20_);
lean_ctor_set(v_reuseFailAlloc_33_, 2, v_error_x3f_23_);
lean_ctor_set_uint8(v_reuseFailAlloc_33_, sizeof(void*)*3, v_badModifier_22_);
lean_ctor_set_uint8(v_reuseFailAlloc_33_, sizeof(void*)*3 + 1, v_isModule_24_);
lean_ctor_set_uint8(v_reuseFailAlloc_33_, sizeof(void*)*3 + 2, v_isMeta_25_);
lean_ctor_set_uint8(v_reuseFailAlloc_33_, sizeof(void*)*3 + 3, v_isExported_26_);
lean_ctor_set_uint8(v_reuseFailAlloc_33_, sizeof(void*)*3 + 4, v_importAll_27_);
v___x_32_ = v_reuseFailAlloc_33_;
goto v_reusejp_31_;
}
v_reusejp_31_:
{
return v___x_32_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_mkError(lean_object* v_s_36_, lean_object* v_msg_37_){
_start:
{
lean_object* v_imports_38_; lean_object* v_pos_39_; uint8_t v_badModifier_40_; uint8_t v_isModule_41_; uint8_t v_isMeta_42_; uint8_t v_isExported_43_; uint8_t v_importAll_44_; lean_object* v___x_46_; uint8_t v_isShared_47_; uint8_t v_isSharedCheck_52_; 
v_imports_38_ = lean_ctor_get(v_s_36_, 0);
v_pos_39_ = lean_ctor_get(v_s_36_, 1);
v_badModifier_40_ = lean_ctor_get_uint8(v_s_36_, sizeof(void*)*3);
v_isModule_41_ = lean_ctor_get_uint8(v_s_36_, sizeof(void*)*3 + 1);
v_isMeta_42_ = lean_ctor_get_uint8(v_s_36_, sizeof(void*)*3 + 2);
v_isExported_43_ = lean_ctor_get_uint8(v_s_36_, sizeof(void*)*3 + 3);
v_importAll_44_ = lean_ctor_get_uint8(v_s_36_, sizeof(void*)*3 + 4);
v_isSharedCheck_52_ = !lean_is_exclusive(v_s_36_);
if (v_isSharedCheck_52_ == 0)
{
lean_object* v_unused_53_; 
v_unused_53_ = lean_ctor_get(v_s_36_, 2);
lean_dec(v_unused_53_);
v___x_46_ = v_s_36_;
v_isShared_47_ = v_isSharedCheck_52_;
goto v_resetjp_45_;
}
else
{
lean_inc(v_pos_39_);
lean_inc(v_imports_38_);
lean_dec(v_s_36_);
v___x_46_ = lean_box(0);
v_isShared_47_ = v_isSharedCheck_52_;
goto v_resetjp_45_;
}
v_resetjp_45_:
{
lean_object* v___x_48_; lean_object* v___x_50_; 
v___x_48_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_48_, 0, v_msg_37_);
if (v_isShared_47_ == 0)
{
lean_ctor_set(v___x_46_, 2, v___x_48_);
v___x_50_ = v___x_46_;
goto v_reusejp_49_;
}
else
{
lean_object* v_reuseFailAlloc_51_; 
v_reuseFailAlloc_51_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_51_, 0, v_imports_38_);
lean_ctor_set(v_reuseFailAlloc_51_, 1, v_pos_39_);
lean_ctor_set(v_reuseFailAlloc_51_, 2, v___x_48_);
lean_ctor_set_uint8(v_reuseFailAlloc_51_, sizeof(void*)*3, v_badModifier_40_);
lean_ctor_set_uint8(v_reuseFailAlloc_51_, sizeof(void*)*3 + 1, v_isModule_41_);
lean_ctor_set_uint8(v_reuseFailAlloc_51_, sizeof(void*)*3 + 2, v_isMeta_42_);
lean_ctor_set_uint8(v_reuseFailAlloc_51_, sizeof(void*)*3 + 3, v_isExported_43_);
lean_ctor_set_uint8(v_reuseFailAlloc_51_, sizeof(void*)*3 + 4, v_importAll_44_);
v___x_50_ = v_reuseFailAlloc_51_;
goto v_reusejp_49_;
}
v_reusejp_49_:
{
return v___x_50_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_mkEOIError(lean_object* v_s_57_){
_start:
{
lean_object* v_imports_58_; lean_object* v_pos_59_; uint8_t v_badModifier_60_; uint8_t v_isModule_61_; uint8_t v_isMeta_62_; uint8_t v_isExported_63_; uint8_t v_importAll_64_; lean_object* v___x_66_; uint8_t v_isShared_67_; uint8_t v_isSharedCheck_72_; 
v_imports_58_ = lean_ctor_get(v_s_57_, 0);
v_pos_59_ = lean_ctor_get(v_s_57_, 1);
v_badModifier_60_ = lean_ctor_get_uint8(v_s_57_, sizeof(void*)*3);
v_isModule_61_ = lean_ctor_get_uint8(v_s_57_, sizeof(void*)*3 + 1);
v_isMeta_62_ = lean_ctor_get_uint8(v_s_57_, sizeof(void*)*3 + 2);
v_isExported_63_ = lean_ctor_get_uint8(v_s_57_, sizeof(void*)*3 + 3);
v_importAll_64_ = lean_ctor_get_uint8(v_s_57_, sizeof(void*)*3 + 4);
v_isSharedCheck_72_ = !lean_is_exclusive(v_s_57_);
if (v_isSharedCheck_72_ == 0)
{
lean_object* v_unused_73_; 
v_unused_73_ = lean_ctor_get(v_s_57_, 2);
lean_dec(v_unused_73_);
v___x_66_ = v_s_57_;
v_isShared_67_ = v_isSharedCheck_72_;
goto v_resetjp_65_;
}
else
{
lean_inc(v_pos_59_);
lean_inc(v_imports_58_);
lean_dec(v_s_57_);
v___x_66_ = lean_box(0);
v_isShared_67_ = v_isSharedCheck_72_;
goto v_resetjp_65_;
}
v_resetjp_65_:
{
lean_object* v___x_68_; lean_object* v___x_70_; 
v___x_68_ = ((lean_object*)(l_Lean_ParseImports_State_mkEOIError___closed__1));
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 2, v___x_68_);
v___x_70_ = v___x_66_;
goto v_reusejp_69_;
}
else
{
lean_object* v_reuseFailAlloc_71_; 
v_reuseFailAlloc_71_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_71_, 0, v_imports_58_);
lean_ctor_set(v_reuseFailAlloc_71_, 1, v_pos_59_);
lean_ctor_set(v_reuseFailAlloc_71_, 2, v___x_68_);
lean_ctor_set_uint8(v_reuseFailAlloc_71_, sizeof(void*)*3, v_badModifier_60_);
lean_ctor_set_uint8(v_reuseFailAlloc_71_, sizeof(void*)*3 + 1, v_isModule_61_);
lean_ctor_set_uint8(v_reuseFailAlloc_71_, sizeof(void*)*3 + 2, v_isMeta_62_);
lean_ctor_set_uint8(v_reuseFailAlloc_71_, sizeof(void*)*3 + 3, v_isExported_63_);
lean_ctor_set_uint8(v_reuseFailAlloc_71_, sizeof(void*)*3 + 4, v_importAll_64_);
v___x_70_ = v_reuseFailAlloc_71_;
goto v_reusejp_69_;
}
v_reusejp_69_:
{
return v___x_70_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_clearError(lean_object* v_s_74_){
_start:
{
lean_object* v_imports_75_; lean_object* v_pos_76_; uint8_t v_isModule_77_; uint8_t v_isMeta_78_; uint8_t v_isExported_79_; uint8_t v_importAll_80_; lean_object* v___x_82_; uint8_t v_isShared_83_; uint8_t v_isSharedCheck_89_; 
v_imports_75_ = lean_ctor_get(v_s_74_, 0);
v_pos_76_ = lean_ctor_get(v_s_74_, 1);
v_isModule_77_ = lean_ctor_get_uint8(v_s_74_, sizeof(void*)*3 + 1);
v_isMeta_78_ = lean_ctor_get_uint8(v_s_74_, sizeof(void*)*3 + 2);
v_isExported_79_ = lean_ctor_get_uint8(v_s_74_, sizeof(void*)*3 + 3);
v_importAll_80_ = lean_ctor_get_uint8(v_s_74_, sizeof(void*)*3 + 4);
v_isSharedCheck_89_ = !lean_is_exclusive(v_s_74_);
if (v_isSharedCheck_89_ == 0)
{
lean_object* v_unused_90_; 
v_unused_90_ = lean_ctor_get(v_s_74_, 2);
lean_dec(v_unused_90_);
v___x_82_ = v_s_74_;
v_isShared_83_ = v_isSharedCheck_89_;
goto v_resetjp_81_;
}
else
{
lean_inc(v_pos_76_);
lean_inc(v_imports_75_);
lean_dec(v_s_74_);
v___x_82_ = lean_box(0);
v_isShared_83_ = v_isSharedCheck_89_;
goto v_resetjp_81_;
}
v_resetjp_81_:
{
uint8_t v___x_84_; lean_object* v___x_85_; lean_object* v___x_87_; 
v___x_84_ = 0;
v___x_85_ = lean_box(0);
if (v_isShared_83_ == 0)
{
lean_ctor_set(v___x_82_, 2, v___x_85_);
v___x_87_ = v___x_82_;
goto v_reusejp_86_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v_imports_75_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v_pos_76_);
lean_ctor_set(v_reuseFailAlloc_88_, 2, v___x_85_);
lean_ctor_set_uint8(v_reuseFailAlloc_88_, sizeof(void*)*3 + 1, v_isModule_77_);
lean_ctor_set_uint8(v_reuseFailAlloc_88_, sizeof(void*)*3 + 2, v_isMeta_78_);
lean_ctor_set_uint8(v_reuseFailAlloc_88_, sizeof(void*)*3 + 3, v_isExported_79_);
lean_ctor_set_uint8(v_reuseFailAlloc_88_, sizeof(void*)*3 + 4, v_importAll_80_);
v___x_87_ = v_reuseFailAlloc_88_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
lean_ctor_set_uint8(v___x_87_, sizeof(void*)*3, v___x_84_);
return v___x_87_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next(lean_object* v_s_91_, lean_object* v_input_92_, lean_object* v_pos_93_){
_start:
{
lean_object* v_imports_94_; uint8_t v_badModifier_95_; lean_object* v_error_x3f_96_; uint8_t v_isModule_97_; uint8_t v_isMeta_98_; uint8_t v_isExported_99_; uint8_t v_importAll_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_108_; 
v_imports_94_ = lean_ctor_get(v_s_91_, 0);
v_badModifier_95_ = lean_ctor_get_uint8(v_s_91_, sizeof(void*)*3);
v_error_x3f_96_ = lean_ctor_get(v_s_91_, 2);
v_isModule_97_ = lean_ctor_get_uint8(v_s_91_, sizeof(void*)*3 + 1);
v_isMeta_98_ = lean_ctor_get_uint8(v_s_91_, sizeof(void*)*3 + 2);
v_isExported_99_ = lean_ctor_get_uint8(v_s_91_, sizeof(void*)*3 + 3);
v_importAll_100_ = lean_ctor_get_uint8(v_s_91_, sizeof(void*)*3 + 4);
v_isSharedCheck_108_ = !lean_is_exclusive(v_s_91_);
if (v_isSharedCheck_108_ == 0)
{
lean_object* v_unused_109_; 
v_unused_109_ = lean_ctor_get(v_s_91_, 1);
lean_dec(v_unused_109_);
v___x_102_ = v_s_91_;
v_isShared_103_ = v_isSharedCheck_108_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_error_x3f_96_);
lean_inc(v_imports_94_);
lean_dec(v_s_91_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_108_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v___x_104_; lean_object* v___x_106_; 
v___x_104_ = lean_string_utf8_next(v_input_92_, v_pos_93_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 1, v___x_104_);
v___x_106_ = v___x_102_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v_imports_94_);
lean_ctor_set(v_reuseFailAlloc_107_, 1, v___x_104_);
lean_ctor_set(v_reuseFailAlloc_107_, 2, v_error_x3f_96_);
lean_ctor_set_uint8(v_reuseFailAlloc_107_, sizeof(void*)*3, v_badModifier_95_);
lean_ctor_set_uint8(v_reuseFailAlloc_107_, sizeof(void*)*3 + 1, v_isModule_97_);
lean_ctor_set_uint8(v_reuseFailAlloc_107_, sizeof(void*)*3 + 2, v_isMeta_98_);
lean_ctor_set_uint8(v_reuseFailAlloc_107_, sizeof(void*)*3 + 3, v_isExported_99_);
lean_ctor_set_uint8(v_reuseFailAlloc_107_, sizeof(void*)*3 + 4, v_importAll_100_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
return v___x_106_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next___boxed(lean_object* v_s_110_, lean_object* v_input_111_, lean_object* v_pos_112_){
_start:
{
lean_object* v_res_113_; 
v_res_113_ = l_Lean_ParseImports_State_next(v_s_110_, v_input_111_, v_pos_112_);
lean_dec(v_pos_112_);
lean_dec_ref(v_input_111_);
return v_res_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next_x27___redArg(lean_object* v_s_114_, lean_object* v_input_115_, lean_object* v_pos_116_){
_start:
{
lean_object* v_imports_117_; uint8_t v_badModifier_118_; lean_object* v_error_x3f_119_; uint8_t v_isModule_120_; uint8_t v_isMeta_121_; uint8_t v_isExported_122_; uint8_t v_importAll_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_131_; 
v_imports_117_ = lean_ctor_get(v_s_114_, 0);
v_badModifier_118_ = lean_ctor_get_uint8(v_s_114_, sizeof(void*)*3);
v_error_x3f_119_ = lean_ctor_get(v_s_114_, 2);
v_isModule_120_ = lean_ctor_get_uint8(v_s_114_, sizeof(void*)*3 + 1);
v_isMeta_121_ = lean_ctor_get_uint8(v_s_114_, sizeof(void*)*3 + 2);
v_isExported_122_ = lean_ctor_get_uint8(v_s_114_, sizeof(void*)*3 + 3);
v_importAll_123_ = lean_ctor_get_uint8(v_s_114_, sizeof(void*)*3 + 4);
v_isSharedCheck_131_ = !lean_is_exclusive(v_s_114_);
if (v_isSharedCheck_131_ == 0)
{
lean_object* v_unused_132_; 
v_unused_132_ = lean_ctor_get(v_s_114_, 1);
lean_dec(v_unused_132_);
v___x_125_ = v_s_114_;
v_isShared_126_ = v_isSharedCheck_131_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_error_x3f_119_);
lean_inc(v_imports_117_);
lean_dec(v_s_114_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_131_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_127_; lean_object* v___x_129_; 
v___x_127_ = lean_string_utf8_next_fast(v_input_115_, v_pos_116_);
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 1, v___x_127_);
v___x_129_ = v___x_125_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v_imports_117_);
lean_ctor_set(v_reuseFailAlloc_130_, 1, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_130_, 2, v_error_x3f_119_);
lean_ctor_set_uint8(v_reuseFailAlloc_130_, sizeof(void*)*3, v_badModifier_118_);
lean_ctor_set_uint8(v_reuseFailAlloc_130_, sizeof(void*)*3 + 1, v_isModule_120_);
lean_ctor_set_uint8(v_reuseFailAlloc_130_, sizeof(void*)*3 + 2, v_isMeta_121_);
lean_ctor_set_uint8(v_reuseFailAlloc_130_, sizeof(void*)*3 + 3, v_isExported_122_);
lean_ctor_set_uint8(v_reuseFailAlloc_130_, sizeof(void*)*3 + 4, v_importAll_123_);
v___x_129_ = v_reuseFailAlloc_130_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
return v___x_129_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next_x27___redArg___boxed(lean_object* v_s_133_, lean_object* v_input_134_, lean_object* v_pos_135_){
_start:
{
lean_object* v_res_136_; 
v_res_136_ = l_Lean_ParseImports_State_next_x27___redArg(v_s_133_, v_input_134_, v_pos_135_);
lean_dec(v_pos_135_);
lean_dec_ref(v_input_134_);
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next_x27(lean_object* v_s_137_, lean_object* v_input_138_, lean_object* v_pos_139_, lean_object* v_h_140_){
_start:
{
lean_object* v_imports_141_; uint8_t v_badModifier_142_; lean_object* v_error_x3f_143_; uint8_t v_isModule_144_; uint8_t v_isMeta_145_; uint8_t v_isExported_146_; uint8_t v_importAll_147_; lean_object* v___x_149_; uint8_t v_isShared_150_; uint8_t v_isSharedCheck_155_; 
v_imports_141_ = lean_ctor_get(v_s_137_, 0);
v_badModifier_142_ = lean_ctor_get_uint8(v_s_137_, sizeof(void*)*3);
v_error_x3f_143_ = lean_ctor_get(v_s_137_, 2);
v_isModule_144_ = lean_ctor_get_uint8(v_s_137_, sizeof(void*)*3 + 1);
v_isMeta_145_ = lean_ctor_get_uint8(v_s_137_, sizeof(void*)*3 + 2);
v_isExported_146_ = lean_ctor_get_uint8(v_s_137_, sizeof(void*)*3 + 3);
v_importAll_147_ = lean_ctor_get_uint8(v_s_137_, sizeof(void*)*3 + 4);
v_isSharedCheck_155_ = !lean_is_exclusive(v_s_137_);
if (v_isSharedCheck_155_ == 0)
{
lean_object* v_unused_156_; 
v_unused_156_ = lean_ctor_get(v_s_137_, 1);
lean_dec(v_unused_156_);
v___x_149_ = v_s_137_;
v_isShared_150_ = v_isSharedCheck_155_;
goto v_resetjp_148_;
}
else
{
lean_inc(v_error_x3f_143_);
lean_inc(v_imports_141_);
lean_dec(v_s_137_);
v___x_149_ = lean_box(0);
v_isShared_150_ = v_isSharedCheck_155_;
goto v_resetjp_148_;
}
v_resetjp_148_:
{
lean_object* v___x_151_; lean_object* v___x_153_; 
v___x_151_ = lean_string_utf8_next_fast(v_input_138_, v_pos_139_);
if (v_isShared_150_ == 0)
{
lean_ctor_set(v___x_149_, 1, v___x_151_);
v___x_153_ = v___x_149_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v_imports_141_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v___x_151_);
lean_ctor_set(v_reuseFailAlloc_154_, 2, v_error_x3f_143_);
lean_ctor_set_uint8(v_reuseFailAlloc_154_, sizeof(void*)*3, v_badModifier_142_);
lean_ctor_set_uint8(v_reuseFailAlloc_154_, sizeof(void*)*3 + 1, v_isModule_144_);
lean_ctor_set_uint8(v_reuseFailAlloc_154_, sizeof(void*)*3 + 2, v_isMeta_145_);
lean_ctor_set_uint8(v_reuseFailAlloc_154_, sizeof(void*)*3 + 3, v_isExported_146_);
lean_ctor_set_uint8(v_reuseFailAlloc_154_, sizeof(void*)*3 + 4, v_importAll_147_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_next_x27___boxed(lean_object* v_s_157_, lean_object* v_input_158_, lean_object* v_pos_159_, lean_object* v_h_160_){
_start:
{
lean_object* v_res_161_; 
v_res_161_ = l_Lean_ParseImports_State_next_x27(v_s_157_, v_input_158_, v_pos_159_, v_h_160_);
lean_dec(v_pos_159_);
lean_dec_ref(v_input_158_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi(lean_object* v_s_165_){
_start:
{
lean_object* v_imports_166_; lean_object* v_pos_167_; uint8_t v_badModifier_168_; uint8_t v_isModule_169_; uint8_t v_isMeta_170_; uint8_t v_isExported_171_; uint8_t v_importAll_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_180_; 
v_imports_166_ = lean_ctor_get(v_s_165_, 0);
v_pos_167_ = lean_ctor_get(v_s_165_, 1);
v_badModifier_168_ = lean_ctor_get_uint8(v_s_165_, sizeof(void*)*3);
v_isModule_169_ = lean_ctor_get_uint8(v_s_165_, sizeof(void*)*3 + 1);
v_isMeta_170_ = lean_ctor_get_uint8(v_s_165_, sizeof(void*)*3 + 2);
v_isExported_171_ = lean_ctor_get_uint8(v_s_165_, sizeof(void*)*3 + 3);
v_importAll_172_ = lean_ctor_get_uint8(v_s_165_, sizeof(void*)*3 + 4);
v_isSharedCheck_180_ = !lean_is_exclusive(v_s_165_);
if (v_isSharedCheck_180_ == 0)
{
lean_object* v_unused_181_; 
v_unused_181_ = lean_ctor_get(v_s_165_, 2);
lean_dec(v_unused_181_);
v___x_174_ = v_s_165_;
v_isShared_175_ = v_isSharedCheck_180_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_pos_167_);
lean_inc(v_imports_166_);
lean_dec(v_s_165_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_180_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_176_; lean_object* v___x_178_; 
v___x_176_ = ((lean_object*)(l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi___closed__1));
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 2, v___x_176_);
v___x_178_ = v___x_174_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v_imports_166_);
lean_ctor_set(v_reuseFailAlloc_179_, 1, v_pos_167_);
lean_ctor_set(v_reuseFailAlloc_179_, 2, v___x_176_);
lean_ctor_set_uint8(v_reuseFailAlloc_179_, sizeof(void*)*3, v_badModifier_168_);
lean_ctor_set_uint8(v_reuseFailAlloc_179_, sizeof(void*)*3 + 1, v_isModule_169_);
lean_ctor_set_uint8(v_reuseFailAlloc_179_, sizeof(void*)*3 + 2, v_isMeta_170_);
lean_ctor_set_uint8(v_reuseFailAlloc_179_, sizeof(void*)*3 + 3, v_isExported_171_);
lean_ctor_set_uint8(v_reuseFailAlloc_179_, sizeof(void*)*3 + 4, v_importAll_172_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_finishCommentBlock(lean_object* v_nesting_182_, lean_object* v_input_183_, lean_object* v_s_184_){
_start:
{
lean_object* v_imports_185_; lean_object* v_pos_186_; uint8_t v_badModifier_187_; lean_object* v_error_x3f_188_; uint8_t v_isModule_189_; uint8_t v_isMeta_190_; uint8_t v_isExported_191_; uint8_t v_importAll_192_; uint8_t v___x_193_; 
v_imports_185_ = lean_ctor_get(v_s_184_, 0);
v_pos_186_ = lean_ctor_get(v_s_184_, 1);
v_badModifier_187_ = lean_ctor_get_uint8(v_s_184_, sizeof(void*)*3);
v_error_x3f_188_ = lean_ctor_get(v_s_184_, 2);
v_isModule_189_ = lean_ctor_get_uint8(v_s_184_, sizeof(void*)*3 + 1);
v_isMeta_190_ = lean_ctor_get_uint8(v_s_184_, sizeof(void*)*3 + 2);
v_isExported_191_ = lean_ctor_get_uint8(v_s_184_, sizeof(void*)*3 + 3);
v_importAll_192_ = lean_ctor_get_uint8(v_s_184_, sizeof(void*)*3 + 4);
v___x_193_ = lean_string_utf8_at_end(v_input_183_, v_pos_186_);
if (v___x_193_ == 0)
{
uint32_t v_curr_194_; lean_object* v_i_195_; uint32_t v___x_196_; uint8_t v___x_197_; 
v_curr_194_ = lean_string_utf8_get_fast(v_input_183_, v_pos_186_);
v_i_195_ = lean_string_utf8_next_fast(v_input_183_, v_pos_186_);
v___x_196_ = 45;
v___x_197_ = lean_uint32_dec_eq(v_curr_194_, v___x_196_);
if (v___x_197_ == 0)
{
uint32_t v___x_198_; uint8_t v___x_199_; 
v___x_198_ = 47;
v___x_199_ = lean_uint32_dec_eq(v_curr_194_, v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_207_; 
lean_inc(v_error_x3f_188_);
lean_inc_ref(v_imports_185_);
v_isSharedCheck_207_ = !lean_is_exclusive(v_s_184_);
if (v_isSharedCheck_207_ == 0)
{
lean_object* v_unused_208_; lean_object* v_unused_209_; lean_object* v_unused_210_; 
v_unused_208_ = lean_ctor_get(v_s_184_, 2);
lean_dec(v_unused_208_);
v_unused_209_ = lean_ctor_get(v_s_184_, 1);
lean_dec(v_unused_209_);
v_unused_210_ = lean_ctor_get(v_s_184_, 0);
lean_dec(v_unused_210_);
v___x_201_ = v_s_184_;
v_isShared_202_ = v_isSharedCheck_207_;
goto v_resetjp_200_;
}
else
{
lean_dec(v_s_184_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_207_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_204_; 
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 1, v_i_195_);
v___x_204_ = v___x_201_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v_imports_185_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_i_195_);
lean_ctor_set(v_reuseFailAlloc_206_, 2, v_error_x3f_188_);
lean_ctor_set_uint8(v_reuseFailAlloc_206_, sizeof(void*)*3, v_badModifier_187_);
lean_ctor_set_uint8(v_reuseFailAlloc_206_, sizeof(void*)*3 + 1, v_isModule_189_);
lean_ctor_set_uint8(v_reuseFailAlloc_206_, sizeof(void*)*3 + 2, v_isMeta_190_);
lean_ctor_set_uint8(v_reuseFailAlloc_206_, sizeof(void*)*3 + 3, v_isExported_191_);
lean_ctor_set_uint8(v_reuseFailAlloc_206_, sizeof(void*)*3 + 4, v_importAll_192_);
v___x_204_ = v_reuseFailAlloc_206_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
v_s_184_ = v___x_204_;
goto _start;
}
}
}
else
{
uint8_t v___x_211_; 
v___x_211_ = lean_string_utf8_at_end(v_input_183_, v_i_195_);
if (v___x_211_ == 0)
{
lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_228_; 
lean_inc(v_error_x3f_188_);
lean_inc_ref(v_imports_185_);
v_isSharedCheck_228_ = !lean_is_exclusive(v_s_184_);
if (v_isSharedCheck_228_ == 0)
{
lean_object* v_unused_229_; lean_object* v_unused_230_; lean_object* v_unused_231_; 
v_unused_229_ = lean_ctor_get(v_s_184_, 2);
lean_dec(v_unused_229_);
v_unused_230_ = lean_ctor_get(v_s_184_, 1);
lean_dec(v_unused_230_);
v_unused_231_ = lean_ctor_get(v_s_184_, 0);
lean_dec(v_unused_231_);
v___x_213_ = v_s_184_;
v_isShared_214_ = v_isSharedCheck_228_;
goto v_resetjp_212_;
}
else
{
lean_dec(v_s_184_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_228_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
uint32_t v_curr_215_; uint8_t v___x_216_; 
v_curr_215_ = lean_string_utf8_get_fast(v_input_183_, v_i_195_);
v___x_216_ = lean_uint32_dec_eq(v_curr_215_, v___x_196_);
if (v___x_216_ == 0)
{
lean_object* v___x_218_; 
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 1, v_i_195_);
v___x_218_ = v___x_213_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v_imports_185_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v_i_195_);
lean_ctor_set(v_reuseFailAlloc_220_, 2, v_error_x3f_188_);
lean_ctor_set_uint8(v_reuseFailAlloc_220_, sizeof(void*)*3, v_badModifier_187_);
lean_ctor_set_uint8(v_reuseFailAlloc_220_, sizeof(void*)*3 + 1, v_isModule_189_);
lean_ctor_set_uint8(v_reuseFailAlloc_220_, sizeof(void*)*3 + 2, v_isMeta_190_);
lean_ctor_set_uint8(v_reuseFailAlloc_220_, sizeof(void*)*3 + 3, v_isExported_191_);
lean_ctor_set_uint8(v_reuseFailAlloc_220_, sizeof(void*)*3 + 4, v_importAll_192_);
v___x_218_ = v_reuseFailAlloc_220_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
v_s_184_ = v___x_218_;
goto _start;
}
}
else
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_225_; 
v___x_221_ = lean_unsigned_to_nat(1u);
v___x_222_ = lean_nat_add(v_nesting_182_, v___x_221_);
lean_dec(v_nesting_182_);
v___x_223_ = lean_string_utf8_next_fast(v_input_183_, v_i_195_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 1, v___x_223_);
v___x_225_ = v___x_213_;
goto v_reusejp_224_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v_imports_185_);
lean_ctor_set(v_reuseFailAlloc_227_, 1, v___x_223_);
lean_ctor_set(v_reuseFailAlloc_227_, 2, v_error_x3f_188_);
lean_ctor_set_uint8(v_reuseFailAlloc_227_, sizeof(void*)*3, v_badModifier_187_);
lean_ctor_set_uint8(v_reuseFailAlloc_227_, sizeof(void*)*3 + 1, v_isModule_189_);
lean_ctor_set_uint8(v_reuseFailAlloc_227_, sizeof(void*)*3 + 2, v_isMeta_190_);
lean_ctor_set_uint8(v_reuseFailAlloc_227_, sizeof(void*)*3 + 3, v_isExported_191_);
lean_ctor_set_uint8(v_reuseFailAlloc_227_, sizeof(void*)*3 + 4, v_importAll_192_);
v___x_225_ = v_reuseFailAlloc_227_;
goto v_reusejp_224_;
}
v_reusejp_224_:
{
v_nesting_182_ = v___x_222_;
v_s_184_ = v___x_225_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_232_; 
lean_dec(v_nesting_182_);
v___x_232_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi(v_s_184_);
return v___x_232_;
}
}
}
else
{
uint8_t v___x_233_; 
v___x_233_ = lean_string_utf8_at_end(v_input_183_, v_i_195_);
if (v___x_233_ == 0)
{
lean_object* v___x_235_; uint8_t v_isShared_236_; uint8_t v_isSharedCheck_256_; 
lean_inc(v_error_x3f_188_);
lean_inc_ref(v_imports_185_);
v_isSharedCheck_256_ = !lean_is_exclusive(v_s_184_);
if (v_isSharedCheck_256_ == 0)
{
lean_object* v_unused_257_; lean_object* v_unused_258_; lean_object* v_unused_259_; 
v_unused_257_ = lean_ctor_get(v_s_184_, 2);
lean_dec(v_unused_257_);
v_unused_258_ = lean_ctor_get(v_s_184_, 1);
lean_dec(v_unused_258_);
v_unused_259_ = lean_ctor_get(v_s_184_, 0);
lean_dec(v_unused_259_);
v___x_235_ = v_s_184_;
v_isShared_236_ = v_isSharedCheck_256_;
goto v_resetjp_234_;
}
else
{
lean_dec(v_s_184_);
v___x_235_ = lean_box(0);
v_isShared_236_ = v_isSharedCheck_256_;
goto v_resetjp_234_;
}
v_resetjp_234_:
{
uint32_t v_curr_237_; uint32_t v___x_238_; uint8_t v___x_239_; 
v_curr_237_ = lean_string_utf8_get_fast(v_input_183_, v_i_195_);
v___x_238_ = 47;
v___x_239_ = lean_uint32_dec_eq(v_curr_237_, v___x_238_);
if (v___x_239_ == 0)
{
lean_object* v___x_241_; 
if (v_isShared_236_ == 0)
{
lean_ctor_set(v___x_235_, 1, v_i_195_);
v___x_241_ = v___x_235_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v_imports_185_);
lean_ctor_set(v_reuseFailAlloc_243_, 1, v_i_195_);
lean_ctor_set(v_reuseFailAlloc_243_, 2, v_error_x3f_188_);
lean_ctor_set_uint8(v_reuseFailAlloc_243_, sizeof(void*)*3, v_badModifier_187_);
lean_ctor_set_uint8(v_reuseFailAlloc_243_, sizeof(void*)*3 + 1, v_isModule_189_);
lean_ctor_set_uint8(v_reuseFailAlloc_243_, sizeof(void*)*3 + 2, v_isMeta_190_);
lean_ctor_set_uint8(v_reuseFailAlloc_243_, sizeof(void*)*3 + 3, v_isExported_191_);
lean_ctor_set_uint8(v_reuseFailAlloc_243_, sizeof(void*)*3 + 4, v_importAll_192_);
v___x_241_ = v_reuseFailAlloc_243_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
v_s_184_ = v___x_241_;
goto _start;
}
}
else
{
lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_244_ = lean_unsigned_to_nat(1u);
v___x_245_ = lean_nat_dec_eq(v_nesting_182_, v___x_244_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_249_; 
v___x_246_ = lean_nat_sub(v_nesting_182_, v___x_244_);
lean_dec(v_nesting_182_);
v___x_247_ = lean_string_utf8_next_fast(v_input_183_, v_i_195_);
if (v_isShared_236_ == 0)
{
lean_ctor_set(v___x_235_, 1, v___x_247_);
v___x_249_ = v___x_235_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v_imports_185_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v___x_247_);
lean_ctor_set(v_reuseFailAlloc_251_, 2, v_error_x3f_188_);
lean_ctor_set_uint8(v_reuseFailAlloc_251_, sizeof(void*)*3, v_badModifier_187_);
lean_ctor_set_uint8(v_reuseFailAlloc_251_, sizeof(void*)*3 + 1, v_isModule_189_);
lean_ctor_set_uint8(v_reuseFailAlloc_251_, sizeof(void*)*3 + 2, v_isMeta_190_);
lean_ctor_set_uint8(v_reuseFailAlloc_251_, sizeof(void*)*3 + 3, v_isExported_191_);
lean_ctor_set_uint8(v_reuseFailAlloc_251_, sizeof(void*)*3 + 4, v_importAll_192_);
v___x_249_ = v_reuseFailAlloc_251_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
v_nesting_182_ = v___x_246_;
v_s_184_ = v___x_249_;
goto _start;
}
}
else
{
lean_object* v___x_252_; lean_object* v___x_254_; 
lean_dec(v_nesting_182_);
v___x_252_ = lean_string_utf8_next(v_input_183_, v_i_195_);
if (v_isShared_236_ == 0)
{
lean_ctor_set(v___x_235_, 1, v___x_252_);
v___x_254_ = v___x_235_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_imports_185_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v___x_252_);
lean_ctor_set(v_reuseFailAlloc_255_, 2, v_error_x3f_188_);
lean_ctor_set_uint8(v_reuseFailAlloc_255_, sizeof(void*)*3, v_badModifier_187_);
lean_ctor_set_uint8(v_reuseFailAlloc_255_, sizeof(void*)*3 + 1, v_isModule_189_);
lean_ctor_set_uint8(v_reuseFailAlloc_255_, sizeof(void*)*3 + 2, v_isMeta_190_);
lean_ctor_set_uint8(v_reuseFailAlloc_255_, sizeof(void*)*3 + 3, v_isExported_191_);
lean_ctor_set_uint8(v_reuseFailAlloc_255_, sizeof(void*)*3 + 4, v_importAll_192_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
}
}
}
else
{
lean_object* v___x_260_; 
lean_dec(v_nesting_182_);
v___x_260_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi(v_s_184_);
return v___x_260_;
}
}
}
else
{
lean_object* v___x_261_; 
lean_dec(v_nesting_182_);
v___x_261_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_finishCommentBlock_eoi(v_s_184_);
return v___x_261_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_finishCommentBlock___boxed(lean_object* v_nesting_262_, lean_object* v_input_263_, lean_object* v_s_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = l_Lean_ParseImports_finishCommentBlock(v_nesting_262_, v_input_263_, v_s_264_);
lean_dec_ref(v_input_263_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go(lean_object* v_p_266_, lean_object* v_input_267_, lean_object* v_i_268_){
_start:
{
uint8_t v___x_269_; 
v___x_269_ = lean_string_utf8_at_end(v_input_267_, v_i_268_);
if (v___x_269_ == 0)
{
uint32_t v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; uint8_t v___x_273_; 
v___x_270_ = lean_string_utf8_get_fast(v_input_267_, v_i_268_);
v___x_271_ = lean_box_uint32(v___x_270_);
lean_inc_ref(v_p_266_);
v___x_272_ = lean_apply_1(v_p_266_, v___x_271_);
v___x_273_ = lean_unbox(v___x_272_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; 
v___x_274_ = lean_string_utf8_next_fast(v_input_267_, v_i_268_);
lean_dec(v_i_268_);
v_i_268_ = v___x_274_;
goto _start;
}
else
{
lean_dec_ref(v_p_266_);
return v_i_268_;
}
}
else
{
lean_dec_ref(v_p_266_);
return v_i_268_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___boxed(lean_object* v_p_276_, lean_object* v_input_277_, lean_object* v_i_278_){
_start:
{
lean_object* v_res_279_; 
v_res_279_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go(v_p_276_, v_input_277_, v_i_278_);
lean_dec_ref(v_input_277_);
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___redArg(lean_object* v_p_280_, lean_object* v_input_281_, size_t v_size_282_, size_t v_i_283_){
_start:
{
uint8_t v___x_284_; 
v___x_284_ = lean_usize_dec_lt(v_i_283_, v_size_282_);
if (v___x_284_ == 0)
{
lean_object* v___x_285_; 
lean_dec_ref(v_p_280_);
v___x_285_ = lean_usize_to_nat(v_i_283_);
return v___x_285_;
}
else
{
uint8_t v_b_286_; uint8_t v___x_287_; uint8_t v___x_288_; 
v_b_286_ = lean_string_uget_byte_fast(v_input_281_, v_i_283_);
v___x_287_ = 128;
v___x_288_ = lean_uint8_dec_le(v___x_287_, v_b_286_);
if (v___x_288_ == 0)
{
uint32_t v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_289_ = lean_uint8_to_uint32(v_b_286_);
v___x_290_ = lean_box_uint32(v___x_289_);
lean_inc_ref(v_p_280_);
v___x_291_ = lean_apply_1(v_p_280_, v___x_290_);
v___x_292_ = lean_unbox(v___x_291_);
if (v___x_292_ == 0)
{
size_t v___x_293_; size_t v___x_294_; 
v___x_293_ = ((size_t)1ULL);
v___x_294_ = lean_usize_add(v_i_283_, v___x_293_);
v_i_283_ = v___x_294_;
goto _start;
}
else
{
lean_object* v___x_296_; 
lean_dec_ref(v_p_280_);
v___x_296_ = lean_usize_to_nat(v_i_283_);
return v___x_296_;
}
}
else
{
lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_297_ = lean_usize_to_nat(v_i_283_);
v___x_298_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go(v_p_280_, v_input_281_, v___x_297_);
return v___x_298_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___redArg___boxed(lean_object* v_p_299_, lean_object* v_input_300_, lean_object* v_size_301_, lean_object* v_i_302_){
_start:
{
size_t v_size_boxed_303_; size_t v_i_boxed_304_; lean_object* v_res_305_; 
v_size_boxed_303_ = lean_unbox_usize(v_size_301_);
lean_dec(v_size_301_);
v_i_boxed_304_ = lean_unbox_usize(v_i_302_);
lean_dec(v_i_302_);
v_res_305_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___redArg(v_p_299_, v_input_300_, v_size_boxed_303_, v_i_boxed_304_);
lean_dec_ref(v_input_300_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii(lean_object* v_p_306_, lean_object* v_input_307_, size_t v_size_308_, lean_object* v_hsize_309_, size_t v_i_310_){
_start:
{
lean_object* v___x_311_; 
v___x_311_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___redArg(v_p_306_, v_input_307_, v_size_308_, v_i_310_);
return v___x_311_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___boxed(lean_object* v_p_312_, lean_object* v_input_313_, lean_object* v_size_314_, lean_object* v_hsize_315_, lean_object* v_i_316_){
_start:
{
size_t v_size_boxed_317_; size_t v_i_boxed_318_; lean_object* v_res_319_; 
v_size_boxed_317_ = lean_unbox_usize(v_size_314_);
lean_dec(v_size_314_);
v_i_boxed_318_ = lean_unbox_usize(v_i_316_);
lean_dec(v_i_316_);
v_res_319_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii(v_p_312_, v_input_313_, v_size_boxed_317_, v_hsize_315_, v_i_boxed_318_);
lean_dec_ref(v_input_313_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_takeUntil(lean_object* v_p_320_, lean_object* v_input_321_, lean_object* v_s_322_){
_start:
{
lean_object* v___x_323_; size_t v_size_324_; lean_object* v___x_325_; uint8_t v___x_326_; 
v___x_323_ = lean_string_utf8_byte_size(v_input_321_);
v_size_324_ = lean_usize_of_nat(v___x_323_);
v___x_325_ = lean_usize_to_nat(v_size_324_);
v___x_326_ = lean_nat_dec_eq(v___x_325_, v___x_323_);
lean_dec(v___x_325_);
if (v___x_326_ == 0)
{
lean_object* v_imports_327_; lean_object* v_pos_328_; uint8_t v_badModifier_329_; lean_object* v_error_x3f_330_; uint8_t v_isModule_331_; uint8_t v_isMeta_332_; uint8_t v_isExported_333_; uint8_t v_importAll_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_342_; 
v_imports_327_ = lean_ctor_get(v_s_322_, 0);
v_pos_328_ = lean_ctor_get(v_s_322_, 1);
v_badModifier_329_ = lean_ctor_get_uint8(v_s_322_, sizeof(void*)*3);
v_error_x3f_330_ = lean_ctor_get(v_s_322_, 2);
v_isModule_331_ = lean_ctor_get_uint8(v_s_322_, sizeof(void*)*3 + 1);
v_isMeta_332_ = lean_ctor_get_uint8(v_s_322_, sizeof(void*)*3 + 2);
v_isExported_333_ = lean_ctor_get_uint8(v_s_322_, sizeof(void*)*3 + 3);
v_importAll_334_ = lean_ctor_get_uint8(v_s_322_, sizeof(void*)*3 + 4);
v_isSharedCheck_342_ = !lean_is_exclusive(v_s_322_);
if (v_isSharedCheck_342_ == 0)
{
v___x_336_ = v_s_322_;
v_isShared_337_ = v_isSharedCheck_342_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_error_x3f_330_);
lean_inc(v_pos_328_);
lean_inc(v_imports_327_);
lean_dec(v_s_322_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_342_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_338_; lean_object* v___x_340_; 
v___x_338_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go(v_p_320_, v_input_321_, v_pos_328_);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 1, v___x_338_);
v___x_340_ = v___x_336_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_imports_327_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_341_, 2, v_error_x3f_330_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*3, v_badModifier_329_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*3 + 1, v_isModule_331_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*3 + 2, v_isMeta_332_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*3 + 3, v_isExported_333_);
lean_ctor_set_uint8(v_reuseFailAlloc_341_, sizeof(void*)*3 + 4, v_importAll_334_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
return v___x_340_;
}
}
}
else
{
lean_object* v_imports_343_; lean_object* v_pos_344_; uint8_t v_badModifier_345_; lean_object* v_error_x3f_346_; uint8_t v_isModule_347_; uint8_t v_isMeta_348_; uint8_t v_isExported_349_; uint8_t v_importAll_350_; uint8_t v___x_351_; 
v_imports_343_ = lean_ctor_get(v_s_322_, 0);
v_pos_344_ = lean_ctor_get(v_s_322_, 1);
v_badModifier_345_ = lean_ctor_get_uint8(v_s_322_, sizeof(void*)*3);
v_error_x3f_346_ = lean_ctor_get(v_s_322_, 2);
v_isModule_347_ = lean_ctor_get_uint8(v_s_322_, sizeof(void*)*3 + 1);
v_isMeta_348_ = lean_ctor_get_uint8(v_s_322_, sizeof(void*)*3 + 2);
v_isExported_349_ = lean_ctor_get_uint8(v_s_322_, sizeof(void*)*3 + 3);
v_importAll_350_ = lean_ctor_get_uint8(v_s_322_, sizeof(void*)*3 + 4);
v___x_351_ = lean_nat_dec_lt(v_pos_344_, v___x_323_);
if (v___x_351_ == 0)
{
lean_dec_ref(v_p_320_);
return v_s_322_;
}
else
{
lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_360_; 
lean_inc(v_error_x3f_346_);
lean_inc(v_pos_344_);
lean_inc_ref(v_imports_343_);
v_isSharedCheck_360_ = !lean_is_exclusive(v_s_322_);
if (v_isSharedCheck_360_ == 0)
{
lean_object* v_unused_361_; lean_object* v_unused_362_; lean_object* v_unused_363_; 
v_unused_361_ = lean_ctor_get(v_s_322_, 2);
lean_dec(v_unused_361_);
v_unused_362_ = lean_ctor_get(v_s_322_, 1);
lean_dec(v_unused_362_);
v_unused_363_ = lean_ctor_get(v_s_322_, 0);
lean_dec(v_unused_363_);
v___x_353_ = v_s_322_;
v_isShared_354_ = v_isSharedCheck_360_;
goto v_resetjp_352_;
}
else
{
lean_dec(v_s_322_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_360_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
size_t v___x_355_; lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_355_ = lean_usize_of_nat(v_pos_344_);
lean_dec(v_pos_344_);
v___x_356_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___redArg(v_p_320_, v_input_321_, v_size_324_, v___x_355_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 1, v___x_356_);
v___x_358_ = v___x_353_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v_imports_343_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v___x_356_);
lean_ctor_set(v_reuseFailAlloc_359_, 2, v_error_x3f_346_);
lean_ctor_set_uint8(v_reuseFailAlloc_359_, sizeof(void*)*3, v_badModifier_345_);
lean_ctor_set_uint8(v_reuseFailAlloc_359_, sizeof(void*)*3 + 1, v_isModule_347_);
lean_ctor_set_uint8(v_reuseFailAlloc_359_, sizeof(void*)*3 + 2, v_isMeta_348_);
lean_ctor_set_uint8(v_reuseFailAlloc_359_, sizeof(void*)*3 + 3, v_isExported_349_);
lean_ctor_set_uint8(v_reuseFailAlloc_359_, sizeof(void*)*3 + 4, v_importAll_350_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_takeUntil___boxed(lean_object* v_p_364_, lean_object* v_input_365_, lean_object* v_s_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l_Lean_ParseImports_takeUntil(v_p_364_, v_input_365_, v_s_366_);
lean_dec_ref(v_input_365_);
return v_res_367_;
}
}
LEAN_EXPORT uint8_t l_Lean_ParseImports_takeWhile___lam__0(lean_object* v_p_368_, uint32_t v_c_369_){
_start:
{
lean_object* v___x_370_; lean_object* v___x_371_; uint8_t v___x_372_; 
v___x_370_ = lean_box_uint32(v_c_369_);
v___x_371_ = lean_apply_1(v_p_368_, v___x_370_);
v___x_372_ = lean_unbox(v___x_371_);
if (v___x_372_ == 0)
{
uint8_t v___x_373_; 
v___x_373_ = 1;
return v___x_373_;
}
else
{
uint8_t v___x_374_; 
v___x_374_ = 0;
return v___x_374_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_takeWhile___lam__0___boxed(lean_object* v_p_375_, lean_object* v_c_376_){
_start:
{
uint32_t v_c_boxed_377_; uint8_t v_res_378_; lean_object* v_r_379_; 
v_c_boxed_377_ = lean_unbox_uint32(v_c_376_);
lean_dec(v_c_376_);
v_res_378_ = l_Lean_ParseImports_takeWhile___lam__0(v_p_375_, v_c_boxed_377_);
v_r_379_ = lean_box(v_res_378_);
return v_r_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_takeWhile(lean_object* v_p_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v___f_383_; lean_object* v___x_384_; size_t v_size_385_; lean_object* v___x_386_; uint8_t v___x_387_; 
v___f_383_ = lean_alloc_closure((void*)(l_Lean_ParseImports_takeWhile___lam__0___boxed), 2, 1);
lean_closure_set(v___f_383_, 0, v_p_380_);
v___x_384_ = lean_string_utf8_byte_size(v_a_381_);
v_size_385_ = lean_usize_of_nat(v___x_384_);
v___x_386_ = lean_usize_to_nat(v_size_385_);
v___x_387_ = lean_nat_dec_eq(v___x_386_, v___x_384_);
lean_dec(v___x_386_);
if (v___x_387_ == 0)
{
lean_object* v_imports_388_; lean_object* v_pos_389_; uint8_t v_badModifier_390_; lean_object* v_error_x3f_391_; uint8_t v_isModule_392_; uint8_t v_isMeta_393_; uint8_t v_isExported_394_; uint8_t v_importAll_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_403_; 
v_imports_388_ = lean_ctor_get(v_a_382_, 0);
v_pos_389_ = lean_ctor_get(v_a_382_, 1);
v_badModifier_390_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*3);
v_error_x3f_391_ = lean_ctor_get(v_a_382_, 2);
v_isModule_392_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*3 + 1);
v_isMeta_393_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*3 + 2);
v_isExported_394_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*3 + 3);
v_importAll_395_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*3 + 4);
v_isSharedCheck_403_ = !lean_is_exclusive(v_a_382_);
if (v_isSharedCheck_403_ == 0)
{
v___x_397_ = v_a_382_;
v_isShared_398_ = v_isSharedCheck_403_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_error_x3f_391_);
lean_inc(v_pos_389_);
lean_inc(v_imports_388_);
lean_dec(v_a_382_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_403_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___x_399_; lean_object* v___x_401_; 
v___x_399_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go(v___f_383_, v_a_381_, v_pos_389_);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 1, v___x_399_);
v___x_401_ = v___x_397_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v_imports_388_);
lean_ctor_set(v_reuseFailAlloc_402_, 1, v___x_399_);
lean_ctor_set(v_reuseFailAlloc_402_, 2, v_error_x3f_391_);
lean_ctor_set_uint8(v_reuseFailAlloc_402_, sizeof(void*)*3, v_badModifier_390_);
lean_ctor_set_uint8(v_reuseFailAlloc_402_, sizeof(void*)*3 + 1, v_isModule_392_);
lean_ctor_set_uint8(v_reuseFailAlloc_402_, sizeof(void*)*3 + 2, v_isMeta_393_);
lean_ctor_set_uint8(v_reuseFailAlloc_402_, sizeof(void*)*3 + 3, v_isExported_394_);
lean_ctor_set_uint8(v_reuseFailAlloc_402_, sizeof(void*)*3 + 4, v_importAll_395_);
v___x_401_ = v_reuseFailAlloc_402_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
return v___x_401_;
}
}
}
else
{
lean_object* v_imports_404_; lean_object* v_pos_405_; uint8_t v_badModifier_406_; lean_object* v_error_x3f_407_; uint8_t v_isModule_408_; uint8_t v_isMeta_409_; uint8_t v_isExported_410_; uint8_t v_importAll_411_; uint8_t v___x_412_; 
v_imports_404_ = lean_ctor_get(v_a_382_, 0);
v_pos_405_ = lean_ctor_get(v_a_382_, 1);
v_badModifier_406_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*3);
v_error_x3f_407_ = lean_ctor_get(v_a_382_, 2);
v_isModule_408_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*3 + 1);
v_isMeta_409_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*3 + 2);
v_isExported_410_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*3 + 3);
v_importAll_411_ = lean_ctor_get_uint8(v_a_382_, sizeof(void*)*3 + 4);
v___x_412_ = lean_nat_dec_lt(v_pos_405_, v___x_384_);
if (v___x_412_ == 0)
{
lean_dec_ref(v___f_383_);
return v_a_382_;
}
else
{
lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_421_; 
lean_inc(v_error_x3f_407_);
lean_inc(v_pos_405_);
lean_inc_ref(v_imports_404_);
v_isSharedCheck_421_ = !lean_is_exclusive(v_a_382_);
if (v_isSharedCheck_421_ == 0)
{
lean_object* v_unused_422_; lean_object* v_unused_423_; lean_object* v_unused_424_; 
v_unused_422_ = lean_ctor_get(v_a_382_, 2);
lean_dec(v_unused_422_);
v_unused_423_ = lean_ctor_get(v_a_382_, 1);
lean_dec(v_unused_423_);
v_unused_424_ = lean_ctor_get(v_a_382_, 0);
lean_dec(v_unused_424_);
v___x_414_ = v_a_382_;
v_isShared_415_ = v_isSharedCheck_421_;
goto v_resetjp_413_;
}
else
{
lean_dec(v_a_382_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_421_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
size_t v___x_416_; lean_object* v___x_417_; lean_object* v___x_419_; 
v___x_416_ = lean_usize_of_nat(v_pos_405_);
lean_dec(v_pos_405_);
v___x_417_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___redArg(v___f_383_, v_a_381_, v_size_385_, v___x_416_);
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 1, v___x_417_);
v___x_419_ = v___x_414_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v_imports_404_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v___x_417_);
lean_ctor_set(v_reuseFailAlloc_420_, 2, v_error_x3f_407_);
lean_ctor_set_uint8(v_reuseFailAlloc_420_, sizeof(void*)*3, v_badModifier_406_);
lean_ctor_set_uint8(v_reuseFailAlloc_420_, sizeof(void*)*3 + 1, v_isModule_408_);
lean_ctor_set_uint8(v_reuseFailAlloc_420_, sizeof(void*)*3 + 2, v_isMeta_409_);
lean_ctor_set_uint8(v_reuseFailAlloc_420_, sizeof(void*)*3 + 3, v_isExported_410_);
lean_ctor_set_uint8(v_reuseFailAlloc_420_, sizeof(void*)*3 + 4, v_importAll_411_);
v___x_419_ = v_reuseFailAlloc_420_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
return v___x_419_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_takeWhile___boxed(lean_object* v_p_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
lean_object* v_res_428_; 
v_res_428_ = l_Lean_ParseImports_takeWhile(v_p_425_, v_a_426_, v_a_427_);
lean_dec_ref(v_a_426_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_andthen(lean_object* v_p_429_, lean_object* v_q_430_, lean_object* v_input_431_, lean_object* v_s_432_){
_start:
{
lean_object* v_s_433_; lean_object* v_error_x3f_434_; 
lean_inc_ref(v_input_431_);
v_s_433_ = lean_apply_2(v_p_429_, v_input_431_, v_s_432_);
v_error_x3f_434_ = lean_ctor_get(v_s_433_, 2);
lean_inc(v_error_x3f_434_);
if (lean_obj_tag(v_error_x3f_434_) == 1)
{
lean_dec_ref_known(v_error_x3f_434_, 1);
lean_dec_ref(v_input_431_);
lean_dec_ref(v_q_430_);
return v_s_433_;
}
else
{
lean_object* v___x_435_; 
lean_dec(v_error_x3f_434_);
v___x_435_ = lean_apply_2(v_q_430_, v_input_431_, v_s_433_);
return v___x_435_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_instAndThenParser___lam__0(lean_object* v_p_436_, lean_object* v_q_437_, lean_object* v___y_438_, lean_object* v___y_439_){
_start:
{
lean_object* v_s_440_; lean_object* v_error_x3f_441_; 
lean_inc_ref(v___y_438_);
v_s_440_ = lean_apply_2(v_p_436_, v___y_438_, v___y_439_);
v_error_x3f_441_ = lean_ctor_get(v_s_440_, 2);
lean_inc(v_error_x3f_441_);
if (lean_obj_tag(v_error_x3f_441_) == 1)
{
lean_dec_ref_known(v_error_x3f_441_, 1);
lean_dec_ref(v___y_438_);
lean_dec_ref(v_q_437_);
return v_s_440_;
}
else
{
lean_object* v___x_442_; lean_object* v___x_443_; 
lean_dec(v_error_x3f_441_);
v___x_442_ = lean_box(0);
v___x_443_ = lean_apply_3(v_q_437_, v___x_442_, v___y_438_, v_s_440_);
return v___x_443_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00Lean_ParseImports_whitespace_spec__0(lean_object* v_input_446_, lean_object* v_i_447_){
_start:
{
uint8_t v___x_448_; 
v___x_448_ = lean_string_utf8_at_end(v_input_446_, v_i_447_);
if (v___x_448_ == 0)
{
uint32_t v___x_449_; uint32_t v___x_450_; uint8_t v___x_451_; 
v___x_449_ = lean_string_utf8_get_fast(v_input_446_, v_i_447_);
v___x_450_ = 10;
v___x_451_ = lean_uint32_dec_eq(v___x_449_, v___x_450_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; 
v___x_452_ = lean_string_utf8_next_fast(v_input_446_, v_i_447_);
lean_dec(v_i_447_);
v_i_447_ = v___x_452_;
goto _start;
}
else
{
return v_i_447_;
}
}
else
{
return v_i_447_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00Lean_ParseImports_whitespace_spec__0___boxed(lean_object* v_input_454_, lean_object* v_i_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00Lean_ParseImports_whitespace_spec__0(v_input_454_, v_i_455_);
lean_dec_ref(v_input_454_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1___redArg(lean_object* v_input_457_, size_t v_size_458_, size_t v_i_459_){
_start:
{
uint8_t v___x_460_; 
v___x_460_ = lean_usize_dec_lt(v_i_459_, v_size_458_);
if (v___x_460_ == 0)
{
lean_object* v___x_461_; 
v___x_461_ = lean_usize_to_nat(v_i_459_);
return v___x_461_;
}
else
{
uint8_t v_b_462_; uint8_t v___x_463_; uint8_t v___x_464_; 
v_b_462_ = lean_string_uget_byte_fast(v_input_457_, v_i_459_);
v___x_463_ = 128;
v___x_464_ = lean_uint8_dec_le(v___x_463_, v_b_462_);
if (v___x_464_ == 0)
{
uint32_t v___x_465_; uint32_t v___x_466_; uint8_t v___x_467_; 
v___x_465_ = lean_uint8_to_uint32(v_b_462_);
v___x_466_ = 10;
v___x_467_ = lean_uint32_dec_eq(v___x_465_, v___x_466_);
if (v___x_467_ == 0)
{
size_t v___x_468_; size_t v___x_469_; 
v___x_468_ = ((size_t)1ULL);
v___x_469_ = lean_usize_add(v_i_459_, v___x_468_);
v_i_459_ = v___x_469_;
goto _start;
}
else
{
lean_object* v___x_471_; 
v___x_471_ = lean_usize_to_nat(v_i_459_);
return v___x_471_;
}
}
else
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = lean_usize_to_nat(v_i_459_);
v___x_473_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00Lean_ParseImports_whitespace_spec__0(v_input_457_, v___x_472_);
return v___x_473_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1___redArg___boxed(lean_object* v_input_474_, lean_object* v_size_475_, lean_object* v_i_476_){
_start:
{
size_t v_size_boxed_477_; size_t v_i_boxed_478_; lean_object* v_res_479_; 
v_size_boxed_477_ = lean_unbox_usize(v_size_475_);
lean_dec(v_size_475_);
v_i_boxed_478_ = lean_unbox_usize(v_i_476_);
lean_dec(v_i_476_);
v_res_479_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1___redArg(v_input_474_, v_size_boxed_477_, v_i_boxed_478_);
lean_dec_ref(v_input_474_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_whitespace(lean_object* v_input_483_, lean_object* v_s_484_){
_start:
{
lean_object* v___y_486_; lean_object* v_error_x3f_487_; lean_object* v_imports_489_; lean_object* v_pos_490_; uint8_t v_badModifier_491_; lean_object* v_error_x3f_492_; uint8_t v_isModule_493_; uint8_t v_isMeta_494_; uint8_t v_isExported_495_; uint8_t v_importAll_496_; uint8_t v___x_501_; 
v_imports_489_ = lean_ctor_get(v_s_484_, 0);
v_pos_490_ = lean_ctor_get(v_s_484_, 1);
v_badModifier_491_ = lean_ctor_get_uint8(v_s_484_, sizeof(void*)*3);
v_error_x3f_492_ = lean_ctor_get(v_s_484_, 2);
v_isModule_493_ = lean_ctor_get_uint8(v_s_484_, sizeof(void*)*3 + 1);
v_isMeta_494_ = lean_ctor_get_uint8(v_s_484_, sizeof(void*)*3 + 2);
v_isExported_495_ = lean_ctor_get_uint8(v_s_484_, sizeof(void*)*3 + 3);
v_importAll_496_ = lean_ctor_get_uint8(v_s_484_, sizeof(void*)*3 + 4);
v___x_501_ = lean_string_utf8_at_end(v_input_483_, v_pos_490_);
if (v___x_501_ == 0)
{
uint32_t v_curr_502_; uint32_t v___x_503_; uint8_t v___x_504_; 
v_curr_502_ = lean_string_utf8_get_fast(v_input_483_, v_pos_490_);
v___x_503_ = 9;
v___x_504_ = lean_uint32_dec_eq(v_curr_502_, v___x_503_);
if (v___x_504_ == 0)
{
uint32_t v___x_505_; uint8_t v___x_506_; 
v___x_505_ = 32;
v___x_506_ = lean_uint32_dec_eq(v_curr_502_, v___x_505_);
if (v___x_506_ == 0)
{
uint32_t v___x_507_; uint8_t v___x_508_; 
v___x_507_ = 13;
v___x_508_ = lean_uint32_dec_eq(v_curr_502_, v___x_507_);
if (v___x_508_ == 0)
{
uint32_t v___x_509_; uint8_t v___x_510_; 
v___x_509_ = 10;
v___x_510_ = lean_uint32_dec_eq(v_curr_502_, v___x_509_);
if (v___x_510_ == 0)
{
uint32_t v___x_511_; uint8_t v___x_512_; 
v___x_511_ = 45;
v___x_512_ = lean_uint32_dec_eq(v_curr_502_, v___x_511_);
if (v___x_512_ == 0)
{
uint32_t v___x_513_; uint8_t v___x_514_; 
v___x_513_ = 47;
v___x_514_ = lean_uint32_dec_eq(v_curr_502_, v___x_513_);
if (v___x_514_ == 0)
{
return v_s_484_;
}
else
{
lean_object* v_i_515_; uint32_t v_curr_516_; uint8_t v___x_517_; 
v_i_515_ = lean_string_utf8_next_fast(v_input_483_, v_pos_490_);
v_curr_516_ = lean_string_utf8_get(v_input_483_, v_i_515_);
v___x_517_ = lean_uint32_dec_eq(v_curr_516_, v___x_511_);
if (v___x_517_ == 0)
{
return v_s_484_;
}
else
{
lean_object* v_i_518_; uint32_t v_curr_519_; uint8_t v___x_520_; 
v_i_518_ = lean_string_utf8_next(v_input_483_, v_i_515_);
v_curr_519_ = lean_string_utf8_get(v_input_483_, v_i_518_);
v___x_520_ = lean_uint32_dec_eq(v_curr_519_, v___x_511_);
if (v___x_520_ == 0)
{
uint32_t v___x_521_; uint8_t v___x_522_; 
v___x_521_ = 33;
v___x_522_ = lean_uint32_dec_eq(v_curr_519_, v___x_521_);
if (v___x_522_ == 0)
{
lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_534_; 
lean_inc(v_error_x3f_492_);
lean_inc_ref(v_imports_489_);
v_isSharedCheck_534_ = !lean_is_exclusive(v_s_484_);
if (v_isSharedCheck_534_ == 0)
{
lean_object* v_unused_535_; lean_object* v_unused_536_; lean_object* v_unused_537_; 
v_unused_535_ = lean_ctor_get(v_s_484_, 2);
lean_dec(v_unused_535_);
v_unused_536_ = lean_ctor_get(v_s_484_, 1);
lean_dec(v_unused_536_);
v_unused_537_ = lean_ctor_get(v_s_484_, 0);
lean_dec(v_unused_537_);
v___x_524_ = v_s_484_;
v_isShared_525_ = v_isSharedCheck_534_;
goto v_resetjp_523_;
}
else
{
lean_dec(v_s_484_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_534_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_529_; 
v___x_526_ = lean_unsigned_to_nat(1u);
v___x_527_ = lean_string_utf8_next(v_input_483_, v_i_518_);
lean_dec(v_i_518_);
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 1, v___x_527_);
v___x_529_ = v___x_524_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v_imports_489_);
lean_ctor_set(v_reuseFailAlloc_533_, 1, v___x_527_);
lean_ctor_set(v_reuseFailAlloc_533_, 2, v_error_x3f_492_);
lean_ctor_set_uint8(v_reuseFailAlloc_533_, sizeof(void*)*3, v_badModifier_491_);
lean_ctor_set_uint8(v_reuseFailAlloc_533_, sizeof(void*)*3 + 1, v_isModule_493_);
lean_ctor_set_uint8(v_reuseFailAlloc_533_, sizeof(void*)*3 + 2, v_isMeta_494_);
lean_ctor_set_uint8(v_reuseFailAlloc_533_, sizeof(void*)*3 + 3, v_isExported_495_);
lean_ctor_set_uint8(v_reuseFailAlloc_533_, sizeof(void*)*3 + 4, v_importAll_496_);
v___x_529_ = v_reuseFailAlloc_533_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
lean_object* v_s_530_; lean_object* v_error_x3f_531_; 
v_s_530_ = l_Lean_ParseImports_finishCommentBlock(v___x_526_, v_input_483_, v___x_529_);
v_error_x3f_531_ = lean_ctor_get(v_s_530_, 2);
if (lean_obj_tag(v_error_x3f_531_) == 1)
{
return v_s_530_;
}
else
{
v_s_484_ = v_s_530_;
goto _start;
}
}
}
}
else
{
lean_dec(v_i_518_);
return v_s_484_;
}
}
else
{
lean_dec(v_i_518_);
return v_s_484_;
}
}
}
}
else
{
lean_object* v_i_538_; uint32_t v_curr_539_; uint8_t v___x_540_; 
v_i_538_ = lean_string_utf8_next_fast(v_input_483_, v_pos_490_);
v_curr_539_ = lean_string_utf8_get(v_input_483_, v_i_538_);
v___x_540_ = lean_uint32_dec_eq(v_curr_539_, v___x_511_);
if (v___x_540_ == 0)
{
return v_s_484_;
}
else
{
lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_562_; 
lean_inc(v_error_x3f_492_);
lean_inc_ref(v_imports_489_);
v_isSharedCheck_562_ = !lean_is_exclusive(v_s_484_);
if (v_isSharedCheck_562_ == 0)
{
lean_object* v_unused_563_; lean_object* v_unused_564_; lean_object* v_unused_565_; 
v_unused_563_ = lean_ctor_get(v_s_484_, 2);
lean_dec(v_unused_563_);
v_unused_564_ = lean_ctor_get(v_s_484_, 1);
lean_dec(v_unused_564_);
v_unused_565_ = lean_ctor_get(v_s_484_, 0);
lean_dec(v_unused_565_);
v___x_542_ = v_s_484_;
v_isShared_543_ = v_isSharedCheck_562_;
goto v_resetjp_541_;
}
else
{
lean_dec(v_s_484_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_562_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v___x_544_; lean_object* v___x_545_; size_t v_size_546_; lean_object* v___x_547_; uint8_t v___x_548_; 
v___x_544_ = lean_string_utf8_next(v_input_483_, v_i_538_);
v___x_545_ = lean_string_utf8_byte_size(v_input_483_);
v_size_546_ = lean_usize_of_nat(v___x_545_);
v___x_547_ = lean_usize_to_nat(v_size_546_);
v___x_548_ = lean_nat_dec_eq(v___x_547_, v___x_545_);
lean_dec(v___x_547_);
if (v___x_548_ == 0)
{
lean_object* v___x_549_; lean_object* v___x_551_; 
v___x_549_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00Lean_ParseImports_whitespace_spec__0(v_input_483_, v___x_544_);
lean_inc(v_error_x3f_492_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 1, v___x_549_);
v___x_551_ = v___x_542_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v_imports_489_);
lean_ctor_set(v_reuseFailAlloc_552_, 1, v___x_549_);
lean_ctor_set(v_reuseFailAlloc_552_, 2, v_error_x3f_492_);
lean_ctor_set_uint8(v_reuseFailAlloc_552_, sizeof(void*)*3, v_badModifier_491_);
lean_ctor_set_uint8(v_reuseFailAlloc_552_, sizeof(void*)*3 + 1, v_isModule_493_);
lean_ctor_set_uint8(v_reuseFailAlloc_552_, sizeof(void*)*3 + 2, v_isMeta_494_);
lean_ctor_set_uint8(v_reuseFailAlloc_552_, sizeof(void*)*3 + 3, v_isExported_495_);
lean_ctor_set_uint8(v_reuseFailAlloc_552_, sizeof(void*)*3 + 4, v_importAll_496_);
v___x_551_ = v_reuseFailAlloc_552_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
v___y_486_ = v___x_551_;
v_error_x3f_487_ = v_error_x3f_492_;
goto v___jp_485_;
}
}
else
{
uint8_t v___x_553_; 
v___x_553_ = lean_nat_dec_lt(v___x_544_, v___x_545_);
if (v___x_553_ == 0)
{
lean_object* v___x_555_; 
lean_inc(v_error_x3f_492_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 1, v___x_544_);
v___x_555_ = v___x_542_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v_imports_489_);
lean_ctor_set(v_reuseFailAlloc_556_, 1, v___x_544_);
lean_ctor_set(v_reuseFailAlloc_556_, 2, v_error_x3f_492_);
lean_ctor_set_uint8(v_reuseFailAlloc_556_, sizeof(void*)*3, v_badModifier_491_);
lean_ctor_set_uint8(v_reuseFailAlloc_556_, sizeof(void*)*3 + 1, v_isModule_493_);
lean_ctor_set_uint8(v_reuseFailAlloc_556_, sizeof(void*)*3 + 2, v_isMeta_494_);
lean_ctor_set_uint8(v_reuseFailAlloc_556_, sizeof(void*)*3 + 3, v_isExported_495_);
lean_ctor_set_uint8(v_reuseFailAlloc_556_, sizeof(void*)*3 + 4, v_importAll_496_);
v___x_555_ = v_reuseFailAlloc_556_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
v___y_486_ = v___x_555_;
v_error_x3f_487_ = v_error_x3f_492_;
goto v___jp_485_;
}
}
else
{
size_t v___x_557_; lean_object* v___x_558_; lean_object* v___x_560_; 
v___x_557_ = lean_usize_of_nat(v___x_544_);
lean_dec(v___x_544_);
v___x_558_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1___redArg(v_input_483_, v_size_546_, v___x_557_);
lean_inc(v_error_x3f_492_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 1, v___x_558_);
v___x_560_ = v___x_542_;
goto v_reusejp_559_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v_imports_489_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v___x_558_);
lean_ctor_set(v_reuseFailAlloc_561_, 2, v_error_x3f_492_);
lean_ctor_set_uint8(v_reuseFailAlloc_561_, sizeof(void*)*3, v_badModifier_491_);
lean_ctor_set_uint8(v_reuseFailAlloc_561_, sizeof(void*)*3 + 1, v_isModule_493_);
lean_ctor_set_uint8(v_reuseFailAlloc_561_, sizeof(void*)*3 + 2, v_isMeta_494_);
lean_ctor_set_uint8(v_reuseFailAlloc_561_, sizeof(void*)*3 + 3, v_isExported_495_);
lean_ctor_set_uint8(v_reuseFailAlloc_561_, sizeof(void*)*3 + 4, v_importAll_496_);
v___x_560_ = v_reuseFailAlloc_561_;
goto v_reusejp_559_;
}
v_reusejp_559_:
{
v___y_486_ = v___x_560_;
v_error_x3f_487_ = v_error_x3f_492_;
goto v___jp_485_;
}
}
}
}
}
}
}
else
{
lean_inc(v_error_x3f_492_);
lean_inc(v_pos_490_);
lean_inc_ref(v_imports_489_);
lean_dec_ref(v_s_484_);
goto v___jp_497_;
}
}
else
{
lean_inc(v_error_x3f_492_);
lean_inc(v_pos_490_);
lean_inc_ref(v_imports_489_);
lean_dec_ref(v_s_484_);
goto v___jp_497_;
}
}
else
{
lean_inc(v_error_x3f_492_);
lean_inc(v_pos_490_);
lean_inc_ref(v_imports_489_);
lean_dec_ref(v_s_484_);
goto v___jp_497_;
}
}
else
{
lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_573_; 
lean_inc(v_pos_490_);
lean_inc_ref(v_imports_489_);
v_isSharedCheck_573_ = !lean_is_exclusive(v_s_484_);
if (v_isSharedCheck_573_ == 0)
{
lean_object* v_unused_574_; lean_object* v_unused_575_; lean_object* v_unused_576_; 
v_unused_574_ = lean_ctor_get(v_s_484_, 2);
lean_dec(v_unused_574_);
v_unused_575_ = lean_ctor_get(v_s_484_, 1);
lean_dec(v_unused_575_);
v_unused_576_ = lean_ctor_get(v_s_484_, 0);
lean_dec(v_unused_576_);
v___x_567_ = v_s_484_;
v_isShared_568_ = v_isSharedCheck_573_;
goto v_resetjp_566_;
}
else
{
lean_dec(v_s_484_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_573_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v___x_569_; lean_object* v___x_571_; 
v___x_569_ = ((lean_object*)(l_Lean_ParseImports_whitespace___closed__1));
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 2, v___x_569_);
v___x_571_ = v___x_567_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v_imports_489_);
lean_ctor_set(v_reuseFailAlloc_572_, 1, v_pos_490_);
lean_ctor_set(v_reuseFailAlloc_572_, 2, v___x_569_);
lean_ctor_set_uint8(v_reuseFailAlloc_572_, sizeof(void*)*3, v_badModifier_491_);
lean_ctor_set_uint8(v_reuseFailAlloc_572_, sizeof(void*)*3 + 1, v_isModule_493_);
lean_ctor_set_uint8(v_reuseFailAlloc_572_, sizeof(void*)*3 + 2, v_isMeta_494_);
lean_ctor_set_uint8(v_reuseFailAlloc_572_, sizeof(void*)*3 + 3, v_isExported_495_);
lean_ctor_set_uint8(v_reuseFailAlloc_572_, sizeof(void*)*3 + 4, v_importAll_496_);
v___x_571_ = v_reuseFailAlloc_572_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
return v___x_571_;
}
}
}
}
else
{
return v_s_484_;
}
v___jp_485_:
{
if (lean_obj_tag(v_error_x3f_487_) == 1)
{
lean_dec_ref_known(v_error_x3f_487_, 1);
return v___y_486_;
}
else
{
lean_dec(v_error_x3f_487_);
v_s_484_ = v___y_486_;
goto _start;
}
}
v___jp_497_:
{
lean_object* v___x_498_; lean_object* v___x_499_; 
v___x_498_ = lean_string_utf8_next(v_input_483_, v_pos_490_);
lean_dec(v_pos_490_);
v___x_499_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_499_, 0, v_imports_489_);
lean_ctor_set(v___x_499_, 1, v___x_498_);
lean_ctor_set(v___x_499_, 2, v_error_x3f_492_);
lean_ctor_set_uint8(v___x_499_, sizeof(void*)*3, v_badModifier_491_);
lean_ctor_set_uint8(v___x_499_, sizeof(void*)*3 + 1, v_isModule_493_);
lean_ctor_set_uint8(v___x_499_, sizeof(void*)*3 + 2, v_isMeta_494_);
lean_ctor_set_uint8(v___x_499_, sizeof(void*)*3 + 3, v_isExported_495_);
lean_ctor_set_uint8(v___x_499_, sizeof(void*)*3 + 4, v_importAll_496_);
v_s_484_ = v___x_499_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_whitespace___boxed(lean_object* v_input_577_, lean_object* v_s_578_){
_start:
{
lean_object* v_res_579_; 
v_res_579_ = l_Lean_ParseImports_whitespace(v_input_577_, v_s_578_);
lean_dec_ref(v_input_577_);
return v_res_579_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1(lean_object* v_input_580_, size_t v_size_581_, lean_object* v_hsize_582_, size_t v_i_583_){
_start:
{
lean_object* v___x_584_; 
v___x_584_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1___redArg(v_input_580_, v_size_581_, v_i_583_);
return v___x_584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1___boxed(lean_object* v_input_585_, lean_object* v_size_586_, lean_object* v_hsize_587_, lean_object* v_i_588_){
_start:
{
size_t v_size_boxed_589_; size_t v_i_boxed_590_; lean_object* v_res_591_; 
v_size_boxed_589_ = lean_unbox_usize(v_size_586_);
lean_dec(v_size_586_);
v_i_boxed_590_ = lean_unbox_usize(v_i_588_);
lean_dec(v_i_588_);
v_res_591_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00Lean_ParseImports_whitespace_spec__1(v_input_585_, v_size_boxed_589_, v_hsize_587_, v_i_boxed_590_);
lean_dec_ref(v_input_585_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go(lean_object* v_k_592_, lean_object* v_failure_593_, lean_object* v_success_594_, lean_object* v_input_595_, lean_object* v_s_596_, lean_object* v_i_597_, lean_object* v_j_598_){
_start:
{
uint8_t v___x_599_; 
v___x_599_ = lean_string_utf8_at_end(v_k_592_, v_i_597_);
if (v___x_599_ == 0)
{
uint8_t v___x_600_; 
v___x_600_ = lean_string_utf8_at_end(v_input_595_, v_j_598_);
if (v___x_600_ == 0)
{
uint32_t v_curr_u2081_601_; uint32_t v_curr_u2082_602_; uint8_t v___x_603_; 
v_curr_u2081_601_ = lean_string_utf8_get_fast(v_k_592_, v_i_597_);
v_curr_u2082_602_ = lean_string_utf8_get_fast(v_input_595_, v_j_598_);
v___x_603_ = lean_uint32_dec_eq(v_curr_u2081_601_, v_curr_u2082_602_);
if (v___x_603_ == 0)
{
lean_object* v___x_604_; 
lean_dec(v_j_598_);
lean_dec(v_i_597_);
lean_dec_ref(v_success_594_);
v___x_604_ = lean_apply_2(v_failure_593_, v_input_595_, v_s_596_);
return v___x_604_;
}
else
{
lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_605_ = lean_string_utf8_next_fast(v_k_592_, v_i_597_);
lean_dec(v_i_597_);
v___x_606_ = lean_string_utf8_next_fast(v_input_595_, v_j_598_);
lean_dec(v_j_598_);
v_i_597_ = v___x_605_;
v_j_598_ = v___x_606_;
goto _start;
}
}
else
{
lean_object* v___x_608_; 
lean_dec(v_j_598_);
lean_dec(v_i_597_);
lean_dec_ref(v_success_594_);
v___x_608_ = lean_apply_2(v_failure_593_, v_input_595_, v_s_596_);
return v___x_608_;
}
}
else
{
lean_object* v_imports_609_; uint8_t v_badModifier_610_; lean_object* v_error_x3f_611_; uint8_t v_isModule_612_; uint8_t v_isMeta_613_; uint8_t v_isExported_614_; uint8_t v_importAll_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_624_; 
lean_dec(v_i_597_);
lean_dec_ref(v_failure_593_);
v_imports_609_ = lean_ctor_get(v_s_596_, 0);
v_badModifier_610_ = lean_ctor_get_uint8(v_s_596_, sizeof(void*)*3);
v_error_x3f_611_ = lean_ctor_get(v_s_596_, 2);
v_isModule_612_ = lean_ctor_get_uint8(v_s_596_, sizeof(void*)*3 + 1);
v_isMeta_613_ = lean_ctor_get_uint8(v_s_596_, sizeof(void*)*3 + 2);
v_isExported_614_ = lean_ctor_get_uint8(v_s_596_, sizeof(void*)*3 + 3);
v_importAll_615_ = lean_ctor_get_uint8(v_s_596_, sizeof(void*)*3 + 4);
v_isSharedCheck_624_ = !lean_is_exclusive(v_s_596_);
if (v_isSharedCheck_624_ == 0)
{
lean_object* v_unused_625_; 
v_unused_625_ = lean_ctor_get(v_s_596_, 1);
lean_dec(v_unused_625_);
v___x_617_ = v_s_596_;
v_isShared_618_ = v_isSharedCheck_624_;
goto v_resetjp_616_;
}
else
{
lean_inc(v_error_x3f_611_);
lean_inc(v_imports_609_);
lean_dec(v_s_596_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_624_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
lean_object* v___x_620_; 
if (v_isShared_618_ == 0)
{
lean_ctor_set(v___x_617_, 1, v_j_598_);
v___x_620_ = v___x_617_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v_imports_609_);
lean_ctor_set(v_reuseFailAlloc_623_, 1, v_j_598_);
lean_ctor_set(v_reuseFailAlloc_623_, 2, v_error_x3f_611_);
lean_ctor_set_uint8(v_reuseFailAlloc_623_, sizeof(void*)*3, v_badModifier_610_);
lean_ctor_set_uint8(v_reuseFailAlloc_623_, sizeof(void*)*3 + 1, v_isModule_612_);
lean_ctor_set_uint8(v_reuseFailAlloc_623_, sizeof(void*)*3 + 2, v_isMeta_613_);
lean_ctor_set_uint8(v_reuseFailAlloc_623_, sizeof(void*)*3 + 3, v_isExported_614_);
lean_ctor_set_uint8(v_reuseFailAlloc_623_, sizeof(void*)*3 + 4, v_importAll_615_);
v___x_620_ = v_reuseFailAlloc_623_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_621_ = l_Lean_ParseImports_whitespace(v_input_595_, v___x_620_);
v___x_622_ = lean_apply_2(v_success_594_, v_input_595_, v___x_621_);
return v___x_622_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___boxed(lean_object* v_k_626_, lean_object* v_failure_627_, lean_object* v_success_628_, lean_object* v_input_629_, lean_object* v_s_630_, lean_object* v_i_631_, lean_object* v_j_632_){
_start:
{
lean_object* v_res_633_; 
v_res_633_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go(v_k_626_, v_failure_627_, v_success_628_, v_input_629_, v_s_630_, v_i_631_, v_j_632_);
lean_dec_ref(v_k_626_);
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_keywordCore(lean_object* v_k_634_, lean_object* v_failure_635_, lean_object* v_success_636_, lean_object* v_input_637_, lean_object* v_s_638_){
_start:
{
lean_object* v_pos_639_; lean_object* v___x_640_; lean_object* v___x_641_; 
v_pos_639_ = lean_ctor_get(v_s_638_, 1);
lean_inc(v_pos_639_);
v___x_640_ = lean_unsigned_to_nat(0u);
v___x_641_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go(v_k_634_, v_failure_635_, v_success_636_, v_input_637_, v_s_638_, v___x_640_, v_pos_639_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_keywordCore___boxed(lean_object* v_k_642_, lean_object* v_failure_643_, lean_object* v_success_644_, lean_object* v_input_645_, lean_object* v_s_646_){
_start:
{
lean_object* v_res_647_; 
v_res_647_ = l_Lean_ParseImports_keywordCore(v_k_642_, v_failure_643_, v_success_644_, v_input_645_, v_s_646_);
lean_dec_ref(v_k_642_);
return v_res_647_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_keyword___lam__0(lean_object* v_k_650_, lean_object* v_x_651_, lean_object* v_s_652_){
_start:
{
lean_object* v_imports_653_; lean_object* v_pos_654_; uint8_t v_badModifier_655_; uint8_t v_isModule_656_; uint8_t v_isMeta_657_; uint8_t v_isExported_658_; uint8_t v_importAll_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_671_; 
v_imports_653_ = lean_ctor_get(v_s_652_, 0);
v_pos_654_ = lean_ctor_get(v_s_652_, 1);
v_badModifier_655_ = lean_ctor_get_uint8(v_s_652_, sizeof(void*)*3);
v_isModule_656_ = lean_ctor_get_uint8(v_s_652_, sizeof(void*)*3 + 1);
v_isMeta_657_ = lean_ctor_get_uint8(v_s_652_, sizeof(void*)*3 + 2);
v_isExported_658_ = lean_ctor_get_uint8(v_s_652_, sizeof(void*)*3 + 3);
v_importAll_659_ = lean_ctor_get_uint8(v_s_652_, sizeof(void*)*3 + 4);
v_isSharedCheck_671_ = !lean_is_exclusive(v_s_652_);
if (v_isSharedCheck_671_ == 0)
{
lean_object* v_unused_672_; 
v_unused_672_ = lean_ctor_get(v_s_652_, 2);
lean_dec(v_unused_672_);
v___x_661_ = v_s_652_;
v_isShared_662_ = v_isSharedCheck_671_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_pos_654_);
lean_inc(v_imports_653_);
lean_dec(v_s_652_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_671_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_669_; 
v___x_663_ = ((lean_object*)(l_Lean_ParseImports_keyword___lam__0___closed__0));
v___x_664_ = lean_string_append(v___x_663_, v_k_650_);
v___x_665_ = ((lean_object*)(l_Lean_ParseImports_keyword___lam__0___closed__1));
v___x_666_ = lean_string_append(v___x_664_, v___x_665_);
v___x_667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_667_, 0, v___x_666_);
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 2, v___x_667_);
v___x_669_ = v___x_661_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_imports_653_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_pos_654_);
lean_ctor_set(v_reuseFailAlloc_670_, 2, v___x_667_);
lean_ctor_set_uint8(v_reuseFailAlloc_670_, sizeof(void*)*3, v_badModifier_655_);
lean_ctor_set_uint8(v_reuseFailAlloc_670_, sizeof(void*)*3 + 1, v_isModule_656_);
lean_ctor_set_uint8(v_reuseFailAlloc_670_, sizeof(void*)*3 + 2, v_isMeta_657_);
lean_ctor_set_uint8(v_reuseFailAlloc_670_, sizeof(void*)*3 + 3, v_isExported_658_);
lean_ctor_set_uint8(v_reuseFailAlloc_670_, sizeof(void*)*3 + 4, v_importAll_659_);
v___x_669_ = v_reuseFailAlloc_670_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
return v___x_669_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_keyword___lam__0___boxed(lean_object* v_k_673_, lean_object* v_x_674_, lean_object* v_s_675_){
_start:
{
lean_object* v_res_676_; 
v_res_676_ = l_Lean_ParseImports_keyword___lam__0(v_k_673_, v_x_674_, v_s_675_);
lean_dec_ref(v_x_674_);
lean_dec_ref(v_k_673_);
return v_res_676_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_keyword(lean_object* v_k_677_, lean_object* v_a_678_, lean_object* v_a_679_){
_start:
{
lean_object* v_pos_680_; lean_object* v___f_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v_pos_680_ = lean_ctor_get(v_a_679_, 1);
lean_inc(v_pos_680_);
lean_inc_ref(v_k_677_);
v___f_681_ = lean_alloc_closure((void*)(l_Lean_ParseImports_keyword___lam__0___boxed), 3, 1);
lean_closure_set(v___f_681_, 0, v_k_677_);
v___x_682_ = lean_alloc_closure((void*)(l_Lean_ParseImports_skip___boxed), 2, 0);
v___x_683_ = lean_unsigned_to_nat(0u);
v___x_684_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go(v_k_677_, v___f_681_, v___x_682_, v_a_678_, v_a_679_, v___x_683_, v_pos_680_);
lean_dec_ref(v_k_677_);
return v___x_684_;
}
}
LEAN_EXPORT uint8_t l_Lean_ParseImports_isIdCont(lean_object* v_input_685_, lean_object* v_s_686_){
_start:
{
lean_object* v_pos_687_; uint32_t v_curr_688_; uint32_t v___x_689_; uint8_t v___x_690_; 
v_pos_687_ = lean_ctor_get(v_s_686_, 1);
v_curr_688_ = lean_string_utf8_get(v_input_685_, v_pos_687_);
v___x_689_ = 46;
v___x_690_ = lean_uint32_dec_eq(v_curr_688_, v___x_689_);
if (v___x_690_ == 0)
{
return v___x_690_;
}
else
{
lean_object* v_i_691_; uint8_t v___x_692_; 
v_i_691_ = lean_string_utf8_next(v_input_685_, v_pos_687_);
v___x_692_ = lean_string_utf8_at_end(v_input_685_, v_i_691_);
if (v___x_692_ == 0)
{
uint32_t v_curr_693_; uint32_t v___x_705_; uint8_t v___x_706_; 
v_curr_693_ = lean_string_utf8_get_fast(v_input_685_, v_i_691_);
lean_dec(v_i_691_);
v___x_705_ = 65;
v___x_706_ = lean_uint32_dec_le(v___x_705_, v_curr_693_);
if (v___x_706_ == 0)
{
goto v___jp_700_;
}
else
{
uint32_t v___x_707_; uint8_t v___x_708_; 
v___x_707_ = 90;
v___x_708_ = lean_uint32_dec_le(v_curr_693_, v___x_707_);
if (v___x_708_ == 0)
{
goto v___jp_700_;
}
else
{
return v___x_690_;
}
}
v___jp_694_:
{
uint32_t v___x_695_; uint8_t v___x_696_; 
v___x_695_ = 95;
v___x_696_ = lean_uint32_dec_eq(v_curr_693_, v___x_695_);
if (v___x_696_ == 0)
{
uint8_t v___x_697_; 
v___x_697_ = l_Lean_isLetterLike(v_curr_693_);
if (v___x_697_ == 0)
{
uint32_t v___x_698_; uint8_t v___x_699_; 
v___x_698_ = l_Lean_idBeginEscape;
v___x_699_ = lean_uint32_dec_eq(v_curr_693_, v___x_698_);
return v___x_699_;
}
else
{
return v___x_690_;
}
}
else
{
return v___x_690_;
}
}
v___jp_700_:
{
uint32_t v___x_701_; uint8_t v___x_702_; 
v___x_701_ = 97;
v___x_702_ = lean_uint32_dec_le(v___x_701_, v_curr_693_);
if (v___x_702_ == 0)
{
goto v___jp_694_;
}
else
{
uint32_t v___x_703_; uint8_t v___x_704_; 
v___x_703_ = 122;
v___x_704_ = lean_uint32_dec_le(v_curr_693_, v___x_703_);
if (v___x_704_ == 0)
{
goto v___jp_694_;
}
else
{
return v___x_690_;
}
}
}
}
else
{
uint8_t v___x_709_; 
lean_dec(v_i_691_);
v___x_709_ = 0;
return v___x_709_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_isIdCont___boxed(lean_object* v_input_710_, lean_object* v_s_711_){
_start:
{
uint8_t v_res_712_; lean_object* v_r_713_; 
v_res_712_ = l_Lean_ParseImports_isIdCont(v_input_710_, v_s_711_);
lean_dec_ref(v_s_711_);
lean_dec_ref(v_input_710_);
v_r_713_ = lean_box(v_res_712_);
return v_r_713_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_State_pushImport(lean_object* v_i_714_, lean_object* v_s_715_){
_start:
{
lean_object* v_imports_716_; lean_object* v_pos_717_; uint8_t v_badModifier_718_; lean_object* v_error_x3f_719_; uint8_t v_isModule_720_; uint8_t v_isMeta_721_; uint8_t v_isExported_722_; uint8_t v_importAll_723_; lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_731_; 
v_imports_716_ = lean_ctor_get(v_s_715_, 0);
v_pos_717_ = lean_ctor_get(v_s_715_, 1);
v_badModifier_718_ = lean_ctor_get_uint8(v_s_715_, sizeof(void*)*3);
v_error_x3f_719_ = lean_ctor_get(v_s_715_, 2);
v_isModule_720_ = lean_ctor_get_uint8(v_s_715_, sizeof(void*)*3 + 1);
v_isMeta_721_ = lean_ctor_get_uint8(v_s_715_, sizeof(void*)*3 + 2);
v_isExported_722_ = lean_ctor_get_uint8(v_s_715_, sizeof(void*)*3 + 3);
v_importAll_723_ = lean_ctor_get_uint8(v_s_715_, sizeof(void*)*3 + 4);
v_isSharedCheck_731_ = !lean_is_exclusive(v_s_715_);
if (v_isSharedCheck_731_ == 0)
{
v___x_725_ = v_s_715_;
v_isShared_726_ = v_isSharedCheck_731_;
goto v_resetjp_724_;
}
else
{
lean_inc(v_error_x3f_719_);
lean_inc(v_pos_717_);
lean_inc(v_imports_716_);
lean_dec(v_s_715_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_731_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
lean_object* v___x_727_; lean_object* v___x_729_; 
v___x_727_ = lean_array_push(v_imports_716_, v_i_714_);
if (v_isShared_726_ == 0)
{
lean_ctor_set(v___x_725_, 0, v___x_727_);
v___x_729_ = v___x_725_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v___x_727_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v_pos_717_);
lean_ctor_set(v_reuseFailAlloc_730_, 2, v_error_x3f_719_);
lean_ctor_set_uint8(v_reuseFailAlloc_730_, sizeof(void*)*3, v_badModifier_718_);
lean_ctor_set_uint8(v_reuseFailAlloc_730_, sizeof(void*)*3 + 1, v_isModule_720_);
lean_ctor_set_uint8(v_reuseFailAlloc_730_, sizeof(void*)*3 + 2, v_isMeta_721_);
lean_ctor_set_uint8(v_reuseFailAlloc_730_, sizeof(void*)*3 + 3, v_isExported_722_);
lean_ctor_set_uint8(v_reuseFailAlloc_730_, sizeof(void*)*3 + 4, v_importAll_723_);
v___x_729_ = v_reuseFailAlloc_730_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
return v___x_729_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_ParseImports_isIdRestCold(uint32_t v_c_732_){
_start:
{
uint32_t v___x_733_; uint8_t v___x_734_; 
v___x_733_ = 95;
v___x_734_ = lean_uint32_dec_eq(v_c_732_, v___x_733_);
if (v___x_734_ == 0)
{
uint32_t v___x_735_; uint8_t v___x_736_; 
v___x_735_ = 39;
v___x_736_ = lean_uint32_dec_eq(v_c_732_, v___x_735_);
if (v___x_736_ == 0)
{
uint32_t v___x_737_; uint8_t v___x_738_; 
v___x_737_ = 33;
v___x_738_ = lean_uint32_dec_eq(v_c_732_, v___x_737_);
if (v___x_738_ == 0)
{
uint32_t v___x_739_; uint8_t v___x_740_; 
v___x_739_ = 63;
v___x_740_ = lean_uint32_dec_eq(v_c_732_, v___x_739_);
if (v___x_740_ == 0)
{
uint8_t v___x_741_; 
v___x_741_ = l_Lean_isLetterLike(v_c_732_);
if (v___x_741_ == 0)
{
uint8_t v___x_742_; 
v___x_742_ = l_Lean_isSubScriptAlnum(v_c_732_);
return v___x_742_;
}
else
{
return v___x_741_;
}
}
else
{
return v___x_740_;
}
}
else
{
return v___x_738_;
}
}
else
{
return v___x_736_;
}
}
else
{
return v___x_734_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_isIdRestCold___boxed(lean_object* v_c_743_){
_start:
{
uint32_t v_c_boxed_744_; uint8_t v_res_745_; lean_object* v_r_746_; 
v_c_boxed_744_ = lean_unbox_uint32(v_c_743_);
lean_dec(v_c_743_);
v_res_745_ = l_Lean_ParseImports_isIdRestCold(v_c_boxed_744_);
v_r_746_ = lean_box(v_res_745_);
return v_r_746_;
}
}
LEAN_EXPORT uint8_t l_Lean_ParseImports_isIdRestFast(uint32_t v_c_747_){
_start:
{
uint32_t v___x_748_; uint8_t v___x_749_; 
v___x_748_ = 128;
v___x_749_ = lean_uint32_dec_lt(v_c_747_, v___x_748_);
if (v___x_749_ == 0)
{
uint32_t v___x_750_; uint8_t v___x_751_; 
v___x_750_ = 95;
v___x_751_ = lean_uint32_dec_eq(v_c_747_, v___x_750_);
if (v___x_751_ == 0)
{
uint32_t v___x_752_; uint8_t v___x_753_; 
v___x_752_ = 39;
v___x_753_ = lean_uint32_dec_eq(v_c_747_, v___x_752_);
if (v___x_753_ == 0)
{
uint32_t v___x_754_; uint8_t v___x_755_; 
v___x_754_ = 33;
v___x_755_ = lean_uint32_dec_eq(v_c_747_, v___x_754_);
if (v___x_755_ == 0)
{
uint32_t v___x_756_; uint8_t v___x_757_; 
v___x_756_ = 63;
v___x_757_ = lean_uint32_dec_eq(v_c_747_, v___x_756_);
if (v___x_757_ == 0)
{
uint8_t v___x_758_; 
v___x_758_ = l_Lean_isLetterLike(v_c_747_);
if (v___x_758_ == 0)
{
uint8_t v___x_759_; 
v___x_759_ = l_Lean_isSubScriptAlnum(v_c_747_);
return v___x_759_;
}
else
{
return v___x_758_;
}
}
else
{
return v___x_757_;
}
}
else
{
return v___x_755_;
}
}
else
{
return v___x_753_;
}
}
else
{
return v___x_751_;
}
}
else
{
uint8_t v___x_760_; uint8_t v___x_780_; uint8_t v___x_781_; 
v___x_760_ = lean_uint32_to_uint8(v_c_747_);
v___x_780_ = 97;
v___x_781_ = lean_uint8_dec_le(v___x_780_, v___x_760_);
if (v___x_781_ == 0)
{
goto v___jp_775_;
}
else
{
uint8_t v___x_782_; uint8_t v___x_783_; 
v___x_782_ = 122;
v___x_783_ = lean_uint8_dec_le(v___x_760_, v___x_782_);
if (v___x_783_ == 0)
{
goto v___jp_775_;
}
else
{
return v___x_783_;
}
}
v___jp_761_:
{
uint8_t v___x_762_; uint8_t v___x_763_; 
v___x_762_ = 95;
v___x_763_ = lean_uint8_dec_eq(v___x_760_, v___x_762_);
if (v___x_763_ == 0)
{
uint8_t v___x_764_; uint8_t v___x_765_; 
v___x_764_ = 39;
v___x_765_ = lean_uint8_dec_eq(v___x_760_, v___x_764_);
if (v___x_765_ == 0)
{
uint8_t v___x_766_; uint8_t v___x_767_; 
v___x_766_ = 33;
v___x_767_ = lean_uint8_dec_eq(v___x_760_, v___x_766_);
if (v___x_767_ == 0)
{
uint8_t v___x_768_; uint8_t v___x_769_; 
v___x_768_ = 63;
v___x_769_ = lean_uint8_dec_eq(v___x_760_, v___x_768_);
return v___x_769_;
}
else
{
return v___x_767_;
}
}
else
{
return v___x_765_;
}
}
else
{
return v___x_763_;
}
}
v___jp_770_:
{
uint8_t v___x_771_; uint8_t v___x_772_; 
v___x_771_ = 48;
v___x_772_ = lean_uint8_dec_le(v___x_771_, v___x_760_);
if (v___x_772_ == 0)
{
goto v___jp_761_;
}
else
{
uint8_t v___x_773_; uint8_t v___x_774_; 
v___x_773_ = 57;
v___x_774_ = lean_uint8_dec_le(v___x_760_, v___x_773_);
if (v___x_774_ == 0)
{
goto v___jp_761_;
}
else
{
return v___x_774_;
}
}
}
v___jp_775_:
{
uint8_t v___x_776_; uint8_t v___x_777_; 
v___x_776_ = 65;
v___x_777_ = lean_uint8_dec_le(v___x_776_, v___x_760_);
if (v___x_777_ == 0)
{
goto v___jp_770_;
}
else
{
uint8_t v___x_778_; uint8_t v___x_779_; 
v___x_778_ = 90;
v___x_779_ = lean_uint8_dec_le(v___x_760_, v___x_778_);
if (v___x_779_ == 0)
{
goto v___jp_770_;
}
else
{
return v___x_779_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_isIdRestFast___boxed(lean_object* v_c_784_){
_start:
{
uint32_t v_c_boxed_785_; uint8_t v_res_786_; lean_object* v_r_787_; 
v_c_boxed_785_ = lean_unbox_uint32(v_c_784_);
lean_dec(v_c_784_);
v_res_786_ = l_Lean_ParseImports_isIdRestFast(v_c_boxed_785_);
v_r_787_ = lean_box(v_res_786_);
return v_r_787_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__2(lean_object* v_input_788_, lean_object* v_i_789_){
_start:
{
uint8_t v___x_790_; 
v___x_790_ = lean_string_utf8_at_end(v_input_788_, v_i_789_);
if (v___x_790_ == 0)
{
uint32_t v___x_791_; uint32_t v___x_792_; uint8_t v___x_793_; 
v___x_791_ = lean_string_utf8_get_fast(v_input_788_, v_i_789_);
v___x_792_ = l_Lean_idEndEscape;
v___x_793_ = lean_uint32_dec_eq(v___x_791_, v___x_792_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; 
v___x_794_ = lean_string_utf8_next_fast(v_input_788_, v_i_789_);
lean_dec(v_i_789_);
v_i_789_ = v___x_794_;
goto _start;
}
else
{
return v_i_789_;
}
}
else
{
return v_i_789_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__2___boxed(lean_object* v_input_796_, lean_object* v_i_797_){
_start:
{
lean_object* v_res_798_; 
v_res_798_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__2(v_input_796_, v_i_797_);
lean_dec_ref(v_input_796_);
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3___redArg(lean_object* v_input_799_, size_t v_size_800_, size_t v_i_801_){
_start:
{
uint8_t v___x_802_; 
v___x_802_ = lean_usize_dec_lt(v_i_801_, v_size_800_);
if (v___x_802_ == 0)
{
lean_object* v___x_803_; 
v___x_803_ = lean_usize_to_nat(v_i_801_);
return v___x_803_;
}
else
{
uint8_t v_b_804_; uint8_t v___x_805_; uint8_t v___x_806_; 
v_b_804_ = lean_string_uget_byte_fast(v_input_799_, v_i_801_);
v___x_805_ = 128;
v___x_806_ = lean_uint8_dec_le(v___x_805_, v_b_804_);
if (v___x_806_ == 0)
{
uint32_t v___x_807_; uint32_t v___x_808_; uint8_t v___x_809_; 
v___x_807_ = lean_uint8_to_uint32(v_b_804_);
v___x_808_ = l_Lean_idEndEscape;
v___x_809_ = lean_uint32_dec_eq(v___x_807_, v___x_808_);
if (v___x_809_ == 0)
{
size_t v___x_810_; size_t v___x_811_; 
v___x_810_ = ((size_t)1ULL);
v___x_811_ = lean_usize_add(v_i_801_, v___x_810_);
v_i_801_ = v___x_811_;
goto _start;
}
else
{
lean_object* v___x_813_; 
v___x_813_ = lean_usize_to_nat(v_i_801_);
return v___x_813_;
}
}
else
{
lean_object* v___x_814_; lean_object* v___x_815_; 
v___x_814_ = lean_usize_to_nat(v_i_801_);
v___x_815_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__2(v_input_799_, v___x_814_);
return v___x_815_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3___redArg___boxed(lean_object* v_input_816_, lean_object* v_size_817_, lean_object* v_i_818_){
_start:
{
size_t v_size_boxed_819_; size_t v_i_boxed_820_; lean_object* v_res_821_; 
v_size_boxed_819_ = lean_unbox_usize(v_size_817_);
lean_dec(v_size_817_);
v_i_boxed_820_ = lean_unbox_usize(v_i_818_);
lean_dec(v_i_818_);
v_res_821_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3___redArg(v_input_816_, v_size_boxed_819_, v_i_boxed_820_);
lean_dec_ref(v_input_816_);
return v_res_821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__0(uint8_t v___y_822_, uint32_t v___x_823_, lean_object* v_input_824_, lean_object* v_i_825_){
_start:
{
uint8_t v___y_827_; uint8_t v___x_830_; 
v___x_830_ = lean_string_utf8_at_end(v_input_824_, v_i_825_);
if (v___x_830_ == 0)
{
uint32_t v___x_831_; uint8_t v___x_832_; uint32_t v___x_833_; uint32_t v___x_834_; uint8_t v___x_835_; 
v___x_831_ = l_Lean_idBeginEscape;
v___x_832_ = lean_uint32_dec_eq(v___x_823_, v___x_831_);
v___x_833_ = lean_string_utf8_get_fast(v_input_824_, v_i_825_);
v___x_834_ = 128;
v___x_835_ = lean_uint32_dec_lt(v___x_833_, v___x_834_);
if (v___x_835_ == 0)
{
uint32_t v___x_836_; uint8_t v___x_837_; 
v___x_836_ = 95;
v___x_837_ = lean_uint32_dec_eq(v___x_833_, v___x_836_);
if (v___x_837_ == 0)
{
uint32_t v___x_838_; uint8_t v___x_839_; 
v___x_838_ = 39;
v___x_839_ = lean_uint32_dec_eq(v___x_833_, v___x_838_);
if (v___x_839_ == 0)
{
uint32_t v___x_840_; uint8_t v___x_841_; 
v___x_840_ = 33;
v___x_841_ = lean_uint32_dec_eq(v___x_833_, v___x_840_);
if (v___x_841_ == 0)
{
uint32_t v___x_842_; uint8_t v___x_843_; 
v___x_842_ = 63;
v___x_843_ = lean_uint32_dec_eq(v___x_833_, v___x_842_);
if (v___x_843_ == 0)
{
uint8_t v___x_844_; 
v___x_844_ = l_Lean_isLetterLike(v___x_833_);
if (v___x_844_ == 0)
{
uint8_t v___x_845_; 
v___x_845_ = l_Lean_isSubScriptAlnum(v___x_833_);
if (v___x_845_ == 0)
{
v___y_827_ = v___y_822_;
goto v___jp_826_;
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
else
{
uint8_t v___x_846_; uint8_t v___x_866_; uint8_t v___x_867_; 
v___x_846_ = lean_uint32_to_uint8(v___x_833_);
v___x_866_ = 97;
v___x_867_ = lean_uint8_dec_le(v___x_866_, v___x_846_);
if (v___x_867_ == 0)
{
goto v___jp_861_;
}
else
{
uint8_t v___x_868_; uint8_t v___x_869_; 
v___x_868_ = 122;
v___x_869_ = lean_uint8_dec_le(v___x_846_, v___x_868_);
if (v___x_869_ == 0)
{
goto v___jp_861_;
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
v___jp_847_:
{
uint8_t v___x_848_; uint8_t v___x_849_; 
v___x_848_ = 95;
v___x_849_ = lean_uint8_dec_eq(v___x_846_, v___x_848_);
if (v___x_849_ == 0)
{
uint8_t v___x_850_; uint8_t v___x_851_; 
v___x_850_ = 39;
v___x_851_ = lean_uint8_dec_eq(v___x_846_, v___x_850_);
if (v___x_851_ == 0)
{
uint8_t v___x_852_; uint8_t v___x_853_; 
v___x_852_ = 33;
v___x_853_ = lean_uint8_dec_eq(v___x_846_, v___x_852_);
if (v___x_853_ == 0)
{
uint8_t v___x_854_; uint8_t v___x_855_; 
v___x_854_ = 63;
v___x_855_ = lean_uint8_dec_eq(v___x_846_, v___x_854_);
if (v___x_855_ == 0)
{
v___y_827_ = v___y_822_;
goto v___jp_826_;
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
v___jp_856_:
{
uint8_t v___x_857_; uint8_t v___x_858_; 
v___x_857_ = 48;
v___x_858_ = lean_uint8_dec_le(v___x_857_, v___x_846_);
if (v___x_858_ == 0)
{
goto v___jp_847_;
}
else
{
uint8_t v___x_859_; uint8_t v___x_860_; 
v___x_859_ = 57;
v___x_860_ = lean_uint8_dec_le(v___x_846_, v___x_859_);
if (v___x_860_ == 0)
{
goto v___jp_847_;
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
}
v___jp_861_:
{
uint8_t v___x_862_; uint8_t v___x_863_; 
v___x_862_ = 65;
v___x_863_ = lean_uint8_dec_le(v___x_862_, v___x_846_);
if (v___x_863_ == 0)
{
goto v___jp_856_;
}
else
{
uint8_t v___x_864_; uint8_t v___x_865_; 
v___x_864_ = 90;
v___x_865_ = lean_uint8_dec_le(v___x_846_, v___x_864_);
if (v___x_865_ == 0)
{
goto v___jp_856_;
}
else
{
v___y_827_ = v___x_832_;
goto v___jp_826_;
}
}
}
}
}
else
{
return v_i_825_;
}
v___jp_826_:
{
if (v___y_827_ == 0)
{
lean_object* v___x_828_; 
v___x_828_ = lean_string_utf8_next_fast(v_input_824_, v_i_825_);
lean_dec(v_i_825_);
v_i_825_ = v___x_828_;
goto _start;
}
else
{
return v_i_825_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__0___boxed(lean_object* v___y_870_, lean_object* v___x_871_, lean_object* v_input_872_, lean_object* v_i_873_){
_start:
{
uint8_t v___y_1547__boxed_874_; uint32_t v___x_1548__boxed_875_; lean_object* v_res_876_; 
v___y_1547__boxed_874_ = lean_unbox(v___y_870_);
v___x_1548__boxed_875_ = lean_unbox_uint32(v___x_871_);
lean_dec(v___x_871_);
v_res_876_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__0(v___y_1547__boxed_874_, v___x_1548__boxed_875_, v_input_872_, v_i_873_);
lean_dec_ref(v_input_872_);
return v_res_876_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1___redArg(uint8_t v___y_877_, uint32_t v___x_878_, lean_object* v_input_879_, size_t v_size_880_, size_t v_i_881_){
_start:
{
uint8_t v___y_883_; uint8_t v___x_888_; 
v___x_888_ = lean_usize_dec_lt(v_i_881_, v_size_880_);
if (v___x_888_ == 0)
{
lean_object* v___x_889_; 
v___x_889_ = lean_usize_to_nat(v_i_881_);
return v___x_889_;
}
else
{
uint8_t v_b_890_; uint8_t v___x_891_; uint8_t v___x_892_; 
v_b_890_ = lean_string_uget_byte_fast(v_input_879_, v_i_881_);
v___x_891_ = 128;
v___x_892_ = lean_uint8_dec_le(v___x_891_, v_b_890_);
if (v___x_892_ == 0)
{
uint32_t v___x_893_; uint8_t v___x_894_; uint32_t v___x_895_; uint32_t v___x_896_; uint8_t v___x_897_; 
v___x_893_ = l_Lean_idBeginEscape;
v___x_894_ = lean_uint32_dec_eq(v___x_878_, v___x_893_);
v___x_895_ = lean_uint8_to_uint32(v_b_890_);
v___x_896_ = 128;
v___x_897_ = lean_uint32_dec_lt(v___x_895_, v___x_896_);
if (v___x_897_ == 0)
{
uint32_t v___x_898_; uint8_t v___x_899_; 
v___x_898_ = 95;
v___x_899_ = lean_uint32_dec_eq(v___x_895_, v___x_898_);
if (v___x_899_ == 0)
{
uint32_t v___x_900_; uint8_t v___x_901_; 
v___x_900_ = 39;
v___x_901_ = lean_uint32_dec_eq(v___x_895_, v___x_900_);
if (v___x_901_ == 0)
{
uint32_t v___x_902_; uint8_t v___x_903_; 
v___x_902_ = 33;
v___x_903_ = lean_uint32_dec_eq(v___x_895_, v___x_902_);
if (v___x_903_ == 0)
{
uint32_t v___x_904_; uint8_t v___x_905_; 
v___x_904_ = 63;
v___x_905_ = lean_uint32_dec_eq(v___x_895_, v___x_904_);
if (v___x_905_ == 0)
{
uint8_t v___x_906_; 
v___x_906_ = l_Lean_isLetterLike(v___x_895_);
if (v___x_906_ == 0)
{
uint8_t v___x_907_; 
v___x_907_ = l_Lean_isSubScriptAlnum(v___x_895_);
if (v___x_907_ == 0)
{
v___y_883_ = v___y_877_;
goto v___jp_882_;
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
else
{
uint8_t v___x_908_; uint8_t v___x_928_; uint8_t v___x_929_; 
v___x_908_ = lean_uint32_to_uint8(v___x_895_);
v___x_928_ = 97;
v___x_929_ = lean_uint8_dec_le(v___x_928_, v___x_908_);
if (v___x_929_ == 0)
{
goto v___jp_923_;
}
else
{
uint8_t v___x_930_; uint8_t v___x_931_; 
v___x_930_ = 122;
v___x_931_ = lean_uint8_dec_le(v___x_908_, v___x_930_);
if (v___x_931_ == 0)
{
goto v___jp_923_;
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
v___jp_909_:
{
uint8_t v___x_910_; uint8_t v___x_911_; 
v___x_910_ = 95;
v___x_911_ = lean_uint8_dec_eq(v___x_908_, v___x_910_);
if (v___x_911_ == 0)
{
uint8_t v___x_912_; uint8_t v___x_913_; 
v___x_912_ = 39;
v___x_913_ = lean_uint8_dec_eq(v___x_908_, v___x_912_);
if (v___x_913_ == 0)
{
uint8_t v___x_914_; uint8_t v___x_915_; 
v___x_914_ = 33;
v___x_915_ = lean_uint8_dec_eq(v___x_908_, v___x_914_);
if (v___x_915_ == 0)
{
uint8_t v___x_916_; uint8_t v___x_917_; 
v___x_916_ = 63;
v___x_917_ = lean_uint8_dec_eq(v___x_908_, v___x_916_);
if (v___x_917_ == 0)
{
v___y_883_ = v___y_877_;
goto v___jp_882_;
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
v___jp_918_:
{
uint8_t v___x_919_; uint8_t v___x_920_; 
v___x_919_ = 48;
v___x_920_ = lean_uint8_dec_le(v___x_919_, v___x_908_);
if (v___x_920_ == 0)
{
goto v___jp_909_;
}
else
{
uint8_t v___x_921_; uint8_t v___x_922_; 
v___x_921_ = 57;
v___x_922_ = lean_uint8_dec_le(v___x_908_, v___x_921_);
if (v___x_922_ == 0)
{
goto v___jp_909_;
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
}
v___jp_923_:
{
uint8_t v___x_924_; uint8_t v___x_925_; 
v___x_924_ = 65;
v___x_925_ = lean_uint8_dec_le(v___x_924_, v___x_908_);
if (v___x_925_ == 0)
{
goto v___jp_918_;
}
else
{
uint8_t v___x_926_; uint8_t v___x_927_; 
v___x_926_ = 90;
v___x_927_ = lean_uint8_dec_le(v___x_908_, v___x_926_);
if (v___x_927_ == 0)
{
goto v___jp_918_;
}
else
{
v___y_883_ = v___x_894_;
goto v___jp_882_;
}
}
}
}
}
else
{
lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_932_ = lean_usize_to_nat(v_i_881_);
v___x_933_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__0(v___y_877_, v___x_878_, v_input_879_, v___x_932_);
return v___x_933_;
}
}
v___jp_882_:
{
if (v___y_883_ == 0)
{
size_t v___x_884_; size_t v___x_885_; 
v___x_884_ = ((size_t)1ULL);
v___x_885_ = lean_usize_add(v_i_881_, v___x_884_);
v_i_881_ = v___x_885_;
goto _start;
}
else
{
lean_object* v___x_887_; 
v___x_887_ = lean_usize_to_nat(v_i_881_);
return v___x_887_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1___redArg___boxed(lean_object* v___y_934_, lean_object* v___x_935_, lean_object* v_input_936_, lean_object* v_size_937_, lean_object* v_i_938_){
_start:
{
uint8_t v___y_1641__boxed_939_; uint32_t v___x_1642__boxed_940_; size_t v_size_boxed_941_; size_t v_i_boxed_942_; lean_object* v_res_943_; 
v___y_1641__boxed_939_ = lean_unbox(v___y_934_);
v___x_1642__boxed_940_ = lean_unbox_uint32(v___x_935_);
lean_dec(v___x_935_);
v_size_boxed_941_ = lean_unbox_usize(v_size_937_);
lean_dec(v_size_937_);
v_i_boxed_942_ = lean_unbox_usize(v_i_938_);
lean_dec(v_i_938_);
v_res_943_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1___redArg(v___y_1641__boxed_939_, v___x_1642__boxed_940_, v_input_936_, v_size_boxed_941_, v_i_boxed_942_);
lean_dec_ref(v_input_936_);
return v_res_943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse(lean_object* v_input_950_, lean_object* v_finalize_951_, lean_object* v_module_952_, lean_object* v_s_953_){
_start:
{
lean_object* v___y_955_; uint8_t v___y_956_; uint8_t v___y_957_; uint8_t v___y_958_; lean_object* v___y_959_; uint8_t v___y_960_; lean_object* v___y_961_; uint8_t v___y_962_; lean_object* v___y_963_; uint8_t v___y_968_; lean_object* v___y_969_; uint8_t v___y_970_; lean_object* v___y_971_; lean_object* v___y_972_; lean_object* v___y_973_; uint8_t v___y_974_; uint8_t v___y_975_; uint8_t v___y_976_; uint8_t v___y_981_; lean_object* v___y_982_; lean_object* v___y_983_; uint8_t v___y_984_; uint32_t v___y_985_; lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v___y_988_; uint8_t v___y_989_; uint8_t v___y_990_; uint8_t v___y_991_; uint8_t v___y_999_; lean_object* v___y_1000_; lean_object* v___y_1001_; uint8_t v___y_1002_; uint32_t v___y_1003_; lean_object* v___y_1004_; lean_object* v___y_1005_; lean_object* v___y_1006_; uint8_t v___y_1007_; uint8_t v___y_1008_; uint8_t v___y_1009_; lean_object* v_imports_1014_; lean_object* v_pos_1015_; uint8_t v_badModifier_1016_; lean_object* v_error_x3f_1017_; uint8_t v_isModule_1018_; uint8_t v_isMeta_1019_; uint8_t v_isExported_1020_; uint8_t v_importAll_1021_; lean_object* v___y_1023_; lean_object* v_imports_1024_; lean_object* v_pos_1025_; uint8_t v_badModifier_1026_; lean_object* v_error_x3f_1027_; uint8_t v_isModule_1028_; uint8_t v_isMeta_1029_; uint8_t v_isExported_1030_; uint8_t v_importAll_1031_; uint8_t v___x_1046_; 
v_imports_1014_ = lean_ctor_get(v_s_953_, 0);
v_pos_1015_ = lean_ctor_get(v_s_953_, 1);
v_badModifier_1016_ = lean_ctor_get_uint8(v_s_953_, sizeof(void*)*3);
v_error_x3f_1017_ = lean_ctor_get(v_s_953_, 2);
v_isModule_1018_ = lean_ctor_get_uint8(v_s_953_, sizeof(void*)*3 + 1);
v_isMeta_1019_ = lean_ctor_get_uint8(v_s_953_, sizeof(void*)*3 + 2);
v_isExported_1020_ = lean_ctor_get_uint8(v_s_953_, sizeof(void*)*3 + 3);
v_importAll_1021_ = lean_ctor_get_uint8(v_s_953_, sizeof(void*)*3 + 4);
v___x_1046_ = lean_string_utf8_at_end(v_input_950_, v_pos_1015_);
if (v___x_1046_ == 0)
{
lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1158_; 
lean_inc(v_error_x3f_1017_);
lean_inc(v_pos_1015_);
lean_inc_ref(v_imports_1014_);
v_isSharedCheck_1158_ = !lean_is_exclusive(v_s_953_);
if (v_isSharedCheck_1158_ == 0)
{
lean_object* v_unused_1159_; lean_object* v_unused_1160_; lean_object* v_unused_1161_; 
v_unused_1159_ = lean_ctor_get(v_s_953_, 2);
lean_dec(v_unused_1159_);
v_unused_1160_ = lean_ctor_get(v_s_953_, 1);
lean_dec(v_unused_1160_);
v_unused_1161_ = lean_ctor_get(v_s_953_, 0);
lean_dec(v_unused_1161_);
v___x_1048_ = v_s_953_;
v_isShared_1049_ = v_isSharedCheck_1158_;
goto v_resetjp_1047_;
}
else
{
lean_dec(v_s_953_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1158_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
uint32_t v_curr_1050_; uint8_t v___y_1052_; uint32_t v___x_1082_; uint8_t v___y_1084_; lean_object* v___y_1085_; uint8_t v___y_1086_; lean_object* v___y_1087_; uint8_t v___y_1088_; uint32_t v___y_1089_; uint8_t v___y_1090_; lean_object* v___y_1091_; lean_object* v___y_1092_; uint8_t v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1101_; uint8_t v___y_1102_; uint8_t v___y_1103_; uint8_t v___y_1104_; lean_object* v___y_1105_; uint32_t v___y_1106_; uint8_t v___y_1107_; lean_object* v___y_1108_; lean_object* v___y_1109_; uint8_t v___y_1110_; lean_object* v___y_1111_; uint8_t v___x_1116_; 
v_curr_1050_ = lean_string_utf8_get_fast(v_input_950_, v_pos_1015_);
v___x_1082_ = l_Lean_idBeginEscape;
v___x_1116_ = lean_uint32_dec_eq(v_curr_1050_, v___x_1082_);
if (v___x_1116_ == 0)
{
uint32_t v___x_1117_; uint8_t v___x_1118_; 
v___x_1117_ = 65;
v___x_1118_ = lean_uint32_dec_le(v___x_1117_, v_curr_1050_);
if (v___x_1118_ == 0)
{
goto v___jp_1077_;
}
else
{
uint32_t v___x_1119_; uint8_t v___x_1120_; 
v___x_1119_ = 90;
v___x_1120_ = lean_uint32_dec_le(v_curr_1050_, v___x_1119_);
if (v___x_1120_ == 0)
{
goto v___jp_1077_;
}
else
{
v___y_1052_ = v___x_1120_;
goto v___jp_1051_;
}
}
}
else
{
lean_object* v_startPart_1121_; lean_object* v_imports_1123_; lean_object* v_pos_1124_; uint8_t v_badModifier_1125_; lean_object* v_error_x3f_1126_; uint8_t v_isModule_1127_; uint8_t v_isMeta_1128_; uint8_t v_isExported_1129_; uint8_t v_importAll_1130_; lean_object* v___x_1150_; size_t v_size_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; 
lean_del_object(v___x_1048_);
v_startPart_1121_ = lean_string_utf8_next_fast(v_input_950_, v_pos_1015_);
lean_dec(v_pos_1015_);
v___x_1150_ = lean_string_utf8_byte_size(v_input_950_);
v_size_1151_ = lean_usize_of_nat(v___x_1150_);
v___x_1152_ = lean_usize_to_nat(v_size_1151_);
v___x_1153_ = lean_nat_dec_eq(v___x_1152_, v___x_1150_);
lean_dec(v___x_1152_);
if (v___x_1153_ == 0)
{
lean_object* v___x_1154_; 
v___x_1154_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__2(v_input_950_, v_startPart_1121_);
v_imports_1123_ = v_imports_1014_;
v_pos_1124_ = v___x_1154_;
v_badModifier_1125_ = v_badModifier_1016_;
v_error_x3f_1126_ = v_error_x3f_1017_;
v_isModule_1127_ = v_isModule_1018_;
v_isMeta_1128_ = v_isMeta_1019_;
v_isExported_1129_ = v_isExported_1020_;
v_importAll_1130_ = v_importAll_1021_;
goto v___jp_1122_;
}
else
{
uint8_t v___x_1155_; 
v___x_1155_ = lean_nat_dec_lt(v_startPart_1121_, v___x_1150_);
if (v___x_1155_ == 0)
{
v_imports_1123_ = v_imports_1014_;
v_pos_1124_ = v_startPart_1121_;
v_badModifier_1125_ = v_badModifier_1016_;
v_error_x3f_1126_ = v_error_x3f_1017_;
v_isModule_1127_ = v_isModule_1018_;
v_isMeta_1128_ = v_isMeta_1019_;
v_isExported_1129_ = v_isExported_1020_;
v_importAll_1130_ = v_importAll_1021_;
goto v___jp_1122_;
}
else
{
size_t v___x_1156_; lean_object* v___x_1157_; 
v___x_1156_ = lean_usize_of_nat(v_startPart_1121_);
v___x_1157_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3___redArg(v_input_950_, v_size_1151_, v___x_1156_);
v_imports_1123_ = v_imports_1014_;
v_pos_1124_ = v___x_1157_;
v_badModifier_1125_ = v_badModifier_1016_;
v_error_x3f_1126_ = v_error_x3f_1017_;
v_isModule_1127_ = v_isModule_1018_;
v_isMeta_1128_ = v_isMeta_1019_;
v_isExported_1129_ = v_isExported_1020_;
v_importAll_1130_ = v_importAll_1021_;
goto v___jp_1122_;
}
}
v___jp_1122_:
{
uint8_t v___x_1131_; 
v___x_1131_ = lean_string_utf8_at_end(v_input_950_, v_pos_1124_);
if (v___x_1131_ == 0)
{
lean_object* v_i_1132_; lean_object* v_s_1133_; lean_object* v___x_1134_; lean_object* v_module_1135_; uint32_t v_curr_1136_; uint32_t v___x_1137_; uint8_t v___x_1138_; 
v_i_1132_ = lean_string_utf8_next_fast(v_input_950_, v_pos_1124_);
lean_inc(v_error_x3f_1126_);
lean_inc_ref(v_imports_1123_);
v_s_1133_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_s_1133_, 0, v_imports_1123_);
lean_ctor_set(v_s_1133_, 1, v_i_1132_);
lean_ctor_set(v_s_1133_, 2, v_error_x3f_1126_);
lean_ctor_set_uint8(v_s_1133_, sizeof(void*)*3, v_badModifier_1125_);
lean_ctor_set_uint8(v_s_1133_, sizeof(void*)*3 + 1, v_isModule_1127_);
lean_ctor_set_uint8(v_s_1133_, sizeof(void*)*3 + 2, v_isMeta_1128_);
lean_ctor_set_uint8(v_s_1133_, sizeof(void*)*3 + 3, v_isExported_1129_);
lean_ctor_set_uint8(v_s_1133_, sizeof(void*)*3 + 4, v_importAll_1130_);
v___x_1134_ = lean_string_utf8_extract(v_input_950_, v_startPart_1121_, v_pos_1124_);
lean_dec(v_pos_1124_);
v_module_1135_ = l_Lean_Name_str___override(v_module_952_, v___x_1134_);
v_curr_1136_ = lean_string_utf8_get(v_input_950_, v_i_1132_);
v___x_1137_ = 46;
v___x_1138_ = lean_uint32_dec_eq(v_curr_1136_, v___x_1137_);
if (v___x_1138_ == 0)
{
lean_object* v___x_1139_; 
lean_dec(v_error_x3f_1126_);
lean_dec_ref(v_imports_1123_);
v___x_1139_ = lean_apply_3(v_finalize_951_, v_module_1135_, v_input_950_, v_s_1133_);
return v___x_1139_;
}
else
{
lean_object* v_i_1140_; uint8_t v___x_1141_; 
v_i_1140_ = lean_string_utf8_next(v_input_950_, v_i_1132_);
v___x_1141_ = lean_string_utf8_at_end(v_input_950_, v_i_1140_);
if (v___x_1141_ == 0)
{
uint32_t v_curr_1142_; uint32_t v___x_1143_; uint8_t v___x_1144_; 
v_curr_1142_ = lean_string_utf8_get_fast(v_input_950_, v_i_1140_);
lean_dec(v_i_1140_);
v___x_1143_ = 65;
v___x_1144_ = lean_uint32_dec_le(v___x_1143_, v_curr_1142_);
if (v___x_1144_ == 0)
{
v___y_1101_ = v_module_1135_;
v___y_1102_ = v_isMeta_1128_;
v___y_1103_ = v_importAll_1130_;
v___y_1104_ = v_isExported_1129_;
v___y_1105_ = v_imports_1123_;
v___y_1106_ = v_curr_1142_;
v___y_1107_ = v_isModule_1127_;
v___y_1108_ = v_s_1133_;
v___y_1109_ = v_error_x3f_1126_;
v___y_1110_ = v_badModifier_1125_;
v___y_1111_ = v_i_1132_;
goto v___jp_1100_;
}
else
{
uint32_t v___x_1145_; uint8_t v___x_1146_; 
v___x_1145_ = 90;
v___x_1146_ = lean_uint32_dec_le(v_curr_1142_, v___x_1145_);
if (v___x_1146_ == 0)
{
v___y_1101_ = v_module_1135_;
v___y_1102_ = v_isMeta_1128_;
v___y_1103_ = v_importAll_1130_;
v___y_1104_ = v_isExported_1129_;
v___y_1105_ = v_imports_1123_;
v___y_1106_ = v_curr_1142_;
v___y_1107_ = v_isModule_1127_;
v___y_1108_ = v_s_1133_;
v___y_1109_ = v_error_x3f_1126_;
v___y_1110_ = v_badModifier_1125_;
v___y_1111_ = v_i_1132_;
goto v___jp_1100_;
}
else
{
lean_dec_ref_known(v_s_1133_, 3);
v___y_955_ = v_module_1135_;
v___y_956_ = v_isMeta_1128_;
v___y_957_ = v_importAll_1130_;
v___y_958_ = v_isExported_1129_;
v___y_959_ = v_imports_1123_;
v___y_960_ = v_isModule_1127_;
v___y_961_ = v_error_x3f_1126_;
v___y_962_ = v_badModifier_1125_;
v___y_963_ = v_i_1132_;
goto v___jp_954_;
}
}
}
else
{
lean_object* v___x_1147_; 
lean_dec(v_i_1140_);
lean_dec(v_error_x3f_1126_);
lean_dec_ref(v_imports_1123_);
v___x_1147_ = lean_apply_3(v_finalize_951_, v_module_1135_, v_input_950_, v_s_1133_);
return v___x_1147_;
}
}
}
else
{
lean_object* v___x_1148_; lean_object* v___x_1149_; 
lean_dec(v_error_x3f_1126_);
lean_dec(v_module_952_);
lean_dec_ref(v_finalize_951_);
lean_dec_ref(v_input_950_);
v___x_1148_ = ((lean_object*)(l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__3));
v___x_1149_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1149_, 0, v_imports_1123_);
lean_ctor_set(v___x_1149_, 1, v_pos_1124_);
lean_ctor_set(v___x_1149_, 2, v___x_1148_);
lean_ctor_set_uint8(v___x_1149_, sizeof(void*)*3, v_badModifier_1125_);
lean_ctor_set_uint8(v___x_1149_, sizeof(void*)*3 + 1, v_isModule_1127_);
lean_ctor_set_uint8(v___x_1149_, sizeof(void*)*3 + 2, v_isMeta_1128_);
lean_ctor_set_uint8(v___x_1149_, sizeof(void*)*3 + 3, v_isExported_1129_);
lean_ctor_set_uint8(v___x_1149_, sizeof(void*)*3 + 4, v_importAll_1130_);
return v___x_1149_;
}
}
}
v___jp_1051_:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; size_t v_size_1055_; lean_object* v___x_1056_; uint8_t v___x_1057_; 
v___x_1053_ = lean_string_utf8_next_fast(v_input_950_, v_pos_1015_);
v___x_1054_ = lean_string_utf8_byte_size(v_input_950_);
v_size_1055_ = lean_usize_of_nat(v___x_1054_);
v___x_1056_ = lean_usize_to_nat(v_size_1055_);
v___x_1057_ = lean_nat_dec_eq(v___x_1056_, v___x_1054_);
lean_dec(v___x_1056_);
if (v___x_1057_ == 0)
{
lean_object* v___x_1058_; lean_object* v___x_1060_; 
v___x_1058_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_go___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__0(v___y_1052_, v_curr_1050_, v_input_950_, v___x_1053_);
lean_inc(v_error_x3f_1017_);
lean_inc(v___x_1058_);
lean_inc_ref(v_imports_1014_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 1, v___x_1058_);
v___x_1060_ = v___x_1048_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_imports_1014_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v___x_1058_);
lean_ctor_set(v_reuseFailAlloc_1061_, 2, v_error_x3f_1017_);
lean_ctor_set_uint8(v_reuseFailAlloc_1061_, sizeof(void*)*3, v_badModifier_1016_);
lean_ctor_set_uint8(v_reuseFailAlloc_1061_, sizeof(void*)*3 + 1, v_isModule_1018_);
lean_ctor_set_uint8(v_reuseFailAlloc_1061_, sizeof(void*)*3 + 2, v_isMeta_1019_);
lean_ctor_set_uint8(v_reuseFailAlloc_1061_, sizeof(void*)*3 + 3, v_isExported_1020_);
lean_ctor_set_uint8(v_reuseFailAlloc_1061_, sizeof(void*)*3 + 4, v_importAll_1021_);
v___x_1060_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
v___y_1023_ = v___x_1060_;
v_imports_1024_ = v_imports_1014_;
v_pos_1025_ = v___x_1058_;
v_badModifier_1026_ = v_badModifier_1016_;
v_error_x3f_1027_ = v_error_x3f_1017_;
v_isModule_1028_ = v_isModule_1018_;
v_isMeta_1029_ = v_isMeta_1019_;
v_isExported_1030_ = v_isExported_1020_;
v_importAll_1031_ = v_importAll_1021_;
goto v___jp_1022_;
}
}
else
{
uint8_t v___x_1062_; 
v___x_1062_ = lean_nat_dec_lt(v___x_1053_, v___x_1054_);
if (v___x_1062_ == 0)
{
lean_object* v___x_1064_; 
lean_inc(v_error_x3f_1017_);
lean_inc_ref(v_imports_1014_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 1, v___x_1053_);
v___x_1064_ = v___x_1048_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_imports_1014_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v___x_1053_);
lean_ctor_set(v_reuseFailAlloc_1065_, 2, v_error_x3f_1017_);
lean_ctor_set_uint8(v_reuseFailAlloc_1065_, sizeof(void*)*3, v_badModifier_1016_);
lean_ctor_set_uint8(v_reuseFailAlloc_1065_, sizeof(void*)*3 + 1, v_isModule_1018_);
lean_ctor_set_uint8(v_reuseFailAlloc_1065_, sizeof(void*)*3 + 2, v_isMeta_1019_);
lean_ctor_set_uint8(v_reuseFailAlloc_1065_, sizeof(void*)*3 + 3, v_isExported_1020_);
lean_ctor_set_uint8(v_reuseFailAlloc_1065_, sizeof(void*)*3 + 4, v_importAll_1021_);
v___x_1064_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
v___y_1023_ = v___x_1064_;
v_imports_1024_ = v_imports_1014_;
v_pos_1025_ = v___x_1053_;
v_badModifier_1026_ = v_badModifier_1016_;
v_error_x3f_1027_ = v_error_x3f_1017_;
v_isModule_1028_ = v_isModule_1018_;
v_isMeta_1029_ = v_isMeta_1019_;
v_isExported_1030_ = v_isExported_1020_;
v_importAll_1031_ = v_importAll_1021_;
goto v___jp_1022_;
}
}
else
{
size_t v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1069_; 
v___x_1066_ = lean_usize_of_nat(v___x_1053_);
v___x_1067_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1___redArg(v___y_1052_, v_curr_1050_, v_input_950_, v_size_1055_, v___x_1066_);
lean_inc(v_error_x3f_1017_);
lean_inc(v___x_1067_);
lean_inc_ref(v_imports_1014_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 1, v___x_1067_);
v___x_1069_ = v___x_1048_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_imports_1014_);
lean_ctor_set(v_reuseFailAlloc_1070_, 1, v___x_1067_);
lean_ctor_set(v_reuseFailAlloc_1070_, 2, v_error_x3f_1017_);
lean_ctor_set_uint8(v_reuseFailAlloc_1070_, sizeof(void*)*3, v_badModifier_1016_);
lean_ctor_set_uint8(v_reuseFailAlloc_1070_, sizeof(void*)*3 + 1, v_isModule_1018_);
lean_ctor_set_uint8(v_reuseFailAlloc_1070_, sizeof(void*)*3 + 2, v_isMeta_1019_);
lean_ctor_set_uint8(v_reuseFailAlloc_1070_, sizeof(void*)*3 + 3, v_isExported_1020_);
lean_ctor_set_uint8(v_reuseFailAlloc_1070_, sizeof(void*)*3 + 4, v_importAll_1021_);
v___x_1069_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
v___y_1023_ = v___x_1069_;
v_imports_1024_ = v_imports_1014_;
v_pos_1025_ = v___x_1067_;
v_badModifier_1026_ = v_badModifier_1016_;
v_error_x3f_1027_ = v_error_x3f_1017_;
v_isModule_1028_ = v_isModule_1018_;
v_isMeta_1029_ = v_isMeta_1019_;
v_isExported_1030_ = v_isExported_1020_;
v_importAll_1031_ = v_importAll_1021_;
goto v___jp_1022_;
}
}
}
}
v___jp_1071_:
{
uint32_t v___x_1072_; uint8_t v___x_1073_; 
v___x_1072_ = 95;
v___x_1073_ = lean_uint32_dec_eq(v_curr_1050_, v___x_1072_);
if (v___x_1073_ == 0)
{
uint8_t v___x_1074_; 
v___x_1074_ = l_Lean_isLetterLike(v_curr_1050_);
if (v___x_1074_ == 0)
{
lean_object* v___x_1075_; lean_object* v___x_1076_; 
lean_del_object(v___x_1048_);
lean_dec(v_error_x3f_1017_);
lean_dec(v_module_952_);
lean_dec_ref(v_finalize_951_);
lean_dec_ref(v_input_950_);
v___x_1075_ = ((lean_object*)(l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse___closed__1));
v___x_1076_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1076_, 0, v_imports_1014_);
lean_ctor_set(v___x_1076_, 1, v_pos_1015_);
lean_ctor_set(v___x_1076_, 2, v___x_1075_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*3, v_badModifier_1016_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*3 + 1, v_isModule_1018_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*3 + 2, v_isMeta_1019_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*3 + 3, v_isExported_1020_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*3 + 4, v_importAll_1021_);
return v___x_1076_;
}
else
{
v___y_1052_ = v___x_1074_;
goto v___jp_1051_;
}
}
else
{
v___y_1052_ = v___x_1073_;
goto v___jp_1051_;
}
}
v___jp_1077_:
{
uint32_t v___x_1078_; uint8_t v___x_1079_; 
v___x_1078_ = 97;
v___x_1079_ = lean_uint32_dec_le(v___x_1078_, v_curr_1050_);
if (v___x_1079_ == 0)
{
goto v___jp_1071_;
}
else
{
uint32_t v___x_1080_; uint8_t v___x_1081_; 
v___x_1080_ = 122;
v___x_1081_ = lean_uint32_dec_le(v_curr_1050_, v___x_1080_);
if (v___x_1081_ == 0)
{
goto v___jp_1071_;
}
else
{
v___y_1052_ = v___x_1081_;
goto v___jp_1051_;
}
}
}
v___jp_1083_:
{
uint32_t v___x_1095_; uint8_t v___x_1096_; 
v___x_1095_ = 95;
v___x_1096_ = lean_uint32_dec_eq(v___y_1089_, v___x_1095_);
if (v___x_1096_ == 0)
{
uint8_t v___x_1097_; 
v___x_1097_ = l_Lean_isLetterLike(v___y_1089_);
if (v___x_1097_ == 0)
{
uint8_t v___x_1098_; 
v___x_1098_ = lean_uint32_dec_eq(v___y_1089_, v___x_1082_);
if (v___x_1098_ == 0)
{
lean_object* v___x_1099_; 
lean_dec(v___y_1094_);
lean_dec(v___y_1092_);
lean_dec_ref(v___y_1087_);
v___x_1099_ = lean_apply_3(v_finalize_951_, v___y_1085_, v_input_950_, v___y_1091_);
return v___x_1099_;
}
else
{
lean_dec_ref(v___y_1091_);
v___y_955_ = v___y_1085_;
v___y_956_ = v___y_1084_;
v___y_957_ = v___y_1086_;
v___y_958_ = v___y_1088_;
v___y_959_ = v___y_1087_;
v___y_960_ = v___y_1090_;
v___y_961_ = v___y_1092_;
v___y_962_ = v___y_1093_;
v___y_963_ = v___y_1094_;
goto v___jp_954_;
}
}
else
{
lean_dec_ref(v___y_1091_);
v___y_955_ = v___y_1085_;
v___y_956_ = v___y_1084_;
v___y_957_ = v___y_1086_;
v___y_958_ = v___y_1088_;
v___y_959_ = v___y_1087_;
v___y_960_ = v___y_1090_;
v___y_961_ = v___y_1092_;
v___y_962_ = v___y_1093_;
v___y_963_ = v___y_1094_;
goto v___jp_954_;
}
}
else
{
lean_dec_ref(v___y_1091_);
v___y_955_ = v___y_1085_;
v___y_956_ = v___y_1084_;
v___y_957_ = v___y_1086_;
v___y_958_ = v___y_1088_;
v___y_959_ = v___y_1087_;
v___y_960_ = v___y_1090_;
v___y_961_ = v___y_1092_;
v___y_962_ = v___y_1093_;
v___y_963_ = v___y_1094_;
goto v___jp_954_;
}
}
v___jp_1100_:
{
uint32_t v___x_1112_; uint8_t v___x_1113_; 
v___x_1112_ = 97;
v___x_1113_ = lean_uint32_dec_le(v___x_1112_, v___y_1106_);
if (v___x_1113_ == 0)
{
v___y_1084_ = v___y_1102_;
v___y_1085_ = v___y_1101_;
v___y_1086_ = v___y_1103_;
v___y_1087_ = v___y_1105_;
v___y_1088_ = v___y_1104_;
v___y_1089_ = v___y_1106_;
v___y_1090_ = v___y_1107_;
v___y_1091_ = v___y_1108_;
v___y_1092_ = v___y_1109_;
v___y_1093_ = v___y_1110_;
v___y_1094_ = v___y_1111_;
goto v___jp_1083_;
}
else
{
uint32_t v___x_1114_; uint8_t v___x_1115_; 
v___x_1114_ = 122;
v___x_1115_ = lean_uint32_dec_le(v___y_1106_, v___x_1114_);
if (v___x_1115_ == 0)
{
v___y_1084_ = v___y_1102_;
v___y_1085_ = v___y_1101_;
v___y_1086_ = v___y_1103_;
v___y_1087_ = v___y_1105_;
v___y_1088_ = v___y_1104_;
v___y_1089_ = v___y_1106_;
v___y_1090_ = v___y_1107_;
v___y_1091_ = v___y_1108_;
v___y_1092_ = v___y_1109_;
v___y_1093_ = v___y_1110_;
v___y_1094_ = v___y_1111_;
goto v___jp_1083_;
}
else
{
lean_dec_ref(v___y_1108_);
v___y_955_ = v___y_1101_;
v___y_956_ = v___y_1102_;
v___y_957_ = v___y_1103_;
v___y_958_ = v___y_1104_;
v___y_959_ = v___y_1105_;
v___y_960_ = v___y_1107_;
v___y_961_ = v___y_1109_;
v___y_962_ = v___y_1110_;
v___y_963_ = v___y_1111_;
goto v___jp_954_;
}
}
}
}
}
else
{
lean_object* v___x_1162_; 
lean_dec(v_module_952_);
lean_dec_ref(v_finalize_951_);
lean_dec_ref(v_input_950_);
v___x_1162_ = l_Lean_ParseImports_State_mkEOIError(v_s_953_);
return v___x_1162_;
}
v___jp_954_:
{
lean_object* v___x_964_; lean_object* v_s_965_; 
v___x_964_ = lean_string_utf8_next(v_input_950_, v___y_963_);
lean_dec(v___y_963_);
v_s_965_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_s_965_, 0, v___y_959_);
lean_ctor_set(v_s_965_, 1, v___x_964_);
lean_ctor_set(v_s_965_, 2, v___y_961_);
lean_ctor_set_uint8(v_s_965_, sizeof(void*)*3, v___y_962_);
lean_ctor_set_uint8(v_s_965_, sizeof(void*)*3 + 1, v___y_960_);
lean_ctor_set_uint8(v_s_965_, sizeof(void*)*3 + 2, v___y_956_);
lean_ctor_set_uint8(v_s_965_, sizeof(void*)*3 + 3, v___y_958_);
lean_ctor_set_uint8(v_s_965_, sizeof(void*)*3 + 4, v___y_957_);
v_module_952_ = v___y_955_;
v_s_953_ = v_s_965_;
goto _start;
}
v___jp_967_:
{
lean_object* v___x_977_; lean_object* v_s_978_; 
v___x_977_ = lean_string_utf8_next(v_input_950_, v___y_972_);
lean_dec(v___y_972_);
v_s_978_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_s_978_, 0, v___y_971_);
lean_ctor_set(v_s_978_, 1, v___x_977_);
lean_ctor_set(v_s_978_, 2, v___y_973_);
lean_ctor_set_uint8(v_s_978_, sizeof(void*)*3, v___y_968_);
lean_ctor_set_uint8(v_s_978_, sizeof(void*)*3 + 1, v___y_975_);
lean_ctor_set_uint8(v_s_978_, sizeof(void*)*3 + 2, v___y_976_);
lean_ctor_set_uint8(v_s_978_, sizeof(void*)*3 + 3, v___y_970_);
lean_ctor_set_uint8(v_s_978_, sizeof(void*)*3 + 4, v___y_974_);
v_module_952_ = v___y_969_;
v_s_953_ = v_s_978_;
goto _start;
}
v___jp_980_:
{
uint32_t v___x_992_; uint8_t v___x_993_; 
v___x_992_ = 95;
v___x_993_ = lean_uint32_dec_eq(v___y_985_, v___x_992_);
if (v___x_993_ == 0)
{
uint8_t v___x_994_; 
v___x_994_ = l_Lean_isLetterLike(v___y_985_);
if (v___x_994_ == 0)
{
uint32_t v___x_995_; uint8_t v___x_996_; 
v___x_995_ = l_Lean_idBeginEscape;
v___x_996_ = lean_uint32_dec_eq(v___y_985_, v___x_995_);
if (v___x_996_ == 0)
{
lean_object* v___x_997_; 
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
lean_dec(v___y_986_);
v___x_997_ = lean_apply_3(v_finalize_951_, v___y_983_, v_input_950_, v___y_982_);
return v___x_997_;
}
else
{
lean_dec_ref(v___y_982_);
v___y_968_ = v___y_981_;
v___y_969_ = v___y_983_;
v___y_970_ = v___y_984_;
v___y_971_ = v___y_987_;
v___y_972_ = v___y_986_;
v___y_973_ = v___y_988_;
v___y_974_ = v___y_989_;
v___y_975_ = v___y_990_;
v___y_976_ = v___y_991_;
goto v___jp_967_;
}
}
else
{
lean_dec_ref(v___y_982_);
v___y_968_ = v___y_981_;
v___y_969_ = v___y_983_;
v___y_970_ = v___y_984_;
v___y_971_ = v___y_987_;
v___y_972_ = v___y_986_;
v___y_973_ = v___y_988_;
v___y_974_ = v___y_989_;
v___y_975_ = v___y_990_;
v___y_976_ = v___y_991_;
goto v___jp_967_;
}
}
else
{
lean_dec_ref(v___y_982_);
v___y_968_ = v___y_981_;
v___y_969_ = v___y_983_;
v___y_970_ = v___y_984_;
v___y_971_ = v___y_987_;
v___y_972_ = v___y_986_;
v___y_973_ = v___y_988_;
v___y_974_ = v___y_989_;
v___y_975_ = v___y_990_;
v___y_976_ = v___y_991_;
goto v___jp_967_;
}
}
v___jp_998_:
{
uint32_t v___x_1010_; uint8_t v___x_1011_; 
v___x_1010_ = 97;
v___x_1011_ = lean_uint32_dec_le(v___x_1010_, v___y_1003_);
if (v___x_1011_ == 0)
{
v___y_981_ = v___y_999_;
v___y_982_ = v___y_1000_;
v___y_983_ = v___y_1001_;
v___y_984_ = v___y_1002_;
v___y_985_ = v___y_1003_;
v___y_986_ = v___y_1005_;
v___y_987_ = v___y_1004_;
v___y_988_ = v___y_1006_;
v___y_989_ = v___y_1007_;
v___y_990_ = v___y_1008_;
v___y_991_ = v___y_1009_;
goto v___jp_980_;
}
else
{
uint32_t v___x_1012_; uint8_t v___x_1013_; 
v___x_1012_ = 122;
v___x_1013_ = lean_uint32_dec_le(v___y_1003_, v___x_1012_);
if (v___x_1013_ == 0)
{
v___y_981_ = v___y_999_;
v___y_982_ = v___y_1000_;
v___y_983_ = v___y_1001_;
v___y_984_ = v___y_1002_;
v___y_985_ = v___y_1003_;
v___y_986_ = v___y_1005_;
v___y_987_ = v___y_1004_;
v___y_988_ = v___y_1006_;
v___y_989_ = v___y_1007_;
v___y_990_ = v___y_1008_;
v___y_991_ = v___y_1009_;
goto v___jp_980_;
}
else
{
lean_dec_ref(v___y_1000_);
v___y_968_ = v___y_999_;
v___y_969_ = v___y_1001_;
v___y_970_ = v___y_1002_;
v___y_971_ = v___y_1004_;
v___y_972_ = v___y_1005_;
v___y_973_ = v___y_1006_;
v___y_974_ = v___y_1007_;
v___y_975_ = v___y_1008_;
v___y_976_ = v___y_1009_;
goto v___jp_967_;
}
}
}
v___jp_1022_:
{
lean_object* v___x_1032_; lean_object* v_module_1033_; uint32_t v_curr_1034_; uint32_t v___x_1035_; uint8_t v___x_1036_; 
v___x_1032_ = lean_string_utf8_extract(v_input_950_, v_pos_1015_, v_pos_1025_);
lean_dec(v_pos_1015_);
v_module_1033_ = l_Lean_Name_str___override(v_module_952_, v___x_1032_);
v_curr_1034_ = lean_string_utf8_get(v_input_950_, v_pos_1025_);
v___x_1035_ = 46;
v___x_1036_ = lean_uint32_dec_eq(v_curr_1034_, v___x_1035_);
if (v___x_1036_ == 0)
{
lean_object* v___x_1037_; 
lean_dec(v_error_x3f_1027_);
lean_dec(v_pos_1025_);
lean_dec_ref(v_imports_1024_);
v___x_1037_ = lean_apply_3(v_finalize_951_, v_module_1033_, v_input_950_, v___y_1023_);
return v___x_1037_;
}
else
{
lean_object* v_i_1038_; uint8_t v___x_1039_; 
v_i_1038_ = lean_string_utf8_next(v_input_950_, v_pos_1025_);
v___x_1039_ = lean_string_utf8_at_end(v_input_950_, v_i_1038_);
if (v___x_1039_ == 0)
{
uint32_t v_curr_1040_; uint32_t v___x_1041_; uint8_t v___x_1042_; 
v_curr_1040_ = lean_string_utf8_get_fast(v_input_950_, v_i_1038_);
lean_dec(v_i_1038_);
v___x_1041_ = 65;
v___x_1042_ = lean_uint32_dec_le(v___x_1041_, v_curr_1040_);
if (v___x_1042_ == 0)
{
v___y_999_ = v_badModifier_1026_;
v___y_1000_ = v___y_1023_;
v___y_1001_ = v_module_1033_;
v___y_1002_ = v_isExported_1030_;
v___y_1003_ = v_curr_1040_;
v___y_1004_ = v_imports_1024_;
v___y_1005_ = v_pos_1025_;
v___y_1006_ = v_error_x3f_1027_;
v___y_1007_ = v_importAll_1031_;
v___y_1008_ = v_isModule_1028_;
v___y_1009_ = v_isMeta_1029_;
goto v___jp_998_;
}
else
{
uint32_t v___x_1043_; uint8_t v___x_1044_; 
v___x_1043_ = 90;
v___x_1044_ = lean_uint32_dec_le(v_curr_1040_, v___x_1043_);
if (v___x_1044_ == 0)
{
v___y_999_ = v_badModifier_1026_;
v___y_1000_ = v___y_1023_;
v___y_1001_ = v_module_1033_;
v___y_1002_ = v_isExported_1030_;
v___y_1003_ = v_curr_1040_;
v___y_1004_ = v_imports_1024_;
v___y_1005_ = v_pos_1025_;
v___y_1006_ = v_error_x3f_1027_;
v___y_1007_ = v_importAll_1031_;
v___y_1008_ = v_isModule_1028_;
v___y_1009_ = v_isMeta_1029_;
goto v___jp_998_;
}
else
{
lean_dec_ref(v___y_1023_);
v___y_968_ = v_badModifier_1026_;
v___y_969_ = v_module_1033_;
v___y_970_ = v_isExported_1030_;
v___y_971_ = v_imports_1024_;
v___y_972_ = v_pos_1025_;
v___y_973_ = v_error_x3f_1027_;
v___y_974_ = v_importAll_1031_;
v___y_975_ = v_isModule_1028_;
v___y_976_ = v_isMeta_1029_;
goto v___jp_967_;
}
}
}
else
{
lean_object* v___x_1045_; 
lean_dec(v_i_1038_);
lean_dec(v_error_x3f_1027_);
lean_dec(v_pos_1025_);
lean_dec_ref(v_imports_1024_);
v___x_1045_ = lean_apply_3(v_finalize_951_, v_module_1033_, v_input_950_, v___y_1023_);
return v___x_1045_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1(uint8_t v___y_1163_, uint32_t v___x_1164_, lean_object* v_input_1165_, size_t v_size_1166_, lean_object* v_hsize_1167_, size_t v_i_1168_){
_start:
{
lean_object* v___x_1169_; 
v___x_1169_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1___redArg(v___y_1163_, v___x_1164_, v_input_1165_, v_size_1166_, v_i_1168_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1___boxed(lean_object* v___y_1170_, lean_object* v___x_1171_, lean_object* v_input_1172_, lean_object* v_size_1173_, lean_object* v_hsize_1174_, lean_object* v_i_1175_){
_start:
{
uint8_t v___y_2105__boxed_1176_; uint32_t v___x_2106__boxed_1177_; size_t v_size_boxed_1178_; size_t v_i_boxed_1179_; lean_object* v_res_1180_; 
v___y_2105__boxed_1176_ = lean_unbox(v___y_1170_);
v___x_2106__boxed_1177_ = lean_unbox_uint32(v___x_1171_);
lean_dec(v___x_1171_);
v_size_boxed_1178_ = lean_unbox_usize(v_size_1173_);
lean_dec(v_size_1173_);
v_i_boxed_1179_ = lean_unbox_usize(v_i_1175_);
lean_dec(v_i_1175_);
v_res_1180_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__1(v___y_2105__boxed_1176_, v___x_2106__boxed_1177_, v_input_1172_, v_size_boxed_1178_, v_hsize_1174_, v_i_boxed_1179_);
lean_dec_ref(v_input_1172_);
return v_res_1180_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3(lean_object* v_input_1181_, size_t v_size_1182_, lean_object* v_hsize_1183_, size_t v_i_1184_){
_start:
{
lean_object* v___x_1185_; 
v___x_1185_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3___redArg(v_input_1181_, v_size_1182_, v_i_1184_);
return v___x_1185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3___boxed(lean_object* v_input_1186_, lean_object* v_size_1187_, lean_object* v_hsize_1188_, lean_object* v_i_1189_){
_start:
{
size_t v_size_boxed_1190_; size_t v_i_boxed_1191_; lean_object* v_res_1192_; 
v_size_boxed_1190_ = lean_unbox_usize(v_size_1187_);
lean_dec(v_size_1187_);
v_i_boxed_1191_ = lean_unbox_usize(v_i_1189_);
lean_dec(v_i_1189_);
v_res_1192_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_takeUntil_ascii___at___00__private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse_spec__3(v_input_1186_, v_size_boxed_1190_, v_hsize_1188_, v_i_boxed_1191_);
lean_dec_ref(v_input_1186_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_moduleIdent___lam__0(lean_object* v_module_1193_, lean_object* v_input_1194_, lean_object* v_s_1195_){
_start:
{
uint8_t v_isMeta_1196_; uint8_t v_isExported_1197_; uint8_t v_importAll_1198_; lean_object* v_imp_1199_; lean_object* v___x_1200_; lean_object* v_s_1201_; lean_object* v_imports_1202_; lean_object* v_pos_1203_; uint8_t v_badModifier_1204_; lean_object* v_error_x3f_1205_; uint8_t v_isModule_1206_; lean_object* v___x_1208_; uint8_t v_isShared_1209_; uint8_t v_isSharedCheck_1218_; 
v_isMeta_1196_ = lean_ctor_get_uint8(v_s_1195_, sizeof(void*)*3 + 2);
v_isExported_1197_ = lean_ctor_get_uint8(v_s_1195_, sizeof(void*)*3 + 3);
v_importAll_1198_ = lean_ctor_get_uint8(v_s_1195_, sizeof(void*)*3 + 4);
v_imp_1199_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_imp_1199_, 0, v_module_1193_);
lean_ctor_set_uint8(v_imp_1199_, sizeof(void*)*1, v_importAll_1198_);
lean_ctor_set_uint8(v_imp_1199_, sizeof(void*)*1 + 1, v_isExported_1197_);
lean_ctor_set_uint8(v_imp_1199_, sizeof(void*)*1 + 2, v_isMeta_1196_);
v___x_1200_ = l_Lean_ParseImports_State_pushImport(v_imp_1199_, v_s_1195_);
v_s_1201_ = l_Lean_ParseImports_whitespace(v_input_1194_, v___x_1200_);
v_imports_1202_ = lean_ctor_get(v_s_1201_, 0);
v_pos_1203_ = lean_ctor_get(v_s_1201_, 1);
v_badModifier_1204_ = lean_ctor_get_uint8(v_s_1201_, sizeof(void*)*3);
v_error_x3f_1205_ = lean_ctor_get(v_s_1201_, 2);
v_isModule_1206_ = lean_ctor_get_uint8(v_s_1201_, sizeof(void*)*3 + 1);
v_isSharedCheck_1218_ = !lean_is_exclusive(v_s_1201_);
if (v_isSharedCheck_1218_ == 0)
{
v___x_1208_ = v_s_1201_;
v_isShared_1209_ = v_isSharedCheck_1218_;
goto v_resetjp_1207_;
}
else
{
lean_inc(v_error_x3f_1205_);
lean_inc(v_pos_1203_);
lean_inc(v_imports_1202_);
lean_dec(v_s_1201_);
v___x_1208_ = lean_box(0);
v_isShared_1209_ = v_isSharedCheck_1218_;
goto v_resetjp_1207_;
}
v_resetjp_1207_:
{
uint8_t v___x_1210_; 
v___x_1210_ = 0;
if (v_isModule_1206_ == 0)
{
uint8_t v___x_1211_; lean_object* v___x_1213_; 
v___x_1211_ = 1;
if (v_isShared_1209_ == 0)
{
v___x_1213_ = v___x_1208_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1214_; 
v_reuseFailAlloc_1214_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1214_, 0, v_imports_1202_);
lean_ctor_set(v_reuseFailAlloc_1214_, 1, v_pos_1203_);
lean_ctor_set(v_reuseFailAlloc_1214_, 2, v_error_x3f_1205_);
lean_ctor_set_uint8(v_reuseFailAlloc_1214_, sizeof(void*)*3, v_badModifier_1204_);
lean_ctor_set_uint8(v_reuseFailAlloc_1214_, sizeof(void*)*3 + 1, v_isModule_1206_);
v___x_1213_ = v_reuseFailAlloc_1214_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
lean_ctor_set_uint8(v___x_1213_, sizeof(void*)*3 + 2, v___x_1210_);
lean_ctor_set_uint8(v___x_1213_, sizeof(void*)*3 + 3, v___x_1211_);
lean_ctor_set_uint8(v___x_1213_, sizeof(void*)*3 + 4, v___x_1210_);
return v___x_1213_;
}
}
else
{
lean_object* v___x_1216_; 
if (v_isShared_1209_ == 0)
{
v___x_1216_ = v___x_1208_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1217_; 
v_reuseFailAlloc_1217_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1217_, 0, v_imports_1202_);
lean_ctor_set(v_reuseFailAlloc_1217_, 1, v_pos_1203_);
lean_ctor_set(v_reuseFailAlloc_1217_, 2, v_error_x3f_1205_);
lean_ctor_set_uint8(v_reuseFailAlloc_1217_, sizeof(void*)*3, v_badModifier_1204_);
lean_ctor_set_uint8(v_reuseFailAlloc_1217_, sizeof(void*)*3 + 1, v_isModule_1206_);
v___x_1216_ = v_reuseFailAlloc_1217_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
lean_ctor_set_uint8(v___x_1216_, sizeof(void*)*3 + 2, v___x_1210_);
lean_ctor_set_uint8(v___x_1216_, sizeof(void*)*3 + 3, v___x_1210_);
lean_ctor_set_uint8(v___x_1216_, sizeof(void*)*3 + 4, v___x_1210_);
return v___x_1216_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_moduleIdent___lam__0___boxed(lean_object* v_module_1219_, lean_object* v_input_1220_, lean_object* v_s_1221_){
_start:
{
lean_object* v_res_1222_; 
v_res_1222_ = l_Lean_ParseImports_moduleIdent___lam__0(v_module_1219_, v_input_1220_, v_s_1221_);
lean_dec_ref(v_input_1220_);
return v_res_1222_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_moduleIdent(lean_object* v_input_1224_, lean_object* v_s_1225_){
_start:
{
lean_object* v_finalize_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; 
v_finalize_1226_ = ((lean_object*)(l_Lean_ParseImports_moduleIdent___closed__0));
v___x_1227_ = lean_box(0);
v___x_1228_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_moduleIdent_parse(v_input_1224_, v_finalize_1226_, v___x_1227_, v_s_1225_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_atomic(lean_object* v_p_1229_, lean_object* v_input_1230_, lean_object* v_s_1231_){
_start:
{
lean_object* v_pos_1232_; lean_object* v_s_1233_; lean_object* v_error_x3f_1234_; 
v_pos_1232_ = lean_ctor_get(v_s_1231_, 1);
lean_inc(v_pos_1232_);
v_s_1233_ = lean_apply_2(v_p_1229_, v_input_1230_, v_s_1231_);
v_error_x3f_1234_ = lean_ctor_get(v_s_1233_, 2);
lean_inc(v_error_x3f_1234_);
if (lean_obj_tag(v_error_x3f_1234_) == 1)
{
lean_object* v_imports_1235_; uint8_t v_badModifier_1236_; uint8_t v_isModule_1237_; uint8_t v_isMeta_1238_; uint8_t v_isExported_1239_; uint8_t v_importAll_1240_; lean_object* v___x_1242_; uint8_t v_isShared_1243_; uint8_t v_isSharedCheck_1247_; 
v_imports_1235_ = lean_ctor_get(v_s_1233_, 0);
v_badModifier_1236_ = lean_ctor_get_uint8(v_s_1233_, sizeof(void*)*3);
v_isModule_1237_ = lean_ctor_get_uint8(v_s_1233_, sizeof(void*)*3 + 1);
v_isMeta_1238_ = lean_ctor_get_uint8(v_s_1233_, sizeof(void*)*3 + 2);
v_isExported_1239_ = lean_ctor_get_uint8(v_s_1233_, sizeof(void*)*3 + 3);
v_importAll_1240_ = lean_ctor_get_uint8(v_s_1233_, sizeof(void*)*3 + 4);
v_isSharedCheck_1247_ = !lean_is_exclusive(v_s_1233_);
if (v_isSharedCheck_1247_ == 0)
{
lean_object* v_unused_1248_; lean_object* v_unused_1249_; 
v_unused_1248_ = lean_ctor_get(v_s_1233_, 2);
lean_dec(v_unused_1248_);
v_unused_1249_ = lean_ctor_get(v_s_1233_, 1);
lean_dec(v_unused_1249_);
v___x_1242_ = v_s_1233_;
v_isShared_1243_ = v_isSharedCheck_1247_;
goto v_resetjp_1241_;
}
else
{
lean_inc(v_imports_1235_);
lean_dec(v_s_1233_);
v___x_1242_ = lean_box(0);
v_isShared_1243_ = v_isSharedCheck_1247_;
goto v_resetjp_1241_;
}
v_resetjp_1241_:
{
lean_object* v___x_1245_; 
if (v_isShared_1243_ == 0)
{
lean_ctor_set(v___x_1242_, 1, v_pos_1232_);
v___x_1245_ = v___x_1242_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v_imports_1235_);
lean_ctor_set(v_reuseFailAlloc_1246_, 1, v_pos_1232_);
lean_ctor_set(v_reuseFailAlloc_1246_, 2, v_error_x3f_1234_);
lean_ctor_set_uint8(v_reuseFailAlloc_1246_, sizeof(void*)*3, v_badModifier_1236_);
lean_ctor_set_uint8(v_reuseFailAlloc_1246_, sizeof(void*)*3 + 1, v_isModule_1237_);
lean_ctor_set_uint8(v_reuseFailAlloc_1246_, sizeof(void*)*3 + 2, v_isMeta_1238_);
lean_ctor_set_uint8(v_reuseFailAlloc_1246_, sizeof(void*)*3 + 3, v_isExported_1239_);
lean_ctor_set_uint8(v_reuseFailAlloc_1246_, sizeof(void*)*3 + 4, v_importAll_1240_);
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
lean_dec(v_error_x3f_1234_);
lean_dec(v_pos_1232_);
return v_s_1233_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_manyImports(lean_object* v_p_1253_, lean_object* v_input_1254_, lean_object* v_s_1255_){
_start:
{
lean_object* v_pos_1256_; lean_object* v_s_1257_; lean_object* v_error_x3f_1258_; 
v_pos_1256_ = lean_ctor_get(v_s_1255_, 1);
lean_inc(v_pos_1256_);
lean_inc_ref(v_p_1253_);
lean_inc_ref(v_input_1254_);
v_s_1257_ = lean_apply_2(v_p_1253_, v_input_1254_, v_s_1255_);
v_error_x3f_1258_ = lean_ctor_get(v_s_1257_, 2);
lean_inc(v_error_x3f_1258_);
if (lean_obj_tag(v_error_x3f_1258_) == 1)
{
lean_object* v_imports_1259_; lean_object* v_pos_1260_; uint8_t v_isModule_1261_; uint8_t v_isMeta_1262_; uint8_t v_isExported_1263_; uint8_t v_importAll_1264_; uint8_t v_decide_1265_; 
lean_dec_ref_known(v_error_x3f_1258_, 1);
lean_dec_ref(v_input_1254_);
lean_dec_ref(v_p_1253_);
v_imports_1259_ = lean_ctor_get(v_s_1257_, 0);
lean_inc_ref(v_imports_1259_);
v_pos_1260_ = lean_ctor_get(v_s_1257_, 1);
lean_inc(v_pos_1260_);
v_isModule_1261_ = lean_ctor_get_uint8(v_s_1257_, sizeof(void*)*3 + 1);
v_isMeta_1262_ = lean_ctor_get_uint8(v_s_1257_, sizeof(void*)*3 + 2);
v_isExported_1263_ = lean_ctor_get_uint8(v_s_1257_, sizeof(void*)*3 + 3);
v_importAll_1264_ = lean_ctor_get_uint8(v_s_1257_, sizeof(void*)*3 + 4);
v_decide_1265_ = lean_nat_dec_eq(v_pos_1260_, v_pos_1256_);
lean_dec(v_pos_1256_);
if (v_decide_1265_ == 0)
{
lean_dec(v_pos_1260_);
lean_dec_ref(v_imports_1259_);
return v_s_1257_;
}
else
{
lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1274_; 
v_isSharedCheck_1274_ = !lean_is_exclusive(v_s_1257_);
if (v_isSharedCheck_1274_ == 0)
{
lean_object* v_unused_1275_; lean_object* v_unused_1276_; lean_object* v_unused_1277_; 
v_unused_1275_ = lean_ctor_get(v_s_1257_, 2);
lean_dec(v_unused_1275_);
v_unused_1276_ = lean_ctor_get(v_s_1257_, 1);
lean_dec(v_unused_1276_);
v_unused_1277_ = lean_ctor_get(v_s_1257_, 0);
lean_dec(v_unused_1277_);
v___x_1267_ = v_s_1257_;
v_isShared_1268_ = v_isSharedCheck_1274_;
goto v_resetjp_1266_;
}
else
{
lean_dec(v_s_1257_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1274_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
uint8_t v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1272_; 
v___x_1269_ = 0;
v___x_1270_ = lean_box(0);
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 2, v___x_1270_);
v___x_1272_ = v___x_1267_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_imports_1259_);
lean_ctor_set(v_reuseFailAlloc_1273_, 1, v_pos_1260_);
lean_ctor_set(v_reuseFailAlloc_1273_, 2, v___x_1270_);
lean_ctor_set_uint8(v_reuseFailAlloc_1273_, sizeof(void*)*3 + 1, v_isModule_1261_);
lean_ctor_set_uint8(v_reuseFailAlloc_1273_, sizeof(void*)*3 + 2, v_isMeta_1262_);
lean_ctor_set_uint8(v_reuseFailAlloc_1273_, sizeof(void*)*3 + 3, v_isExported_1263_);
lean_ctor_set_uint8(v_reuseFailAlloc_1273_, sizeof(void*)*3 + 4, v_importAll_1264_);
v___x_1272_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
lean_ctor_set_uint8(v___x_1272_, sizeof(void*)*3, v___x_1269_);
return v___x_1272_;
}
}
}
}
else
{
uint8_t v_badModifier_1278_; 
lean_dec(v_error_x3f_1258_);
v_badModifier_1278_ = lean_ctor_get_uint8(v_s_1257_, sizeof(void*)*3);
if (v_badModifier_1278_ == 0)
{
lean_dec(v_pos_1256_);
v_s_1255_ = v_s_1257_;
goto _start;
}
else
{
lean_object* v_imports_1280_; uint8_t v_isModule_1281_; uint8_t v_isMeta_1282_; uint8_t v_isExported_1283_; uint8_t v_importAll_1284_; lean_object* v___x_1286_; uint8_t v_isShared_1287_; uint8_t v_isSharedCheck_1293_; 
lean_dec_ref(v_input_1254_);
lean_dec_ref(v_p_1253_);
v_imports_1280_ = lean_ctor_get(v_s_1257_, 0);
v_isModule_1281_ = lean_ctor_get_uint8(v_s_1257_, sizeof(void*)*3 + 1);
v_isMeta_1282_ = lean_ctor_get_uint8(v_s_1257_, sizeof(void*)*3 + 2);
v_isExported_1283_ = lean_ctor_get_uint8(v_s_1257_, sizeof(void*)*3 + 3);
v_importAll_1284_ = lean_ctor_get_uint8(v_s_1257_, sizeof(void*)*3 + 4);
v_isSharedCheck_1293_ = !lean_is_exclusive(v_s_1257_);
if (v_isSharedCheck_1293_ == 0)
{
lean_object* v_unused_1294_; lean_object* v_unused_1295_; 
v_unused_1294_ = lean_ctor_get(v_s_1257_, 2);
lean_dec(v_unused_1294_);
v_unused_1295_ = lean_ctor_get(v_s_1257_, 1);
lean_dec(v_unused_1295_);
v___x_1286_ = v_s_1257_;
v_isShared_1287_ = v_isSharedCheck_1293_;
goto v_resetjp_1285_;
}
else
{
lean_inc(v_imports_1280_);
lean_dec(v_s_1257_);
v___x_1286_ = lean_box(0);
v_isShared_1287_ = v_isSharedCheck_1293_;
goto v_resetjp_1285_;
}
v_resetjp_1285_:
{
uint8_t v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1291_; 
v___x_1288_ = 0;
v___x_1289_ = ((lean_object*)(l_Lean_ParseImports_manyImports___closed__1));
if (v_isShared_1287_ == 0)
{
lean_ctor_set(v___x_1286_, 2, v___x_1289_);
lean_ctor_set(v___x_1286_, 1, v_pos_1256_);
v___x_1291_ = v___x_1286_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v_imports_1280_);
lean_ctor_set(v_reuseFailAlloc_1292_, 1, v_pos_1256_);
lean_ctor_set(v_reuseFailAlloc_1292_, 2, v___x_1289_);
lean_ctor_set_uint8(v_reuseFailAlloc_1292_, sizeof(void*)*3 + 1, v_isModule_1281_);
lean_ctor_set_uint8(v_reuseFailAlloc_1292_, sizeof(void*)*3 + 2, v_isMeta_1282_);
lean_ctor_set_uint8(v_reuseFailAlloc_1292_, sizeof(void*)*3 + 3, v_isExported_1283_);
lean_ctor_set_uint8(v_reuseFailAlloc_1292_, sizeof(void*)*3 + 4, v_importAll_1284_);
v___x_1291_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
lean_ctor_set_uint8(v___x_1291_, sizeof(void*)*3, v___x_1288_);
return v___x_1291_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setIsModule___redArg(uint8_t v_isModule_1296_, lean_object* v_s_1297_){
_start:
{
if (v_isModule_1296_ == 0)
{
lean_object* v_imports_1298_; lean_object* v_pos_1299_; uint8_t v_badModifier_1300_; lean_object* v_error_x3f_1301_; uint8_t v_isMeta_1302_; uint8_t v_importAll_1303_; lean_object* v___x_1305_; uint8_t v_isShared_1306_; uint8_t v_isSharedCheck_1311_; 
v_imports_1298_ = lean_ctor_get(v_s_1297_, 0);
v_pos_1299_ = lean_ctor_get(v_s_1297_, 1);
v_badModifier_1300_ = lean_ctor_get_uint8(v_s_1297_, sizeof(void*)*3);
v_error_x3f_1301_ = lean_ctor_get(v_s_1297_, 2);
v_isMeta_1302_ = lean_ctor_get_uint8(v_s_1297_, sizeof(void*)*3 + 2);
v_importAll_1303_ = lean_ctor_get_uint8(v_s_1297_, sizeof(void*)*3 + 4);
v_isSharedCheck_1311_ = !lean_is_exclusive(v_s_1297_);
if (v_isSharedCheck_1311_ == 0)
{
v___x_1305_ = v_s_1297_;
v_isShared_1306_ = v_isSharedCheck_1311_;
goto v_resetjp_1304_;
}
else
{
lean_inc(v_error_x3f_1301_);
lean_inc(v_pos_1299_);
lean_inc(v_imports_1298_);
lean_dec(v_s_1297_);
v___x_1305_ = lean_box(0);
v_isShared_1306_ = v_isSharedCheck_1311_;
goto v_resetjp_1304_;
}
v_resetjp_1304_:
{
uint8_t v___x_1307_; lean_object* v___x_1309_; 
v___x_1307_ = 1;
if (v_isShared_1306_ == 0)
{
v___x_1309_ = v___x_1305_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v_imports_1298_);
lean_ctor_set(v_reuseFailAlloc_1310_, 1, v_pos_1299_);
lean_ctor_set(v_reuseFailAlloc_1310_, 2, v_error_x3f_1301_);
lean_ctor_set_uint8(v_reuseFailAlloc_1310_, sizeof(void*)*3, v_badModifier_1300_);
lean_ctor_set_uint8(v_reuseFailAlloc_1310_, sizeof(void*)*3 + 2, v_isMeta_1302_);
lean_ctor_set_uint8(v_reuseFailAlloc_1310_, sizeof(void*)*3 + 4, v_importAll_1303_);
v___x_1309_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
lean_ctor_set_uint8(v___x_1309_, sizeof(void*)*3 + 1, v_isModule_1296_);
lean_ctor_set_uint8(v___x_1309_, sizeof(void*)*3 + 3, v___x_1307_);
return v___x_1309_;
}
}
}
else
{
lean_object* v_imports_1312_; lean_object* v_pos_1313_; uint8_t v_badModifier_1314_; lean_object* v_error_x3f_1315_; uint8_t v_isMeta_1316_; uint8_t v_importAll_1317_; lean_object* v___x_1319_; uint8_t v_isShared_1320_; uint8_t v_isSharedCheck_1325_; 
v_imports_1312_ = lean_ctor_get(v_s_1297_, 0);
v_pos_1313_ = lean_ctor_get(v_s_1297_, 1);
v_badModifier_1314_ = lean_ctor_get_uint8(v_s_1297_, sizeof(void*)*3);
v_error_x3f_1315_ = lean_ctor_get(v_s_1297_, 2);
v_isMeta_1316_ = lean_ctor_get_uint8(v_s_1297_, sizeof(void*)*3 + 2);
v_importAll_1317_ = lean_ctor_get_uint8(v_s_1297_, sizeof(void*)*3 + 4);
v_isSharedCheck_1325_ = !lean_is_exclusive(v_s_1297_);
if (v_isSharedCheck_1325_ == 0)
{
v___x_1319_ = v_s_1297_;
v_isShared_1320_ = v_isSharedCheck_1325_;
goto v_resetjp_1318_;
}
else
{
lean_inc(v_error_x3f_1315_);
lean_inc(v_pos_1313_);
lean_inc(v_imports_1312_);
lean_dec(v_s_1297_);
v___x_1319_ = lean_box(0);
v_isShared_1320_ = v_isSharedCheck_1325_;
goto v_resetjp_1318_;
}
v_resetjp_1318_:
{
uint8_t v___x_1321_; lean_object* v___x_1323_; 
v___x_1321_ = 0;
if (v_isShared_1320_ == 0)
{
v___x_1323_ = v___x_1319_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v_imports_1312_);
lean_ctor_set(v_reuseFailAlloc_1324_, 1, v_pos_1313_);
lean_ctor_set(v_reuseFailAlloc_1324_, 2, v_error_x3f_1315_);
lean_ctor_set_uint8(v_reuseFailAlloc_1324_, sizeof(void*)*3, v_badModifier_1314_);
lean_ctor_set_uint8(v_reuseFailAlloc_1324_, sizeof(void*)*3 + 2, v_isMeta_1316_);
lean_ctor_set_uint8(v_reuseFailAlloc_1324_, sizeof(void*)*3 + 4, v_importAll_1317_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
lean_ctor_set_uint8(v___x_1323_, sizeof(void*)*3 + 1, v_isModule_1296_);
lean_ctor_set_uint8(v___x_1323_, sizeof(void*)*3 + 3, v___x_1321_);
return v___x_1323_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setIsModule___redArg___boxed(lean_object* v_isModule_1326_, lean_object* v_s_1327_){
_start:
{
uint8_t v_isModule_boxed_1328_; lean_object* v_res_1329_; 
v_isModule_boxed_1328_ = lean_unbox(v_isModule_1326_);
v_res_1329_ = l_Lean_ParseImports_setIsModule___redArg(v_isModule_boxed_1328_, v_s_1327_);
return v_res_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setIsModule(uint8_t v_isModule_1330_, lean_object* v_x_1331_, lean_object* v_s_1332_){
_start:
{
lean_object* v___x_1333_; 
v___x_1333_ = l_Lean_ParseImports_setIsModule___redArg(v_isModule_1330_, v_s_1332_);
return v___x_1333_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setIsModule___boxed(lean_object* v_isModule_1334_, lean_object* v_x_1335_, lean_object* v_s_1336_){
_start:
{
uint8_t v_isModule_boxed_1337_; lean_object* v_res_1338_; 
v_isModule_boxed_1337_ = lean_unbox(v_isModule_1334_);
v_res_1338_ = l_Lean_ParseImports_setIsModule(v_isModule_boxed_1337_, v_x_1335_, v_s_1336_);
lean_dec_ref(v_x_1335_);
return v_res_1338_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setMeta___redArg(lean_object* v_s_1339_){
_start:
{
lean_object* v_imports_1340_; lean_object* v_pos_1341_; uint8_t v_badModifier_1342_; lean_object* v_error_x3f_1343_; uint8_t v_isModule_1344_; uint8_t v_isMeta_1345_; uint8_t v_isExported_1346_; uint8_t v_importAll_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1358_; 
v_imports_1340_ = lean_ctor_get(v_s_1339_, 0);
v_pos_1341_ = lean_ctor_get(v_s_1339_, 1);
v_badModifier_1342_ = lean_ctor_get_uint8(v_s_1339_, sizeof(void*)*3);
v_error_x3f_1343_ = lean_ctor_get(v_s_1339_, 2);
v_isModule_1344_ = lean_ctor_get_uint8(v_s_1339_, sizeof(void*)*3 + 1);
v_isMeta_1345_ = lean_ctor_get_uint8(v_s_1339_, sizeof(void*)*3 + 2);
v_isExported_1346_ = lean_ctor_get_uint8(v_s_1339_, sizeof(void*)*3 + 3);
v_importAll_1347_ = lean_ctor_get_uint8(v_s_1339_, sizeof(void*)*3 + 4);
v_isSharedCheck_1358_ = !lean_is_exclusive(v_s_1339_);
if (v_isSharedCheck_1358_ == 0)
{
v___x_1349_ = v_s_1339_;
v_isShared_1350_ = v_isSharedCheck_1358_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_error_x3f_1343_);
lean_inc(v_pos_1341_);
lean_inc(v_imports_1340_);
lean_dec(v_s_1339_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1358_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
uint8_t v___x_1351_; 
v___x_1351_ = 1;
if (v_isModule_1344_ == 0)
{
lean_object* v___x_1353_; 
if (v_isShared_1350_ == 0)
{
v___x_1353_ = v___x_1349_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_imports_1340_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v_pos_1341_);
lean_ctor_set(v_reuseFailAlloc_1354_, 2, v_error_x3f_1343_);
lean_ctor_set_uint8(v_reuseFailAlloc_1354_, sizeof(void*)*3 + 1, v_isModule_1344_);
lean_ctor_set_uint8(v_reuseFailAlloc_1354_, sizeof(void*)*3 + 2, v_isMeta_1345_);
lean_ctor_set_uint8(v_reuseFailAlloc_1354_, sizeof(void*)*3 + 3, v_isExported_1346_);
lean_ctor_set_uint8(v_reuseFailAlloc_1354_, sizeof(void*)*3 + 4, v_importAll_1347_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
lean_ctor_set_uint8(v___x_1353_, sizeof(void*)*3, v___x_1351_);
return v___x_1353_;
}
}
else
{
lean_object* v___x_1356_; 
if (v_isShared_1350_ == 0)
{
v___x_1356_ = v___x_1349_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1357_; 
v_reuseFailAlloc_1357_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1357_, 0, v_imports_1340_);
lean_ctor_set(v_reuseFailAlloc_1357_, 1, v_pos_1341_);
lean_ctor_set(v_reuseFailAlloc_1357_, 2, v_error_x3f_1343_);
lean_ctor_set_uint8(v_reuseFailAlloc_1357_, sizeof(void*)*3, v_badModifier_1342_);
lean_ctor_set_uint8(v_reuseFailAlloc_1357_, sizeof(void*)*3 + 1, v_isModule_1344_);
lean_ctor_set_uint8(v_reuseFailAlloc_1357_, sizeof(void*)*3 + 3, v_isExported_1346_);
lean_ctor_set_uint8(v_reuseFailAlloc_1357_, sizeof(void*)*3 + 4, v_importAll_1347_);
v___x_1356_ = v_reuseFailAlloc_1357_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
lean_ctor_set_uint8(v___x_1356_, sizeof(void*)*3 + 2, v___x_1351_);
return v___x_1356_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setMeta(lean_object* v_x_1359_, lean_object* v_s_1360_){
_start:
{
lean_object* v___x_1361_; 
v___x_1361_ = l_Lean_ParseImports_setMeta___redArg(v_s_1360_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setMeta___boxed(lean_object* v_x_1362_, lean_object* v_s_1363_){
_start:
{
lean_object* v_res_1364_; 
v_res_1364_ = l_Lean_ParseImports_setMeta(v_x_1362_, v_s_1363_);
lean_dec_ref(v_x_1362_);
return v_res_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setExported___redArg(lean_object* v_s_1365_){
_start:
{
lean_object* v_imports_1366_; lean_object* v_pos_1367_; uint8_t v_badModifier_1368_; lean_object* v_error_x3f_1369_; uint8_t v_isModule_1370_; uint8_t v_isMeta_1371_; uint8_t v_isExported_1372_; uint8_t v_importAll_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1384_; 
v_imports_1366_ = lean_ctor_get(v_s_1365_, 0);
v_pos_1367_ = lean_ctor_get(v_s_1365_, 1);
v_badModifier_1368_ = lean_ctor_get_uint8(v_s_1365_, sizeof(void*)*3);
v_error_x3f_1369_ = lean_ctor_get(v_s_1365_, 2);
v_isModule_1370_ = lean_ctor_get_uint8(v_s_1365_, sizeof(void*)*3 + 1);
v_isMeta_1371_ = lean_ctor_get_uint8(v_s_1365_, sizeof(void*)*3 + 2);
v_isExported_1372_ = lean_ctor_get_uint8(v_s_1365_, sizeof(void*)*3 + 3);
v_importAll_1373_ = lean_ctor_get_uint8(v_s_1365_, sizeof(void*)*3 + 4);
v_isSharedCheck_1384_ = !lean_is_exclusive(v_s_1365_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1375_ = v_s_1365_;
v_isShared_1376_ = v_isSharedCheck_1384_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_error_x3f_1369_);
lean_inc(v_pos_1367_);
lean_inc(v_imports_1366_);
lean_dec(v_s_1365_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1384_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
uint8_t v___x_1377_; 
v___x_1377_ = 1;
if (v_isModule_1370_ == 0)
{
lean_object* v___x_1379_; 
if (v_isShared_1376_ == 0)
{
v___x_1379_ = v___x_1375_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1380_; 
v_reuseFailAlloc_1380_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1380_, 0, v_imports_1366_);
lean_ctor_set(v_reuseFailAlloc_1380_, 1, v_pos_1367_);
lean_ctor_set(v_reuseFailAlloc_1380_, 2, v_error_x3f_1369_);
lean_ctor_set_uint8(v_reuseFailAlloc_1380_, sizeof(void*)*3 + 1, v_isModule_1370_);
lean_ctor_set_uint8(v_reuseFailAlloc_1380_, sizeof(void*)*3 + 2, v_isMeta_1371_);
lean_ctor_set_uint8(v_reuseFailAlloc_1380_, sizeof(void*)*3 + 3, v_isExported_1372_);
lean_ctor_set_uint8(v_reuseFailAlloc_1380_, sizeof(void*)*3 + 4, v_importAll_1373_);
v___x_1379_ = v_reuseFailAlloc_1380_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
lean_ctor_set_uint8(v___x_1379_, sizeof(void*)*3, v___x_1377_);
return v___x_1379_;
}
}
else
{
lean_object* v___x_1382_; 
if (v_isShared_1376_ == 0)
{
v___x_1382_ = v___x_1375_;
goto v_reusejp_1381_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_imports_1366_);
lean_ctor_set(v_reuseFailAlloc_1383_, 1, v_pos_1367_);
lean_ctor_set(v_reuseFailAlloc_1383_, 2, v_error_x3f_1369_);
lean_ctor_set_uint8(v_reuseFailAlloc_1383_, sizeof(void*)*3, v_badModifier_1368_);
lean_ctor_set_uint8(v_reuseFailAlloc_1383_, sizeof(void*)*3 + 1, v_isModule_1370_);
lean_ctor_set_uint8(v_reuseFailAlloc_1383_, sizeof(void*)*3 + 2, v_isMeta_1371_);
lean_ctor_set_uint8(v_reuseFailAlloc_1383_, sizeof(void*)*3 + 4, v_importAll_1373_);
v___x_1382_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1381_;
}
v_reusejp_1381_:
{
lean_ctor_set_uint8(v___x_1382_, sizeof(void*)*3 + 3, v___x_1377_);
return v___x_1382_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setExported(lean_object* v_x_1385_, lean_object* v_s_1386_){
_start:
{
lean_object* v___x_1387_; 
v___x_1387_ = l_Lean_ParseImports_setExported___redArg(v_s_1386_);
return v___x_1387_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setExported___boxed(lean_object* v_x_1388_, lean_object* v_s_1389_){
_start:
{
lean_object* v_res_1390_; 
v_res_1390_ = l_Lean_ParseImports_setExported(v_x_1388_, v_s_1389_);
lean_dec_ref(v_x_1388_);
return v_res_1390_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setImportAll___redArg(lean_object* v_s_1391_){
_start:
{
lean_object* v_imports_1392_; lean_object* v_pos_1393_; uint8_t v_badModifier_1394_; lean_object* v_error_x3f_1395_; uint8_t v_isModule_1396_; uint8_t v_isMeta_1397_; uint8_t v_isExported_1398_; uint8_t v_importAll_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1410_; 
v_imports_1392_ = lean_ctor_get(v_s_1391_, 0);
v_pos_1393_ = lean_ctor_get(v_s_1391_, 1);
v_badModifier_1394_ = lean_ctor_get_uint8(v_s_1391_, sizeof(void*)*3);
v_error_x3f_1395_ = lean_ctor_get(v_s_1391_, 2);
v_isModule_1396_ = lean_ctor_get_uint8(v_s_1391_, sizeof(void*)*3 + 1);
v_isMeta_1397_ = lean_ctor_get_uint8(v_s_1391_, sizeof(void*)*3 + 2);
v_isExported_1398_ = lean_ctor_get_uint8(v_s_1391_, sizeof(void*)*3 + 3);
v_importAll_1399_ = lean_ctor_get_uint8(v_s_1391_, sizeof(void*)*3 + 4);
v_isSharedCheck_1410_ = !lean_is_exclusive(v_s_1391_);
if (v_isSharedCheck_1410_ == 0)
{
v___x_1401_ = v_s_1391_;
v_isShared_1402_ = v_isSharedCheck_1410_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_error_x3f_1395_);
lean_inc(v_pos_1393_);
lean_inc(v_imports_1392_);
lean_dec(v_s_1391_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1410_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
uint8_t v___x_1403_; 
v___x_1403_ = 1;
if (v_isModule_1396_ == 0)
{
lean_object* v___x_1405_; 
if (v_isShared_1402_ == 0)
{
v___x_1405_ = v___x_1401_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1406_; 
v_reuseFailAlloc_1406_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1406_, 0, v_imports_1392_);
lean_ctor_set(v_reuseFailAlloc_1406_, 1, v_pos_1393_);
lean_ctor_set(v_reuseFailAlloc_1406_, 2, v_error_x3f_1395_);
lean_ctor_set_uint8(v_reuseFailAlloc_1406_, sizeof(void*)*3 + 1, v_isModule_1396_);
lean_ctor_set_uint8(v_reuseFailAlloc_1406_, sizeof(void*)*3 + 2, v_isMeta_1397_);
lean_ctor_set_uint8(v_reuseFailAlloc_1406_, sizeof(void*)*3 + 3, v_isExported_1398_);
lean_ctor_set_uint8(v_reuseFailAlloc_1406_, sizeof(void*)*3 + 4, v_importAll_1399_);
v___x_1405_ = v_reuseFailAlloc_1406_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
lean_ctor_set_uint8(v___x_1405_, sizeof(void*)*3, v___x_1403_);
return v___x_1405_;
}
}
else
{
lean_object* v___x_1408_; 
if (v_isShared_1402_ == 0)
{
v___x_1408_ = v___x_1401_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v_imports_1392_);
lean_ctor_set(v_reuseFailAlloc_1409_, 1, v_pos_1393_);
lean_ctor_set(v_reuseFailAlloc_1409_, 2, v_error_x3f_1395_);
lean_ctor_set_uint8(v_reuseFailAlloc_1409_, sizeof(void*)*3, v_badModifier_1394_);
lean_ctor_set_uint8(v_reuseFailAlloc_1409_, sizeof(void*)*3 + 1, v_isModule_1396_);
lean_ctor_set_uint8(v_reuseFailAlloc_1409_, sizeof(void*)*3 + 2, v_isMeta_1397_);
lean_ctor_set_uint8(v_reuseFailAlloc_1409_, sizeof(void*)*3 + 3, v_isExported_1398_);
v___x_1408_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
lean_ctor_set_uint8(v___x_1408_, sizeof(void*)*3 + 4, v___x_1403_);
return v___x_1408_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setImportAll(lean_object* v_x_1411_, lean_object* v_s_1412_){
_start:
{
lean_object* v___x_1413_; 
v___x_1413_ = l_Lean_ParseImports_setImportAll___redArg(v_s_1412_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_setImportAll___boxed(lean_object* v_x_1414_, lean_object* v_s_1415_){
_start:
{
lean_object* v_res_1416_; 
v_res_1416_ = l_Lean_ParseImports_setImportAll(v_x_1414_, v_s_1415_);
lean_dec_ref(v_x_1414_);
return v_res_1416_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1(lean_object* v_k_1420_, lean_object* v_input_1421_, lean_object* v_s_1422_, lean_object* v_i_1423_, lean_object* v_j_1424_){
_start:
{
uint8_t v___x_1425_; 
v___x_1425_ = lean_string_utf8_at_end(v_k_1420_, v_i_1423_);
if (v___x_1425_ == 0)
{
uint8_t v___x_1426_; lean_object* v_s_1428_; uint8_t v___x_1434_; 
v___x_1426_ = 1;
v___x_1434_ = lean_string_utf8_at_end(v_input_1421_, v_j_1424_);
if (v___x_1434_ == 0)
{
uint32_t v_curr_u2081_1435_; uint32_t v_curr_u2082_1436_; uint8_t v___x_1437_; 
v_curr_u2081_1435_ = lean_string_utf8_get_fast(v_k_1420_, v_i_1423_);
v_curr_u2082_1436_ = lean_string_utf8_get_fast(v_input_1421_, v_j_1424_);
v___x_1437_ = lean_uint32_dec_eq(v_curr_u2081_1435_, v_curr_u2082_1436_);
if (v___x_1437_ == 0)
{
lean_dec(v_j_1424_);
lean_dec(v_i_1423_);
v_s_1428_ = v_s_1422_;
goto v___jp_1427_;
}
else
{
lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1438_ = lean_string_utf8_next_fast(v_k_1420_, v_i_1423_);
lean_dec(v_i_1423_);
v___x_1439_ = lean_string_utf8_next_fast(v_input_1421_, v_j_1424_);
lean_dec(v_j_1424_);
v_i_1423_ = v___x_1438_;
v_j_1424_ = v___x_1439_;
goto _start;
}
}
else
{
lean_dec(v_j_1424_);
lean_dec(v_i_1423_);
v_s_1428_ = v_s_1422_;
goto v___jp_1427_;
}
v___jp_1427_:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1429_ = ((lean_object*)(l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1___closed__1));
v___x_1430_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_1430_, 0, v___x_1429_);
lean_ctor_set_uint8(v___x_1430_, sizeof(void*)*1, v___x_1425_);
lean_ctor_set_uint8(v___x_1430_, sizeof(void*)*1 + 1, v___x_1426_);
lean_ctor_set_uint8(v___x_1430_, sizeof(void*)*1 + 2, v___x_1426_);
v___x_1431_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_1431_, 0, v___x_1429_);
lean_ctor_set_uint8(v___x_1431_, sizeof(void*)*1, v___x_1425_);
lean_ctor_set_uint8(v___x_1431_, sizeof(void*)*1 + 1, v___x_1426_);
lean_ctor_set_uint8(v___x_1431_, sizeof(void*)*1 + 2, v___x_1425_);
v___x_1432_ = l_Lean_ParseImports_State_pushImport(v___x_1431_, v_s_1428_);
v___x_1433_ = l_Lean_ParseImports_State_pushImport(v___x_1430_, v___x_1432_);
return v___x_1433_;
}
}
else
{
lean_object* v_imports_1441_; uint8_t v_badModifier_1442_; lean_object* v_error_x3f_1443_; uint8_t v_isModule_1444_; uint8_t v_isMeta_1445_; uint8_t v_isExported_1446_; uint8_t v_importAll_1447_; lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1455_; 
lean_dec(v_i_1423_);
v_imports_1441_ = lean_ctor_get(v_s_1422_, 0);
v_badModifier_1442_ = lean_ctor_get_uint8(v_s_1422_, sizeof(void*)*3);
v_error_x3f_1443_ = lean_ctor_get(v_s_1422_, 2);
v_isModule_1444_ = lean_ctor_get_uint8(v_s_1422_, sizeof(void*)*3 + 1);
v_isMeta_1445_ = lean_ctor_get_uint8(v_s_1422_, sizeof(void*)*3 + 2);
v_isExported_1446_ = lean_ctor_get_uint8(v_s_1422_, sizeof(void*)*3 + 3);
v_importAll_1447_ = lean_ctor_get_uint8(v_s_1422_, sizeof(void*)*3 + 4);
v_isSharedCheck_1455_ = !lean_is_exclusive(v_s_1422_);
if (v_isSharedCheck_1455_ == 0)
{
lean_object* v_unused_1456_; 
v_unused_1456_ = lean_ctor_get(v_s_1422_, 1);
lean_dec(v_unused_1456_);
v___x_1449_ = v_s_1422_;
v_isShared_1450_ = v_isSharedCheck_1455_;
goto v_resetjp_1448_;
}
else
{
lean_inc(v_error_x3f_1443_);
lean_inc(v_imports_1441_);
lean_dec(v_s_1422_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1455_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
lean_object* v___x_1452_; 
if (v_isShared_1450_ == 0)
{
lean_ctor_set(v___x_1449_, 1, v_j_1424_);
v___x_1452_ = v___x_1449_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1454_; 
v_reuseFailAlloc_1454_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1454_, 0, v_imports_1441_);
lean_ctor_set(v_reuseFailAlloc_1454_, 1, v_j_1424_);
lean_ctor_set(v_reuseFailAlloc_1454_, 2, v_error_x3f_1443_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*3, v_badModifier_1442_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*3 + 1, v_isModule_1444_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*3 + 2, v_isMeta_1445_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*3 + 3, v_isExported_1446_);
lean_ctor_set_uint8(v_reuseFailAlloc_1454_, sizeof(void*)*3 + 4, v_importAll_1447_);
v___x_1452_ = v_reuseFailAlloc_1454_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
lean_object* v___x_1453_; 
v___x_1453_ = l_Lean_ParseImports_whitespace(v_input_1421_, v___x_1452_);
return v___x_1453_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1___boxed(lean_object* v_k_1457_, lean_object* v_input_1458_, lean_object* v_s_1459_, lean_object* v_i_1460_, lean_object* v_j_1461_){
_start:
{
lean_object* v_res_1462_; 
v_res_1462_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1(v_k_1457_, v_input_1458_, v_s_1459_, v_i_1460_, v_j_1461_);
lean_dec_ref(v_input_1458_);
lean_dec_ref(v_k_1457_);
return v_res_1462_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5(lean_object* v_k_1466_, lean_object* v_input_1467_, lean_object* v_s_1468_, lean_object* v_i_1469_, lean_object* v_j_1470_){
_start:
{
lean_object* v_s_1472_; uint8_t v___x_1489_; 
v___x_1489_ = lean_string_utf8_at_end(v_k_1466_, v_i_1469_);
if (v___x_1489_ == 0)
{
uint8_t v___x_1490_; 
v___x_1490_ = lean_string_utf8_at_end(v_input_1467_, v_j_1470_);
if (v___x_1490_ == 0)
{
uint32_t v_curr_u2081_1491_; uint32_t v_curr_u2082_1492_; uint8_t v___x_1493_; 
v_curr_u2081_1491_ = lean_string_utf8_get_fast(v_k_1466_, v_i_1469_);
v_curr_u2082_1492_ = lean_string_utf8_get_fast(v_input_1467_, v_j_1470_);
v___x_1493_ = lean_uint32_dec_eq(v_curr_u2081_1491_, v_curr_u2082_1492_);
if (v___x_1493_ == 0)
{
lean_dec(v_j_1470_);
lean_dec(v_i_1469_);
v_s_1472_ = v_s_1468_;
goto v___jp_1471_;
}
else
{
lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1494_ = lean_string_utf8_next_fast(v_k_1466_, v_i_1469_);
lean_dec(v_i_1469_);
v___x_1495_ = lean_string_utf8_next_fast(v_input_1467_, v_j_1470_);
lean_dec(v_j_1470_);
v_i_1469_ = v___x_1494_;
v_j_1470_ = v___x_1495_;
goto _start;
}
}
else
{
lean_dec(v_j_1470_);
lean_dec(v_i_1469_);
v_s_1472_ = v_s_1468_;
goto v___jp_1471_;
}
}
else
{
lean_object* v_imports_1497_; uint8_t v_badModifier_1498_; lean_object* v_error_x3f_1499_; uint8_t v_isModule_1500_; uint8_t v_isMeta_1501_; uint8_t v_isExported_1502_; uint8_t v_importAll_1503_; lean_object* v___x_1505_; uint8_t v_isShared_1506_; uint8_t v_isSharedCheck_1511_; 
lean_dec(v_i_1469_);
v_imports_1497_ = lean_ctor_get(v_s_1468_, 0);
v_badModifier_1498_ = lean_ctor_get_uint8(v_s_1468_, sizeof(void*)*3);
v_error_x3f_1499_ = lean_ctor_get(v_s_1468_, 2);
v_isModule_1500_ = lean_ctor_get_uint8(v_s_1468_, sizeof(void*)*3 + 1);
v_isMeta_1501_ = lean_ctor_get_uint8(v_s_1468_, sizeof(void*)*3 + 2);
v_isExported_1502_ = lean_ctor_get_uint8(v_s_1468_, sizeof(void*)*3 + 3);
v_importAll_1503_ = lean_ctor_get_uint8(v_s_1468_, sizeof(void*)*3 + 4);
v_isSharedCheck_1511_ = !lean_is_exclusive(v_s_1468_);
if (v_isSharedCheck_1511_ == 0)
{
lean_object* v_unused_1512_; 
v_unused_1512_ = lean_ctor_get(v_s_1468_, 1);
lean_dec(v_unused_1512_);
v___x_1505_ = v_s_1468_;
v_isShared_1506_ = v_isSharedCheck_1511_;
goto v_resetjp_1504_;
}
else
{
lean_inc(v_error_x3f_1499_);
lean_inc(v_imports_1497_);
lean_dec(v_s_1468_);
v___x_1505_ = lean_box(0);
v_isShared_1506_ = v_isSharedCheck_1511_;
goto v_resetjp_1504_;
}
v_resetjp_1504_:
{
lean_object* v___x_1508_; 
if (v_isShared_1506_ == 0)
{
lean_ctor_set(v___x_1505_, 1, v_j_1470_);
v___x_1508_ = v___x_1505_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v_imports_1497_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v_j_1470_);
lean_ctor_set(v_reuseFailAlloc_1510_, 2, v_error_x3f_1499_);
lean_ctor_set_uint8(v_reuseFailAlloc_1510_, sizeof(void*)*3, v_badModifier_1498_);
lean_ctor_set_uint8(v_reuseFailAlloc_1510_, sizeof(void*)*3 + 1, v_isModule_1500_);
lean_ctor_set_uint8(v_reuseFailAlloc_1510_, sizeof(void*)*3 + 2, v_isMeta_1501_);
lean_ctor_set_uint8(v_reuseFailAlloc_1510_, sizeof(void*)*3 + 3, v_isExported_1502_);
lean_ctor_set_uint8(v_reuseFailAlloc_1510_, sizeof(void*)*3 + 4, v_importAll_1503_);
v___x_1508_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
lean_object* v___x_1509_; 
v___x_1509_ = l_Lean_ParseImports_whitespace(v_input_1467_, v___x_1508_);
return v___x_1509_;
}
}
}
v___jp_1471_:
{
lean_object* v_imports_1473_; lean_object* v_pos_1474_; uint8_t v_badModifier_1475_; uint8_t v_isModule_1476_; uint8_t v_isMeta_1477_; uint8_t v_isExported_1478_; uint8_t v_importAll_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1487_; 
v_imports_1473_ = lean_ctor_get(v_s_1472_, 0);
v_pos_1474_ = lean_ctor_get(v_s_1472_, 1);
v_badModifier_1475_ = lean_ctor_get_uint8(v_s_1472_, sizeof(void*)*3);
v_isModule_1476_ = lean_ctor_get_uint8(v_s_1472_, sizeof(void*)*3 + 1);
v_isMeta_1477_ = lean_ctor_get_uint8(v_s_1472_, sizeof(void*)*3 + 2);
v_isExported_1478_ = lean_ctor_get_uint8(v_s_1472_, sizeof(void*)*3 + 3);
v_importAll_1479_ = lean_ctor_get_uint8(v_s_1472_, sizeof(void*)*3 + 4);
v_isSharedCheck_1487_ = !lean_is_exclusive(v_s_1472_);
if (v_isSharedCheck_1487_ == 0)
{
lean_object* v_unused_1488_; 
v_unused_1488_ = lean_ctor_get(v_s_1472_, 2);
lean_dec(v_unused_1488_);
v___x_1481_ = v_s_1472_;
v_isShared_1482_ = v_isSharedCheck_1487_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_pos_1474_);
lean_inc(v_imports_1473_);
lean_dec(v_s_1472_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1487_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___x_1483_; lean_object* v___x_1485_; 
v___x_1483_ = ((lean_object*)(l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5___closed__1));
if (v_isShared_1482_ == 0)
{
lean_ctor_set(v___x_1481_, 2, v___x_1483_);
v___x_1485_ = v___x_1481_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v_imports_1473_);
lean_ctor_set(v_reuseFailAlloc_1486_, 1, v_pos_1474_);
lean_ctor_set(v_reuseFailAlloc_1486_, 2, v___x_1483_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3, v_badModifier_1475_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 1, v_isModule_1476_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 2, v_isMeta_1477_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 3, v_isExported_1478_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*3 + 4, v_importAll_1479_);
v___x_1485_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
return v___x_1485_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5___boxed(lean_object* v_k_1513_, lean_object* v_input_1514_, lean_object* v_s_1515_, lean_object* v_i_1516_, lean_object* v_j_1517_){
_start:
{
lean_object* v_res_1518_; 
v_res_1518_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5(v_k_1513_, v_input_1514_, v_s_1515_, v_i_1516_, v_j_1517_);
lean_dec_ref(v_input_1514_);
lean_dec_ref(v_k_1513_);
return v_res_1518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__2(lean_object* v_k_1519_, lean_object* v_input_1520_, lean_object* v_s_1521_, lean_object* v_i_1522_, lean_object* v_j_1523_){
_start:
{
uint8_t v___x_1524_; 
v___x_1524_ = lean_string_utf8_at_end(v_k_1519_, v_i_1522_);
if (v___x_1524_ == 0)
{
uint8_t v___x_1525_; 
v___x_1525_ = lean_string_utf8_at_end(v_input_1520_, v_j_1523_);
if (v___x_1525_ == 0)
{
uint32_t v_curr_u2081_1526_; uint32_t v_curr_u2082_1527_; uint8_t v___x_1528_; 
v_curr_u2081_1526_ = lean_string_utf8_get_fast(v_k_1519_, v_i_1522_);
v_curr_u2082_1527_ = lean_string_utf8_get_fast(v_input_1520_, v_j_1523_);
v___x_1528_ = lean_uint32_dec_eq(v_curr_u2081_1526_, v_curr_u2082_1527_);
if (v___x_1528_ == 0)
{
lean_dec(v_j_1523_);
lean_dec(v_i_1522_);
return v_s_1521_;
}
else
{
lean_object* v___x_1529_; lean_object* v___x_1530_; 
v___x_1529_ = lean_string_utf8_next_fast(v_k_1519_, v_i_1522_);
lean_dec(v_i_1522_);
v___x_1530_ = lean_string_utf8_next_fast(v_input_1520_, v_j_1523_);
lean_dec(v_j_1523_);
v_i_1522_ = v___x_1529_;
v_j_1523_ = v___x_1530_;
goto _start;
}
}
else
{
lean_dec(v_j_1523_);
lean_dec(v_i_1522_);
return v_s_1521_;
}
}
else
{
lean_object* v_imports_1532_; uint8_t v_badModifier_1533_; lean_object* v_error_x3f_1534_; uint8_t v_isModule_1535_; uint8_t v_isMeta_1536_; uint8_t v_isExported_1537_; uint8_t v_importAll_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1547_; 
lean_dec(v_i_1522_);
v_imports_1532_ = lean_ctor_get(v_s_1521_, 0);
v_badModifier_1533_ = lean_ctor_get_uint8(v_s_1521_, sizeof(void*)*3);
v_error_x3f_1534_ = lean_ctor_get(v_s_1521_, 2);
v_isModule_1535_ = lean_ctor_get_uint8(v_s_1521_, sizeof(void*)*3 + 1);
v_isMeta_1536_ = lean_ctor_get_uint8(v_s_1521_, sizeof(void*)*3 + 2);
v_isExported_1537_ = lean_ctor_get_uint8(v_s_1521_, sizeof(void*)*3 + 3);
v_importAll_1538_ = lean_ctor_get_uint8(v_s_1521_, sizeof(void*)*3 + 4);
v_isSharedCheck_1547_ = !lean_is_exclusive(v_s_1521_);
if (v_isSharedCheck_1547_ == 0)
{
lean_object* v_unused_1548_; 
v_unused_1548_ = lean_ctor_get(v_s_1521_, 1);
lean_dec(v_unused_1548_);
v___x_1540_ = v_s_1521_;
v_isShared_1541_ = v_isSharedCheck_1547_;
goto v_resetjp_1539_;
}
else
{
lean_inc(v_error_x3f_1534_);
lean_inc(v_imports_1532_);
lean_dec(v_s_1521_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1547_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v___x_1543_; 
if (v_isShared_1541_ == 0)
{
lean_ctor_set(v___x_1540_, 1, v_j_1523_);
v___x_1543_ = v___x_1540_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1546_; 
v_reuseFailAlloc_1546_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1546_, 0, v_imports_1532_);
lean_ctor_set(v_reuseFailAlloc_1546_, 1, v_j_1523_);
lean_ctor_set(v_reuseFailAlloc_1546_, 2, v_error_x3f_1534_);
lean_ctor_set_uint8(v_reuseFailAlloc_1546_, sizeof(void*)*3, v_badModifier_1533_);
lean_ctor_set_uint8(v_reuseFailAlloc_1546_, sizeof(void*)*3 + 1, v_isModule_1535_);
lean_ctor_set_uint8(v_reuseFailAlloc_1546_, sizeof(void*)*3 + 2, v_isMeta_1536_);
lean_ctor_set_uint8(v_reuseFailAlloc_1546_, sizeof(void*)*3 + 3, v_isExported_1537_);
lean_ctor_set_uint8(v_reuseFailAlloc_1546_, sizeof(void*)*3 + 4, v_importAll_1538_);
v___x_1543_ = v_reuseFailAlloc_1546_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
lean_object* v___x_1544_; lean_object* v___x_1545_; 
v___x_1544_ = l_Lean_ParseImports_whitespace(v_input_1520_, v___x_1543_);
v___x_1545_ = l_Lean_ParseImports_setImportAll___redArg(v___x_1544_);
return v___x_1545_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__2___boxed(lean_object* v_k_1549_, lean_object* v_input_1550_, lean_object* v_s_1551_, lean_object* v_i_1552_, lean_object* v_j_1553_){
_start:
{
lean_object* v_res_1554_; 
v_res_1554_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__2(v_k_1549_, v_input_1550_, v_s_1551_, v_i_1552_, v_j_1553_);
lean_dec_ref(v_input_1550_);
lean_dec_ref(v_k_1549_);
return v_res_1554_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__3(lean_object* v_k_1555_, lean_object* v_input_1556_, lean_object* v_s_1557_, lean_object* v_i_1558_, lean_object* v_j_1559_){
_start:
{
uint8_t v___x_1560_; 
v___x_1560_ = lean_string_utf8_at_end(v_k_1555_, v_i_1558_);
if (v___x_1560_ == 0)
{
uint8_t v___x_1561_; 
v___x_1561_ = lean_string_utf8_at_end(v_input_1556_, v_j_1559_);
if (v___x_1561_ == 0)
{
uint32_t v_curr_u2081_1562_; uint32_t v_curr_u2082_1563_; uint8_t v___x_1564_; 
v_curr_u2081_1562_ = lean_string_utf8_get_fast(v_k_1555_, v_i_1558_);
v_curr_u2082_1563_ = lean_string_utf8_get_fast(v_input_1556_, v_j_1559_);
v___x_1564_ = lean_uint32_dec_eq(v_curr_u2081_1562_, v_curr_u2082_1563_);
if (v___x_1564_ == 0)
{
lean_dec(v_j_1559_);
lean_dec(v_i_1558_);
return v_s_1557_;
}
else
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1565_ = lean_string_utf8_next_fast(v_k_1555_, v_i_1558_);
lean_dec(v_i_1558_);
v___x_1566_ = lean_string_utf8_next_fast(v_input_1556_, v_j_1559_);
lean_dec(v_j_1559_);
v_i_1558_ = v___x_1565_;
v_j_1559_ = v___x_1566_;
goto _start;
}
}
else
{
lean_dec(v_j_1559_);
lean_dec(v_i_1558_);
return v_s_1557_;
}
}
else
{
lean_object* v_imports_1568_; uint8_t v_badModifier_1569_; lean_object* v_error_x3f_1570_; uint8_t v_isModule_1571_; uint8_t v_isMeta_1572_; uint8_t v_isExported_1573_; uint8_t v_importAll_1574_; lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1583_; 
lean_dec(v_i_1558_);
v_imports_1568_ = lean_ctor_get(v_s_1557_, 0);
v_badModifier_1569_ = lean_ctor_get_uint8(v_s_1557_, sizeof(void*)*3);
v_error_x3f_1570_ = lean_ctor_get(v_s_1557_, 2);
v_isModule_1571_ = lean_ctor_get_uint8(v_s_1557_, sizeof(void*)*3 + 1);
v_isMeta_1572_ = lean_ctor_get_uint8(v_s_1557_, sizeof(void*)*3 + 2);
v_isExported_1573_ = lean_ctor_get_uint8(v_s_1557_, sizeof(void*)*3 + 3);
v_importAll_1574_ = lean_ctor_get_uint8(v_s_1557_, sizeof(void*)*3 + 4);
v_isSharedCheck_1583_ = !lean_is_exclusive(v_s_1557_);
if (v_isSharedCheck_1583_ == 0)
{
lean_object* v_unused_1584_; 
v_unused_1584_ = lean_ctor_get(v_s_1557_, 1);
lean_dec(v_unused_1584_);
v___x_1576_ = v_s_1557_;
v_isShared_1577_ = v_isSharedCheck_1583_;
goto v_resetjp_1575_;
}
else
{
lean_inc(v_error_x3f_1570_);
lean_inc(v_imports_1568_);
lean_dec(v_s_1557_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1583_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
lean_object* v___x_1579_; 
if (v_isShared_1577_ == 0)
{
lean_ctor_set(v___x_1576_, 1, v_j_1559_);
v___x_1579_ = v___x_1576_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v_imports_1568_);
lean_ctor_set(v_reuseFailAlloc_1582_, 1, v_j_1559_);
lean_ctor_set(v_reuseFailAlloc_1582_, 2, v_error_x3f_1570_);
lean_ctor_set_uint8(v_reuseFailAlloc_1582_, sizeof(void*)*3, v_badModifier_1569_);
lean_ctor_set_uint8(v_reuseFailAlloc_1582_, sizeof(void*)*3 + 1, v_isModule_1571_);
lean_ctor_set_uint8(v_reuseFailAlloc_1582_, sizeof(void*)*3 + 2, v_isMeta_1572_);
lean_ctor_set_uint8(v_reuseFailAlloc_1582_, sizeof(void*)*3 + 3, v_isExported_1573_);
lean_ctor_set_uint8(v_reuseFailAlloc_1582_, sizeof(void*)*3 + 4, v_importAll_1574_);
v___x_1579_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1580_ = l_Lean_ParseImports_whitespace(v_input_1556_, v___x_1579_);
v___x_1581_ = l_Lean_ParseImports_setExported___redArg(v___x_1580_);
return v___x_1581_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__3___boxed(lean_object* v_k_1585_, lean_object* v_input_1586_, lean_object* v_s_1587_, lean_object* v_i_1588_, lean_object* v_j_1589_){
_start:
{
lean_object* v_res_1590_; 
v_res_1590_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__3(v_k_1585_, v_input_1586_, v_s_1587_, v_i_1588_, v_j_1589_);
lean_dec_ref(v_input_1586_);
lean_dec_ref(v_k_1585_);
return v_res_1590_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__4(lean_object* v_k_1591_, lean_object* v_input_1592_, lean_object* v_s_1593_, lean_object* v_i_1594_, lean_object* v_j_1595_){
_start:
{
uint8_t v___x_1596_; 
v___x_1596_ = lean_string_utf8_at_end(v_k_1591_, v_i_1594_);
if (v___x_1596_ == 0)
{
uint8_t v___x_1597_; 
v___x_1597_ = lean_string_utf8_at_end(v_input_1592_, v_j_1595_);
if (v___x_1597_ == 0)
{
uint32_t v_curr_u2081_1598_; uint32_t v_curr_u2082_1599_; uint8_t v___x_1600_; 
v_curr_u2081_1598_ = lean_string_utf8_get_fast(v_k_1591_, v_i_1594_);
v_curr_u2082_1599_ = lean_string_utf8_get_fast(v_input_1592_, v_j_1595_);
v___x_1600_ = lean_uint32_dec_eq(v_curr_u2081_1598_, v_curr_u2082_1599_);
if (v___x_1600_ == 0)
{
lean_dec(v_j_1595_);
lean_dec(v_i_1594_);
return v_s_1593_;
}
else
{
lean_object* v___x_1601_; lean_object* v___x_1602_; 
v___x_1601_ = lean_string_utf8_next_fast(v_k_1591_, v_i_1594_);
lean_dec(v_i_1594_);
v___x_1602_ = lean_string_utf8_next_fast(v_input_1592_, v_j_1595_);
lean_dec(v_j_1595_);
v_i_1594_ = v___x_1601_;
v_j_1595_ = v___x_1602_;
goto _start;
}
}
else
{
lean_dec(v_j_1595_);
lean_dec(v_i_1594_);
return v_s_1593_;
}
}
else
{
lean_object* v_imports_1604_; uint8_t v_badModifier_1605_; lean_object* v_error_x3f_1606_; uint8_t v_isModule_1607_; uint8_t v_isMeta_1608_; uint8_t v_isExported_1609_; uint8_t v_importAll_1610_; lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1619_; 
lean_dec(v_i_1594_);
v_imports_1604_ = lean_ctor_get(v_s_1593_, 0);
v_badModifier_1605_ = lean_ctor_get_uint8(v_s_1593_, sizeof(void*)*3);
v_error_x3f_1606_ = lean_ctor_get(v_s_1593_, 2);
v_isModule_1607_ = lean_ctor_get_uint8(v_s_1593_, sizeof(void*)*3 + 1);
v_isMeta_1608_ = lean_ctor_get_uint8(v_s_1593_, sizeof(void*)*3 + 2);
v_isExported_1609_ = lean_ctor_get_uint8(v_s_1593_, sizeof(void*)*3 + 3);
v_importAll_1610_ = lean_ctor_get_uint8(v_s_1593_, sizeof(void*)*3 + 4);
v_isSharedCheck_1619_ = !lean_is_exclusive(v_s_1593_);
if (v_isSharedCheck_1619_ == 0)
{
lean_object* v_unused_1620_; 
v_unused_1620_ = lean_ctor_get(v_s_1593_, 1);
lean_dec(v_unused_1620_);
v___x_1612_ = v_s_1593_;
v_isShared_1613_ = v_isSharedCheck_1619_;
goto v_resetjp_1611_;
}
else
{
lean_inc(v_error_x3f_1606_);
lean_inc(v_imports_1604_);
lean_dec(v_s_1593_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1619_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1615_; 
if (v_isShared_1613_ == 0)
{
lean_ctor_set(v___x_1612_, 1, v_j_1595_);
v___x_1615_ = v___x_1612_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v_imports_1604_);
lean_ctor_set(v_reuseFailAlloc_1618_, 1, v_j_1595_);
lean_ctor_set(v_reuseFailAlloc_1618_, 2, v_error_x3f_1606_);
lean_ctor_set_uint8(v_reuseFailAlloc_1618_, sizeof(void*)*3, v_badModifier_1605_);
lean_ctor_set_uint8(v_reuseFailAlloc_1618_, sizeof(void*)*3 + 1, v_isModule_1607_);
lean_ctor_set_uint8(v_reuseFailAlloc_1618_, sizeof(void*)*3 + 2, v_isMeta_1608_);
lean_ctor_set_uint8(v_reuseFailAlloc_1618_, sizeof(void*)*3 + 3, v_isExported_1609_);
lean_ctor_set_uint8(v_reuseFailAlloc_1618_, sizeof(void*)*3 + 4, v_importAll_1610_);
v___x_1615_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; 
v___x_1616_ = l_Lean_ParseImports_whitespace(v_input_1592_, v___x_1615_);
v___x_1617_ = l_Lean_ParseImports_setMeta___redArg(v___x_1616_);
return v___x_1617_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__4___boxed(lean_object* v_k_1621_, lean_object* v_input_1622_, lean_object* v_s_1623_, lean_object* v_i_1624_, lean_object* v_j_1625_){
_start:
{
lean_object* v_res_1626_; 
v_res_1626_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__4(v_k_1621_, v_input_1622_, v_s_1623_, v_i_1624_, v_j_1625_);
lean_dec_ref(v_input_1622_);
lean_dec_ref(v_k_1621_);
return v_res_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6(lean_object* v_input_1631_, lean_object* v_s_1632_){
_start:
{
lean_object* v_pos_1633_; lean_object* v___y_1635_; lean_object* v_imports_1636_; lean_object* v_pos_1637_; uint8_t v_isModule_1638_; uint8_t v_isMeta_1639_; uint8_t v_isExported_1640_; uint8_t v_importAll_1641_; lean_object* v_imports_1647_; uint8_t v_badModifier_1648_; lean_object* v_error_x3f_1649_; uint8_t v_isModule_1650_; uint8_t v_isMeta_1651_; uint8_t v_isExported_1652_; uint8_t v_importAll_1653_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v_error_x3f_1658_; 
v_pos_1633_ = lean_ctor_get(v_s_1632_, 1);
lean_inc_n(v_pos_1633_, 2);
v___x_1655_ = ((lean_object*)(l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__0));
v___x_1656_ = lean_unsigned_to_nat(0u);
v___x_1657_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__3(v___x_1655_, v_input_1631_, v_s_1632_, v___x_1656_, v_pos_1633_);
v_error_x3f_1658_ = lean_ctor_get(v___x_1657_, 2);
if (lean_obj_tag(v_error_x3f_1658_) == 1)
{
lean_object* v_imports_1659_; uint8_t v_badModifier_1660_; uint8_t v_isModule_1661_; uint8_t v_isMeta_1662_; uint8_t v_isExported_1663_; uint8_t v_importAll_1664_; 
lean_inc_ref(v_error_x3f_1658_);
lean_dec_ref(v_input_1631_);
v_imports_1659_ = lean_ctor_get(v___x_1657_, 0);
lean_inc_ref(v_imports_1659_);
v_badModifier_1660_ = lean_ctor_get_uint8(v___x_1657_, sizeof(void*)*3);
v_isModule_1661_ = lean_ctor_get_uint8(v___x_1657_, sizeof(void*)*3 + 1);
v_isMeta_1662_ = lean_ctor_get_uint8(v___x_1657_, sizeof(void*)*3 + 2);
v_isExported_1663_ = lean_ctor_get_uint8(v___x_1657_, sizeof(void*)*3 + 3);
v_importAll_1664_ = lean_ctor_get_uint8(v___x_1657_, sizeof(void*)*3 + 4);
lean_dec_ref(v___x_1657_);
v_imports_1647_ = v_imports_1659_;
v_badModifier_1648_ = v_badModifier_1660_;
v_error_x3f_1649_ = v_error_x3f_1658_;
v_isModule_1650_ = v_isModule_1661_;
v_isMeta_1651_ = v_isMeta_1662_;
v_isExported_1652_ = v_isExported_1663_;
v_importAll_1653_ = v_importAll_1664_;
goto v___jp_1646_;
}
else
{
lean_object* v_pos_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v_error_x3f_1668_; 
v_pos_1665_ = lean_ctor_get(v___x_1657_, 1);
lean_inc(v_pos_1665_);
v___x_1666_ = ((lean_object*)(l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__1));
v___x_1667_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__4(v___x_1666_, v_input_1631_, v___x_1657_, v___x_1656_, v_pos_1665_);
v_error_x3f_1668_ = lean_ctor_get(v___x_1667_, 2);
if (lean_obj_tag(v_error_x3f_1668_) == 1)
{
lean_object* v_imports_1669_; uint8_t v_badModifier_1670_; uint8_t v_isModule_1671_; uint8_t v_isMeta_1672_; uint8_t v_isExported_1673_; uint8_t v_importAll_1674_; 
lean_inc_ref(v_error_x3f_1668_);
lean_dec_ref(v_input_1631_);
v_imports_1669_ = lean_ctor_get(v___x_1667_, 0);
lean_inc_ref(v_imports_1669_);
v_badModifier_1670_ = lean_ctor_get_uint8(v___x_1667_, sizeof(void*)*3);
v_isModule_1671_ = lean_ctor_get_uint8(v___x_1667_, sizeof(void*)*3 + 1);
v_isMeta_1672_ = lean_ctor_get_uint8(v___x_1667_, sizeof(void*)*3 + 2);
v_isExported_1673_ = lean_ctor_get_uint8(v___x_1667_, sizeof(void*)*3 + 3);
v_importAll_1674_ = lean_ctor_get_uint8(v___x_1667_, sizeof(void*)*3 + 4);
lean_dec_ref(v___x_1667_);
v_imports_1647_ = v_imports_1669_;
v_badModifier_1648_ = v_badModifier_1670_;
v_error_x3f_1649_ = v_error_x3f_1668_;
v_isModule_1650_ = v_isModule_1671_;
v_isMeta_1651_ = v_isMeta_1672_;
v_isExported_1652_ = v_isExported_1673_;
v_importAll_1653_ = v_importAll_1674_;
goto v___jp_1646_;
}
else
{
lean_object* v_pos_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v_error_x3f_1678_; 
v_pos_1675_ = lean_ctor_get(v___x_1667_, 1);
lean_inc(v_pos_1675_);
v___x_1676_ = ((lean_object*)(l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__2));
v___x_1677_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__5(v___x_1676_, v_input_1631_, v___x_1667_, v___x_1656_, v_pos_1675_);
v_error_x3f_1678_ = lean_ctor_get(v___x_1677_, 2);
if (lean_obj_tag(v_error_x3f_1678_) == 1)
{
lean_object* v_imports_1679_; uint8_t v_badModifier_1680_; uint8_t v_isModule_1681_; uint8_t v_isMeta_1682_; uint8_t v_isExported_1683_; uint8_t v_importAll_1684_; 
lean_inc_ref(v_error_x3f_1678_);
lean_dec_ref(v_input_1631_);
v_imports_1679_ = lean_ctor_get(v___x_1677_, 0);
lean_inc_ref(v_imports_1679_);
v_badModifier_1680_ = lean_ctor_get_uint8(v___x_1677_, sizeof(void*)*3);
v_isModule_1681_ = lean_ctor_get_uint8(v___x_1677_, sizeof(void*)*3 + 1);
v_isMeta_1682_ = lean_ctor_get_uint8(v___x_1677_, sizeof(void*)*3 + 2);
v_isExported_1683_ = lean_ctor_get_uint8(v___x_1677_, sizeof(void*)*3 + 3);
v_importAll_1684_ = lean_ctor_get_uint8(v___x_1677_, sizeof(void*)*3 + 4);
lean_dec_ref(v___x_1677_);
v_imports_1647_ = v_imports_1679_;
v_badModifier_1648_ = v_badModifier_1680_;
v_error_x3f_1649_ = v_error_x3f_1678_;
v_isModule_1650_ = v_isModule_1681_;
v_isMeta_1651_ = v_isMeta_1682_;
v_isExported_1652_ = v_isExported_1683_;
v_importAll_1653_ = v_importAll_1684_;
goto v___jp_1646_;
}
else
{
if (lean_obj_tag(v_error_x3f_1678_) == 1)
{
lean_object* v_imports_1685_; lean_object* v_pos_1686_; uint8_t v_isModule_1687_; uint8_t v_isMeta_1688_; uint8_t v_isExported_1689_; uint8_t v_importAll_1690_; 
lean_dec_ref(v_input_1631_);
v_imports_1685_ = lean_ctor_get(v___x_1677_, 0);
lean_inc_ref(v_imports_1685_);
v_pos_1686_ = lean_ctor_get(v___x_1677_, 1);
lean_inc(v_pos_1686_);
v_isModule_1687_ = lean_ctor_get_uint8(v___x_1677_, sizeof(void*)*3 + 1);
v_isMeta_1688_ = lean_ctor_get_uint8(v___x_1677_, sizeof(void*)*3 + 2);
v_isExported_1689_ = lean_ctor_get_uint8(v___x_1677_, sizeof(void*)*3 + 3);
v_importAll_1690_ = lean_ctor_get_uint8(v___x_1677_, sizeof(void*)*3 + 4);
v___y_1635_ = v___x_1677_;
v_imports_1636_ = v_imports_1685_;
v_pos_1637_ = v_pos_1686_;
v_isModule_1638_ = v_isModule_1687_;
v_isMeta_1639_ = v_isMeta_1688_;
v_isExported_1640_ = v_isExported_1689_;
v_importAll_1641_ = v_importAll_1690_;
goto v___jp_1634_;
}
else
{
lean_object* v_pos_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v_error_x3f_1694_; 
v_pos_1691_ = lean_ctor_get(v___x_1677_, 1);
lean_inc(v_pos_1691_);
v___x_1692_ = ((lean_object*)(l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6___closed__3));
v___x_1693_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__2(v___x_1692_, v_input_1631_, v___x_1677_, v___x_1656_, v_pos_1691_);
v_error_x3f_1694_ = lean_ctor_get(v___x_1693_, 2);
if (lean_obj_tag(v_error_x3f_1694_) == 1)
{
lean_object* v_imports_1695_; lean_object* v_pos_1696_; uint8_t v_isModule_1697_; uint8_t v_isMeta_1698_; uint8_t v_isExported_1699_; uint8_t v_importAll_1700_; 
lean_dec_ref(v_input_1631_);
v_imports_1695_ = lean_ctor_get(v___x_1693_, 0);
lean_inc_ref(v_imports_1695_);
v_pos_1696_ = lean_ctor_get(v___x_1693_, 1);
lean_inc(v_pos_1696_);
v_isModule_1697_ = lean_ctor_get_uint8(v___x_1693_, sizeof(void*)*3 + 1);
v_isMeta_1698_ = lean_ctor_get_uint8(v___x_1693_, sizeof(void*)*3 + 2);
v_isExported_1699_ = lean_ctor_get_uint8(v___x_1693_, sizeof(void*)*3 + 3);
v_importAll_1700_ = lean_ctor_get_uint8(v___x_1693_, sizeof(void*)*3 + 4);
v___y_1635_ = v___x_1693_;
v_imports_1636_ = v_imports_1695_;
v_pos_1637_ = v_pos_1696_;
v_isModule_1638_ = v_isModule_1697_;
v_isMeta_1639_ = v_isMeta_1698_;
v_isExported_1640_ = v_isExported_1699_;
v_importAll_1641_ = v_importAll_1700_;
goto v___jp_1634_;
}
else
{
lean_object* v___x_1701_; lean_object* v_error_x3f_1702_; 
lean_inc_ref(v_input_1631_);
v___x_1701_ = l_Lean_ParseImports_moduleIdent(v_input_1631_, v___x_1693_);
v_error_x3f_1702_ = lean_ctor_get(v___x_1701_, 2);
if (lean_obj_tag(v_error_x3f_1702_) == 1)
{
lean_object* v_imports_1703_; lean_object* v_pos_1704_; uint8_t v_isModule_1705_; uint8_t v_isMeta_1706_; uint8_t v_isExported_1707_; uint8_t v_importAll_1708_; 
lean_dec_ref(v_input_1631_);
v_imports_1703_ = lean_ctor_get(v___x_1701_, 0);
lean_inc_ref(v_imports_1703_);
v_pos_1704_ = lean_ctor_get(v___x_1701_, 1);
lean_inc(v_pos_1704_);
v_isModule_1705_ = lean_ctor_get_uint8(v___x_1701_, sizeof(void*)*3 + 1);
v_isMeta_1706_ = lean_ctor_get_uint8(v___x_1701_, sizeof(void*)*3 + 2);
v_isExported_1707_ = lean_ctor_get_uint8(v___x_1701_, sizeof(void*)*3 + 3);
v_importAll_1708_ = lean_ctor_get_uint8(v___x_1701_, sizeof(void*)*3 + 4);
v___y_1635_ = v___x_1701_;
v_imports_1636_ = v_imports_1703_;
v_pos_1637_ = v_pos_1704_;
v_isModule_1638_ = v_isModule_1705_;
v_isMeta_1639_ = v_isMeta_1706_;
v_isExported_1640_ = v_isExported_1707_;
v_importAll_1641_ = v_importAll_1708_;
goto v___jp_1634_;
}
else
{
uint8_t v_badModifier_1709_; 
v_badModifier_1709_ = lean_ctor_get_uint8(v___x_1701_, sizeof(void*)*3);
if (v_badModifier_1709_ == 0)
{
lean_dec(v_pos_1633_);
v_s_1632_ = v___x_1701_;
goto _start;
}
else
{
lean_object* v_imports_1711_; uint8_t v_isModule_1712_; uint8_t v_isMeta_1713_; uint8_t v_isExported_1714_; uint8_t v_importAll_1715_; lean_object* v___x_1717_; uint8_t v_isShared_1718_; uint8_t v_isSharedCheck_1724_; 
lean_dec_ref(v_input_1631_);
v_imports_1711_ = lean_ctor_get(v___x_1701_, 0);
v_isModule_1712_ = lean_ctor_get_uint8(v___x_1701_, sizeof(void*)*3 + 1);
v_isMeta_1713_ = lean_ctor_get_uint8(v___x_1701_, sizeof(void*)*3 + 2);
v_isExported_1714_ = lean_ctor_get_uint8(v___x_1701_, sizeof(void*)*3 + 3);
v_importAll_1715_ = lean_ctor_get_uint8(v___x_1701_, sizeof(void*)*3 + 4);
v_isSharedCheck_1724_ = !lean_is_exclusive(v___x_1701_);
if (v_isSharedCheck_1724_ == 0)
{
lean_object* v_unused_1725_; lean_object* v_unused_1726_; 
v_unused_1725_ = lean_ctor_get(v___x_1701_, 2);
lean_dec(v_unused_1725_);
v_unused_1726_ = lean_ctor_get(v___x_1701_, 1);
lean_dec(v_unused_1726_);
v___x_1717_ = v___x_1701_;
v_isShared_1718_ = v_isSharedCheck_1724_;
goto v_resetjp_1716_;
}
else
{
lean_inc(v_imports_1711_);
lean_dec(v___x_1701_);
v___x_1717_ = lean_box(0);
v_isShared_1718_ = v_isSharedCheck_1724_;
goto v_resetjp_1716_;
}
v_resetjp_1716_:
{
uint8_t v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1722_; 
v___x_1719_ = 0;
v___x_1720_ = ((lean_object*)(l_Lean_ParseImports_manyImports___closed__1));
if (v_isShared_1718_ == 0)
{
lean_ctor_set(v___x_1717_, 2, v___x_1720_);
lean_ctor_set(v___x_1717_, 1, v_pos_1633_);
v___x_1722_ = v___x_1717_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v_imports_1711_);
lean_ctor_set(v_reuseFailAlloc_1723_, 1, v_pos_1633_);
lean_ctor_set(v_reuseFailAlloc_1723_, 2, v___x_1720_);
lean_ctor_set_uint8(v_reuseFailAlloc_1723_, sizeof(void*)*3 + 1, v_isModule_1712_);
lean_ctor_set_uint8(v_reuseFailAlloc_1723_, sizeof(void*)*3 + 2, v_isMeta_1713_);
lean_ctor_set_uint8(v_reuseFailAlloc_1723_, sizeof(void*)*3 + 3, v_isExported_1714_);
lean_ctor_set_uint8(v_reuseFailAlloc_1723_, sizeof(void*)*3 + 4, v_importAll_1715_);
v___x_1722_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
lean_ctor_set_uint8(v___x_1722_, sizeof(void*)*3, v___x_1719_);
return v___x_1722_;
}
}
}
}
}
}
}
}
}
v___jp_1634_:
{
uint8_t v_decide_1642_; 
v_decide_1642_ = lean_nat_dec_eq(v_pos_1637_, v_pos_1633_);
lean_dec(v_pos_1633_);
if (v_decide_1642_ == 0)
{
lean_dec(v_pos_1637_);
lean_dec_ref(v_imports_1636_);
return v___y_1635_;
}
else
{
uint8_t v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
lean_dec_ref(v___y_1635_);
v___x_1643_ = 0;
v___x_1644_ = lean_box(0);
v___x_1645_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1645_, 0, v_imports_1636_);
lean_ctor_set(v___x_1645_, 1, v_pos_1637_);
lean_ctor_set(v___x_1645_, 2, v___x_1644_);
lean_ctor_set_uint8(v___x_1645_, sizeof(void*)*3, v___x_1643_);
lean_ctor_set_uint8(v___x_1645_, sizeof(void*)*3 + 1, v_isModule_1638_);
lean_ctor_set_uint8(v___x_1645_, sizeof(void*)*3 + 2, v_isMeta_1639_);
lean_ctor_set_uint8(v___x_1645_, sizeof(void*)*3 + 3, v_isExported_1640_);
lean_ctor_set_uint8(v___x_1645_, sizeof(void*)*3 + 4, v_importAll_1641_);
return v___x_1645_;
}
}
v___jp_1646_:
{
lean_object* v___x_1654_; 
lean_inc_n(v_pos_1633_, 2);
lean_inc_ref(v_imports_1647_);
v___x_1654_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1654_, 0, v_imports_1647_);
lean_ctor_set(v___x_1654_, 1, v_pos_1633_);
lean_ctor_set(v___x_1654_, 2, v_error_x3f_1649_);
lean_ctor_set_uint8(v___x_1654_, sizeof(void*)*3, v_badModifier_1648_);
lean_ctor_set_uint8(v___x_1654_, sizeof(void*)*3 + 1, v_isModule_1650_);
lean_ctor_set_uint8(v___x_1654_, sizeof(void*)*3 + 2, v_isMeta_1651_);
lean_ctor_set_uint8(v___x_1654_, sizeof(void*)*3 + 3, v_isExported_1652_);
lean_ctor_set_uint8(v___x_1654_, sizeof(void*)*3 + 4, v_importAll_1653_);
v___y_1635_ = v___x_1654_;
v_imports_1636_ = v_imports_1647_;
v_pos_1637_ = v_pos_1633_;
v_isModule_1638_ = v_isModule_1650_;
v_isMeta_1639_ = v_isMeta_1651_;
v_isExported_1640_ = v_isExported_1652_;
v_importAll_1641_ = v_importAll_1653_;
goto v___jp_1634_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__0(lean_object* v_k_1727_, lean_object* v_input_1728_, lean_object* v_s_1729_, lean_object* v_i_1730_, lean_object* v_j_1731_){
_start:
{
uint8_t v___x_1732_; 
v___x_1732_ = lean_string_utf8_at_end(v_k_1727_, v_i_1730_);
if (v___x_1732_ == 0)
{
uint8_t v___x_1733_; 
v___x_1733_ = lean_string_utf8_at_end(v_input_1728_, v_j_1731_);
if (v___x_1733_ == 0)
{
uint32_t v_curr_u2081_1734_; uint32_t v_curr_u2082_1735_; uint8_t v___x_1736_; 
v_curr_u2081_1734_ = lean_string_utf8_get_fast(v_k_1727_, v_i_1730_);
v_curr_u2082_1735_ = lean_string_utf8_get_fast(v_input_1728_, v_j_1731_);
v___x_1736_ = lean_uint32_dec_eq(v_curr_u2081_1734_, v_curr_u2082_1735_);
if (v___x_1736_ == 0)
{
lean_object* v___x_1737_; 
lean_dec(v_j_1731_);
lean_dec(v_i_1730_);
v___x_1737_ = l_Lean_ParseImports_setIsModule___redArg(v___x_1732_, v_s_1729_);
return v___x_1737_;
}
else
{
lean_object* v___x_1738_; lean_object* v___x_1739_; 
v___x_1738_ = lean_string_utf8_next_fast(v_k_1727_, v_i_1730_);
lean_dec(v_i_1730_);
v___x_1739_ = lean_string_utf8_next_fast(v_input_1728_, v_j_1731_);
lean_dec(v_j_1731_);
v_i_1730_ = v___x_1738_;
v_j_1731_ = v___x_1739_;
goto _start;
}
}
else
{
lean_object* v___x_1741_; 
lean_dec(v_j_1731_);
lean_dec(v_i_1730_);
v___x_1741_ = l_Lean_ParseImports_setIsModule___redArg(v___x_1732_, v_s_1729_);
return v___x_1741_;
}
}
else
{
lean_object* v_imports_1742_; uint8_t v_badModifier_1743_; lean_object* v_error_x3f_1744_; uint8_t v_isModule_1745_; uint8_t v_isMeta_1746_; uint8_t v_isExported_1747_; uint8_t v_importAll_1748_; lean_object* v___x_1750_; uint8_t v_isShared_1751_; uint8_t v_isSharedCheck_1757_; 
lean_dec(v_i_1730_);
v_imports_1742_ = lean_ctor_get(v_s_1729_, 0);
v_badModifier_1743_ = lean_ctor_get_uint8(v_s_1729_, sizeof(void*)*3);
v_error_x3f_1744_ = lean_ctor_get(v_s_1729_, 2);
v_isModule_1745_ = lean_ctor_get_uint8(v_s_1729_, sizeof(void*)*3 + 1);
v_isMeta_1746_ = lean_ctor_get_uint8(v_s_1729_, sizeof(void*)*3 + 2);
v_isExported_1747_ = lean_ctor_get_uint8(v_s_1729_, sizeof(void*)*3 + 3);
v_importAll_1748_ = lean_ctor_get_uint8(v_s_1729_, sizeof(void*)*3 + 4);
v_isSharedCheck_1757_ = !lean_is_exclusive(v_s_1729_);
if (v_isSharedCheck_1757_ == 0)
{
lean_object* v_unused_1758_; 
v_unused_1758_ = lean_ctor_get(v_s_1729_, 1);
lean_dec(v_unused_1758_);
v___x_1750_ = v_s_1729_;
v_isShared_1751_ = v_isSharedCheck_1757_;
goto v_resetjp_1749_;
}
else
{
lean_inc(v_error_x3f_1744_);
lean_inc(v_imports_1742_);
lean_dec(v_s_1729_);
v___x_1750_ = lean_box(0);
v_isShared_1751_ = v_isSharedCheck_1757_;
goto v_resetjp_1749_;
}
v_resetjp_1749_:
{
lean_object* v___x_1753_; 
if (v_isShared_1751_ == 0)
{
lean_ctor_set(v___x_1750_, 1, v_j_1731_);
v___x_1753_ = v___x_1750_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v_imports_1742_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v_j_1731_);
lean_ctor_set(v_reuseFailAlloc_1756_, 2, v_error_x3f_1744_);
lean_ctor_set_uint8(v_reuseFailAlloc_1756_, sizeof(void*)*3, v_badModifier_1743_);
lean_ctor_set_uint8(v_reuseFailAlloc_1756_, sizeof(void*)*3 + 1, v_isModule_1745_);
lean_ctor_set_uint8(v_reuseFailAlloc_1756_, sizeof(void*)*3 + 2, v_isMeta_1746_);
lean_ctor_set_uint8(v_reuseFailAlloc_1756_, sizeof(void*)*3 + 3, v_isExported_1747_);
lean_ctor_set_uint8(v_reuseFailAlloc_1756_, sizeof(void*)*3 + 4, v_importAll_1748_);
v___x_1753_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1754_ = l_Lean_ParseImports_whitespace(v_input_1728_, v___x_1753_);
v___x_1755_ = l_Lean_ParseImports_setIsModule___redArg(v___x_1732_, v___x_1754_);
return v___x_1755_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__0___boxed(lean_object* v_k_1759_, lean_object* v_input_1760_, lean_object* v_s_1761_, lean_object* v_i_1762_, lean_object* v_j_1763_){
_start:
{
lean_object* v_res_1764_; 
v_res_1764_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__0(v_k_1759_, v_input_1760_, v_s_1761_, v_i_1762_, v_j_1763_);
lean_dec_ref(v_input_1760_);
lean_dec_ref(v_k_1759_);
return v_res_1764_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParseImports_main(lean_object* v_a_1767_, lean_object* v_a_1768_){
_start:
{
lean_object* v_pos_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v_s_1772_; lean_object* v_error_x3f_1773_; 
v_pos_1769_ = lean_ctor_get(v_a_1768_, 1);
lean_inc(v_pos_1769_);
v___x_1770_ = ((lean_object*)(l_Lean_ParseImports_main___closed__0));
v___x_1771_ = lean_unsigned_to_nat(0u);
v_s_1772_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__0(v___x_1770_, v_a_1767_, v_a_1768_, v___x_1771_, v_pos_1769_);
v_error_x3f_1773_ = lean_ctor_get(v_s_1772_, 2);
if (lean_obj_tag(v_error_x3f_1773_) == 1)
{
lean_dec_ref(v_a_1767_);
return v_s_1772_;
}
else
{
lean_object* v_pos_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v_error_x3f_1777_; 
v_pos_1774_ = lean_ctor_get(v_s_1772_, 1);
lean_inc(v_pos_1774_);
v___x_1775_ = ((lean_object*)(l_Lean_ParseImports_main___closed__1));
v___x_1776_ = l___private_Lean_Elab_ParseImportsFast_0__Lean_ParseImports_keywordCore_go___at___00Lean_ParseImports_main_spec__1(v___x_1775_, v_a_1767_, v_s_1772_, v___x_1771_, v_pos_1774_);
v_error_x3f_1777_ = lean_ctor_get(v___x_1776_, 2);
if (lean_obj_tag(v_error_x3f_1777_) == 1)
{
lean_dec_ref(v_a_1767_);
return v___x_1776_;
}
else
{
lean_object* v___x_1778_; 
v___x_1778_ = l_Lean_ParseImports_manyImports___at___00Lean_ParseImports_main_spec__6(v_a_1767_, v___x_1776_);
return v___x_1778_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_parseImports_x27(lean_object* v_input_1781_, lean_object* v_fileName_1782_){
_start:
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v_s_1786_; lean_object* v_error_x3f_1787_; 
v___x_1784_ = ((lean_object*)(l_Lean_ParseImports_instInhabitedState_default___closed__1));
v___x_1785_ = l_Lean_ParseImports_whitespace(v_input_1781_, v___x_1784_);
lean_inc_ref(v_input_1781_);
v_s_1786_ = l_Lean_ParseImports_main(v_input_1781_, v___x_1785_);
v_error_x3f_1787_ = lean_ctor_get(v_s_1786_, 2);
lean_inc(v_error_x3f_1787_);
if (lean_obj_tag(v_error_x3f_1787_) == 1)
{
lean_object* v_pos_1788_; lean_object* v_val_1789_; lean_object* v___x_1791_; uint8_t v_isShared_1792_; uint8_t v_isSharedCheck_1811_; 
v_pos_1788_ = lean_ctor_get(v_s_1786_, 1);
lean_inc(v_pos_1788_);
lean_dec_ref(v_s_1786_);
v_val_1789_ = lean_ctor_get(v_error_x3f_1787_, 0);
v_isSharedCheck_1811_ = !lean_is_exclusive(v_error_x3f_1787_);
if (v_isSharedCheck_1811_ == 0)
{
v___x_1791_ = v_error_x3f_1787_;
v_isShared_1792_ = v_isSharedCheck_1811_;
goto v_resetjp_1790_;
}
else
{
lean_inc(v_val_1789_);
lean_dec(v_error_x3f_1787_);
v___x_1791_ = lean_box(0);
v_isShared_1792_ = v_isSharedCheck_1811_;
goto v_resetjp_1790_;
}
v_resetjp_1790_:
{
lean_object* v_fileMap_1793_; lean_object* v_pos_1794_; lean_object* v_line_1795_; lean_object* v_column_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1808_; 
v_fileMap_1793_ = l_Lean_String_toFileMap(v_input_1781_);
v_pos_1794_ = l_Lean_FileMap_toPosition(v_fileMap_1793_, v_pos_1788_);
lean_dec(v_pos_1788_);
v_line_1795_ = lean_ctor_get(v_pos_1794_, 0);
lean_inc(v_line_1795_);
v_column_1796_ = lean_ctor_get(v_pos_1794_, 1);
lean_inc(v_column_1796_);
lean_dec_ref(v_pos_1794_);
v___x_1797_ = ((lean_object*)(l_Lean_parseImports_x27___closed__0));
v___x_1798_ = lean_string_append(v_fileName_1782_, v___x_1797_);
v___x_1799_ = l_Nat_reprFast(v_line_1795_);
lean_dec(v_line_1795_);
v___x_1800_ = lean_string_append(v___x_1798_, v___x_1799_);
lean_dec_ref(v___x_1799_);
v___x_1801_ = lean_string_append(v___x_1800_, v___x_1797_);
v___x_1802_ = l_Nat_reprFast(v_column_1796_);
lean_dec(v_column_1796_);
v___x_1803_ = lean_string_append(v___x_1801_, v___x_1802_);
lean_dec_ref(v___x_1802_);
v___x_1804_ = ((lean_object*)(l_Lean_parseImports_x27___closed__1));
v___x_1805_ = lean_string_append(v___x_1803_, v___x_1804_);
v___x_1806_ = lean_string_append(v___x_1805_, v_val_1789_);
lean_dec(v_val_1789_);
if (v_isShared_1792_ == 0)
{
lean_ctor_set_tag(v___x_1791_, 18);
lean_ctor_set(v___x_1791_, 0, v___x_1806_);
v___x_1808_ = v___x_1791_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v___x_1806_);
v___x_1808_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
lean_object* v___x_1809_; 
v___x_1809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1809_, 0, v___x_1808_);
return v___x_1809_;
}
}
}
else
{
lean_object* v_imports_1812_; uint8_t v_isModule_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; 
lean_dec(v_error_x3f_1787_);
lean_dec_ref(v_fileName_1782_);
lean_dec_ref(v_input_1781_);
v_imports_1812_ = lean_ctor_get(v_s_1786_, 0);
lean_inc_ref(v_imports_1812_);
v_isModule_1813_ = lean_ctor_get_uint8(v_s_1786_, sizeof(void*)*3 + 1);
lean_dec_ref(v_s_1786_);
v___x_1814_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1814_, 0, v_imports_1812_);
lean_ctor_set_uint8(v___x_1814_, sizeof(void*)*1, v_isModule_1813_);
v___x_1815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1815_, 0, v___x_1814_);
return v___x_1815_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_parseImports_x27___boxed(lean_object* v_input_1816_, lean_object* v_fileName_1817_, lean_object* v_a_1818_){
_start:
{
lean_object* v_res_1819_; 
v_res_1819_ = l_Lean_parseImports_x27(v_input_1816_, v_fileName_1817_);
return v_res_1819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_instToJsonPrintImportResult_toJson_spec__0(lean_object* v_k_1820_, lean_object* v_x_1821_){
_start:
{
if (!lean_is_scalar(v_x_1821_))
{
lean_object* v_val_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; 
v_val_1823_ = lean_ctor_get(v_x_1821_, 0);
lean_inc(v_val_1823_);
lean_dec_ref_known(v_x_1821_, 1);
v___x_1824_ = l_Lean_instToJsonModuleHeader_toJson(v_val_1823_);
v___x_1825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1825_, 0, v_k_1820_);
lean_ctor_set(v___x_1825_, 1, v___x_1824_);
v___x_1826_ = lean_box(0);
v___x_1827_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1827_, 0, v___x_1825_);
lean_ctor_set(v___x_1827_, 1, v___x_1826_);
return v___x_1827_;
}
else
{
lean_object* v___x_1822_; 
lean_dec_ref(v_k_1820_);
v___x_1822_ = lean_box(0);
return v___x_1822_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonPrintImportResult_toJson_spec__2(lean_object* v_a_1828_, lean_object* v_a_1829_){
_start:
{
if (!lean_is_scalar(v_a_1828_))
{
lean_object* v_head_1831_; lean_object* v_tail_1832_; lean_object* v___x_1833_; 
v_head_1831_ = lean_ctor_get(v_a_1828_, 0);
lean_inc(v_head_1831_);
v_tail_1832_ = lean_ctor_get(v_a_1828_, 1);
lean_inc(v_tail_1832_);
lean_dec_ref_known(v_a_1828_, 2);
v___x_1833_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1829_, v_head_1831_);
v_a_1828_ = v_tail_1832_;
v_a_1829_ = v___x_1833_;
goto _start;
}
else
{
lean_object* v___x_1830_; 
v___x_1830_ = lean_array_to_list(v_a_1829_);
return v___x_1830_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportResult_toJson_spec__1_spec__1(size_t v_sz_1835_, size_t v_i_1836_, lean_object* v_bs_1837_){
_start:
{
uint8_t v___x_1838_; 
v___x_1838_ = lean_usize_dec_lt(v_i_1836_, v_sz_1835_);
if (v___x_1838_ == 0)
{
return v_bs_1837_;
}
else
{
lean_object* v_v_1839_; lean_object* v___x_1840_; lean_object* v_bs_x27_1841_; lean_object* v___x_1842_; size_t v___x_1843_; size_t v___x_1844_; lean_object* v___x_1845_; 
v_v_1839_ = lean_array_uget(v_bs_1837_, v_i_1836_);
v___x_1840_ = lean_unsigned_to_nat(0u);
v_bs_x27_1841_ = lean_array_uset(v_bs_1837_, v_i_1836_, v___x_1840_);
v___x_1842_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1842_, 0, v_v_1839_);
v___x_1843_ = ((size_t)1ULL);
v___x_1844_ = lean_usize_add(v_i_1836_, v___x_1843_);
v___x_1845_ = lean_array_uset(v_bs_x27_1841_, v_i_1836_, v___x_1842_);
v_i_1836_ = v___x_1844_;
v_bs_1837_ = v___x_1845_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportResult_toJson_spec__1_spec__1___boxed(lean_object* v_sz_1847_, lean_object* v_i_1848_, lean_object* v_bs_1849_){
_start:
{
size_t v_sz_boxed_1850_; size_t v_i_boxed_1851_; lean_object* v_res_1852_; 
v_sz_boxed_1850_ = lean_unbox_usize(v_sz_1847_);
lean_dec(v_sz_1847_);
v_i_boxed_1851_ = lean_unbox_usize(v_i_1848_);
lean_dec(v_i_1848_);
v_res_1852_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportResult_toJson_spec__1_spec__1(v_sz_boxed_1850_, v_i_boxed_1851_, v_bs_1849_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_instToJsonPrintImportResult_toJson_spec__1(lean_object* v_a_1853_){
_start:
{
size_t v_sz_1854_; size_t v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; 
v_sz_1854_ = lean_array_size(v_a_1853_);
v___x_1855_ = ((size_t)0ULL);
v___x_1856_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportResult_toJson_spec__1_spec__1(v_sz_1854_, v___x_1855_, v_a_1853_);
v___x_1857_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1856_);
return v___x_1857_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonPrintImportResult_toJson(lean_object* v_x_1862_){
_start:
{
lean_object* v_result_x3f_1863_; lean_object* v_errors_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1882_; 
v_result_x3f_1863_ = lean_ctor_get(v_x_1862_, 0);
v_errors_1864_ = lean_ctor_get(v_x_1862_, 1);
v_isSharedCheck_1882_ = !lean_is_exclusive(v_x_1862_);
if (v_isSharedCheck_1882_ == 0)
{
v___x_1866_ = v_x_1862_;
v_isShared_1867_ = v_isSharedCheck_1882_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_errors_1864_);
lean_inc(v_result_x3f_1863_);
lean_dec(v_x_1862_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1882_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1873_; 
v___x_1868_ = ((lean_object*)(l_Lean_instToJsonPrintImportResult_toJson___closed__0));
v___x_1869_ = l_Lean_Json_opt___at___00Lean_instToJsonPrintImportResult_toJson_spec__0(v___x_1868_, v_result_x3f_1863_);
v___x_1870_ = ((lean_object*)(l_Lean_instToJsonPrintImportResult_toJson___closed__1));
v___x_1871_ = l_Lean_Array_toJson___at___00Lean_instToJsonPrintImportResult_toJson_spec__1(v_errors_1864_);
if (v_isShared_1867_ == 0)
{
lean_ctor_set(v___x_1866_, 1, v___x_1871_);
lean_ctor_set(v___x_1866_, 0, v___x_1870_);
v___x_1873_ = v___x_1866_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1881_; 
v_reuseFailAlloc_1881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1881_, 0, v___x_1870_);
lean_ctor_set(v_reuseFailAlloc_1881_, 1, v___x_1871_);
v___x_1873_ = v_reuseFailAlloc_1881_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; 
v___x_1874_ = lean_box(0);
v___x_1875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1873_);
lean_ctor_set(v___x_1875_, 1, v___x_1874_);
v___x_1876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1875_);
lean_ctor_set(v___x_1876_, 1, v___x_1874_);
v___x_1877_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1877_, 0, v___x_1869_);
lean_ctor_set(v___x_1877_, 1, v___x_1876_);
v___x_1878_ = ((lean_object*)(l_Lean_instToJsonPrintImportResult_toJson___closed__2));
v___x_1879_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonPrintImportResult_toJson_spec__2(v___x_1877_, v___x_1878_);
v___x_1880_ = l_Lean_Json_mkObj(v___x_1879_);
lean_dec(v___x_1879_);
return v___x_1880_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportsResult_toJson_spec__0_spec__0(size_t v_sz_1885_, size_t v_i_1886_, lean_object* v_bs_1887_){
_start:
{
uint8_t v___x_1888_; 
v___x_1888_ = lean_usize_dec_lt(v_i_1886_, v_sz_1885_);
if (v___x_1888_ == 0)
{
return v_bs_1887_;
}
else
{
lean_object* v_v_1889_; lean_object* v___x_1890_; lean_object* v_bs_x27_1891_; lean_object* v___x_1892_; size_t v___x_1893_; size_t v___x_1894_; lean_object* v___x_1895_; 
v_v_1889_ = lean_array_uget(v_bs_1887_, v_i_1886_);
v___x_1890_ = lean_unsigned_to_nat(0u);
v_bs_x27_1891_ = lean_array_uset(v_bs_1887_, v_i_1886_, v___x_1890_);
v___x_1892_ = l_Lean_instToJsonPrintImportResult_toJson(v_v_1889_);
v___x_1893_ = ((size_t)1ULL);
v___x_1894_ = lean_usize_add(v_i_1886_, v___x_1893_);
v___x_1895_ = lean_array_uset(v_bs_x27_1891_, v_i_1886_, v___x_1892_);
v_i_1886_ = v___x_1894_;
v_bs_1887_ = v___x_1895_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportsResult_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1897_, lean_object* v_i_1898_, lean_object* v_bs_1899_){
_start:
{
size_t v_sz_boxed_1900_; size_t v_i_boxed_1901_; lean_object* v_res_1902_; 
v_sz_boxed_1900_ = lean_unbox_usize(v_sz_1897_);
lean_dec(v_sz_1897_);
v_i_boxed_1901_ = lean_unbox_usize(v_i_1898_);
lean_dec(v_i_1898_);
v_res_1902_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportsResult_toJson_spec__0_spec__0(v_sz_boxed_1900_, v_i_boxed_1901_, v_bs_1899_);
return v_res_1902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_instToJsonPrintImportsResult_toJson_spec__0(lean_object* v_a_1903_){
_start:
{
size_t v_sz_1904_; size_t v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v_sz_1904_ = lean_array_size(v_a_1903_);
v___x_1905_ = ((size_t)0ULL);
v___x_1906_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_instToJsonPrintImportsResult_toJson_spec__0_spec__0(v_sz_1904_, v___x_1905_, v_a_1903_);
v___x_1907_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1907_, 0, v___x_1906_);
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonPrintImportsResult_toJson(lean_object* v_x_1909_){
_start:
{
lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; 
v___x_1910_ = ((lean_object*)(l_Lean_instToJsonPrintImportsResult_toJson___closed__0));
v___x_1911_ = l_Lean_Array_toJson___at___00Lean_instToJsonPrintImportsResult_toJson_spec__0(v_x_1909_);
v___x_1912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1910_);
lean_ctor_set(v___x_1912_, 1, v___x_1911_);
v___x_1913_ = lean_box(0);
v___x_1914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1914_, 0, v___x_1912_);
lean_ctor_set(v___x_1914_, 1, v___x_1913_);
v___x_1915_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1915_, 0, v___x_1914_);
lean_ctor_set(v___x_1915_, 1, v___x_1913_);
v___x_1916_ = ((lean_object*)(l_Lean_instToJsonPrintImportResult_toJson___closed__2));
v___x_1917_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonPrintImportResult_toJson_spec__2(v___x_1915_, v___x_1916_);
v___x_1918_ = l_Lean_Json_mkObj(v___x_1917_);
lean_dec(v___x_1917_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_printImportsJson_spec__0(size_t v_sz_1923_, size_t v_i_1924_, lean_object* v_bs_1925_){
_start:
{
uint8_t v___x_1927_; 
v___x_1927_ = lean_usize_dec_lt(v_i_1924_, v_sz_1923_);
if (v___x_1927_ == 0)
{
lean_object* v___x_1928_; 
v___x_1928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1928_, 0, v_bs_1925_);
return v___x_1928_;
}
else
{
lean_object* v_v_1929_; lean_object* v___x_1930_; lean_object* v_bs_x27_1931_; lean_object* v_a_1933_; lean_object* v_a_1939_; lean_object* v___x_1946_; 
v_v_1929_ = lean_array_uget(v_bs_1925_, v_i_1924_);
v___x_1930_ = lean_unsigned_to_nat(0u);
v_bs_x27_1931_ = lean_array_uset(v_bs_1925_, v_i_1924_, v___x_1930_);
v___x_1946_ = l_IO_FS_readFile(v_v_1929_);
if (lean_ptr_tag(v___x_1946_) == 0)
{
lean_object* v_a_1947_; lean_object* v___x_1948_; 
v_a_1947_ = lean_ctor_get(v___x_1946_, 0);
lean_inc(v_a_1947_);
lean_dec_ref_known(v___x_1946_, 1);
v___x_1948_ = l_Lean_parseImports_x27(v_a_1947_, v_v_1929_);
if (lean_ptr_tag(v___x_1948_) == 0)
{
lean_object* v_a_1949_; lean_object* v___x_1951_; uint8_t v_isShared_1952_; uint8_t v_isSharedCheck_1958_; 
v_a_1949_ = lean_ctor_get(v___x_1948_, 0);
v_isSharedCheck_1958_ = !lean_is_exclusive(v___x_1948_);
if (v_isSharedCheck_1958_ == 0)
{
v___x_1951_ = v___x_1948_;
v_isShared_1952_ = v_isSharedCheck_1958_;
goto v_resetjp_1950_;
}
else
{
lean_inc(v_a_1949_);
lean_dec(v___x_1948_);
v___x_1951_ = lean_box(0);
v_isShared_1952_ = v_isSharedCheck_1958_;
goto v_resetjp_1950_;
}
v_resetjp_1950_:
{
lean_object* v___x_1954_; 
if (v_isShared_1952_ == 0)
{
lean_ctor_set_tag(v___x_1951_, 1);
v___x_1954_ = v___x_1951_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v_a_1949_);
v___x_1954_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
lean_object* v___x_1955_; lean_object* v___x_1956_; 
v___x_1955_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_printImportsJson_spec__0___closed__0));
v___x_1956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1956_, 0, v___x_1954_);
lean_ctor_set(v___x_1956_, 1, v___x_1955_);
v_a_1933_ = v___x_1956_;
goto v___jp_1932_;
}
}
}
else
{
lean_object* v_a_1959_; 
v_a_1959_ = lean_ctor_get(v___x_1948_, 0);
lean_inc(v_a_1959_);
lean_dec_ref_known(v___x_1948_, 1);
v_a_1939_ = v_a_1959_;
goto v___jp_1938_;
}
}
else
{
lean_object* v_a_1960_; 
lean_dec(v_v_1929_);
v_a_1960_ = lean_ctor_get(v___x_1946_, 0);
lean_inc(v_a_1960_);
lean_dec_ref_known(v___x_1946_, 1);
v_a_1939_ = v_a_1960_;
goto v___jp_1938_;
}
v___jp_1932_:
{
size_t v___x_1934_; size_t v___x_1935_; lean_object* v___x_1936_; 
v___x_1934_ = ((size_t)1ULL);
v___x_1935_ = lean_usize_add(v_i_1924_, v___x_1934_);
v___x_1936_ = lean_array_uset(v_bs_x27_1931_, v_i_1924_, v_a_1933_);
v_i_1924_ = v___x_1935_;
v_bs_1925_ = v___x_1936_;
goto _start;
}
v___jp_1938_:
{
lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; 
v___x_1940_ = lean_box(0);
v___x_1941_ = lean_io_error_to_string(v_a_1939_);
v___x_1942_ = lean_unsigned_to_nat(1u);
v___x_1943_ = lean_mk_empty_array_with_capacity(v___x_1942_);
v___x_1944_ = lean_array_push(v___x_1943_, v___x_1941_);
v___x_1945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1945_, 0, v___x_1940_);
lean_ctor_set(v___x_1945_, 1, v___x_1944_);
v_a_1933_ = v___x_1945_;
goto v___jp_1932_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_printImportsJson_spec__0___boxed(lean_object* v_sz_1961_, lean_object* v_i_1962_, lean_object* v_bs_1963_, lean_object* v___y_1964_){
_start:
{
size_t v_sz_boxed_1965_; size_t v_i_boxed_1966_; lean_object* v_res_1967_; 
v_sz_boxed_1965_ = lean_unbox_usize(v_sz_1961_);
lean_dec(v_sz_1961_);
v_i_boxed_1966_ = lean_unbox_usize(v_i_1962_);
lean_dec(v_i_1962_);
v_res_1967_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_printImportsJson_spec__0(v_sz_boxed_1965_, v_i_boxed_1966_, v_bs_1963_);
return v_res_1967_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00Lean_printImportsJson_spec__1_spec__1(lean_object* v_s_1968_){
_start:
{
lean_object* v___x_1970_; lean_object* v_putStr_1971_; lean_object* v___x_1972_; 
v___x_1970_ = lean_get_stdout();
v_putStr_1971_ = lean_ctor_get(v___x_1970_, 4);
lean_inc_ref(v_putStr_1971_);
lean_dec_ref(v___x_1970_);
v___x_1972_ = lean_apply_2(v_putStr_1971_, v_s_1968_, lean_box(0));
return v___x_1972_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00Lean_printImportsJson_spec__1_spec__1___boxed(lean_object* v_s_1973_, lean_object* v_a_1974_){
_start:
{
lean_object* v_res_1975_; 
v_res_1975_ = l_IO_print___at___00IO_println___at___00Lean_printImportsJson_spec__1_spec__1(v_s_1973_);
return v_res_1975_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00Lean_printImportsJson_spec__1(lean_object* v_s_1976_){
_start:
{
uint32_t v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1978_ = 10;
v___x_1979_ = lean_string_push(v_s_1976_, v___x_1978_);
v___x_1980_ = l_IO_print___at___00IO_println___at___00Lean_printImportsJson_spec__1_spec__1(v___x_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00Lean_printImportsJson_spec__1___boxed(lean_object* v_s_1981_, lean_object* v_a_1982_){
_start:
{
lean_object* v_res_1983_; 
v_res_1983_ = l_IO_println___at___00Lean_printImportsJson_spec__1(v_s_1981_);
return v_res_1983_;
}
}
LEAN_EXPORT lean_object* l_Lean_printImportsJson(lean_object* v_fileNames_1984_){
_start:
{
size_t v_sz_1986_; size_t v___x_1987_; lean_object* v___x_1988_; 
v_sz_1986_ = lean_array_size(v_fileNames_1984_);
v___x_1987_ = ((size_t)0ULL);
v___x_1988_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_printImportsJson_spec__0(v_sz_1986_, v___x_1987_, v_fileNames_1984_);
if (lean_ptr_tag(v___x_1988_) == 0)
{
lean_object* v_a_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; 
v_a_1989_ = lean_ctor_get(v___x_1988_, 0);
lean_inc(v_a_1989_);
lean_dec_ref_known(v___x_1988_, 1);
v___x_1990_ = l_Lean_instToJsonPrintImportsResult_toJson(v_a_1989_);
v___x_1991_ = l_Lean_Json_compress(v___x_1990_);
v___x_1992_ = l_IO_println___at___00Lean_printImportsJson_spec__1(v___x_1991_);
return v___x_1992_;
}
else
{
lean_object* v_a_1993_; lean_object* v___x_1995_; uint8_t v_isShared_1996_; uint8_t v_isSharedCheck_2000_; 
v_a_1993_ = lean_ctor_get(v___x_1988_, 0);
v_isSharedCheck_2000_ = !lean_is_exclusive(v___x_1988_);
if (v_isSharedCheck_2000_ == 0)
{
v___x_1995_ = v___x_1988_;
v_isShared_1996_ = v_isSharedCheck_2000_;
goto v_resetjp_1994_;
}
else
{
lean_inc(v_a_1993_);
lean_dec(v___x_1988_);
v___x_1995_ = lean_box(0);
v_isShared_1996_ = v_isSharedCheck_2000_;
goto v_resetjp_1994_;
}
v_resetjp_1994_:
{
lean_object* v___x_1998_; 
if (v_isShared_1996_ == 0)
{
v___x_1998_ = v___x_1995_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v_a_1993_);
v___x_1998_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
return v___x_1998_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_printImportsJson___boxed(lean_object* v_fileNames_2001_, lean_object* v_a_2002_){
_start:
{
lean_object* v_res_2003_; 
v_res_2003_ = l_Lean_printImportsJson(v_fileNames_2001_);
return v_res_2003_;
}
}
lean_object* runtime_initialize_Lean_Parser_Module(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_ParseImportsFast(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_ParseImportsFast(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Parser_Module(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_ParseImportsFast(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ParseImportsFast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_ParseImportsFast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_ParseImportsFast(builtin);
}
#ifdef __cplusplus
}
#endif
