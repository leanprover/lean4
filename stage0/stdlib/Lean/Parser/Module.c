// Lean compiler output
// Module: Lean.Parser.Module
// Imports: public import Lean.Parser.Module.Syntax meta import Lean.Parser.Module.Syntax import Init.While meta import Lean.Parser.Extra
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
lean_object* l_Lean_Parser_tokenFn(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Parser_InputContext_atEnd(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Parser_categoryParser(lean_object*, lean_object*);
lean_object* l_Lean_Parser_withPosition(lean_object*);
lean_object* l_Lean_Parser_whitespace(lean_object*, lean_object*);
lean_object* l_Lean_Parser_andthenFn(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_getTokenTable(lean_object*);
extern lean_object* l_Lean_Parser_SyntaxStack_empty;
lean_object* l_Lean_Parser_initCacheForInput(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Parser_ParserFn_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Parser_Error_toString(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_toSubarray(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Subarray_get___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailInfo(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isMissing(lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Parser_SyntaxStack_back(lean_object*);
uint8_t l_Lean_Parser_SyntaxStack_isEmpty(lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isAntiquot(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo_x3f(lean_object*);
lean_object* l_Lean_Syntax_setHeadInfo(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_FS_readFile(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Lean_Parser_mkInputContext___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_mkEmptyEnvironment(uint32_t);
extern lean_object* l_Lean_Parser_Module_header;
lean_object* l_Lean_Parser_mkParserState(lean_object*);
struct lean_results_1 l_Lean_Parser_addParserTokens(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Data_Trie_empty___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
extern lean_object* l_Lean_Options_empty;
uint8_t l_Lean_Parser_instBEqError_beq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
uint8_t l_Lean_Syntax_isNone(lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_Parser_ParserState_allErrors(lean_object*);
uint8_t l_Lean_MessageLog_hasUnreported(lean_object*);
lean_object* l_Lean_Message_toString(lean_object*, uint8_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_get_stdout();
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Lean_mkListNode(lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Parser_Module_updateTokens_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Parser_Module_updateTokens_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_Module_updateTokens_spec__0(lean_object*);
static const lean_string_object l_Lean_Parser_Module_updateTokens___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Parser.Module"};
static const lean_object* l_Lean_Parser_Module_updateTokens___closed__0 = (const lean_object*)&l_Lean_Parser_Module_updateTokens___closed__0_value;
static const lean_string_object l_Lean_Parser_Module_updateTokens___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Parser.Module.updateTokens"};
static const lean_object* l_Lean_Parser_Module_updateTokens___closed__1 = (const lean_object*)&l_Lean_Parser_Module_updateTokens___closed__1_value;
static const lean_string_object l_Lean_Parser_Module_updateTokens___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Parser_Module_updateTokens___closed__2 = (const lean_object*)&l_Lean_Parser_Module_updateTokens___closed__2_value;
static lean_once_cell_t l_Lean_Parser_Module_updateTokens___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_Module_updateTokens___closed__3;
LEAN_EXPORT lean_object* l_Lean_Parser_Module_updateTokens(lean_object*);
static const lean_ctor_object l_Lean_Parser_instInhabitedModuleParserState_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Parser_instInhabitedModuleParserState_default___closed__0 = (const lean_object*)&l_Lean_Parser_instInhabitedModuleParserState_default___closed__0_value;
static const lean_ctor_object l_Lean_Parser_instInhabitedModuleParserState_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_instInhabitedModuleParserState_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Parser_instInhabitedModuleParserState_default___closed__1 = (const lean_object*)&l_Lean_Parser_instInhabitedModuleParserState_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instInhabitedModuleParserState_default = (const lean_object*)&l_Lean_Parser_instInhabitedModuleParserState_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instInhabitedModuleParserState = (const lean_object*)&l_Lean_Parser_instInhabitedModuleParserState_default___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__0 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unexpected identifier"};
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__1 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "unexpected token '"};
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__2 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__2_value;
static const lean_string_object l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__3 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__3_value;
static const lean_string_object l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "unexpected token"};
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__4 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_setLeadingStart(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_parseHeader_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_parseHeader_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Module"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "import"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__4_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__4_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__4_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(177, 219, 158, 40, 50, 143, 61, 44)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "cannot use `import all` without `module`"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__5_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__6_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__6_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__7_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "cannot use `meta import` without `module`"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__8_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__8_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__9_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__9_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__10_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "cannot use `public import` without `module`"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__11_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__11_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__12 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__12_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__12_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__13 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__13_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "cannot use `all` with `public import`; consider using separate `public import "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__14 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__14_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "` and `import all "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__15 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__15_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 107, .m_capacity = 107, .m_length = 106, .m_data = "` directives in order to import public data into the public scope and private data into the private scope."};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__16 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__16_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "all"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__17 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__17_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__18_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__18_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__18_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(107, 73, 92, 3, 207, 252, 164, 131)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__18 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__18_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__19 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__19_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__20_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__20_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__20_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__20_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__20_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__19_value),LEAN_SCALAR_PTR_LITERAL(89, 228, 64, 55, 26, 167, 248, 235)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__20 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__20_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__21 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__21_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__22_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__22_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__22_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__22_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__21_value),LEAN_SCALAR_PTR_LITERAL(198, 166, 14, 39, 152, 190, 236, 172)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__22 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__22_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_parseHeader___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_whitespace, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_parseHeader___closed__0 = (const lean_object*)&l_Lean_Parser_parseHeader___closed__0_value;
static const lean_string_object l_Lean_Parser_parseHeader___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "prelude"};
static const lean_object* l_Lean_Parser_parseHeader___closed__1 = (const lean_object*)&l_Lean_Parser_parseHeader___closed__1_value;
static lean_once_cell_t l_Lean_Parser_parseHeader___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_parseHeader___closed__2;
static lean_once_cell_t l_Lean_Parser_parseHeader___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_parseHeader___closed__3;
static lean_once_cell_t l_Lean_Parser_parseHeader___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_parseHeader___closed__4;
static const lean_string_object l_Lean_Parser_parseHeader___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "header"};
static const lean_object* l_Lean_Parser_parseHeader___closed__5 = (const lean_object*)&l_Lean_Parser_parseHeader___closed__5_value;
static const lean_ctor_object l_Lean_Parser_parseHeader___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_parseHeader___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_parseHeader___closed__6_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_parseHeader___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_parseHeader___closed__6_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Parser_parseHeader___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_parseHeader___closed__6_value_aux_2),((lean_object*)&l_Lean_Parser_parseHeader___closed__5_value),LEAN_SCALAR_PTR_LITERAL(40, 173, 92, 3, 94, 219, 131, 202)}};
static const lean_object* l_Lean_Parser_parseHeader___closed__6 = (const lean_object*)&l_Lean_Parser_parseHeader___closed__6_value;
static const lean_string_object l_Lean_Parser_parseHeader___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "moduleTk"};
static const lean_object* l_Lean_Parser_parseHeader___closed__7 = (const lean_object*)&l_Lean_Parser_parseHeader___closed__7_value;
static const lean_ctor_object l_Lean_Parser_parseHeader___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_parseHeader___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_parseHeader___closed__8_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_parseHeader___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_parseHeader___closed__8_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Parser_parseHeader___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_parseHeader___closed__8_value_aux_2),((lean_object*)&l_Lean_Parser_parseHeader___closed__7_value),LEAN_SCALAR_PTR_LITERAL(198, 239, 28, 252, 21, 233, 71, 221)}};
static const lean_object* l_Lean_Parser_parseHeader___closed__8 = (const lean_object*)&l_Lean_Parser_parseHeader___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_parseHeader(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parseHeader___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__0 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "eoi"};
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__1 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__1_value;
static const lean_ctor_object l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__1_value),LEAN_SCALAR_PTR_LITERAL(26, 206, 8, 118, 9, 188, 233, 7)}};
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_isTerminalCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "exit"};
static const lean_object* l_Lean_Parser_isTerminalCommand___closed__0 = (const lean_object*)&l_Lean_Parser_isTerminalCommand___closed__0_value;
static const lean_ctor_object l_Lean_Parser_isTerminalCommand___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_isTerminalCommand___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_isTerminalCommand___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_isTerminalCommand___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_isTerminalCommand___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Parser_isTerminalCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_isTerminalCommand___closed__1_value_aux_2),((lean_object*)&l_Lean_Parser_isTerminalCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(215, 245, 50, 125, 205, 155, 109, 0)}};
static const lean_object* l_Lean_Parser_isTerminalCommand___closed__1 = (const lean_object*)&l_Lean_Parser_isTerminalCommand___closed__1_value;
static const lean_ctor_object l_Lean_Parser_isTerminalCommand___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_isTerminalCommand___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_isTerminalCommand___closed__2_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_isTerminalCommand___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_isTerminalCommand___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Parser_isTerminalCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_isTerminalCommand___closed__2_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(36, 144, 26, 198, 154, 96, 74, 167)}};
static const lean_object* l_Lean_Parser_isTerminalCommand___closed__2 = (const lean_object*)&l_Lean_Parser_isTerminalCommand___closed__2_value;
LEAN_EXPORT uint8_t l_Lean_Parser_isTerminalCommand(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_isTerminalCommand___boxed(lean_object*);
static const lean_array_object l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__0 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__0_value;
static const lean_closure_object l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_tokenFn, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__1 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_topLevelCommandParserFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "command"};
static const lean_object* l_Lean_Parser_topLevelCommandParserFn___closed__0 = (const lean_object*)&l_Lean_Parser_topLevelCommandParserFn___closed__0_value;
static const lean_ctor_object l_Lean_Parser_topLevelCommandParserFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_topLevelCommandParserFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 69, 134, 125, 237, 175, 69, 70)}};
static const lean_object* l_Lean_Parser_topLevelCommandParserFn___closed__1 = (const lean_object*)&l_Lean_Parser_topLevelCommandParserFn___closed__1_value;
static lean_once_cell_t l_Lean_Parser_topLevelCommandParserFn___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_topLevelCommandParserFn___closed__2;
static lean_once_cell_t l_Lean_Parser_topLevelCommandParserFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_topLevelCommandParserFn___closed__3;
LEAN_EXPORT lean_object* l_Lean_Parser_topLevelCommandParserFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseCommand_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseCommand_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_parseCommand(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__0 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "failed to parse file"};
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__1 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__1_value;
static lean_once_cell_t l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_testParseModuleAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_testParseModuleAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Parser_testParseModule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_testParseModule___closed__0 = (const lean_object*)&l_Lean_Parser_testParseModule___closed__0_value;
static const lean_string_object l_Lean_Parser_testParseModule___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "module"};
static const lean_object* l_Lean_Parser_testParseModule___closed__1 = (const lean_object*)&l_Lean_Parser_testParseModule___closed__1_value;
static const lean_ctor_object l_Lean_Parser_testParseModule___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_testParseModule___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_testParseModule___closed__2_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_testParseModule___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_testParseModule___closed__2_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Parser_testParseModule___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_testParseModule___closed__2_value_aux_2),((lean_object*)&l_Lean_Parser_testParseModule___closed__1_value),LEAN_SCALAR_PTR_LITERAL(59, 203, 142, 146, 93, 76, 229, 9)}};
static const lean_object* l_Lean_Parser_testParseModule___closed__2 = (const lean_object*)&l_Lean_Parser_testParseModule___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_testParseModule(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_testParseModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_testParseFile(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_testParseFile___boxed(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_panic___at___00Lean_Parser_Module_updateTokens_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_Data_Trie_empty___redArg();
return v___x_1_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_Module_updateTokens_spec__0(lean_object* v_msg_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_obj_once(&l_panic___at___00Lean_Parser_Module_updateTokens_spec__0___closed__0, &l_panic___at___00Lean_Parser_Module_updateTokens_spec__0___closed__0_once, _init_l_panic___at___00Lean_Parser_Module_updateTokens_spec__0___closed__0);
v___x_4_ = lean_panic_fn_borrowed(v___x_3_, v_msg_2_);
return v___x_4_;
}
}
static lean_object* _init_l_Lean_Parser_Module_updateTokens___closed__3(void){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_8_ = ((lean_object*)(l_Lean_Parser_Module_updateTokens___closed__2));
v___x_9_ = lean_unsigned_to_nat(26u);
v___x_10_ = lean_unsigned_to_nat(24u);
v___x_11_ = ((lean_object*)(l_Lean_Parser_Module_updateTokens___closed__1));
v___x_12_ = ((lean_object*)(l_Lean_Parser_Module_updateTokens___closed__0));
v___x_13_ = l_mkPanicMessageWithDecl(v___x_12_, v___x_11_, v___x_10_, v___x_9_, v___x_8_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_Module_updateTokens(lean_object* v_tokens_14_){
_start:
{
lean_object* v___x_15_; lean_object* v_info_16_; lean_object* v___y_17_; uint8_t v___y_18_; 
v___x_15_ = l_Lean_Parser_Module_header;
v_info_16_ = lean_ctor_get(v___x_15_, 0);
lean_inc_ref(v_info_16_);
{
struct lean_results_1 _res = l_Lean_Parser_addParserTokens(v_tokens_14_, v_info_16_);
v___y_17_ = _res.v0;
v___y_18_ = _res.v1;
}
if (v___y_18_ == 0)
{
lean_object* v___x_19_; lean_object* v___x_20_; 
lean_dec(v___y_17_);
v___x_19_ = lean_obj_once(&l_Lean_Parser_Module_updateTokens___closed__3, &l_Lean_Parser_Module_updateTokens___closed__3_once, _init_l_Lean_Parser_Module_updateTokens___closed__3);
v___x_20_ = l_panic___at___00Lean_Parser_Module_updateTokens_spec__0(v___x_19_);
return v___x_20_;
}
else
{
return v___y_17_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0___redArg(lean_object* v_as_29_, lean_object* v_i_30_){
_start:
{
lean_object* v_zero_31_; uint8_t v_isZero_32_; 
v_zero_31_ = lean_unsigned_to_nat(0u);
v_isZero_32_ = lean_nat_dec_eq(v_i_30_, v_zero_31_);
if (v_isZero_32_ == 1)
{
lean_object* v___x_33_; 
lean_dec(v_i_30_);
v___x_33_ = lean_box(0);
return v___x_33_;
}
else
{
lean_object* v_one_34_; lean_object* v_n_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v_one_34_ = lean_unsigned_to_nat(1u);
v_n_35_ = lean_nat_sub(v_i_30_, v_one_34_);
lean_dec(v_i_30_);
v___x_36_ = l_Subarray_get___redArg(v_as_29_, v_n_35_);
v___x_37_ = l_Lean_Syntax_getTailInfo(v___x_36_);
lean_dec(v___x_36_);
if (lean_obj_tag(v___x_37_) == 0)
{
lean_object* v_trailing_38_; lean_object* v___x_39_; 
lean_dec(v_n_35_);
v_trailing_38_ = lean_ctor_get(v___x_37_, 2);
lean_inc_ref(v_trailing_38_);
lean_dec_ref_known(v___x_37_, 4);
v___x_39_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_39_, 0, v_trailing_38_);
return v___x_39_;
}
else
{
lean_dec(v___x_37_);
v_i_30_ = v_n_35_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0___redArg___boxed(lean_object* v_as_41_, lean_object* v_i_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0___redArg(v_as_41_, v_i_42_);
lean_dec_ref(v_as_41_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing(lean_object* v_s_44_){
_start:
{
lean_object* v___x_45_; lean_object* v_start_46_; lean_object* v_stop_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_45_ = l_Lean_Parser_SyntaxStack_toSubarray(v_s_44_);
v_start_46_ = lean_ctor_get(v___x_45_, 1);
v_stop_47_ = lean_ctor_get(v___x_45_, 2);
v___x_48_ = lean_nat_sub(v_stop_47_, v_start_46_);
v___x_49_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0___redArg(v___x_45_, v___x_48_);
lean_dec_ref(v___x_45_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0(lean_object* v_as_50_, lean_object* v_i_51_, lean_object* v_a_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0___redArg(v_as_50_, v_i_51_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0___boxed(lean_object* v_as_54_, lean_object* v_i_55_, lean_object* v_a_56_){
_start:
{
lean_object* v_res_57_; 
v_res_57_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing_spec__0(v_as_54_, v_i_55_, v_a_56_);
lean_dec_ref(v_as_54_);
return v_res_57_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage(lean_object* v_c_63_, lean_object* v_pos_64_, lean_object* v_stk_65_, lean_object* v_e_66_){
_start:
{
lean_object* v___y_68_; lean_object* v___y_69_; lean_object* v___y_70_; lean_object* v___y_71_; lean_object* v_pos_81_; lean_object* v_endPos_x3f_82_; lean_object* v_e_83_; lean_object* v_unexpectedTk_97_; lean_object* v_expected_98_; lean_object* v___y_100_; lean_object* v___y_101_; lean_object* v___y_102_; lean_object* v_pos_110_; lean_object* v_endPos_x3f_111_; lean_object* v_endPos_x3f_119_; uint8_t v___x_120_; 
v_unexpectedTk_97_ = lean_ctor_get(v_e_66_, 0);
v_expected_98_ = lean_ctor_get(v_e_66_, 2);
v_endPos_x3f_119_ = lean_box(0);
v___x_120_ = l_Lean_Syntax_isMissing(v_unexpectedTk_97_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; 
lean_inc(v_expected_98_);
lean_inc(v_unexpectedTk_97_);
lean_dec_ref(v_e_66_);
v___x_121_ = l_Lean_Syntax_getRange_x3f(v_unexpectedTk_97_, v___x_120_);
if (lean_obj_tag(v___x_121_) == 1)
{
lean_object* v_val_122_; lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_131_; 
lean_dec(v_pos_64_);
v_val_122_ = lean_ctor_get(v___x_121_, 0);
v_isSharedCheck_131_ = !lean_is_exclusive(v___x_121_);
if (v_isSharedCheck_131_ == 0)
{
v___x_124_ = v___x_121_;
v_isShared_125_ = v_isSharedCheck_131_;
goto v_resetjp_123_;
}
else
{
lean_inc(v_val_122_);
lean_dec(v___x_121_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_131_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
lean_object* v_start_126_; lean_object* v_stop_127_; lean_object* v_endPos_x3f_129_; 
v_start_126_ = lean_ctor_get(v_val_122_, 0);
lean_inc(v_start_126_);
v_stop_127_ = lean_ctor_get(v_val_122_, 1);
lean_inc(v_stop_127_);
lean_dec(v_val_122_);
if (v_isShared_125_ == 0)
{
lean_ctor_set(v___x_124_, 0, v_stop_127_);
v_endPos_x3f_129_ = v___x_124_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v_stop_127_);
v_endPos_x3f_129_ = v_reuseFailAlloc_130_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
v_pos_110_ = v_start_126_;
v_endPos_x3f_111_ = v_endPos_x3f_129_;
goto v___jp_109_;
}
}
}
else
{
lean_dec(v___x_121_);
v_pos_110_ = v_pos_64_;
v_endPos_x3f_111_ = v_endPos_x3f_119_;
goto v___jp_109_;
}
}
else
{
lean_dec_ref(v_stk_65_);
v_pos_81_ = v_pos_64_;
v_endPos_x3f_82_ = v_endPos_x3f_119_;
v_e_83_ = v_e_66_;
goto v___jp_80_;
}
v___jp_67_:
{
uint8_t v___x_72_; uint8_t v___x_73_; uint8_t v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_72_ = 1;
v___x_73_ = 2;
v___x_74_ = 0;
v___x_75_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__0));
v___x_76_ = l_Lean_Parser_Error_toString(v___y_68_);
v___x_77_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
v___x_78_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_78_, 0, v___x_77_);
v___x_79_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_79_, 0, v___y_69_);
lean_ctor_set(v___x_79_, 1, v___y_70_);
lean_ctor_set(v___x_79_, 2, v___y_71_);
lean_ctor_set(v___x_79_, 3, v___x_75_);
lean_ctor_set(v___x_79_, 4, v___x_78_);
lean_ctor_set_uint8(v___x_79_, sizeof(void*)*5, v___x_72_);
lean_ctor_set_uint8(v___x_79_, sizeof(void*)*5 + 1, v___x_73_);
lean_ctor_set_uint8(v___x_79_, sizeof(void*)*5 + 2, v___x_74_);
return v___x_79_;
}
v___jp_80_:
{
lean_object* v_fileName_84_; lean_object* v_fileMap_85_; lean_object* v___x_86_; 
v_fileName_84_ = lean_ctor_get(v_c_63_, 1);
lean_inc_ref(v_fileName_84_);
v_fileMap_85_ = lean_ctor_get(v_c_63_, 2);
lean_inc_ref_n(v_fileMap_85_, 2);
lean_dec_ref(v_c_63_);
v___x_86_ = l_Lean_FileMap_toPosition(v_fileMap_85_, v_pos_81_);
lean_dec(v_pos_81_);
if (!lean_is_scalar(v_endPos_x3f_82_))
{
lean_object* v_val_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_96_; 
v_val_88_ = lean_ctor_get(v_endPos_x3f_82_, 0);
v_isSharedCheck_96_ = !lean_is_exclusive(v_endPos_x3f_82_);
if (v_isSharedCheck_96_ == 0)
{
v___x_90_ = v_endPos_x3f_82_;
v_isShared_91_ = v_isSharedCheck_96_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_val_88_);
lean_dec(v_endPos_x3f_82_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_96_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v___x_92_; lean_object* v___x_94_; 
v___x_92_ = l_Lean_FileMap_toPosition(v_fileMap_85_, v_val_88_);
lean_dec(v_val_88_);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 0, v___x_92_);
v___x_94_ = v___x_90_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_95_; 
v_reuseFailAlloc_95_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_95_, 0, v___x_92_);
v___x_94_ = v_reuseFailAlloc_95_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
v___y_68_ = v_e_83_;
v___y_69_ = v_fileName_84_;
v___y_70_ = v___x_86_;
v___y_71_ = v___x_94_;
goto v___jp_67_;
}
}
}
else
{
lean_object* v___x_87_; 
lean_dec_ref(v_fileMap_85_);
v___x_87_ = lean_box(0);
v___y_68_ = v_e_83_;
v___y_69_ = v_fileName_84_;
v___y_70_ = v___x_86_;
v___y_71_ = v___x_87_;
goto v___jp_67_;
}
}
v___jp_99_:
{
lean_object* v_e_103_; lean_object* v___x_104_; 
v_e_103_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_e_103_, 0, v_unexpectedTk_97_);
lean_ctor_set(v_e_103_, 1, v___y_102_);
lean_ctor_set(v_e_103_, 2, v_expected_98_);
v___x_104_ = l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage_lastTrailing(v_stk_65_);
if (lean_obj_tag(v___x_104_) == 1)
{
lean_object* v_val_105_; lean_object* v_startPos_106_; lean_object* v_stopPos_107_; uint8_t v_decide_108_; 
v_val_105_ = lean_ctor_get(v___x_104_, 0);
lean_inc(v_val_105_);
lean_dec_ref_known(v___x_104_, 1);
v_startPos_106_ = lean_ctor_get(v_val_105_, 1);
lean_inc(v_startPos_106_);
v_stopPos_107_ = lean_ctor_get(v_val_105_, 2);
lean_inc(v_stopPos_107_);
lean_dec(v_val_105_);
v_decide_108_ = lean_nat_dec_eq(v_stopPos_107_, v___y_100_);
lean_dec(v_stopPos_107_);
if (v_decide_108_ == 0)
{
lean_dec(v_startPos_106_);
v_pos_81_ = v___y_100_;
v_endPos_x3f_82_ = v___y_101_;
v_e_83_ = v_e_103_;
goto v___jp_80_;
}
else
{
lean_dec(v___y_100_);
v_pos_81_ = v_startPos_106_;
v_endPos_x3f_82_ = v___y_101_;
v_e_83_ = v_e_103_;
goto v___jp_80_;
}
}
else
{
lean_dec(v___x_104_);
v_pos_81_ = v___y_100_;
v_endPos_x3f_82_ = v___y_101_;
v_e_83_ = v_e_103_;
goto v___jp_80_;
}
}
v___jp_109_:
{
switch(lean_obj_tag(v_unexpectedTk_97_))
{
case 3:
{
lean_object* v___x_112_; 
v___x_112_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__1));
v___y_100_ = v_pos_110_;
v___y_101_ = v_endPos_x3f_111_;
v___y_102_ = v___x_112_;
goto v___jp_99_;
}
case 2:
{
lean_object* v_val_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v_val_113_ = lean_ctor_get(v_unexpectedTk_97_, 1);
v___x_114_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__2));
v___x_115_ = lean_string_append(v___x_114_, v_val_113_);
v___x_116_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__3));
v___x_117_ = lean_string_append(v___x_115_, v___x_116_);
v___y_100_ = v_pos_110_;
v___y_101_ = v_endPos_x3f_111_;
v___y_102_ = v___x_117_;
goto v___jp_99_;
}
default: 
{
lean_object* v___x_118_; 
v___x_118_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__4));
v___y_100_ = v_pos_110_;
v___y_101_ = v_endPos_x3f_111_;
v___y_102_ = v___x_118_;
goto v___jp_99_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_setLeadingStart(lean_object* v_stx_132_, lean_object* v_startPos_133_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l_Lean_Syntax_getHeadInfo_x3f(v_stx_132_);
if (lean_obj_tag(v___x_138_) == 1)
{
lean_object* v_val_139_; 
v_val_139_ = lean_ctor_get(v___x_138_, 0);
lean_inc(v_val_139_);
lean_dec_ref_known(v___x_138_, 1);
if (lean_obj_tag(v_val_139_) == 0)
{
lean_object* v_leading_140_; lean_object* v_pos_141_; lean_object* v_trailing_142_; lean_object* v_endPos_143_; lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_164_; 
v_leading_140_ = lean_ctor_get(v_val_139_, 0);
v_pos_141_ = lean_ctor_get(v_val_139_, 1);
v_trailing_142_ = lean_ctor_get(v_val_139_, 2);
v_endPos_143_ = lean_ctor_get(v_val_139_, 3);
v_isSharedCheck_164_ = !lean_is_exclusive(v_val_139_);
if (v_isSharedCheck_164_ == 0)
{
v___x_145_ = v_val_139_;
v_isShared_146_ = v_isSharedCheck_164_;
goto v_resetjp_144_;
}
else
{
lean_inc(v_endPos_143_);
lean_inc(v_trailing_142_);
lean_inc(v_pos_141_);
lean_inc(v_leading_140_);
lean_dec(v_val_139_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_164_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
lean_object* v_str_147_; lean_object* v_stopPos_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_162_; 
v_str_147_ = lean_ctor_get(v_leading_140_, 0);
v_stopPos_148_ = lean_ctor_get(v_leading_140_, 2);
v_isSharedCheck_162_ = !lean_is_exclusive(v_leading_140_);
if (v_isSharedCheck_162_ == 0)
{
lean_object* v_unused_163_; 
v_unused_163_ = lean_ctor_get(v_leading_140_, 1);
lean_dec(v_unused_163_);
v___x_150_ = v_leading_140_;
v_isShared_151_ = v_isSharedCheck_162_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_stopPos_148_);
lean_inc(v_str_147_);
lean_dec(v_leading_140_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_162_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_153_; 
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 1, v_startPos_133_);
v___x_153_ = v___x_150_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v_str_147_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_startPos_133_);
lean_ctor_set(v_reuseFailAlloc_161_, 2, v_stopPos_148_);
v___x_153_ = v_reuseFailAlloc_161_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
lean_object* v___x_155_; 
if (v_isShared_146_ == 0)
{
lean_ctor_set(v___x_145_, 0, v___x_153_);
v___x_155_ = v___x_145_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v___x_153_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_pos_141_);
lean_ctor_set(v_reuseFailAlloc_160_, 2, v_trailing_142_);
lean_ctor_set(v_reuseFailAlloc_160_, 3, v_endPos_143_);
v___x_155_ = v_reuseFailAlloc_160_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
lean_object* v___x_156_; uint8_t v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_156_ = l_Lean_Syntax_setHeadInfo(v_stx_132_, v___x_155_);
v___x_157_ = 1;
v___x_158_ = lean_box(v___x_157_);
v___x_159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_159_, 0, v___x_156_);
lean_ctor_set(v___x_159_, 1, v___x_158_);
return v___x_159_;
}
}
}
}
}
else
{
lean_dec(v_val_139_);
lean_dec(v_startPos_133_);
goto v___jp_134_;
}
}
else
{
lean_dec(v___x_138_);
lean_dec(v_startPos_133_);
goto v___jp_134_;
}
v___jp_134_:
{
uint8_t v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_135_ = 0;
v___x_136_ = lean_box(v___x_135_);
v___x_137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_137_, 0, v_stx_132_);
lean_ctor_set(v___x_137_, 1, v___x_136_);
return v___x_137_;
}
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_parseHeader_spec__0(lean_object* v_x_165_, lean_object* v_x_166_){
_start:
{
if (!lean_is_scalar(v_x_165_))
{
if (!lean_is_scalar(v_x_166_))
{
lean_object* v_val_170_; lean_object* v_val_171_; uint8_t v___x_172_; 
v_val_170_ = lean_ctor_get(v_x_165_, 0);
v_val_171_ = lean_ctor_get(v_x_166_, 0);
v___x_172_ = l_Lean_Parser_instBEqError_beq(v_val_170_, v_val_171_);
return v___x_172_;
}
else
{
uint8_t v___x_169_; 
v___x_169_ = 0;
return v___x_169_;
}
}
else
{
if (!lean_is_scalar(v_x_166_))
{
uint8_t v___x_168_; 
v___x_168_ = 0;
return v___x_168_;
}
else
{
uint8_t v___x_167_; 
v___x_167_ = 1;
return v___x_167_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_parseHeader_spec__0___boxed(lean_object* v_x_173_, lean_object* v_x_174_){
_start:
{
uint8_t v_res_175_; lean_object* v_r_176_; 
v_res_175_ = l_instBEqOption_beq___at___00Lean_Parser_parseHeader_spec__0(v_x_173_, v_x_174_);
lean_dec(v_x_174_);
lean_dec(v_x_173_);
v_r_176_ = lean_box(v_res_175_);
return v_r_176_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__1(lean_object* v_inputCtx_177_, lean_object* v_as_178_, size_t v_sz_179_, size_t v_i_180_, lean_object* v_b_181_){
_start:
{
uint8_t v___x_183_; 
v___x_183_ = lean_usize_dec_lt(v_i_180_, v_sz_179_);
if (v___x_183_ == 0)
{
uint8_t v_tag_184_; 
lean_dec_ref(v_inputCtx_177_);
v_tag_184_ = 0;
struct lean_results_1 _res = {v_b_181_, v_tag_184_};
return _res;
}
else
{
lean_object* v_a_185_; lean_object* v_snd_186_; lean_object* v_fst_187_; lean_object* v_fst_188_; lean_object* v_snd_189_; lean_object* v___x_190_; lean_object* v___x_191_; size_t v___x_192_; size_t v___x_193_; 
v_a_185_ = lean_array_uget_borrowed(v_as_178_, v_i_180_);
v_snd_186_ = lean_ctor_get(v_a_185_, 1);
v_fst_187_ = lean_ctor_get(v_a_185_, 0);
v_fst_188_ = lean_ctor_get(v_snd_186_, 0);
v_snd_189_ = lean_ctor_get(v_snd_186_, 1);
lean_inc(v_snd_189_);
lean_inc(v_fst_188_);
lean_inc(v_fst_187_);
lean_inc_ref(v_inputCtx_177_);
v___x_190_ = l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage(v_inputCtx_177_, v_fst_187_, v_fst_188_, v_snd_189_);
v___x_191_ = l_Lean_MessageLog_add(v___x_190_, v_b_181_);
v___x_192_ = ((size_t)1ULL);
v___x_193_ = lean_usize_add(v_i_180_, v___x_192_);
v_i_180_ = v___x_193_;
v_b_181_ = v___x_191_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__1___boxed(lean_object* v_inputCtx_196_, lean_object* v_as_197_, lean_object* v_sz_198_, lean_object* v_i_199_, lean_object* v_b_200_, lean_object* v___y_201_){
_start:
{
size_t v_sz_boxed_202_; size_t v_i_boxed_203_; lean_object* v_res_204_; 
v_sz_boxed_202_ = lean_unbox_usize(v_sz_198_);
lean_dec(v_sz_198_);
v_i_boxed_203_ = lean_unbox_usize(v_i_199_);
lean_dec(v_i_199_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__1(v_inputCtx_196_, v_as_197_, v_sz_boxed_202_, v_i_boxed_203_, v_b_200_);
v_res_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_204_, 0, _res.v0);
}
lean_dec_ref(v_as_197_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(uint8_t v___x_205_, lean_object* v_inputCtx_206_, lean_object* v_ref_207_, lean_object* v_msg_208_){
_start:
{
uint8_t v___x_209_; lean_object* v___y_211_; lean_object* v___y_212_; lean_object* v___y_213_; lean_object* v___y_214_; lean_object* v___y_221_; lean_object* v___x_227_; 
v___x_209_ = 0;
v___x_227_ = l_Lean_Syntax_getPos_x3f(v_ref_207_, v___x_209_);
if (!lean_is_scalar(v___x_227_))
{
lean_object* v_val_229_; 
v_val_229_ = lean_ctor_get(v___x_227_, 0);
lean_inc(v_val_229_);
lean_dec_ref_known(v___x_227_, 1);
v___y_221_ = v_val_229_;
goto v___jp_220_;
}
else
{
lean_object* v___x_228_; 
v___x_228_ = lean_unsigned_to_nat(0u);
v___y_221_ = v___x_228_;
goto v___jp_220_;
}
v___jp_210_:
{
lean_object* v___x_215_; lean_object* v___x_216_; uint8_t v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_215_ = l_Lean_FileMap_toPosition(v___y_211_, v___y_214_);
lean_dec(v___y_214_);
v___x_216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_216_, 0, v___x_215_);
v___x_217_ = 2;
v___x_218_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__0));
v___x_219_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_219_, 0, v___y_212_);
lean_ctor_set(v___x_219_, 1, v___y_213_);
lean_ctor_set(v___x_219_, 2, v___x_216_);
lean_ctor_set(v___x_219_, 3, v___x_218_);
lean_ctor_set(v___x_219_, 4, v_msg_208_);
lean_ctor_set_uint8(v___x_219_, sizeof(void*)*5, v___x_205_);
lean_ctor_set_uint8(v___x_219_, sizeof(void*)*5 + 1, v___x_217_);
lean_ctor_set_uint8(v___x_219_, sizeof(void*)*5 + 2, v___x_209_);
return v___x_219_;
}
v___jp_220_:
{
lean_object* v_fileName_222_; lean_object* v_fileMap_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v_fileName_222_ = lean_ctor_get(v_inputCtx_206_, 1);
lean_inc_ref(v_fileName_222_);
v_fileMap_223_ = lean_ctor_get(v_inputCtx_206_, 2);
lean_inc_ref_n(v_fileMap_223_, 2);
lean_dec_ref(v_inputCtx_206_);
v___x_224_ = l_Lean_FileMap_toPosition(v_fileMap_223_, v___y_221_);
v___x_225_ = l_Lean_Syntax_getTailPos_x3f(v_ref_207_, v___x_209_);
if (!lean_is_scalar(v___x_225_))
{
lean_object* v_val_226_; 
lean_dec(v___y_221_);
v_val_226_ = lean_ctor_get(v___x_225_, 0);
lean_inc(v_val_226_);
lean_dec_ref_known(v___x_225_, 1);
v___y_211_ = v_fileMap_223_;
v___y_212_ = v_fileName_222_;
v___y_213_ = v___x_224_;
v___y_214_ = v_val_226_;
goto v___jp_210_;
}
else
{
v___y_211_ = v_fileMap_223_;
v___y_212_ = v_fileName_222_;
v___y_213_ = v___x_224_;
v___y_214_ = v___y_221_;
goto v___jp_210_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0___boxed(lean_object* v___x_230_, lean_object* v_inputCtx_231_, lean_object* v_ref_232_, lean_object* v_msg_233_){
_start:
{
uint8_t v___x_2925__boxed_234_; lean_object* v_res_235_; 
v___x_2925__boxed_234_ = lean_unbox(v___x_230_);
v_res_235_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(v___x_2925__boxed_234_, v_inputCtx_231_, v_ref_232_, v_msg_233_);
lean_dec(v_ref_232_);
return v_res_235_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2(lean_object* v_inputCtx_281_, lean_object* v_moduleTk_x3f_282_, lean_object* v_as_283_, size_t v_sz_284_, size_t v_i_285_, lean_object* v_b_286_){
_start:
{
lean_object* v_a_289_; uint8_t v___x_294_; 
v___x_294_ = lean_usize_dec_lt(v_i_285_, v_sz_284_);
if (v___x_294_ == 0)
{
uint8_t v_tag_295_; 
lean_dec_ref(v_inputCtx_281_);
v_tag_295_ = 0;
struct lean_results_1 _res = {v_b_286_, v_tag_295_};
return _res;
}
else
{
lean_object* v___x_296_; lean_object* v_a_297_; uint8_t v___x_298_; 
v___x_296_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__4));
v_a_297_ = lean_array_uget_borrowed(v_as_283_, v_i_285_);
lean_inc(v_a_297_);
v___x_298_ = l_Lean_Syntax_isOfKind(v_a_297_, v___x_296_);
if (v___x_298_ == 0)
{
v_a_289_ = v_b_286_;
goto v___jp_288_;
}
else
{
lean_object* v___y_300_; lean_object* v_messages_301_; lean_object* v___y_307_; lean_object* v___y_308_; lean_object* v_messages_309_; lean_object* v___x_314_; lean_object* v___y_316_; lean_object* v___y_317_; lean_object* v_allTk_x3f_318_; lean_object* v___x_355_; lean_object* v___y_357_; lean_object* v_metaTk_x3f_358_; lean_object* v_pubTk_x3f_370_; lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_314_ = lean_unsigned_to_nat(0u);
v___x_355_ = lean_unsigned_to_nat(1u);
v___x_380_ = l_Lean_Syntax_getArg(v_a_297_, v___x_314_);
v___x_381_ = l_Lean_Syntax_isNone(v___x_380_);
if (v___x_381_ == 0)
{
uint8_t v___x_382_; 
lean_inc(v___x_380_);
v___x_382_ = l_Lean_Syntax_matchesNull(v___x_380_, v___x_355_);
if (v___x_382_ == 0)
{
lean_dec(v___x_380_);
v_a_289_ = v_b_286_;
goto v___jp_288_;
}
else
{
lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v___x_385_; 
v___x_383_ = l_Lean_Syntax_getArg(v___x_380_, v___x_314_);
lean_dec(v___x_380_);
v___x_384_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__22));
lean_inc(v___x_383_);
v___x_385_ = l_Lean_Syntax_isOfKind(v___x_383_, v___x_384_);
if (v___x_385_ == 0)
{
lean_dec(v___x_383_);
v_a_289_ = v_b_286_;
goto v___jp_288_;
}
else
{
lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_386_ = l_Lean_Syntax_getArg(v___x_383_, v___x_314_);
lean_dec(v___x_383_);
v___x_387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
v_pubTk_x3f_370_ = v___x_387_;
goto v___jp_369_;
}
}
}
else
{
lean_object* v___x_388_; 
lean_dec(v___x_380_);
v___x_388_ = lean_box(0);
v_pubTk_x3f_370_ = v___x_388_;
goto v___jp_369_;
}
v___jp_299_:
{
if (lean_obj_tag(v___y_300_) == 1)
{
lean_object* v_val_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v_val_302_ = lean_ctor_get(v___y_300_, 0);
lean_inc(v_val_302_);
lean_dec_ref_known(v___y_300_, 1);
v___x_303_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__7));
lean_inc_ref(v_inputCtx_281_);
v___x_304_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(v___x_298_, v_inputCtx_281_, v_val_302_, v___x_303_);
lean_dec(v_val_302_);
v___x_305_ = l_Lean_MessageLog_add(v___x_304_, v_messages_301_);
v_a_289_ = v___x_305_;
goto v___jp_288_;
}
else
{
lean_dec(v___y_300_);
v_a_289_ = v_messages_301_;
goto v___jp_288_;
}
}
v___jp_306_:
{
if (lean_obj_tag(v___y_307_) == 1)
{
lean_object* v_val_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v_val_310_ = lean_ctor_get(v___y_307_, 0);
lean_inc(v_val_310_);
lean_dec_ref_known(v___y_307_, 1);
v___x_311_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__10));
lean_inc_ref(v_inputCtx_281_);
v___x_312_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(v___x_298_, v_inputCtx_281_, v_val_310_, v___x_311_);
lean_dec(v_val_310_);
v___x_313_ = l_Lean_MessageLog_add(v___x_312_, v_messages_309_);
v___y_300_ = v___y_308_;
v_messages_301_ = v___x_313_;
goto v___jp_299_;
}
else
{
lean_dec(v___y_307_);
v___y_300_ = v___y_308_;
v_messages_301_ = v_messages_309_;
goto v___jp_299_;
}
}
v___jp_315_:
{
lean_object* v___x_319_; lean_object* v___x_320_; uint8_t v___x_321_; 
v___x_319_ = lean_unsigned_to_nat(5u);
v___x_320_ = l_Lean_Syntax_getArg(v_a_297_, v___x_319_);
v___x_321_ = l_Lean_Syntax_matchesNull(v___x_320_, v___x_314_);
if (v___x_321_ == 0)
{
lean_dec(v_allTk_x3f_318_);
lean_dec(v___y_317_);
lean_dec(v___y_316_);
v_a_289_ = v_b_286_;
goto v___jp_288_;
}
else
{
if (!lean_is_scalar(v_moduleTk_x3f_282_))
{
lean_dec(v___y_317_);
if (lean_obj_tag(v_allTk_x3f_318_) == 1)
{
if (!lean_is_scalar(v___y_316_))
{
lean_object* v_val_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_354_; 
v_val_326_ = lean_ctor_get(v_allTk_x3f_318_, 0);
v_isSharedCheck_354_ = !lean_is_exclusive(v_allTk_x3f_318_);
if (v_isSharedCheck_354_ == 0)
{
v___x_328_ = v_allTk_x3f_318_;
v_isShared_329_ = v_isSharedCheck_354_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_val_326_);
lean_dec(v_allTk_x3f_318_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_354_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_352_; 
v_isSharedCheck_352_ = !lean_is_exclusive(v___y_316_);
if (v_isSharedCheck_352_ == 0)
{
lean_object* v_unused_353_; 
v_unused_353_ = lean_ctor_get(v___y_316_, 0);
lean_dec(v_unused_353_);
v___x_331_ = v___y_316_;
v_isShared_332_ = v_isSharedCheck_352_;
goto v_resetjp_330_;
}
else
{
lean_dec(v___y_316_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_352_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_345_; 
v___x_333_ = lean_unsigned_to_nat(4u);
v___x_334_ = l_Lean_Syntax_getArg(v_a_297_, v___x_333_);
v___x_335_ = l_Lean_TSyntax_getId(v___x_334_);
lean_dec(v___x_334_);
v___x_336_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__14));
v___x_337_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_335_, v___x_321_);
v___x_338_ = lean_string_append(v___x_336_, v___x_337_);
v___x_339_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__15));
v___x_340_ = lean_string_append(v___x_338_, v___x_339_);
v___x_341_ = lean_string_append(v___x_340_, v___x_337_);
lean_dec_ref(v___x_337_);
v___x_342_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__16));
v___x_343_ = lean_string_append(v___x_341_, v___x_342_);
if (v_isShared_332_ == 0)
{
lean_ctor_set_tag(v___x_331_, 3);
lean_ctor_set(v___x_331_, 0, v___x_343_);
v___x_345_ = v___x_331_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v___x_343_);
v___x_345_ = v_reuseFailAlloc_351_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
lean_object* v___x_347_; 
if (v_isShared_329_ == 0)
{
lean_ctor_set_tag(v___x_328_, 0);
lean_ctor_set(v___x_328_, 0, v___x_345_);
v___x_347_ = v___x_328_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v___x_345_);
v___x_347_ = v_reuseFailAlloc_350_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
lean_object* v___x_348_; lean_object* v___x_349_; 
lean_inc_ref(v_inputCtx_281_);
v___x_348_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(v___x_298_, v_inputCtx_281_, v_val_326_, v___x_347_);
lean_dec(v_val_326_);
v___x_349_ = l_Lean_MessageLog_add(v___x_348_, v_b_286_);
v_a_289_ = v___x_349_;
goto v___jp_288_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_allTk_x3f_318_, 1);
v_a_289_ = v_b_286_;
goto v___jp_288_;
}
}
else
{
lean_dec(v_allTk_x3f_318_);
lean_dec(v___y_316_);
v_a_289_ = v_b_286_;
goto v___jp_288_;
}
}
else
{
if (lean_obj_tag(v___y_316_) == 1)
{
lean_object* v_val_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; 
v_val_322_ = lean_ctor_get(v___y_316_, 0);
lean_inc(v_val_322_);
lean_dec_ref_known(v___y_316_, 1);
v___x_323_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__13));
lean_inc_ref(v_inputCtx_281_);
v___x_324_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(v___x_298_, v_inputCtx_281_, v_val_322_, v___x_323_);
lean_dec(v_val_322_);
v___x_325_ = l_Lean_MessageLog_add(v___x_324_, v_b_286_);
v___y_307_ = v___y_317_;
v___y_308_ = v_allTk_x3f_318_;
v_messages_309_ = v___x_325_;
goto v___jp_306_;
}
else
{
lean_dec(v___y_316_);
v___y_307_ = v___y_317_;
v___y_308_ = v_allTk_x3f_318_;
v_messages_309_ = v_b_286_;
goto v___jp_306_;
}
}
}
}
v___jp_356_:
{
lean_object* v___x_359_; lean_object* v___x_360_; uint8_t v___x_361_; 
v___x_359_ = lean_unsigned_to_nat(3u);
v___x_360_ = l_Lean_Syntax_getArg(v_a_297_, v___x_359_);
v___x_361_ = l_Lean_Syntax_isNone(v___x_360_);
if (v___x_361_ == 0)
{
uint8_t v___x_362_; 
lean_inc(v___x_360_);
v___x_362_ = l_Lean_Syntax_matchesNull(v___x_360_, v___x_355_);
if (v___x_362_ == 0)
{
lean_dec(v___x_360_);
lean_dec(v_metaTk_x3f_358_);
lean_dec(v___y_357_);
v_a_289_ = v_b_286_;
goto v___jp_288_;
}
else
{
lean_object* v___x_363_; lean_object* v___x_364_; uint8_t v___x_365_; 
v___x_363_ = l_Lean_Syntax_getArg(v___x_360_, v___x_314_);
lean_dec(v___x_360_);
v___x_364_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__18));
lean_inc(v___x_363_);
v___x_365_ = l_Lean_Syntax_isOfKind(v___x_363_, v___x_364_);
if (v___x_365_ == 0)
{
lean_dec(v___x_363_);
lean_dec(v_metaTk_x3f_358_);
lean_dec(v___y_357_);
v_a_289_ = v_b_286_;
goto v___jp_288_;
}
else
{
lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_366_ = l_Lean_Syntax_getArg(v___x_363_, v___x_314_);
lean_dec(v___x_363_);
v___x_367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_367_, 0, v___x_366_);
v___y_316_ = v___y_357_;
v___y_317_ = v_metaTk_x3f_358_;
v_allTk_x3f_318_ = v___x_367_;
goto v___jp_315_;
}
}
}
else
{
lean_object* v___x_368_; 
lean_dec(v___x_360_);
v___x_368_ = lean_box(0);
v___y_316_ = v___y_357_;
v___y_317_ = v_metaTk_x3f_358_;
v_allTk_x3f_318_ = v___x_368_;
goto v___jp_315_;
}
}
v___jp_369_:
{
lean_object* v___x_371_; uint8_t v___x_372_; 
v___x_371_ = l_Lean_Syntax_getArg(v_a_297_, v___x_355_);
v___x_372_ = l_Lean_Syntax_isNone(v___x_371_);
if (v___x_372_ == 0)
{
uint8_t v___x_373_; 
lean_inc(v___x_371_);
v___x_373_ = l_Lean_Syntax_matchesNull(v___x_371_, v___x_355_);
if (v___x_373_ == 0)
{
lean_dec(v___x_371_);
lean_dec(v_pubTk_x3f_370_);
v_a_289_ = v_b_286_;
goto v___jp_288_;
}
else
{
lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_374_ = l_Lean_Syntax_getArg(v___x_371_, v___x_314_);
lean_dec(v___x_371_);
v___x_375_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__20));
lean_inc(v___x_374_);
v___x_376_ = l_Lean_Syntax_isOfKind(v___x_374_, v___x_375_);
if (v___x_376_ == 0)
{
lean_dec(v___x_374_);
lean_dec(v_pubTk_x3f_370_);
v_a_289_ = v_b_286_;
goto v___jp_288_;
}
else
{
lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_377_ = l_Lean_Syntax_getArg(v___x_374_, v___x_314_);
lean_dec(v___x_374_);
v___x_378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_378_, 0, v___x_377_);
v___y_357_ = v_pubTk_x3f_370_;
v_metaTk_x3f_358_ = v___x_378_;
goto v___jp_356_;
}
}
}
else
{
lean_object* v___x_379_; 
lean_dec(v___x_371_);
v___x_379_ = lean_box(0);
v___y_357_ = v_pubTk_x3f_370_;
v_metaTk_x3f_358_ = v___x_379_;
goto v___jp_356_;
}
}
}
}
v___jp_288_:
{
size_t v___x_290_; size_t v___x_291_; 
v___x_290_ = ((size_t)1ULL);
v___x_291_ = lean_usize_add(v_i_285_, v___x_290_);
v_i_285_ = v___x_291_;
v_b_286_ = v_a_289_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___boxed(lean_object* v_inputCtx_389_, lean_object* v_moduleTk_x3f_390_, lean_object* v_as_391_, lean_object* v_sz_392_, lean_object* v_i_393_, lean_object* v_b_394_, lean_object* v___y_395_){
_start:
{
size_t v_sz_boxed_396_; size_t v_i_boxed_397_; lean_object* v_res_398_; 
v_sz_boxed_396_ = lean_unbox_usize(v_sz_392_);
lean_dec(v_sz_392_);
v_i_boxed_397_ = lean_unbox_usize(v_i_393_);
lean_dec(v_i_393_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2(v_inputCtx_389_, v_moduleTk_x3f_390_, v_as_391_, v_sz_boxed_396_, v_i_boxed_397_, v_b_394_);
v_res_398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_398_, 0, _res.v0);
}
lean_dec_ref(v_as_391_);
lean_dec(v_moduleTk_x3f_390_);
return v_res_398_;
}
}
static lean_object* _init_l_Lean_Parser_parseHeader___closed__2(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_401_ = lean_unsigned_to_nat(32u);
v___x_402_ = lean_mk_empty_array_with_capacity(v___x_401_);
v___x_403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_403_, 0, v___x_402_);
return v___x_403_;
}
}
static lean_object* _init_l_Lean_Parser_parseHeader___closed__3(void){
_start:
{
size_t v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_404_ = ((size_t)5ULL);
v___x_405_ = lean_unsigned_to_nat(0u);
v___x_406_ = lean_unsigned_to_nat(32u);
v___x_407_ = lean_mk_empty_array_with_capacity(v___x_406_);
v___x_408_ = lean_obj_once(&l_Lean_Parser_parseHeader___closed__2, &l_Lean_Parser_parseHeader___closed__2_once, _init_l_Lean_Parser_parseHeader___closed__2);
v___x_409_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_409_, 0, v___x_408_);
lean_ctor_set(v___x_409_, 1, v___x_407_);
lean_ctor_set(v___x_409_, 2, v___x_405_);
lean_ctor_set(v___x_409_, 3, v___x_405_);
lean_ctor_set_usize(v___x_409_, 4, v___x_404_);
return v___x_409_;
}
}
static lean_object* _init_l_Lean_Parser_parseHeader___closed__4(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_410_ = l_Lean_NameSet_empty;
v___x_411_ = lean_obj_once(&l_Lean_Parser_parseHeader___closed__3, &l_Lean_Parser_parseHeader___closed__3_once, _init_l_Lean_Parser_parseHeader___closed__3);
v___x_412_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_412_, 0, v___x_411_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
lean_ctor_set(v___x_412_, 2, v___x_410_);
return v___x_412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_parseHeader(lean_object* v_inputCtx_425_, lean_object* v_startPos_426_){
_start:
{
lean_object* v___x_428_; uint32_t v___x_429_; lean_object* v___y_430_; uint8_t v___y_431_; 
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = 0;
{
struct lean_results_1 _res = l_Lean_mkEmptyEnvironment(v___x_429_);
v___y_430_ = _res.v0;
v___y_431_ = _res.v1;
}
if (v___y_431_ == 0)
{
lean_object* v___x_432_; lean_object* v_fn_433_; lean_object* v_inputString_434_; lean_object* v___x_435_; lean_object* v_stxStack_436_; lean_object* v_lhsPrec_437_; lean_object* v_cache_438_; lean_object* v_errorMsg_439_; lean_object* v_recoveredErrors_440_; lean_object* v___x_442_; uint8_t v_isShared_443_; uint8_t v_isSharedCheck_542_; 
v___x_432_ = l_Lean_Parser_Module_header;
v_fn_433_ = lean_ctor_get(v___x_432_, 1);
v_inputString_434_ = lean_ctor_get(v_inputCtx_425_, 0);
v___x_435_ = l_Lean_Parser_mkParserState(v_inputString_434_);
v_stxStack_436_ = lean_ctor_get(v___x_435_, 0);
v_lhsPrec_437_ = lean_ctor_get(v___x_435_, 1);
v_cache_438_ = lean_ctor_get(v___x_435_, 3);
v_errorMsg_439_ = lean_ctor_get(v___x_435_, 4);
v_recoveredErrors_440_ = lean_ctor_get(v___x_435_, 5);
v_isSharedCheck_542_ = !lean_is_exclusive(v___x_435_);
if (v_isSharedCheck_542_ == 0)
{
lean_object* v_unused_543_; 
v_unused_543_ = lean_ctor_get(v___x_435_, 2);
lean_dec(v_unused_543_);
v___x_442_ = v___x_435_;
v_isShared_443_ = v_isSharedCheck_542_;
goto v_resetjp_441_;
}
else
{
lean_inc(v_recoveredErrors_440_);
lean_inc(v_errorMsg_439_);
lean_inc(v_cache_438_);
lean_inc(v_lhsPrec_437_);
lean_inc(v_stxStack_436_);
lean_dec(v___x_435_);
v___x_442_ = lean_box(0);
v_isShared_443_ = v_isSharedCheck_542_;
goto v_resetjp_441_;
}
v_resetjp_441_:
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_453_; 
v___x_444_ = l_Lean_Parser_getTokenTable(v___y_430_);
v___x_445_ = ((lean_object*)(l_Lean_Parser_parseHeader___closed__0));
lean_inc_ref(v_fn_433_);
v___x_446_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v___x_446_, 0, v___x_445_);
lean_closure_set(v___x_446_, 1, v_fn_433_);
v___x_447_ = l_Lean_Parser_Module_updateTokens(v___x_444_);
v___x_448_ = l_Lean_Options_empty;
v___x_449_ = lean_box(0);
v___x_450_ = lean_box(0);
v___x_451_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_451_, 0, v___y_430_);
lean_ctor_set(v___x_451_, 1, v___x_448_);
lean_ctor_set(v___x_451_, 2, v___x_449_);
lean_ctor_set(v___x_451_, 3, v___x_450_);
lean_inc(v_startPos_426_);
if (v_isShared_443_ == 0)
{
lean_ctor_set(v___x_442_, 2, v_startPos_426_);
v___x_453_ = v___x_442_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v_stxStack_436_);
lean_ctor_set(v_reuseFailAlloc_541_, 1, v_lhsPrec_437_);
lean_ctor_set(v_reuseFailAlloc_541_, 2, v_startPos_426_);
lean_ctor_set(v_reuseFailAlloc_541_, 3, v_cache_438_);
lean_ctor_set(v_reuseFailAlloc_541_, 4, v_errorMsg_439_);
lean_ctor_set(v_reuseFailAlloc_541_, 5, v_recoveredErrors_440_);
v___x_453_ = v_reuseFailAlloc_541_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
lean_object* v___x_454_; lean_object* v_stxStack_455_; lean_object* v_pos_456_; lean_object* v_errorMsg_457_; lean_object* v___y_459_; lean_object* v___y_460_; uint8_t v___y_461_; lean_object* v___y_462_; uint8_t v___y_468_; lean_object* v___y_469_; lean_object* v___y_470_; uint8_t v___y_471_; lean_object* v___y_475_; lean_object* v_messages_476_; lean_object* v___y_487_; lean_object* v___y_488_; lean_object* v___y_489_; size_t v___y_490_; lean_object* v___y_499_; lean_object* v___y_500_; lean_object* v___y_501_; lean_object* v___y_502_; lean_object* v___y_503_; size_t v___y_504_; lean_object* v_moduleTk_x3f_505_; lean_object* v___y_515_; uint8_t v___x_538_; 
lean_inc_ref(v_inputCtx_425_);
v___x_454_ = l_Lean_Parser_ParserFn_run(v___x_446_, v_inputCtx_425_, v___x_451_, v___x_447_, v___x_453_);
v_stxStack_455_ = lean_ctor_get(v___x_454_, 0);
v_pos_456_ = lean_ctor_get(v___x_454_, 2);
lean_inc(v_pos_456_);
v_errorMsg_457_ = lean_ctor_get(v___x_454_, 4);
lean_inc(v_errorMsg_457_);
v___x_538_ = l_Lean_Parser_SyntaxStack_isEmpty(v_stxStack_455_);
if (v___x_538_ == 0)
{
lean_object* v___x_539_; 
v___x_539_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_455_);
v___y_515_ = v___x_539_;
goto v___jp_514_;
}
else
{
lean_object* v___x_540_; 
v___x_540_ = lean_box(0);
v___y_515_ = v___x_540_;
goto v___jp_514_;
}
v___jp_458_:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; uint8_t v_tag_466_; 
v___x_463_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_463_, 0, v_pos_456_);
lean_ctor_set(v___x_463_, 1, v___y_462_);
lean_ctor_set_uint8(v___x_463_, sizeof(void*)*2, v___y_461_);
v___x_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_464_, 0, v___x_463_);
lean_ctor_set(v___x_464_, 1, v___y_460_);
v___x_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_465_, 0, v___y_459_);
lean_ctor_set(v___x_465_, 1, v___x_464_);
v_tag_466_ = 0;
struct lean_results_1 _res = {v___x_465_, v_tag_466_};
return _res;
}
v___jp_467_:
{
if (v___y_468_ == 0)
{
lean_object* v___x_472_; 
v___x_472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_472_, 0, v_startPos_426_);
v___y_459_ = v___y_469_;
v___y_460_ = v___y_470_;
v___y_461_ = v___y_471_;
v___y_462_ = v___x_472_;
goto v___jp_458_;
}
else
{
lean_object* v___x_473_; 
lean_dec(v_startPos_426_);
v___x_473_ = lean_box(0);
v___y_459_ = v___y_469_;
v___y_460_ = v___y_470_;
v___y_461_ = v___y_471_;
v___y_462_ = v___x_473_;
goto v___jp_458_;
}
}
v___jp_474_:
{
lean_object* v___x_477_; lean_object* v_fst_478_; lean_object* v_snd_479_; lean_object* v___x_480_; uint8_t v___x_481_; 
lean_inc(v_startPos_426_);
v___x_477_ = l___private_Lean_Parser_Module_0__Lean_Parser_setLeadingStart(v___y_475_, v_startPos_426_);
v_fst_478_ = lean_ctor_get(v___x_477_, 0);
lean_inc(v_fst_478_);
v_snd_479_ = lean_ctor_get(v___x_477_, 1);
lean_inc(v_snd_479_);
lean_dec_ref(v___x_477_);
v___x_480_ = lean_box(0);
v___x_481_ = l_instBEqOption_beq___at___00Lean_Parser_parseHeader_spec__0(v_errorMsg_457_, v___x_480_);
lean_dec(v_errorMsg_457_);
if (v___x_481_ == 0)
{
uint8_t v___x_482_; uint8_t v___x_483_; 
v___x_482_ = 1;
v___x_483_ = lean_unbox(v_snd_479_);
lean_dec(v_snd_479_);
v___y_468_ = v___x_483_;
v___y_469_ = v_fst_478_;
v___y_470_ = v_messages_476_;
v___y_471_ = v___x_482_;
goto v___jp_467_;
}
else
{
uint8_t v___x_484_; uint8_t v___x_485_; 
v___x_484_ = 0;
v___x_485_ = lean_unbox(v_snd_479_);
lean_dec(v_snd_479_);
v___y_468_ = v___x_485_;
v___y_469_ = v_fst_478_;
v___y_470_ = v_messages_476_;
v___y_471_ = v___x_484_;
goto v___jp_467_;
}
}
v___jp_486_:
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; size_t v_sz_494_; lean_object* v___y_495_; uint8_t v___y_496_; 
v___x_491_ = lean_unsigned_to_nat(2u);
v___x_492_ = l_Lean_Syntax_getArg(v___y_488_, v___x_491_);
v___x_493_ = l_Lean_Syntax_getArgs(v___x_492_);
lean_dec(v___x_492_);
v_sz_494_ = lean_array_size(v___x_493_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2(v_inputCtx_425_, v___y_487_, v___x_493_, v_sz_494_, v___y_490_, v___y_489_);
v___y_495_ = _res.v0;
v___y_496_ = _res.v1;
}
lean_dec_ref(v___x_493_);
lean_dec(v___y_487_);
if (v___y_496_ == 0)
{
v___y_475_ = v___y_488_;
v_messages_476_ = v___y_495_;
goto v___jp_474_;
}
else
{
uint8_t v_tag_497_; 
lean_dec(v___y_488_);
lean_dec(v_errorMsg_457_);
lean_dec(v_pos_456_);
lean_dec(v_startPos_426_);
v_tag_497_ = 1;
struct lean_results_1 _res = {v___y_495_, v_tag_497_};
return _res;
}
}
v___jp_498_:
{
lean_object* v___x_506_; lean_object* v___x_507_; uint8_t v___x_508_; 
v___x_506_ = lean_unsigned_to_nat(1u);
v___x_507_ = l_Lean_Syntax_getArg(v___y_500_, v___x_506_);
v___x_508_ = l_Lean_Syntax_isNone(v___x_507_);
if (v___x_508_ == 0)
{
uint8_t v___x_509_; 
lean_inc(v___x_507_);
v___x_509_ = l_Lean_Syntax_matchesNull(v___x_507_, v___x_506_);
if (v___x_509_ == 0)
{
lean_dec(v___x_507_);
lean_dec(v_moduleTk_x3f_505_);
lean_dec_ref(v_inputCtx_425_);
v___y_475_ = v___y_500_;
v_messages_476_ = v___y_501_;
goto v___jp_474_;
}
else
{
lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; uint8_t v___x_513_; 
v___x_510_ = l_Lean_Syntax_getArg(v___x_507_, v___x_428_);
lean_dec(v___x_507_);
v___x_511_ = ((lean_object*)(l_Lean_Parser_parseHeader___closed__1));
lean_inc_ref(v___y_499_);
lean_inc_ref(v___y_503_);
lean_inc_ref(v___y_502_);
v___x_512_ = l_Lean_Name_mkStr4(v___y_502_, v___y_503_, v___y_499_, v___x_511_);
v___x_513_ = l_Lean_Syntax_isOfKind(v___x_510_, v___x_512_);
lean_dec(v___x_512_);
if (v___x_513_ == 0)
{
lean_dec(v_moduleTk_x3f_505_);
lean_dec_ref(v_inputCtx_425_);
v___y_475_ = v___y_500_;
v_messages_476_ = v___y_501_;
goto v___jp_474_;
}
else
{
v___y_487_ = v_moduleTk_x3f_505_;
v___y_488_ = v___y_500_;
v___y_489_ = v___y_501_;
v___y_490_ = v___y_504_;
goto v___jp_486_;
}
}
}
else
{
lean_dec(v___x_507_);
v___y_487_ = v_moduleTk_x3f_505_;
v___y_488_ = v___y_500_;
v___y_489_ = v___y_501_;
v___y_490_ = v___y_504_;
goto v___jp_486_;
}
}
v___jp_514_:
{
lean_object* v___x_516_; lean_object* v___x_517_; size_t v_sz_518_; size_t v___x_519_; lean_object* v___y_520_; uint8_t v___y_521_; 
v___x_516_ = lean_obj_once(&l_Lean_Parser_parseHeader___closed__4, &l_Lean_Parser_parseHeader___closed__4_once, _init_l_Lean_Parser_parseHeader___closed__4);
v___x_517_ = l_Lean_Parser_ParserState_allErrors(v___x_454_);
v_sz_518_ = lean_array_size(v___x_517_);
v___x_519_ = ((size_t)0ULL);
lean_inc_ref(v_inputCtx_425_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__1(v_inputCtx_425_, v___x_517_, v_sz_518_, v___x_519_, v___x_516_);
v___y_520_ = _res.v0;
v___y_521_ = _res.v1;
}
lean_dec_ref(v___x_517_);
if (v___y_521_ == 0)
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_522_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0));
v___x_523_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1));
v___x_524_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2));
v___x_525_ = ((lean_object*)(l_Lean_Parser_parseHeader___closed__6));
lean_inc(v___y_515_);
v___x_526_ = l_Lean_Syntax_isOfKind(v___y_515_, v___x_525_);
if (v___x_526_ == 0)
{
lean_dec_ref(v_inputCtx_425_);
v___y_475_ = v___y_515_;
v_messages_476_ = v___y_520_;
goto v___jp_474_;
}
else
{
lean_object* v___x_527_; uint8_t v___x_528_; 
v___x_527_ = l_Lean_Syntax_getArg(v___y_515_, v___x_428_);
v___x_528_ = l_Lean_Syntax_isNone(v___x_527_);
if (v___x_528_ == 0)
{
lean_object* v___x_529_; uint8_t v___x_530_; 
v___x_529_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_527_);
v___x_530_ = l_Lean_Syntax_matchesNull(v___x_527_, v___x_529_);
if (v___x_530_ == 0)
{
lean_dec(v___x_527_);
lean_dec_ref(v_inputCtx_425_);
v___y_475_ = v___y_515_;
v_messages_476_ = v___y_520_;
goto v___jp_474_;
}
else
{
lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v___x_531_ = l_Lean_Syntax_getArg(v___x_527_, v___x_428_);
lean_dec(v___x_527_);
v___x_532_ = ((lean_object*)(l_Lean_Parser_parseHeader___closed__8));
lean_inc(v___x_531_);
v___x_533_ = l_Lean_Syntax_isOfKind(v___x_531_, v___x_532_);
if (v___x_533_ == 0)
{
lean_dec(v___x_531_);
lean_dec_ref(v_inputCtx_425_);
v___y_475_ = v___y_515_;
v_messages_476_ = v___y_520_;
goto v___jp_474_;
}
else
{
lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_534_ = l_Lean_Syntax_getArg(v___x_531_, v___x_428_);
lean_dec(v___x_531_);
v___x_535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_535_, 0, v___x_534_);
v___y_499_ = v___x_524_;
v___y_500_ = v___y_515_;
v___y_501_ = v___y_520_;
v___y_502_ = v___x_522_;
v___y_503_ = v___x_523_;
v___y_504_ = v___x_519_;
v_moduleTk_x3f_505_ = v___x_535_;
goto v___jp_498_;
}
}
}
else
{
lean_object* v___x_536_; 
lean_dec(v___x_527_);
v___x_536_ = lean_box(0);
v___y_499_ = v___x_524_;
v___y_500_ = v___y_515_;
v___y_501_ = v___y_520_;
v___y_502_ = v___x_522_;
v___y_503_ = v___x_523_;
v___y_504_ = v___x_519_;
v_moduleTk_x3f_505_ = v___x_536_;
goto v___jp_498_;
}
}
}
else
{
uint8_t v_tag_537_; 
lean_dec(v___y_515_);
lean_dec(v_errorMsg_457_);
lean_dec(v_pos_456_);
lean_dec(v_startPos_426_);
lean_dec_ref(v_inputCtx_425_);
v_tag_537_ = 1;
struct lean_results_1 _res = {v___y_520_, v_tag_537_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_544_; 
lean_dec(v_startPos_426_);
lean_dec_ref(v_inputCtx_425_);
v_tag_544_ = 1;
struct lean_results_1 _res = {v___y_430_, v_tag_544_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parseHeader___boxed(lean_object* v_inputCtx_545_, lean_object* v_startPos_546_, lean_object* v_a_547_){
_start:
{
lean_object* v_res_548_; 
{
struct lean_results_1 _res = l_Lean_Parser_parseHeader(v_inputCtx_545_, v_startPos_546_);
v_res_548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_548_, 0, _res.v0);
}
return v_res_548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI(lean_object* v_inputCtx_556_, lean_object* v_pos_557_){
_start:
{
lean_object* v___y_559_; lean_object* v_inputString_569_; lean_object* v_endPos_570_; uint8_t v___x_571_; 
v_inputString_569_ = lean_ctor_get(v_inputCtx_556_, 0);
v_endPos_570_ = lean_ctor_get(v_inputCtx_556_, 3);
v___x_571_ = lean_nat_dec_le(v_pos_557_, v_endPos_570_);
if (v___x_571_ == 0)
{
lean_object* v___x_572_; 
lean_inc(v_endPos_570_);
lean_inc(v_pos_557_);
lean_inc_ref(v_inputString_569_);
v___x_572_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_572_, 0, v_inputString_569_);
lean_ctor_set(v___x_572_, 1, v_pos_557_);
lean_ctor_set(v___x_572_, 2, v_endPos_570_);
v___y_559_ = v___x_572_;
goto v___jp_558_;
}
else
{
lean_object* v___x_573_; 
lean_inc_n(v_pos_557_, 2);
lean_inc_ref(v_inputString_569_);
v___x_573_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_573_, 0, v_inputString_569_);
lean_ctor_set(v___x_573_, 1, v_pos_557_);
lean_ctor_set(v___x_573_, 2, v_pos_557_);
v___y_559_ = v___x_573_;
goto v___jp_558_;
}
v___jp_558_:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v_atom_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; 
lean_inc(v_pos_557_);
lean_inc_ref(v___y_559_);
v___x_560_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_560_, 0, v___y_559_);
lean_ctor_set(v___x_560_, 1, v_pos_557_);
lean_ctor_set(v___x_560_, 2, v___y_559_);
lean_ctor_set(v___x_560_, 3, v_pos_557_);
v___x_561_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__0));
v_atom_562_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_562_, 0, v___x_560_);
lean_ctor_set(v_atom_562_, 1, v___x_561_);
v___x_563_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2));
v___x_564_ = lean_unsigned_to_nat(1u);
v___x_565_ = lean_mk_empty_array_with_capacity(v___x_564_);
v___x_566_ = lean_array_push(v___x_565_, v_atom_562_);
v___x_567_ = lean_box(2);
v___x_568_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
lean_ctor_set(v___x_568_, 1, v___x_563_);
lean_ctor_set(v___x_568_, 2, v___x_566_);
return v___x_568_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___boxed(lean_object* v_inputCtx_574_, lean_object* v_pos_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI(v_inputCtx_574_, v_pos_575_);
lean_dec_ref(v_inputCtx_574_);
return v_res_576_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isTerminalCommand(lean_object* v_s_588_){
_start:
{
lean_object* v___x_589_; uint8_t v___x_590_; 
v___x_589_ = ((lean_object*)(l_Lean_Parser_isTerminalCommand___closed__1));
lean_inc(v_s_588_);
v___x_590_ = l_Lean_Syntax_isOfKind(v_s_588_, v___x_589_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_591_ = ((lean_object*)(l_Lean_Parser_isTerminalCommand___closed__2));
lean_inc(v_s_588_);
v___x_592_ = l_Lean_Syntax_isOfKind(v_s_588_, v___x_591_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_593_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2));
v___x_594_ = l_Lean_Syntax_isOfKind(v_s_588_, v___x_593_);
return v___x_594_;
}
else
{
lean_dec(v_s_588_);
return v___x_592_;
}
}
else
{
lean_dec(v_s_588_);
return v___x_590_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isTerminalCommand___boxed(lean_object* v_s_595_){
_start:
{
uint8_t v_res_596_; lean_object* v_r_597_; 
v_res_596_ = l_Lean_Parser_isTerminalCommand(v_s_595_);
v_r_597_ = lean_box(v_res_596_);
return v_r_597_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput(lean_object* v_inputCtx_602_, lean_object* v_pmctx_603_, lean_object* v_pos_604_){
_start:
{
lean_object* v_inputString_605_; lean_object* v_env_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v_s_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v_s_615_; lean_object* v_errorMsg_616_; 
v_inputString_605_ = lean_ctor_get(v_inputCtx_602_, 0);
v_env_606_ = lean_ctor_get(v_pmctx_603_, 0);
v___x_607_ = lean_unsigned_to_nat(0u);
v___x_608_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__0));
v___x_609_ = l_Lean_Parser_SyntaxStack_empty;
v___x_610_ = l_Lean_Parser_initCacheForInput(v_inputString_605_);
v___x_611_ = lean_box(0);
lean_inc(v_pos_604_);
v_s_612_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_s_612_, 0, v___x_609_);
lean_ctor_set(v_s_612_, 1, v___x_607_);
lean_ctor_set(v_s_612_, 2, v_pos_604_);
lean_ctor_set(v_s_612_, 3, v___x_610_);
lean_ctor_set(v_s_612_, 4, v___x_611_);
lean_ctor_set(v_s_612_, 5, v___x_608_);
v___x_613_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__1));
v___x_614_ = l_Lean_Parser_getTokenTable(v_env_606_);
v_s_615_ = l_Lean_Parser_ParserFn_run(v___x_613_, v_inputCtx_602_, v_pmctx_603_, v___x_614_, v_s_612_);
v_errorMsg_616_ = lean_ctor_get(v_s_615_, 4);
if (!lean_is_scalar(v_errorMsg_616_))
{
lean_object* v___x_618_; lean_object* v___x_619_; 
lean_dec_ref(v_s_615_);
v___x_618_ = lean_unsigned_to_nat(1u);
v___x_619_ = lean_nat_add(v_pos_604_, v___x_618_);
lean_dec(v_pos_604_);
return v___x_619_;
}
else
{
lean_object* v_pos_617_; 
lean_dec(v_pos_604_);
v_pos_617_ = lean_ctor_get(v_s_615_, 2);
lean_inc(v_pos_617_);
lean_dec_ref(v_s_615_);
return v_pos_617_;
}
}
}
static lean_object* _init_l_Lean_Parser_topLevelCommandParserFn___closed__2(void){
_start:
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_623_ = lean_unsigned_to_nat(0u);
v___x_624_ = ((lean_object*)(l_Lean_Parser_topLevelCommandParserFn___closed__1));
v___x_625_ = l_Lean_Parser_categoryParser(v___x_624_, v___x_623_);
return v___x_625_;
}
}
static lean_object* _init_l_Lean_Parser_topLevelCommandParserFn___closed__3(void){
_start:
{
lean_object* v___x_626_; lean_object* v___x_627_; 
v___x_626_ = lean_obj_once(&l_Lean_Parser_topLevelCommandParserFn___closed__2, &l_Lean_Parser_topLevelCommandParserFn___closed__2_once, _init_l_Lean_Parser_topLevelCommandParserFn___closed__2);
v___x_627_ = l_Lean_Parser_withPosition(v___x_626_);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_topLevelCommandParserFn(lean_object* v_a_628_, lean_object* v_a_629_){
_start:
{
lean_object* v___x_630_; lean_object* v_fn_631_; lean_object* v___x_632_; 
v___x_630_ = lean_obj_once(&l_Lean_Parser_topLevelCommandParserFn___closed__3, &l_Lean_Parser_topLevelCommandParserFn___closed__3_once, _init_l_Lean_Parser_topLevelCommandParserFn___closed__3);
v_fn_631_ = lean_ctor_get(v___x_630_, 1);
lean_inc_ref(v_fn_631_);
v___x_632_ = lean_apply_2(v_fn_631_, v_a_628_, v_a_629_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseCommand_spec__0(lean_object* v_inputCtx_633_, lean_object* v_as_634_, size_t v_sz_635_, size_t v_i_636_, lean_object* v_b_637_){
_start:
{
uint8_t v___x_638_; 
v___x_638_ = lean_usize_dec_lt(v_i_636_, v_sz_635_);
if (v___x_638_ == 0)
{
lean_dec_ref(v_inputCtx_633_);
return v_b_637_;
}
else
{
lean_object* v_a_639_; lean_object* v_snd_640_; lean_object* v_fst_641_; lean_object* v_fst_642_; lean_object* v_snd_643_; lean_object* v___x_644_; lean_object* v___x_645_; size_t v___x_646_; size_t v___x_647_; 
v_a_639_ = lean_array_uget_borrowed(v_as_634_, v_i_636_);
v_snd_640_ = lean_ctor_get(v_a_639_, 1);
v_fst_641_ = lean_ctor_get(v_a_639_, 0);
v_fst_642_ = lean_ctor_get(v_snd_640_, 0);
v_snd_643_ = lean_ctor_get(v_snd_640_, 1);
lean_inc(v_snd_643_);
lean_inc(v_fst_642_);
lean_inc(v_fst_641_);
lean_inc_ref(v_inputCtx_633_);
v___x_644_ = l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage(v_inputCtx_633_, v_fst_641_, v_fst_642_, v_snd_643_);
v___x_645_ = l_Lean_MessageLog_add(v___x_644_, v_b_637_);
v___x_646_ = ((size_t)1ULL);
v___x_647_ = lean_usize_add(v_i_636_, v___x_646_);
v_i_636_ = v___x_647_;
v_b_637_ = v___x_645_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseCommand_spec__0___boxed(lean_object* v_inputCtx_649_, lean_object* v_as_650_, lean_object* v_sz_651_, lean_object* v_i_652_, lean_object* v_b_653_){
_start:
{
size_t v_sz_boxed_654_; size_t v_i_boxed_655_; lean_object* v_res_656_; 
v_sz_boxed_654_ = lean_unbox_usize(v_sz_651_);
lean_dec(v_sz_651_);
v_i_boxed_655_ = lean_unbox_usize(v_i_652_);
lean_dec(v_i_652_);
v_res_656_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseCommand_spec__0(v_inputCtx_649_, v_as_650_, v_sz_boxed_654_, v_i_boxed_655_, v_b_653_);
lean_dec_ref(v_as_650_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0(lean_object* v_snd_657_, uint8_t v___x_658_, lean_object* v_inputCtx_659_, lean_object* v_pos_660_, lean_object* v_stxStack_661_, lean_object* v_val_662_, lean_object* v___x_663_, lean_object* v_fst_664_, uint8_t v___y_665_, lean_object* v_____r_666_, lean_object* v_pos_667_){
_start:
{
lean_object* v_messages_669_; uint8_t v___y_676_; uint8_t v___y_686_; uint8_t v___x_688_; 
v___x_688_ = l_Lean_Parser_SyntaxStack_isEmpty(v_stxStack_661_);
if (v___x_688_ == 0)
{
lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_689_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_661_);
v___x_690_ = l_Lean_Syntax_getPos_x3f(v___x_689_, v___y_665_);
lean_dec(v___x_689_);
if (!lean_is_scalar(v___x_690_))
{
lean_dec_ref_known(v___x_690_, 1);
v___y_686_ = v___y_665_;
goto v___jp_685_;
}
else
{
v___y_686_ = v___x_658_;
goto v___jp_685_;
}
}
else
{
v___y_686_ = v___x_658_;
goto v___jp_685_;
}
v___jp_668_:
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_670_, 0, v_messages_669_);
lean_ctor_set(v___x_670_, 1, v_snd_657_);
v___x_671_ = lean_box(v___x_658_);
v___x_672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_672_, 0, v___x_671_);
lean_ctor_set(v___x_672_, 1, v___x_670_);
v___x_673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_673_, 0, v_pos_667_);
lean_ctor_set(v___x_673_, 1, v___x_672_);
v___x_674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_674_, 0, v___x_673_);
return v___x_674_;
}
v___jp_675_:
{
lean_object* v___x_677_; lean_object* v___x_678_; 
lean_inc_ref(v_stxStack_661_);
v___x_677_ = l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage(v_inputCtx_659_, v_pos_660_, v_stxStack_661_, v_val_662_);
v___x_678_ = l_Lean_MessageLog_add(v___x_677_, v___x_663_);
if (v___y_676_ == 0)
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
lean_dec(v_snd_657_);
v___x_679_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_661_);
lean_dec_ref(v_stxStack_661_);
v___x_680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_680_, 0, v___x_678_);
lean_ctor_set(v___x_680_, 1, v___x_679_);
v___x_681_ = lean_box(v___x_658_);
v___x_682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_682_, 0, v___x_681_);
lean_ctor_set(v___x_682_, 1, v___x_680_);
v___x_683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_683_, 0, v_pos_667_);
lean_ctor_set(v___x_683_, 1, v___x_682_);
v___x_684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_684_, 0, v___x_683_);
return v___x_684_;
}
else
{
lean_dec_ref(v_stxStack_661_);
v_messages_669_ = v___x_678_;
goto v___jp_668_;
}
}
v___jp_685_:
{
uint8_t v___x_687_; 
v___x_687_ = lean_unbox(v_fst_664_);
if (v___x_687_ == 0)
{
v___y_676_ = v___y_686_;
goto v___jp_675_;
}
else
{
if (v___y_686_ == 0)
{
v___y_676_ = v___y_686_;
goto v___jp_675_;
}
else
{
lean_dec_ref(v_val_662_);
lean_dec_ref(v_stxStack_661_);
lean_dec(v_pos_660_);
lean_dec_ref(v_inputCtx_659_);
v_messages_669_ = v___x_663_;
goto v___jp_668_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0___boxed(lean_object* v_snd_691_, lean_object* v___x_692_, lean_object* v_inputCtx_693_, lean_object* v_pos_694_, lean_object* v_stxStack_695_, lean_object* v_val_696_, lean_object* v___x_697_, lean_object* v_fst_698_, lean_object* v___y_699_, lean_object* v_____r_700_, lean_object* v_pos_701_){
_start:
{
uint8_t v___x_1351__boxed_702_; uint8_t v___y_1354__boxed_703_; lean_object* v_res_704_; 
v___x_1351__boxed_702_ = lean_unbox(v___x_692_);
v___y_1354__boxed_703_ = lean_unbox(v___y_699_);
v_res_704_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0(v_snd_691_, v___x_1351__boxed_702_, v_inputCtx_693_, v_pos_694_, v_stxStack_695_, v_val_696_, v___x_697_, v_fst_698_, v___y_1354__boxed_703_, v_____r_700_, v_pos_701_);
lean_dec(v_fst_698_);
return v_res_704_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; 
v___x_705_ = lean_alloc_closure((void*)(l_Lean_Parser_topLevelCommandParserFn), 2, 0);
v___x_706_ = ((lean_object*)(l_Lean_Parser_parseHeader___closed__0));
v___x_707_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v___x_707_, 0, v___x_706_);
lean_closure_set(v___x_707_, 1, v___x_705_);
return v___x_707_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg(lean_object* v_inputCtx_708_, lean_object* v_pmctx_709_, lean_object* v_a_710_){
_start:
{
lean_object* v___y_712_; lean_object* v_snd_716_; lean_object* v_snd_717_; lean_object* v_fst_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_792_; 
v_snd_716_ = lean_ctor_get(v_a_710_, 1);
lean_inc(v_snd_716_);
v_snd_717_ = lean_ctor_get(v_snd_716_, 1);
lean_inc(v_snd_717_);
v_fst_718_ = lean_ctor_get(v_a_710_, 0);
v_isSharedCheck_792_ = !lean_is_exclusive(v_a_710_);
if (v_isSharedCheck_792_ == 0)
{
lean_object* v_unused_793_; 
v_unused_793_ = lean_ctor_get(v_a_710_, 1);
lean_dec(v_unused_793_);
v___x_720_ = v_a_710_;
v_isShared_721_ = v_isSharedCheck_792_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_fst_718_);
lean_dec(v_a_710_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_792_;
goto v_resetjp_719_;
}
v___jp_711_:
{
if (lean_ptr_tag(v___y_712_) == 0)
{
lean_object* v_a_713_; 
lean_dec_ref(v_pmctx_709_);
lean_dec_ref(v_inputCtx_708_);
v_a_713_ = lean_ctor_get(v___y_712_, 0);
lean_inc(v_a_713_);
lean_dec_ref_known(v___y_712_, 1);
return v_a_713_;
}
else
{
lean_object* v_a_714_; 
v_a_714_ = lean_ctor_get(v___y_712_, 0);
lean_inc(v_a_714_);
lean_dec_ref_known(v___y_712_, 1);
v_a_710_ = v_a_714_;
goto _start;
}
}
v_resetjp_719_:
{
lean_object* v_fst_722_; lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_790_; 
v_fst_722_ = lean_ctor_get(v_snd_716_, 0);
v_isSharedCheck_790_ = !lean_is_exclusive(v_snd_716_);
if (v_isSharedCheck_790_ == 0)
{
lean_object* v_unused_791_; 
v_unused_791_ = lean_ctor_get(v_snd_716_, 1);
lean_dec(v_unused_791_);
v___x_724_ = v_snd_716_;
v_isShared_725_ = v_isSharedCheck_790_;
goto v_resetjp_723_;
}
else
{
lean_inc(v_fst_722_);
lean_dec(v_snd_716_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_790_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
lean_object* v_fst_726_; lean_object* v_snd_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_789_; 
v_fst_726_ = lean_ctor_get(v_snd_717_, 0);
v_snd_727_ = lean_ctor_get(v_snd_717_, 1);
v_isSharedCheck_789_ = !lean_is_exclusive(v_snd_717_);
if (v_isSharedCheck_789_ == 0)
{
v___x_729_ = v_snd_717_;
v_isShared_730_ = v_isSharedCheck_789_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_snd_727_);
lean_inc(v_fst_726_);
lean_dec(v_snd_717_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_789_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
uint8_t v___x_731_; 
v___x_731_ = l_Lean_Parser_InputContext_atEnd(v_inputCtx_708_, v_fst_718_);
if (v___x_731_ == 0)
{
lean_object* v_env_732_; lean_object* v_inputString_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v_stxStack_743_; lean_object* v_pos_744_; lean_object* v_errorMsg_745_; lean_object* v_recoveredErrors_746_; uint8_t v___x_747_; size_t v_sz_748_; size_t v___x_749_; lean_object* v___x_750_; uint8_t v___y_752_; uint8_t v___x_771_; 
v_env_732_ = lean_ctor_get(v_pmctx_709_, 0);
v_inputString_733_ = lean_ctor_get(v_inputCtx_708_, 0);
v___x_734_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___closed__0);
v___x_735_ = l_Lean_Parser_getTokenTable(v_env_732_);
v___x_736_ = l_Lean_Parser_SyntaxStack_empty;
v___x_737_ = lean_unsigned_to_nat(0u);
v___x_738_ = l_Lean_Parser_initCacheForInput(v_inputString_733_);
v___x_739_ = lean_box(0);
v___x_740_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__0));
lean_inc(v_fst_718_);
v___x_741_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_741_, 0, v___x_736_);
lean_ctor_set(v___x_741_, 1, v___x_737_);
lean_ctor_set(v___x_741_, 2, v_fst_718_);
lean_ctor_set(v___x_741_, 3, v___x_738_);
lean_ctor_set(v___x_741_, 4, v___x_739_);
lean_ctor_set(v___x_741_, 5, v___x_740_);
lean_inc_ref(v_pmctx_709_);
lean_inc_ref_n(v_inputCtx_708_, 2);
v___x_742_ = l_Lean_Parser_ParserFn_run(v___x_734_, v_inputCtx_708_, v_pmctx_709_, v___x_735_, v___x_741_);
v_stxStack_743_ = lean_ctor_get(v___x_742_, 0);
lean_inc_ref(v_stxStack_743_);
v_pos_744_ = lean_ctor_get(v___x_742_, 2);
lean_inc(v_pos_744_);
v_errorMsg_745_ = lean_ctor_get(v___x_742_, 4);
lean_inc(v_errorMsg_745_);
v_recoveredErrors_746_ = lean_ctor_get(v___x_742_, 5);
lean_inc_ref(v_recoveredErrors_746_);
lean_dec_ref(v___x_742_);
v___x_747_ = 1;
v_sz_748_ = lean_array_size(v_recoveredErrors_746_);
v___x_749_ = ((size_t)0ULL);
v___x_750_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseCommand_spec__0(v_inputCtx_708_, v_recoveredErrors_746_, v_sz_748_, v___x_749_, v_fst_726_);
lean_dec_ref(v_recoveredErrors_746_);
v___x_771_ = lean_unbox(v_fst_722_);
if (v___x_771_ == 0)
{
v___y_752_ = v___x_731_;
goto v___jp_751_;
}
else
{
uint8_t v___x_772_; 
v___x_772_ = l_Lean_Parser_SyntaxStack_isEmpty(v_stxStack_743_);
if (v___x_772_ == 0)
{
lean_object* v___x_773_; uint8_t v___x_774_; 
v___x_773_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_743_);
v___x_774_ = l_Lean_Syntax_isAntiquot(v___x_773_);
lean_dec(v___x_773_);
if (v___x_774_ == 0)
{
v___y_752_ = v___x_774_;
goto v___jp_751_;
}
else
{
lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; 
lean_dec(v_errorMsg_745_);
lean_dec_ref(v_stxStack_743_);
lean_del_object(v___x_729_);
lean_del_object(v___x_724_);
lean_del_object(v___x_720_);
lean_dec(v_fst_718_);
v___x_775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_775_, 0, v___x_750_);
lean_ctor_set(v___x_775_, 1, v_snd_727_);
v___x_776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_776_, 0, v_fst_722_);
lean_ctor_set(v___x_776_, 1, v___x_775_);
v___x_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_777_, 0, v_pos_744_);
lean_ctor_set(v___x_777_, 1, v___x_776_);
v_a_710_ = v___x_777_;
goto _start;
}
}
else
{
v___y_752_ = v___x_731_;
goto v___jp_751_;
}
}
v___jp_751_:
{
if (!lean_is_scalar(v_errorMsg_745_))
{
lean_object* v_val_764_; uint8_t v_decide_765_; 
lean_del_object(v___x_729_);
lean_del_object(v___x_724_);
lean_del_object(v___x_720_);
v_val_764_ = lean_ctor_get(v_errorMsg_745_, 0);
lean_inc(v_val_764_);
lean_dec_ref_known(v_errorMsg_745_, 1);
v_decide_765_ = lean_nat_dec_eq(v_pos_744_, v_fst_718_);
lean_dec(v_fst_718_);
if (v_decide_765_ == 0)
{
lean_object* v___x_766_; lean_object* v___x_767_; 
v___x_766_ = lean_box(0);
lean_inc(v_pos_744_);
lean_inc_ref(v_inputCtx_708_);
v___x_767_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0(v_snd_727_, v___x_747_, v_inputCtx_708_, v_pos_744_, v_stxStack_743_, v_val_764_, v___x_750_, v_fst_722_, v___y_752_, v___x_766_, v_pos_744_);
lean_dec(v_fst_722_);
v___y_712_ = v___x_767_;
goto v___jp_711_;
}
else
{
lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
lean_inc(v_pos_744_);
lean_inc_ref(v_pmctx_709_);
lean_inc_ref_n(v_inputCtx_708_, 2);
v___x_768_ = l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput(v_inputCtx_708_, v_pmctx_709_, v_pos_744_);
v___x_769_ = lean_box(0);
v___x_770_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0(v_snd_727_, v___x_747_, v_inputCtx_708_, v_pos_744_, v_stxStack_743_, v_val_764_, v___x_750_, v_fst_722_, v___y_752_, v___x_769_, v___x_768_);
lean_dec(v_fst_722_);
v___y_712_ = v___x_770_;
goto v___jp_711_;
}
}
else
{
lean_object* v___x_753_; lean_object* v___x_755_; 
lean_dec(v_snd_727_);
lean_dec(v_fst_722_);
lean_dec(v_fst_718_);
lean_dec_ref(v_pmctx_709_);
lean_dec_ref(v_inputCtx_708_);
v___x_753_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_743_);
lean_dec_ref(v_stxStack_743_);
if (v_isShared_730_ == 0)
{
lean_ctor_set(v___x_729_, 1, v___x_753_);
lean_ctor_set(v___x_729_, 0, v___x_750_);
v___x_755_ = v___x_729_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v___x_750_);
lean_ctor_set(v_reuseFailAlloc_763_, 1, v___x_753_);
v___x_755_ = v_reuseFailAlloc_763_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
lean_object* v___x_756_; lean_object* v___x_758_; 
v___x_756_ = lean_box(v___y_752_);
if (v_isShared_725_ == 0)
{
lean_ctor_set(v___x_724_, 1, v___x_755_);
lean_ctor_set(v___x_724_, 0, v___x_756_);
v___x_758_ = v___x_724_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v___x_756_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v___x_755_);
v___x_758_ = v_reuseFailAlloc_762_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
lean_object* v___x_760_; 
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 1, v___x_758_);
lean_ctor_set(v___x_720_, 0, v_pos_744_);
v___x_760_ = v___x_720_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_pos_744_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v___x_758_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
}
}
}
else
{
lean_object* v___x_779_; lean_object* v___x_781_; 
lean_dec(v_snd_727_);
lean_dec_ref(v_pmctx_709_);
lean_inc(v_fst_718_);
v___x_779_ = l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI(v_inputCtx_708_, v_fst_718_);
lean_dec_ref(v_inputCtx_708_);
if (v_isShared_730_ == 0)
{
lean_ctor_set(v___x_729_, 1, v___x_779_);
v___x_781_ = v___x_729_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_fst_726_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v___x_779_);
v___x_781_ = v_reuseFailAlloc_788_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
lean_object* v___x_783_; 
if (v_isShared_725_ == 0)
{
lean_ctor_set(v___x_724_, 1, v___x_781_);
v___x_783_ = v___x_724_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v_fst_722_);
lean_ctor_set(v_reuseFailAlloc_787_, 1, v___x_781_);
v___x_783_ = v_reuseFailAlloc_787_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
lean_object* v___x_785_; 
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 1, v___x_783_);
v___x_785_ = v___x_720_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v_fst_718_);
lean_ctor_set(v_reuseFailAlloc_786_, 1, v___x_783_);
v___x_785_ = v_reuseFailAlloc_786_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
return v___x_785_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parseCommand(lean_object* v_inputCtx_794_, lean_object* v_pmctx_795_, lean_object* v_mps_796_, lean_object* v_messages_797_){
_start:
{
lean_object* v_pos_798_; uint8_t v_recovering_799_; lean_object* v_leadingStartPos_x3f_800_; lean_object* v___x_802_; uint8_t v_isShared_803_; uint8_t v_isSharedCheck_841_; 
v_pos_798_ = lean_ctor_get(v_mps_796_, 0);
v_recovering_799_ = lean_ctor_get_uint8(v_mps_796_, sizeof(void*)*2);
v_leadingStartPos_x3f_800_ = lean_ctor_get(v_mps_796_, 1);
v_isSharedCheck_841_ = !lean_is_exclusive(v_mps_796_);
if (v_isSharedCheck_841_ == 0)
{
v___x_802_ = v_mps_796_;
v_isShared_803_ = v_isSharedCheck_841_;
goto v_resetjp_801_;
}
else
{
lean_inc(v_leadingStartPos_x3f_800_);
lean_inc(v_pos_798_);
lean_dec(v_mps_796_);
v___x_802_ = lean_box(0);
v_isShared_803_ = v_isSharedCheck_841_;
goto v_resetjp_801_;
}
v_resetjp_801_:
{
lean_object* v_stx_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v_snd_810_; lean_object* v_snd_811_; lean_object* v_fst_812_; lean_object* v_fst_813_; lean_object* v___x_815_; uint8_t v_isShared_816_; uint8_t v_isSharedCheck_839_; 
v_stx_804_ = lean_box(0);
v___x_805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_805_, 0, v_messages_797_);
lean_ctor_set(v___x_805_, 1, v_stx_804_);
v___x_806_ = lean_box(v_recovering_799_);
v___x_807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_807_, 0, v___x_806_);
lean_ctor_set(v___x_807_, 1, v___x_805_);
v___x_808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_808_, 0, v_pos_798_);
lean_ctor_set(v___x_808_, 1, v___x_807_);
v___x_809_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg(v_inputCtx_794_, v_pmctx_795_, v___x_808_);
v_snd_810_ = lean_ctor_get(v___x_809_, 1);
lean_inc(v_snd_810_);
v_snd_811_ = lean_ctor_get(v_snd_810_, 1);
lean_inc(v_snd_811_);
v_fst_812_ = lean_ctor_get(v___x_809_, 0);
lean_inc(v_fst_812_);
lean_dec_ref(v___x_809_);
v_fst_813_ = lean_ctor_get(v_snd_810_, 0);
v_isSharedCheck_839_ = !lean_is_exclusive(v_snd_810_);
if (v_isSharedCheck_839_ == 0)
{
lean_object* v_unused_840_; 
v_unused_840_ = lean_ctor_get(v_snd_810_, 1);
lean_dec(v_unused_840_);
v___x_815_ = v_snd_810_;
v_isShared_816_ = v_isSharedCheck_839_;
goto v_resetjp_814_;
}
else
{
lean_inc(v_fst_813_);
lean_dec(v_snd_810_);
v___x_815_ = lean_box(0);
v_isShared_816_ = v_isSharedCheck_839_;
goto v_resetjp_814_;
}
v_resetjp_814_:
{
lean_object* v_fst_817_; lean_object* v_snd_818_; lean_object* v___x_820_; uint8_t v_isShared_821_; uint8_t v_isSharedCheck_838_; 
v_fst_817_ = lean_ctor_get(v_snd_811_, 0);
v_snd_818_ = lean_ctor_get(v_snd_811_, 1);
v_isSharedCheck_838_ = !lean_is_exclusive(v_snd_811_);
if (v_isSharedCheck_838_ == 0)
{
v___x_820_ = v_snd_811_;
v_isShared_821_ = v_isSharedCheck_838_;
goto v_resetjp_819_;
}
else
{
lean_inc(v_snd_818_);
lean_inc(v_fst_817_);
lean_dec(v_snd_811_);
v___x_820_ = lean_box(0);
v_isShared_821_ = v_isSharedCheck_838_;
goto v_resetjp_819_;
}
v_resetjp_819_:
{
lean_object* v_stx_823_; 
if (lean_obj_tag(v_leadingStartPos_x3f_800_) == 1)
{
lean_object* v_val_835_; lean_object* v___x_836_; lean_object* v_fst_837_; 
v_val_835_ = lean_ctor_get(v_leadingStartPos_x3f_800_, 0);
lean_inc(v_val_835_);
lean_dec_ref_known(v_leadingStartPos_x3f_800_, 1);
v___x_836_ = l___private_Lean_Parser_Module_0__Lean_Parser_setLeadingStart(v_snd_818_, v_val_835_);
v_fst_837_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_fst_837_);
lean_dec_ref(v___x_836_);
v_stx_823_ = v_fst_837_;
goto v___jp_822_;
}
else
{
lean_dec(v_leadingStartPos_x3f_800_);
v_stx_823_ = v_snd_818_;
goto v___jp_822_;
}
v___jp_822_:
{
lean_object* v___x_824_; lean_object* v___x_826_; 
v___x_824_ = lean_box(0);
if (v_isShared_803_ == 0)
{
lean_ctor_set(v___x_802_, 1, v___x_824_);
lean_ctor_set(v___x_802_, 0, v_fst_812_);
v___x_826_ = v___x_802_;
goto v_reusejp_825_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_fst_812_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v___x_824_);
v___x_826_ = v_reuseFailAlloc_834_;
goto v_reusejp_825_;
}
v_reusejp_825_:
{
uint8_t v___x_827_; lean_object* v___x_829_; 
v___x_827_ = lean_unbox(v_fst_813_);
lean_dec(v_fst_813_);
lean_ctor_set_uint8(v___x_826_, sizeof(void*)*2, v___x_827_);
if (v_isShared_821_ == 0)
{
lean_ctor_set(v___x_820_, 1, v_fst_817_);
lean_ctor_set(v___x_820_, 0, v___x_826_);
v___x_829_ = v___x_820_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v___x_826_);
lean_ctor_set(v_reuseFailAlloc_833_, 1, v_fst_817_);
v___x_829_ = v_reuseFailAlloc_833_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
lean_object* v___x_831_; 
if (v_isShared_816_ == 0)
{
lean_ctor_set(v___x_815_, 1, v___x_829_);
lean_ctor_set(v___x_815_, 0, v_stx_823_);
v___x_831_ = v___x_815_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v_stx_823_);
lean_ctor_set(v_reuseFailAlloc_832_, 1, v___x_829_);
v___x_831_ = v_reuseFailAlloc_832_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
return v___x_831_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1(lean_object* v_inputCtx_842_, lean_object* v_pmctx_843_, lean_object* v_inst_844_, lean_object* v_a_845_){
_start:
{
lean_object* v___x_846_; 
v___x_846_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg(v_inputCtx_842_, v_pmctx_843_, v_a_845_);
return v___x_846_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0(lean_object* v_s_847_){
_start:
{
lean_object* v___x_849_; lean_object* v_putStr_850_; lean_object* v___x_851_; 
v___x_849_ = lean_get_stdout();
v_putStr_850_ = lean_ctor_get(v___x_849_, 4);
lean_inc_ref(v_putStr_850_);
lean_dec_ref(v___x_849_);
v___x_851_ = lean_apply_2(v_putStr_850_, v_s_847_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_851_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_851_);
lean_dec_ref(v___x_851_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0___boxed(lean_object* v_s_852_, lean_object* v_a_853_){
_start:
{
lean_object* v_res_854_; 
{
struct lean_results_1 _res = l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0(v_s_852_);
v_res_854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_854_, 0, _res.v0);
}
return v_res_854_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0(lean_object* v_s_855_){
_start:
{
uint32_t v___x_857_; lean_object* v___x_858_; 
v___x_857_ = 10;
v___x_858_ = lean_string_push(v_s_855_, v___x_857_);
return l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0(v___x_858_);
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0___boxed(lean_object* v_s_861_, lean_object* v_a_862_){
_start:
{
lean_object* v_res_863_; 
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0(v_s_861_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
return v_res_863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0(uint8_t v___x_864_, lean_object* v_msg_865_){
_start:
{
lean_object* v___x_867_; 
v___x_867_ = l_Lean_Message_toString(v_msg_865_, v___x_864_);
return l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0(v___x_867_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0___boxed(lean_object* v___x_870_, lean_object* v_msg_871_, lean_object* v___y_872_){
_start:
{
uint8_t v___x_1058__boxed_873_; lean_object* v_res_874_; 
v___x_1058__boxed_873_ = lean_unbox(v___x_870_);
{
struct lean_results_1 _res = l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0(v___x_1058__boxed_873_, v_msg_871_);
v_res_874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_874_, 0, _res.v0);
}
return v_res_874_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(lean_object* v_f_875_, lean_object* v_as_876_, size_t v_i_877_, size_t v_stop_878_, lean_object* v_b_879_){
_start:
{
uint8_t v___x_881_; 
v___x_881_ = lean_usize_dec_eq(v_i_877_, v_stop_878_);
if (v___x_881_ == 0)
{
lean_object* v___x_882_; lean_object* v___x_883_; 
v___x_882_ = lean_array_uget_borrowed(v_as_876_, v_i_877_);
lean_inc_ref(v_f_875_);
lean_inc(v___x_882_);
v___x_883_ = lean_apply_2(v_f_875_, v___x_882_, lean_box(0));
if (lean_ptr_tag(v___x_883_) == 0)
{
lean_object* v_a_884_; size_t v___x_885_; size_t v___x_886_; 
v_a_884_ = lean_ctor_get(v___x_883_, 0);
lean_inc(v_a_884_);
lean_dec_ref_known(v___x_883_, 1);
v___x_885_ = ((size_t)1ULL);
v___x_886_ = lean_usize_add(v_i_877_, v___x_885_);
v_i_877_ = v___x_886_;
v_b_879_ = v_a_884_;
goto _start;
}
else
{
lean_dec_ref(v_f_875_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_883_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_883_);
lean_dec_ref(v___x_883_);
return _res;
}
}
else
{
uint8_t v_tag_889_; 
lean_dec_ref(v_f_875_);
v_tag_889_ = 0;
struct lean_results_1 _res = {v_b_879_, v_tag_889_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4___boxed(lean_object* v_f_890_, lean_object* v_as_891_, lean_object* v_i_892_, lean_object* v_stop_893_, lean_object* v_b_894_, lean_object* v___y_895_){
_start:
{
size_t v_i_boxed_896_; size_t v_stop_boxed_897_; lean_object* v_res_898_; 
v_i_boxed_896_ = lean_unbox_usize(v_i_892_);
lean_dec(v_i_892_);
v_stop_boxed_897_ = lean_unbox_usize(v_stop_893_);
lean_dec(v_stop_893_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_890_, v_as_891_, v_i_boxed_896_, v_stop_boxed_897_, v_b_894_);
v_res_898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_898_, 0, _res.v0);
}
lean_dec_ref(v_as_891_);
return v_res_898_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4(lean_object* v_f_899_, lean_object* v_x_900_){
_start:
{
if (lean_ptr_tag(v_x_900_) == 0)
{
lean_object* v_cs_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; uint8_t v___x_906_; 
v_cs_902_ = lean_ctor_get(v_x_900_, 0);
v___x_903_ = lean_unsigned_to_nat(0u);
v___x_904_ = lean_array_get_size(v_cs_902_);
v___x_905_ = lean_box(0);
v___x_906_ = lean_nat_dec_lt(v___x_903_, v___x_904_);
if (v___x_906_ == 0)
{
uint8_t v_tag_907_; 
lean_dec_ref(v_f_899_);
v_tag_907_ = 0;
struct lean_results_1 _res = {v___x_905_, v_tag_907_};
return _res;
}
else
{
size_t v___x_908_; size_t v___x_909_; 
v___x_908_ = ((size_t)0ULL);
v___x_909_ = lean_usize_of_nat(v___x_904_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5(v_f_899_, v_cs_902_, v___x_908_, v___x_909_, v___x_905_);
}
}
else
{
lean_object* v_vs_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; uint8_t v___x_916_; 
v_vs_912_ = lean_ctor_get(v_x_900_, 0);
v___x_913_ = lean_unsigned_to_nat(0u);
v___x_914_ = lean_array_get_size(v_vs_912_);
v___x_915_ = lean_box(0);
v___x_916_ = lean_nat_dec_lt(v___x_913_, v___x_914_);
if (v___x_916_ == 0)
{
uint8_t v_tag_917_; 
lean_dec_ref(v_f_899_);
v_tag_917_ = 0;
struct lean_results_1 _res = {v___x_915_, v_tag_917_};
return _res;
}
else
{
size_t v___x_918_; size_t v___x_919_; 
v___x_918_ = ((size_t)0ULL);
v___x_919_ = lean_usize_of_nat(v___x_914_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_899_, v_vs_912_, v___x_918_, v___x_919_, v___x_915_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5(lean_object* v_f_922_, lean_object* v_as_923_, size_t v_i_924_, size_t v_stop_925_, lean_object* v_b_926_){
_start:
{
uint8_t v___x_928_; 
v___x_928_ = lean_usize_dec_eq(v_i_924_, v_stop_925_);
if (v___x_928_ == 0)
{
lean_object* v___x_929_; lean_object* v___y_930_; uint8_t v___y_931_; 
v___x_929_ = lean_array_uget_borrowed(v_as_923_, v_i_924_);
lean_inc_ref(v_f_922_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4(v_f_922_, v___x_929_);
v___y_930_ = _res.v0;
v___y_931_ = _res.v1;
}
if (v___y_931_ == 0)
{
size_t v___x_932_; size_t v___x_933_; 
v___x_932_ = ((size_t)1ULL);
v___x_933_ = lean_usize_add(v_i_924_, v___x_932_);
v_i_924_ = v___x_933_;
v_b_926_ = v___y_930_;
goto _start;
}
else
{
lean_dec_ref(v_f_922_);
struct lean_results_1 _res = {v___y_930_, v___y_931_};
return _res;
}
}
else
{
uint8_t v_tag_936_; 
lean_dec_ref(v_f_922_);
v_tag_936_ = 0;
struct lean_results_1 _res = {v_b_926_, v_tag_936_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5___boxed(lean_object* v_f_937_, lean_object* v_as_938_, lean_object* v_i_939_, lean_object* v_stop_940_, lean_object* v_b_941_, lean_object* v___y_942_){
_start:
{
size_t v_i_boxed_943_; size_t v_stop_boxed_944_; lean_object* v_res_945_; 
v_i_boxed_943_ = lean_unbox_usize(v_i_939_);
lean_dec(v_i_939_);
v_stop_boxed_944_ = lean_unbox_usize(v_stop_940_);
lean_dec(v_stop_940_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5(v_f_937_, v_as_938_, v_i_boxed_943_, v_stop_boxed_944_, v_b_941_);
v_res_945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_945_, 0, _res.v0);
}
lean_dec_ref(v_as_938_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4___boxed(lean_object* v_f_946_, lean_object* v_x_947_, lean_object* v___y_948_){
_start:
{
lean_object* v_res_949_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4(v_f_946_, v_x_947_);
v_res_949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_949_, 0, _res.v0);
}
lean_dec_ref(v_x_947_);
return v_res_949_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5(lean_object* v_f_950_, lean_object* v_t_951_){
_start:
{
lean_object* v_root_953_; lean_object* v_tail_954_; lean_object* v___y_955_; uint8_t v___y_956_; 
v_root_953_ = lean_ctor_get(v_t_951_, 0);
v_tail_954_ = lean_ctor_get(v_t_951_, 1);
lean_inc_ref(v_f_950_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4(v_f_950_, v_root_953_);
v___y_955_ = _res.v0;
v___y_956_ = _res.v1;
}
if (v___y_956_ == 0)
{
lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; uint8_t v___x_960_; 
lean_dec(v___y_955_);
v___x_957_ = lean_unsigned_to_nat(0u);
v___x_958_ = lean_array_get_size(v_tail_954_);
v___x_959_ = lean_box(0);
v___x_960_ = lean_nat_dec_lt(v___x_957_, v___x_958_);
if (v___x_960_ == 0)
{
uint8_t v_tag_961_; 
lean_dec_ref(v_f_950_);
v_tag_961_ = 0;
struct lean_results_1 _res = {v___x_959_, v_tag_961_};
return _res;
}
else
{
size_t v___x_962_; size_t v___x_963_; 
v___x_962_ = ((size_t)0ULL);
v___x_963_ = lean_usize_of_nat(v___x_958_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_950_, v_tail_954_, v___x_962_, v___x_963_, v___x_959_);
}
}
else
{
lean_dec_ref(v_f_950_);
struct lean_results_1 _res = {v___y_955_, v___y_956_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5___boxed(lean_object* v_f_966_, lean_object* v_t_967_, lean_object* v___y_968_){
_start:
{
lean_object* v_res_969_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5(v_f_966_, v_t_967_);
v_res_969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_969_, 0, _res.v0);
}
lean_dec_ref(v_t_967_);
return v_res_969_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_970_; 
v___x_970_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_970_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3(lean_object* v_f_971_, lean_object* v_x_972_, size_t v_x_973_, size_t v_x_974_){
_start:
{
if (lean_ptr_tag(v_x_972_) == 0)
{
lean_object* v_cs_976_; lean_object* v___x_977_; size_t v___x_978_; lean_object* v_j_979_; lean_object* v___x_980_; size_t v___x_981_; size_t v___x_982_; size_t v___x_983_; size_t v___x_984_; size_t v___x_985_; size_t v___x_986_; lean_object* v___y_987_; uint8_t v___y_988_; 
v_cs_976_ = lean_ctor_get(v_x_972_, 0);
v___x_977_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0);
v___x_978_ = lean_usize_shift_right(v_x_973_, v_x_974_);
v_j_979_ = lean_usize_to_nat(v___x_978_);
v___x_980_ = lean_array_get_borrowed(v___x_977_, v_cs_976_, v_j_979_);
v___x_981_ = ((size_t)1ULL);
v___x_982_ = lean_usize_shift_left(v___x_981_, v_x_974_);
v___x_983_ = lean_usize_sub(v___x_982_, v___x_981_);
v___x_984_ = lean_usize_land(v_x_973_, v___x_983_);
v___x_985_ = ((size_t)5ULL);
v___x_986_ = lean_usize_sub(v_x_974_, v___x_985_);
lean_inc_ref(v_f_971_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3(v_f_971_, v___x_980_, v___x_984_, v___x_986_);
v___y_987_ = _res.v0;
v___y_988_ = _res.v1;
}
if (v___y_988_ == 0)
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; uint8_t v___x_993_; 
lean_dec(v___y_987_);
v___x_989_ = lean_unsigned_to_nat(1u);
v___x_990_ = lean_nat_add(v_j_979_, v___x_989_);
lean_dec(v_j_979_);
v___x_991_ = lean_array_get_size(v_cs_976_);
v___x_992_ = lean_box(0);
v___x_993_ = lean_nat_dec_lt(v___x_990_, v___x_991_);
if (v___x_993_ == 0)
{
uint8_t v_tag_994_; 
lean_dec(v___x_990_);
lean_dec_ref(v_f_971_);
v_tag_994_ = 0;
struct lean_results_1 _res = {v___x_992_, v_tag_994_};
return _res;
}
else
{
size_t v___x_995_; size_t v___x_996_; 
v___x_995_ = lean_usize_of_nat(v___x_990_);
lean_dec(v___x_990_);
v___x_996_ = lean_usize_of_nat(v___x_991_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5(v_f_971_, v_cs_976_, v___x_995_, v___x_996_, v___x_992_);
}
}
else
{
lean_dec(v_j_979_);
lean_dec_ref(v_f_971_);
struct lean_results_1 _res = {v___y_987_, v___y_988_};
return _res;
}
}
else
{
lean_object* v_vs_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; uint8_t v___x_1003_; 
v_vs_999_ = lean_ctor_get(v_x_972_, 0);
v___x_1000_ = lean_usize_to_nat(v_x_973_);
v___x_1001_ = lean_array_get_size(v_vs_999_);
v___x_1002_ = lean_box(0);
v___x_1003_ = lean_nat_dec_lt(v___x_1000_, v___x_1001_);
if (v___x_1003_ == 0)
{
uint8_t v_tag_1004_; 
lean_dec(v___x_1000_);
lean_dec_ref(v_f_971_);
v_tag_1004_ = 0;
struct lean_results_1 _res = {v___x_1002_, v_tag_1004_};
return _res;
}
else
{
size_t v___x_1005_; size_t v___x_1006_; 
v___x_1005_ = lean_usize_of_nat(v___x_1000_);
lean_dec(v___x_1000_);
v___x_1006_ = lean_usize_of_nat(v___x_1001_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_971_, v_vs_999_, v___x_1005_, v___x_1006_, v___x_1002_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___boxed(lean_object* v_f_1009_, lean_object* v_x_1010_, lean_object* v_x_1011_, lean_object* v_x_1012_, lean_object* v___y_1013_){
_start:
{
size_t v_x_1214__boxed_1014_; size_t v_x_1215__boxed_1015_; lean_object* v_res_1016_; 
v_x_1214__boxed_1014_ = lean_unbox_usize(v_x_1011_);
lean_dec(v_x_1011_);
v_x_1215__boxed_1015_ = lean_unbox_usize(v_x_1012_);
lean_dec(v_x_1012_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3(v_f_1009_, v_x_1010_, v_x_1214__boxed_1014_, v_x_1215__boxed_1015_);
v_res_1016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1016_, 0, _res.v0);
}
lean_dec_ref(v_x_1010_);
return v_res_1016_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2(lean_object* v_f_1017_, lean_object* v_t_1018_, lean_object* v_start_1019_){
_start:
{
lean_object* v___x_1021_; uint8_t v___x_1022_; 
v___x_1021_ = lean_unsigned_to_nat(0u);
v___x_1022_ = lean_nat_dec_eq(v_start_1019_, v___x_1021_);
if (v___x_1022_ == 0)
{
lean_object* v_root_1023_; lean_object* v_tail_1024_; size_t v_shift_1025_; lean_object* v_tailOff_1026_; uint8_t v___x_1027_; 
v_root_1023_ = lean_ctor_get(v_t_1018_, 0);
v_tail_1024_ = lean_ctor_get(v_t_1018_, 1);
v_shift_1025_ = lean_ctor_get_usize(v_t_1018_, 4);
v_tailOff_1026_ = lean_ctor_get(v_t_1018_, 3);
v___x_1027_ = lean_nat_dec_le(v_tailOff_1026_, v_start_1019_);
if (v___x_1027_ == 0)
{
size_t v___x_1028_; lean_object* v___y_1029_; uint8_t v___y_1030_; 
v___x_1028_ = lean_usize_of_nat(v_start_1019_);
lean_inc_ref(v_f_1017_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3(v_f_1017_, v_root_1023_, v___x_1028_, v_shift_1025_);
v___y_1029_ = _res.v0;
v___y_1030_ = _res.v1;
}
if (v___y_1030_ == 0)
{
lean_object* v___x_1031_; lean_object* v___x_1032_; uint8_t v___x_1033_; 
lean_dec(v___y_1029_);
v___x_1031_ = lean_array_get_size(v_tail_1024_);
v___x_1032_ = lean_box(0);
v___x_1033_ = lean_nat_dec_lt(v___x_1021_, v___x_1031_);
if (v___x_1033_ == 0)
{
uint8_t v_tag_1034_; 
lean_dec_ref(v_f_1017_);
v_tag_1034_ = 0;
struct lean_results_1 _res = {v___x_1032_, v_tag_1034_};
return _res;
}
else
{
size_t v___x_1035_; size_t v___x_1036_; 
v___x_1035_ = ((size_t)0ULL);
v___x_1036_ = lean_usize_of_nat(v___x_1031_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_1017_, v_tail_1024_, v___x_1035_, v___x_1036_, v___x_1032_);
}
}
else
{
lean_dec_ref(v_f_1017_);
struct lean_results_1 _res = {v___y_1029_, v___y_1030_};
return _res;
}
}
else
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v___x_1039_ = lean_nat_sub(v_start_1019_, v_tailOff_1026_);
v___x_1040_ = lean_array_get_size(v_tail_1024_);
v___x_1041_ = lean_box(0);
v___x_1042_ = lean_nat_dec_lt(v___x_1039_, v___x_1040_);
if (v___x_1042_ == 0)
{
uint8_t v_tag_1043_; 
lean_dec(v___x_1039_);
lean_dec_ref(v_f_1017_);
v_tag_1043_ = 0;
struct lean_results_1 _res = {v___x_1041_, v_tag_1043_};
return _res;
}
else
{
size_t v___x_1044_; size_t v___x_1045_; 
v___x_1044_ = lean_usize_of_nat(v___x_1039_);
lean_dec(v___x_1039_);
v___x_1045_ = lean_usize_of_nat(v___x_1040_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_1017_, v_tail_1024_, v___x_1044_, v___x_1045_, v___x_1041_);
}
}
}
else
{
return l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5(v_f_1017_, v_t_1018_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2___boxed(lean_object* v_f_1050_, lean_object* v_t_1051_, lean_object* v_start_1052_, lean_object* v___y_1053_){
_start:
{
lean_object* v_res_1054_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2(v_f_1050_, v_t_1051_, v_start_1052_);
v_res_1054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1054_, 0, _res.v0);
}
lean_dec(v_start_1052_);
lean_dec_ref(v_t_1051_);
return v_res_1054_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1(lean_object* v_log_1055_, lean_object* v_f_1056_){
_start:
{
lean_object* v_unreported_1058_; lean_object* v___x_1059_; 
v_unreported_1058_ = lean_ctor_get(v_log_1055_, 1);
v___x_1059_ = lean_unsigned_to_nat(0u);
return l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2(v_f_1056_, v_unreported_1058_, v___x_1059_);
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1___boxed(lean_object* v_log_1062_, lean_object* v_f_1063_, lean_object* v___y_1064_){
_start:
{
lean_object* v_res_1065_; 
{
struct lean_results_1 _res = l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1(v_log_1062_, v_f_1063_);
v_res_1065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1065_, 0, _res.v0);
}
lean_dec_ref(v_log_1062_);
return v_res_1065_;
}
}
static lean_object* _init_l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2(void){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1070_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__1));
v___x_1071_ = lean_mk_io_user_error(v___x_1070_);
return v___x_1071_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse(lean_object* v_env_1072_, lean_object* v_inputCtx_1073_, lean_object* v_state_1074_, lean_object* v_msgs_1075_, lean_object* v_stxs_1076_){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v_snd_1083_; lean_object* v_fst_1084_; lean_object* v_fst_1085_; lean_object* v_snd_1086_; uint8_t v___x_1087_; 
v___x_1078_ = l_Lean_Options_empty;
v___x_1079_ = lean_box(0);
v___x_1080_ = lean_box(0);
lean_inc_ref(v_env_1072_);
v___x_1081_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1081_, 0, v_env_1072_);
lean_ctor_set(v___x_1081_, 1, v___x_1078_);
lean_ctor_set(v___x_1081_, 2, v___x_1079_);
lean_ctor_set(v___x_1081_, 3, v___x_1080_);
lean_inc_ref(v_inputCtx_1073_);
v___x_1082_ = l_Lean_Parser_parseCommand(v_inputCtx_1073_, v___x_1081_, v_state_1074_, v_msgs_1075_);
v_snd_1083_ = lean_ctor_get(v___x_1082_, 1);
lean_inc(v_snd_1083_);
v_fst_1084_ = lean_ctor_get(v___x_1082_, 0);
lean_inc_n(v_fst_1084_, 2);
lean_dec_ref(v___x_1082_);
v_fst_1085_ = lean_ctor_get(v_snd_1083_, 0);
lean_inc(v_fst_1085_);
v_snd_1086_ = lean_ctor_get(v_snd_1083_, 1);
lean_inc(v_snd_1086_);
lean_dec(v_snd_1083_);
v___x_1087_ = l_Lean_Parser_isTerminalCommand(v_fst_1084_);
if (v___x_1087_ == 0)
{
lean_object* v___x_1088_; 
v___x_1088_ = lean_array_push(v_stxs_1076_, v_fst_1084_);
v_state_1074_ = v_fst_1085_;
v_msgs_1075_ = v_snd_1086_;
v_stxs_1076_ = v___x_1088_;
goto _start;
}
else
{
uint8_t v___x_1091_; 
lean_dec(v_fst_1085_);
lean_dec_ref(v_inputCtx_1073_);
lean_dec_ref(v_env_1072_);
v___x_1091_ = l_Lean_MessageLog_hasUnreported(v_snd_1086_);
if (v___x_1091_ == 0)
{
lean_object* v___x_1092_; uint8_t v_tag_1093_; 
lean_dec(v_snd_1086_);
v___x_1092_ = lean_array_push(v_stxs_1076_, v_fst_1084_);
v_tag_1093_ = 0;
struct lean_results_1 _res = {v___x_1092_, v_tag_1093_};
return _res;
}
else
{
lean_object* v___f_1094_; lean_object* v___y_1095_; uint8_t v___y_1096_; 
lean_dec(v_fst_1084_);
lean_dec_ref(v_stxs_1076_);
v___f_1094_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__0));
{
struct lean_results_1 _res = l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1(v_snd_1086_, v___f_1094_);
v___y_1095_ = _res.v0;
v___y_1096_ = _res.v1;
}
lean_dec(v_snd_1086_);
if (v___y_1096_ == 0)
{
lean_object* v___x_1097_; uint8_t v_tag_1098_; 
lean_dec(v___y_1095_);
v___x_1097_ = lean_obj_once(&l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2, &l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2_once, _init_l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2);
v_tag_1098_ = 1;
struct lean_results_1 _res = {v___x_1097_, v_tag_1098_};
return _res;
}
else
{
uint8_t v_tag_1099_; 
v_tag_1099_ = 1;
struct lean_results_1 _res = {v___y_1095_, v_tag_1099_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___boxed(lean_object* v_env_1100_, lean_object* v_inputCtx_1101_, lean_object* v_state_1102_, lean_object* v_msgs_1103_, lean_object* v_stxs_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v_res_1106_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse(v_env_1100_, v_inputCtx_1101_, v_state_1102_, v_msgs_1103_, v_stxs_1104_);
v_res_1106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1106_, 0, _res.v0);
}
return v_res_1106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_testParseModuleAux(lean_object* v_env_1107_, lean_object* v_inputCtx_1108_, lean_object* v_s_1109_, lean_object* v_msgs_1110_, lean_object* v_stxs_1111_){
_start:
{
return l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse(v_env_1107_, v_inputCtx_1108_, v_s_1109_, v_msgs_1110_, v_stxs_1111_);
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_testParseModuleAux___boxed(lean_object* v_env_1115_, lean_object* v_inputCtx_1116_, lean_object* v_s_1117_, lean_object* v_msgs_1118_, lean_object* v_stxs_1119_, lean_object* v_a_1120_){
_start:
{
lean_object* v_res_1121_; 
{
struct lean_results_1 _res = l_Lean_Parser_testParseModuleAux(v_env_1115_, v_inputCtx_1116_, v_s_1117_, v_msgs_1118_, v_stxs_1119_);
v_res_1121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1121_, 0, _res.v0);
}
return v_res_1121_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_testParseModule(lean_object* v_env_1130_, lean_object* v_fname_1131_, lean_object* v_contents_1132_){
_start:
{
uint8_t v___x_1134_; lean_object* v___x_1135_; lean_object* v_inputCtx_1136_; lean_object* v___x_1137_; lean_object* v___y_1138_; uint8_t v___y_1139_; 
v___x_1134_ = 1;
v___x_1135_ = lean_string_utf8_byte_size(v_contents_1132_);
v_inputCtx_1136_ = l_Lean_Parser_mkInputContext___redArg(v_contents_1132_, v_fname_1131_, v___x_1134_, v___x_1135_);
v___x_1137_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_inputCtx_1136_);
{
struct lean_results_1 _res = l_Lean_Parser_parseHeader(v_inputCtx_1136_, v___x_1137_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
if (v___y_1139_ == 0)
{
lean_object* v_snd_1140_; lean_object* v_fst_1141_; lean_object* v_fst_1142_; lean_object* v_snd_1143_; lean_object* v___x_1144_; lean_object* v___y_1145_; uint8_t v___y_1146_; 
v_snd_1140_ = lean_ctor_get(v___y_1138_, 1);
lean_inc(v_snd_1140_);
v_fst_1141_ = lean_ctor_get(v___y_1138_, 0);
lean_inc(v_fst_1141_);
lean_dec(v___y_1138_);
v_fst_1142_ = lean_ctor_get(v_snd_1140_, 0);
lean_inc(v_fst_1142_);
v_snd_1143_ = lean_ctor_get(v_snd_1140_, 1);
lean_inc(v_snd_1143_);
lean_dec(v_snd_1140_);
v___x_1144_ = ((lean_object*)(l_Lean_Parser_testParseModule___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse(v_env_1130_, v_inputCtx_1136_, v_fst_1142_, v_snd_1143_, v___x_1144_);
v___y_1145_ = _res.v0;
v___y_1146_ = _res.v1;
}
if (v___y_1146_ == 0)
{
lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; uint8_t v_tag_1155_; 
v___x_1147_ = ((lean_object*)(l_Lean_Parser_testParseModule___closed__2));
v___x_1148_ = l_Lean_mkListNode(v___y_1145_);
v___x_1149_ = lean_unsigned_to_nat(2u);
v___x_1150_ = lean_mk_empty_array_with_capacity(v___x_1149_);
v___x_1151_ = lean_array_push(v___x_1150_, v_fst_1141_);
v___x_1152_ = lean_array_push(v___x_1151_, v___x_1148_);
v___x_1153_ = lean_box(2);
v___x_1154_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
lean_ctor_set(v___x_1154_, 1, v___x_1147_);
lean_ctor_set(v___x_1154_, 2, v___x_1152_);
v_tag_1155_ = 0;
struct lean_results_1 _res = {v___x_1154_, v_tag_1155_};
return _res;
}
else
{
uint8_t v_tag_1156_; 
lean_dec(v_fst_1141_);
v_tag_1156_ = 1;
struct lean_results_1 _res = {v___y_1145_, v_tag_1156_};
return _res;
}
}
else
{
uint8_t v_tag_1157_; 
lean_dec_ref(v_inputCtx_1136_);
lean_dec_ref(v_env_1130_);
v_tag_1157_ = 1;
struct lean_results_1 _res = {v___y_1138_, v_tag_1157_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_testParseModule___boxed(lean_object* v_env_1158_, lean_object* v_fname_1159_, lean_object* v_contents_1160_, lean_object* v_a_1161_){
_start:
{
lean_object* v_res_1162_; 
{
struct lean_results_1 _res = l_Lean_Parser_testParseModule(v_env_1158_, v_fname_1159_, v_contents_1160_);
v_res_1162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1162_, 0, _res.v0);
}
return v_res_1162_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Parser_testParseFile(lean_object* v_env_1163_, lean_object* v_fname_1164_){
_start:
{
lean_object* v___y_1166_; uint8_t v___y_1167_; 
{
struct lean_results_1 _res = l_IO_FS_readFile(v_fname_1164_);
v___y_1166_ = _res.v0;
v___y_1167_ = _res.v1;
}
if (v___y_1167_ == 0)
{
return l_Lean_Parser_testParseModule(v_env_1163_, v_fname_1164_, v___y_1166_);
}
else
{
uint8_t v_tag_1170_; 
lean_dec_ref(v_fname_1164_);
lean_dec_ref(v_env_1163_);
v_tag_1170_ = 1;
struct lean_results_1 _res = {v___y_1166_, v_tag_1170_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_testParseFile___boxed(lean_object* v_env_1171_, lean_object* v_fname_1172_, lean_object* v_a_1173_){
_start:
{
lean_object* v_res_1174_; 
{
struct lean_results_1 _res = l_Lean_Parser_testParseFile(v_env_1171_, v_fname_1172_);
v_res_1174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1174_, 0, _res.v0);
}
return v_res_1174_;
}
}
lean_object* runtime_initialize_Lean_Parser_Module_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Parser_Module(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Parser_Module_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Module_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Extra(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Parser_Module(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Module_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Parser_Module_Syntax(uint8_t builtin);
lean_object* initialize_Lean_Parser_Module_Syntax(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Lean_Parser_Extra(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Parser_Module(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Parser_Module_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Module_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Parser_Module(builtin);
}
#ifdef __cplusplus
}
#endif
