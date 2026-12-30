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
lean_object* l_IO_FS_readFile(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Lean_Parser_mkInputContext___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_mkEmptyEnvironment(uint32_t);
extern lean_object* l_Lean_Parser_Module_header;
lean_object* l_Lean_Parser_mkParserState(lean_object*);
lean_object* l_Lean_Parser_addParserTokens(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Parser_parseHeader(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__0 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "failed to parse file"};
static const lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__1 = (const lean_object*)&l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__1_value;
static lean_once_cell_t l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_testParseModuleAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Parser_testParseModule(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_testParseModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_testParseFile(lean_object*, lean_object*);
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
lean_object* v___x_15_; lean_object* v_info_16_; lean_object* v___x_17_; 
v___x_15_ = l_Lean_Parser_Module_header;
v_info_16_ = lean_ctor_get(v___x_15_, 0);
lean_inc_ref(v_info_16_);
v___x_17_ = l_Lean_Parser_addParserTokens(v_tokens_14_, v_info_16_);
if (lean_ptr_tag(v___x_17_) == 0)
{
lean_object* v___x_18_; lean_object* v___x_19_; 
lean_dec_ref_known(v___x_17_, 1);
v___x_18_ = lean_obj_once(&l_Lean_Parser_Module_updateTokens___closed__3, &l_Lean_Parser_Module_updateTokens___closed__3_once, _init_l_Lean_Parser_Module_updateTokens___closed__3);
v___x_19_ = l_panic___at___00Lean_Parser_Module_updateTokens_spec__0(v___x_18_);
return v___x_19_;
}
else
{
lean_object* v_a_20_; 
v_a_20_ = lean_ctor_get(v___x_17_, 0);
lean_inc(v_a_20_);
lean_dec_ref_known(v___x_17_, 1);
return v_a_20_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__1(lean_object* v_inputCtx_177_, lean_object* v_as_178_, size_t v_sz_179_, size_t v_i_180_, lean_object* v_b_181_){
_start:
{
uint8_t v___x_183_; 
v___x_183_ = lean_usize_dec_lt(v_i_180_, v_sz_179_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; 
lean_dec_ref(v_inputCtx_177_);
v___x_184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_184_, 0, v_b_181_);
return v___x_184_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__1___boxed(lean_object* v_inputCtx_195_, lean_object* v_as_196_, lean_object* v_sz_197_, lean_object* v_i_198_, lean_object* v_b_199_, lean_object* v___y_200_){
_start:
{
size_t v_sz_boxed_201_; size_t v_i_boxed_202_; lean_object* v_res_203_; 
v_sz_boxed_201_ = lean_unbox_usize(v_sz_197_);
lean_dec(v_sz_197_);
v_i_boxed_202_ = lean_unbox_usize(v_i_198_);
lean_dec(v_i_198_);
v_res_203_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__1(v_inputCtx_195_, v_as_196_, v_sz_boxed_201_, v_i_boxed_202_, v_b_199_);
lean_dec_ref(v_as_196_);
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(uint8_t v___x_204_, lean_object* v_inputCtx_205_, lean_object* v_ref_206_, lean_object* v_msg_207_){
_start:
{
uint8_t v___x_208_; lean_object* v___y_210_; lean_object* v___y_211_; lean_object* v___y_212_; lean_object* v___y_213_; lean_object* v___y_220_; lean_object* v___x_226_; 
v___x_208_ = 0;
v___x_226_ = l_Lean_Syntax_getPos_x3f(v_ref_206_, v___x_208_);
if (!lean_is_scalar(v___x_226_))
{
lean_object* v_val_228_; 
v_val_228_ = lean_ctor_get(v___x_226_, 0);
lean_inc(v_val_228_);
lean_dec_ref_known(v___x_226_, 1);
v___y_220_ = v_val_228_;
goto v___jp_219_;
}
else
{
lean_object* v___x_227_; 
v___x_227_ = lean_unsigned_to_nat(0u);
v___y_220_ = v___x_227_;
goto v___jp_219_;
}
v___jp_209_:
{
lean_object* v___x_214_; lean_object* v___x_215_; uint8_t v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_214_ = l_Lean_FileMap_toPosition(v___y_210_, v___y_213_);
lean_dec(v___y_213_);
v___x_215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_215_, 0, v___x_214_);
v___x_216_ = 2;
v___x_217_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__0));
v___x_218_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_218_, 0, v___y_211_);
lean_ctor_set(v___x_218_, 1, v___y_212_);
lean_ctor_set(v___x_218_, 2, v___x_215_);
lean_ctor_set(v___x_218_, 3, v___x_217_);
lean_ctor_set(v___x_218_, 4, v_msg_207_);
lean_ctor_set_uint8(v___x_218_, sizeof(void*)*5, v___x_204_);
lean_ctor_set_uint8(v___x_218_, sizeof(void*)*5 + 1, v___x_216_);
lean_ctor_set_uint8(v___x_218_, sizeof(void*)*5 + 2, v___x_208_);
return v___x_218_;
}
v___jp_219_:
{
lean_object* v_fileName_221_; lean_object* v_fileMap_222_; lean_object* v___x_223_; lean_object* v___x_224_; 
v_fileName_221_ = lean_ctor_get(v_inputCtx_205_, 1);
lean_inc_ref(v_fileName_221_);
v_fileMap_222_ = lean_ctor_get(v_inputCtx_205_, 2);
lean_inc_ref_n(v_fileMap_222_, 2);
lean_dec_ref(v_inputCtx_205_);
v___x_223_ = l_Lean_FileMap_toPosition(v_fileMap_222_, v___y_220_);
v___x_224_ = l_Lean_Syntax_getTailPos_x3f(v_ref_206_, v___x_208_);
if (!lean_is_scalar(v___x_224_))
{
lean_object* v_val_225_; 
lean_dec(v___y_220_);
v_val_225_ = lean_ctor_get(v___x_224_, 0);
lean_inc(v_val_225_);
lean_dec_ref_known(v___x_224_, 1);
v___y_210_ = v_fileMap_222_;
v___y_211_ = v_fileName_221_;
v___y_212_ = v___x_223_;
v___y_213_ = v_val_225_;
goto v___jp_209_;
}
else
{
v___y_210_ = v_fileMap_222_;
v___y_211_ = v_fileName_221_;
v___y_212_ = v___x_223_;
v___y_213_ = v___y_220_;
goto v___jp_209_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0___boxed(lean_object* v___x_229_, lean_object* v_inputCtx_230_, lean_object* v_ref_231_, lean_object* v_msg_232_){
_start:
{
uint8_t v___x_2920__boxed_233_; lean_object* v_res_234_; 
v___x_2920__boxed_233_ = lean_unbox(v___x_229_);
v_res_234_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(v___x_2920__boxed_233_, v_inputCtx_230_, v_ref_231_, v_msg_232_);
lean_dec(v_ref_231_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2(lean_object* v_inputCtx_280_, lean_object* v_moduleTk_x3f_281_, lean_object* v_as_282_, size_t v_sz_283_, size_t v_i_284_, lean_object* v_b_285_){
_start:
{
lean_object* v_a_288_; uint8_t v___x_292_; 
v___x_292_ = lean_usize_dec_lt(v_i_284_, v_sz_283_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; 
lean_dec_ref(v_inputCtx_280_);
v___x_293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_293_, 0, v_b_285_);
return v___x_293_;
}
else
{
lean_object* v___x_294_; lean_object* v_a_295_; uint8_t v___x_296_; 
v___x_294_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__4));
v_a_295_ = lean_array_uget_borrowed(v_as_282_, v_i_284_);
lean_inc(v_a_295_);
v___x_296_ = l_Lean_Syntax_isOfKind(v_a_295_, v___x_294_);
if (v___x_296_ == 0)
{
v_a_288_ = v_b_285_;
goto v___jp_287_;
}
else
{
lean_object* v___y_298_; lean_object* v_messages_299_; lean_object* v___y_305_; lean_object* v___y_306_; lean_object* v_messages_307_; lean_object* v___x_312_; lean_object* v___y_314_; lean_object* v___y_315_; lean_object* v_allTk_x3f_316_; lean_object* v___x_353_; lean_object* v___y_355_; lean_object* v_metaTk_x3f_356_; lean_object* v_pubTk_x3f_368_; lean_object* v___x_378_; uint8_t v___x_379_; 
v___x_312_ = lean_unsigned_to_nat(0u);
v___x_353_ = lean_unsigned_to_nat(1u);
v___x_378_ = l_Lean_Syntax_getArg(v_a_295_, v___x_312_);
v___x_379_ = l_Lean_Syntax_isNone(v___x_378_);
if (v___x_379_ == 0)
{
uint8_t v___x_380_; 
lean_inc(v___x_378_);
v___x_380_ = l_Lean_Syntax_matchesNull(v___x_378_, v___x_353_);
if (v___x_380_ == 0)
{
lean_dec(v___x_378_);
v_a_288_ = v_b_285_;
goto v___jp_287_;
}
else
{
lean_object* v___x_381_; lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_381_ = l_Lean_Syntax_getArg(v___x_378_, v___x_312_);
lean_dec(v___x_378_);
v___x_382_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__22));
lean_inc(v___x_381_);
v___x_383_ = l_Lean_Syntax_isOfKind(v___x_381_, v___x_382_);
if (v___x_383_ == 0)
{
lean_dec(v___x_381_);
v_a_288_ = v_b_285_;
goto v___jp_287_;
}
else
{
lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_384_ = l_Lean_Syntax_getArg(v___x_381_, v___x_312_);
lean_dec(v___x_381_);
v___x_385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
v_pubTk_x3f_368_ = v___x_385_;
goto v___jp_367_;
}
}
}
else
{
lean_object* v___x_386_; 
lean_dec(v___x_378_);
v___x_386_ = lean_box(0);
v_pubTk_x3f_368_ = v___x_386_;
goto v___jp_367_;
}
v___jp_297_:
{
if (lean_obj_tag(v___y_298_) == 1)
{
lean_object* v_val_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v_val_300_ = lean_ctor_get(v___y_298_, 0);
lean_inc(v_val_300_);
lean_dec_ref_known(v___y_298_, 1);
v___x_301_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__7));
lean_inc_ref(v_inputCtx_280_);
v___x_302_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(v___x_296_, v_inputCtx_280_, v_val_300_, v___x_301_);
lean_dec(v_val_300_);
v___x_303_ = l_Lean_MessageLog_add(v___x_302_, v_messages_299_);
v_a_288_ = v___x_303_;
goto v___jp_287_;
}
else
{
lean_dec(v___y_298_);
v_a_288_ = v_messages_299_;
goto v___jp_287_;
}
}
v___jp_304_:
{
if (lean_obj_tag(v___y_305_) == 1)
{
lean_object* v_val_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
v_val_308_ = lean_ctor_get(v___y_305_, 0);
lean_inc(v_val_308_);
lean_dec_ref_known(v___y_305_, 1);
v___x_309_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__10));
lean_inc_ref(v_inputCtx_280_);
v___x_310_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(v___x_296_, v_inputCtx_280_, v_val_308_, v___x_309_);
lean_dec(v_val_308_);
v___x_311_ = l_Lean_MessageLog_add(v___x_310_, v_messages_307_);
v___y_298_ = v___y_306_;
v_messages_299_ = v___x_311_;
goto v___jp_297_;
}
else
{
lean_dec(v___y_305_);
v___y_298_ = v___y_306_;
v_messages_299_ = v_messages_307_;
goto v___jp_297_;
}
}
v___jp_313_:
{
lean_object* v___x_317_; lean_object* v___x_318_; uint8_t v___x_319_; 
v___x_317_ = lean_unsigned_to_nat(5u);
v___x_318_ = l_Lean_Syntax_getArg(v_a_295_, v___x_317_);
v___x_319_ = l_Lean_Syntax_matchesNull(v___x_318_, v___x_312_);
if (v___x_319_ == 0)
{
lean_dec(v_allTk_x3f_316_);
lean_dec(v___y_315_);
lean_dec(v___y_314_);
v_a_288_ = v_b_285_;
goto v___jp_287_;
}
else
{
if (!lean_is_scalar(v_moduleTk_x3f_281_))
{
lean_dec(v___y_315_);
if (lean_obj_tag(v_allTk_x3f_316_) == 1)
{
if (!lean_is_scalar(v___y_314_))
{
lean_object* v_val_324_; lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_352_; 
v_val_324_ = lean_ctor_get(v_allTk_x3f_316_, 0);
v_isSharedCheck_352_ = !lean_is_exclusive(v_allTk_x3f_316_);
if (v_isSharedCheck_352_ == 0)
{
v___x_326_ = v_allTk_x3f_316_;
v_isShared_327_ = v_isSharedCheck_352_;
goto v_resetjp_325_;
}
else
{
lean_inc(v_val_324_);
lean_dec(v_allTk_x3f_316_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_352_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_350_; 
v_isSharedCheck_350_ = !lean_is_exclusive(v___y_314_);
if (v_isSharedCheck_350_ == 0)
{
lean_object* v_unused_351_; 
v_unused_351_ = lean_ctor_get(v___y_314_, 0);
lean_dec(v_unused_351_);
v___x_329_ = v___y_314_;
v_isShared_330_ = v_isSharedCheck_350_;
goto v_resetjp_328_;
}
else
{
lean_dec(v___y_314_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_350_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_343_; 
v___x_331_ = lean_unsigned_to_nat(4u);
v___x_332_ = l_Lean_Syntax_getArg(v_a_295_, v___x_331_);
v___x_333_ = l_Lean_TSyntax_getId(v___x_332_);
lean_dec(v___x_332_);
v___x_334_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__14));
v___x_335_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_333_, v___x_319_);
v___x_336_ = lean_string_append(v___x_334_, v___x_335_);
v___x_337_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__15));
v___x_338_ = lean_string_append(v___x_336_, v___x_337_);
v___x_339_ = lean_string_append(v___x_338_, v___x_335_);
lean_dec_ref(v___x_335_);
v___x_340_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__16));
v___x_341_ = lean_string_append(v___x_339_, v___x_340_);
if (v_isShared_330_ == 0)
{
lean_ctor_set_tag(v___x_329_, 3);
lean_ctor_set(v___x_329_, 0, v___x_341_);
v___x_343_ = v___x_329_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v___x_341_);
v___x_343_ = v_reuseFailAlloc_349_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
lean_object* v___x_345_; 
if (v_isShared_327_ == 0)
{
lean_ctor_set_tag(v___x_326_, 0);
lean_ctor_set(v___x_326_, 0, v___x_343_);
v___x_345_ = v___x_326_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v___x_343_);
v___x_345_ = v_reuseFailAlloc_348_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
lean_object* v___x_346_; lean_object* v___x_347_; 
lean_inc_ref(v_inputCtx_280_);
v___x_346_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(v___x_296_, v_inputCtx_280_, v_val_324_, v___x_345_);
lean_dec(v_val_324_);
v___x_347_ = l_Lean_MessageLog_add(v___x_346_, v_b_285_);
v_a_288_ = v___x_347_;
goto v___jp_287_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_allTk_x3f_316_, 1);
v_a_288_ = v_b_285_;
goto v___jp_287_;
}
}
else
{
lean_dec(v_allTk_x3f_316_);
lean_dec(v___y_314_);
v_a_288_ = v_b_285_;
goto v___jp_287_;
}
}
else
{
if (lean_obj_tag(v___y_314_) == 1)
{
lean_object* v_val_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v_val_320_ = lean_ctor_get(v___y_314_, 0);
lean_inc(v_val_320_);
lean_dec_ref_known(v___y_314_, 1);
v___x_321_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__13));
lean_inc_ref(v_inputCtx_280_);
v___x_322_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___lam__0(v___x_296_, v_inputCtx_280_, v_val_320_, v___x_321_);
lean_dec(v_val_320_);
v___x_323_ = l_Lean_MessageLog_add(v___x_322_, v_b_285_);
v___y_305_ = v___y_315_;
v___y_306_ = v_allTk_x3f_316_;
v_messages_307_ = v___x_323_;
goto v___jp_304_;
}
else
{
lean_dec(v___y_314_);
v___y_305_ = v___y_315_;
v___y_306_ = v_allTk_x3f_316_;
v_messages_307_ = v_b_285_;
goto v___jp_304_;
}
}
}
}
v___jp_354_:
{
lean_object* v___x_357_; lean_object* v___x_358_; uint8_t v___x_359_; 
v___x_357_ = lean_unsigned_to_nat(3u);
v___x_358_ = l_Lean_Syntax_getArg(v_a_295_, v___x_357_);
v___x_359_ = l_Lean_Syntax_isNone(v___x_358_);
if (v___x_359_ == 0)
{
uint8_t v___x_360_; 
lean_inc(v___x_358_);
v___x_360_ = l_Lean_Syntax_matchesNull(v___x_358_, v___x_353_);
if (v___x_360_ == 0)
{
lean_dec(v___x_358_);
lean_dec(v_metaTk_x3f_356_);
lean_dec(v___y_355_);
v_a_288_ = v_b_285_;
goto v___jp_287_;
}
else
{
lean_object* v___x_361_; lean_object* v___x_362_; uint8_t v___x_363_; 
v___x_361_ = l_Lean_Syntax_getArg(v___x_358_, v___x_312_);
lean_dec(v___x_358_);
v___x_362_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__18));
lean_inc(v___x_361_);
v___x_363_ = l_Lean_Syntax_isOfKind(v___x_361_, v___x_362_);
if (v___x_363_ == 0)
{
lean_dec(v___x_361_);
lean_dec(v_metaTk_x3f_356_);
lean_dec(v___y_355_);
v_a_288_ = v_b_285_;
goto v___jp_287_;
}
else
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = l_Lean_Syntax_getArg(v___x_361_, v___x_312_);
lean_dec(v___x_361_);
v___x_365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_365_, 0, v___x_364_);
v___y_314_ = v___y_355_;
v___y_315_ = v_metaTk_x3f_356_;
v_allTk_x3f_316_ = v___x_365_;
goto v___jp_313_;
}
}
}
else
{
lean_object* v___x_366_; 
lean_dec(v___x_358_);
v___x_366_ = lean_box(0);
v___y_314_ = v___y_355_;
v___y_315_ = v_metaTk_x3f_356_;
v_allTk_x3f_316_ = v___x_366_;
goto v___jp_313_;
}
}
v___jp_367_:
{
lean_object* v___x_369_; uint8_t v___x_370_; 
v___x_369_ = l_Lean_Syntax_getArg(v_a_295_, v___x_353_);
v___x_370_ = l_Lean_Syntax_isNone(v___x_369_);
if (v___x_370_ == 0)
{
uint8_t v___x_371_; 
lean_inc(v___x_369_);
v___x_371_ = l_Lean_Syntax_matchesNull(v___x_369_, v___x_353_);
if (v___x_371_ == 0)
{
lean_dec(v___x_369_);
lean_dec(v_pubTk_x3f_368_);
v_a_288_ = v_b_285_;
goto v___jp_287_;
}
else
{
lean_object* v___x_372_; lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_372_ = l_Lean_Syntax_getArg(v___x_369_, v___x_312_);
lean_dec(v___x_369_);
v___x_373_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__20));
lean_inc(v___x_372_);
v___x_374_ = l_Lean_Syntax_isOfKind(v___x_372_, v___x_373_);
if (v___x_374_ == 0)
{
lean_dec(v___x_372_);
lean_dec(v_pubTk_x3f_368_);
v_a_288_ = v_b_285_;
goto v___jp_287_;
}
else
{
lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_375_ = l_Lean_Syntax_getArg(v___x_372_, v___x_312_);
lean_dec(v___x_372_);
v___x_376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_376_, 0, v___x_375_);
v___y_355_ = v_pubTk_x3f_368_;
v_metaTk_x3f_356_ = v___x_376_;
goto v___jp_354_;
}
}
}
else
{
lean_object* v___x_377_; 
lean_dec(v___x_369_);
v___x_377_ = lean_box(0);
v___y_355_ = v_pubTk_x3f_368_;
v_metaTk_x3f_356_ = v___x_377_;
goto v___jp_354_;
}
}
}
}
v___jp_287_:
{
size_t v___x_289_; size_t v___x_290_; 
v___x_289_ = ((size_t)1ULL);
v___x_290_ = lean_usize_add(v_i_284_, v___x_289_);
v_i_284_ = v___x_290_;
v_b_285_ = v_a_288_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___boxed(lean_object* v_inputCtx_387_, lean_object* v_moduleTk_x3f_388_, lean_object* v_as_389_, lean_object* v_sz_390_, lean_object* v_i_391_, lean_object* v_b_392_, lean_object* v___y_393_){
_start:
{
size_t v_sz_boxed_394_; size_t v_i_boxed_395_; lean_object* v_res_396_; 
v_sz_boxed_394_ = lean_unbox_usize(v_sz_390_);
lean_dec(v_sz_390_);
v_i_boxed_395_ = lean_unbox_usize(v_i_391_);
lean_dec(v_i_391_);
v_res_396_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2(v_inputCtx_387_, v_moduleTk_x3f_388_, v_as_389_, v_sz_boxed_394_, v_i_boxed_395_, v_b_392_);
lean_dec_ref(v_as_389_);
lean_dec(v_moduleTk_x3f_388_);
return v_res_396_;
}
}
static lean_object* _init_l_Lean_Parser_parseHeader___closed__2(void){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_399_ = lean_unsigned_to_nat(32u);
v___x_400_ = lean_mk_empty_array_with_capacity(v___x_399_);
v___x_401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_401_, 0, v___x_400_);
return v___x_401_;
}
}
static lean_object* _init_l_Lean_Parser_parseHeader___closed__3(void){
_start:
{
size_t v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_402_ = ((size_t)5ULL);
v___x_403_ = lean_unsigned_to_nat(0u);
v___x_404_ = lean_unsigned_to_nat(32u);
v___x_405_ = lean_mk_empty_array_with_capacity(v___x_404_);
v___x_406_ = lean_obj_once(&l_Lean_Parser_parseHeader___closed__2, &l_Lean_Parser_parseHeader___closed__2_once, _init_l_Lean_Parser_parseHeader___closed__2);
v___x_407_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_407_, 0, v___x_406_);
lean_ctor_set(v___x_407_, 1, v___x_405_);
lean_ctor_set(v___x_407_, 2, v___x_403_);
lean_ctor_set(v___x_407_, 3, v___x_403_);
lean_ctor_set_usize(v___x_407_, 4, v___x_402_);
return v___x_407_;
}
}
static lean_object* _init_l_Lean_Parser_parseHeader___closed__4(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_408_ = l_Lean_NameSet_empty;
v___x_409_ = lean_obj_once(&l_Lean_Parser_parseHeader___closed__3, &l_Lean_Parser_parseHeader___closed__3_once, _init_l_Lean_Parser_parseHeader___closed__3);
v___x_410_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_410_, 0, v___x_409_);
lean_ctor_set(v___x_410_, 1, v___x_409_);
lean_ctor_set(v___x_410_, 2, v___x_408_);
return v___x_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parseHeader(lean_object* v_inputCtx_423_, lean_object* v_startPos_424_){
_start:
{
lean_object* v___x_426_; uint32_t v___x_427_; lean_object* v___x_428_; 
v___x_426_ = lean_unsigned_to_nat(0u);
v___x_427_ = 0;
v___x_428_ = l_Lean_mkEmptyEnvironment(v___x_427_);
if (lean_ptr_tag(v___x_428_) == 0)
{
lean_object* v_a_429_; lean_object* v___x_431_; uint8_t v_isShared_432_; uint8_t v_isSharedCheck_561_; 
v_a_429_ = lean_ctor_get(v___x_428_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v___x_428_);
if (v_isSharedCheck_561_ == 0)
{
v___x_431_ = v___x_428_;
v_isShared_432_ = v_isSharedCheck_561_;
goto v_resetjp_430_;
}
else
{
lean_inc(v_a_429_);
lean_dec(v___x_428_);
v___x_431_ = lean_box(0);
v_isShared_432_ = v_isSharedCheck_561_;
goto v_resetjp_430_;
}
v_resetjp_430_:
{
lean_object* v___x_433_; lean_object* v_fn_434_; lean_object* v_inputString_435_; lean_object* v___x_436_; lean_object* v_stxStack_437_; lean_object* v_lhsPrec_438_; lean_object* v_cache_439_; lean_object* v_errorMsg_440_; lean_object* v_recoveredErrors_441_; lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_559_; 
v___x_433_ = l_Lean_Parser_Module_header;
v_fn_434_ = lean_ctor_get(v___x_433_, 1);
v_inputString_435_ = lean_ctor_get(v_inputCtx_423_, 0);
v___x_436_ = l_Lean_Parser_mkParserState(v_inputString_435_);
v_stxStack_437_ = lean_ctor_get(v___x_436_, 0);
v_lhsPrec_438_ = lean_ctor_get(v___x_436_, 1);
v_cache_439_ = lean_ctor_get(v___x_436_, 3);
v_errorMsg_440_ = lean_ctor_get(v___x_436_, 4);
v_recoveredErrors_441_ = lean_ctor_get(v___x_436_, 5);
v_isSharedCheck_559_ = !lean_is_exclusive(v___x_436_);
if (v_isSharedCheck_559_ == 0)
{
lean_object* v_unused_560_; 
v_unused_560_ = lean_ctor_get(v___x_436_, 2);
lean_dec(v_unused_560_);
v___x_443_ = v___x_436_;
v_isShared_444_ = v_isSharedCheck_559_;
goto v_resetjp_442_;
}
else
{
lean_inc(v_recoveredErrors_441_);
lean_inc(v_errorMsg_440_);
lean_inc(v_cache_439_);
lean_inc(v_lhsPrec_438_);
lean_inc(v_stxStack_437_);
lean_dec(v___x_436_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_559_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_454_; 
v___x_445_ = l_Lean_Parser_getTokenTable(v_a_429_);
v___x_446_ = ((lean_object*)(l_Lean_Parser_parseHeader___closed__0));
lean_inc_ref(v_fn_434_);
v___x_447_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v___x_447_, 0, v___x_446_);
lean_closure_set(v___x_447_, 1, v_fn_434_);
v___x_448_ = l_Lean_Parser_Module_updateTokens(v___x_445_);
v___x_449_ = l_Lean_Options_empty;
v___x_450_ = lean_box(0);
v___x_451_ = lean_box(0);
v___x_452_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_452_, 0, v_a_429_);
lean_ctor_set(v___x_452_, 1, v___x_449_);
lean_ctor_set(v___x_452_, 2, v___x_450_);
lean_ctor_set(v___x_452_, 3, v___x_451_);
lean_inc(v_startPos_424_);
if (v_isShared_444_ == 0)
{
lean_ctor_set(v___x_443_, 2, v_startPos_424_);
v___x_454_ = v___x_443_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v_stxStack_437_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v_lhsPrec_438_);
lean_ctor_set(v_reuseFailAlloc_558_, 2, v_startPos_424_);
lean_ctor_set(v_reuseFailAlloc_558_, 3, v_cache_439_);
lean_ctor_set(v_reuseFailAlloc_558_, 4, v_errorMsg_440_);
lean_ctor_set(v_reuseFailAlloc_558_, 5, v_recoveredErrors_441_);
v___x_454_ = v_reuseFailAlloc_558_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
lean_object* v___x_455_; lean_object* v_stxStack_456_; lean_object* v_pos_457_; lean_object* v_errorMsg_458_; lean_object* v___y_460_; lean_object* v___y_461_; uint8_t v___y_462_; lean_object* v___y_463_; uint8_t v___y_471_; lean_object* v___y_472_; lean_object* v___y_473_; uint8_t v___y_474_; lean_object* v___y_478_; lean_object* v_messages_479_; lean_object* v___y_490_; lean_object* v___y_491_; lean_object* v___y_492_; size_t v___y_493_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_511_; lean_object* v___y_512_; lean_object* v___y_513_; size_t v___y_514_; lean_object* v_moduleTk_x3f_515_; lean_object* v___y_525_; uint8_t v___x_555_; 
lean_inc_ref(v_inputCtx_423_);
v___x_455_ = l_Lean_Parser_ParserFn_run(v___x_447_, v_inputCtx_423_, v___x_452_, v___x_448_, v___x_454_);
v_stxStack_456_ = lean_ctor_get(v___x_455_, 0);
v_pos_457_ = lean_ctor_get(v___x_455_, 2);
lean_inc(v_pos_457_);
v_errorMsg_458_ = lean_ctor_get(v___x_455_, 4);
lean_inc(v_errorMsg_458_);
v___x_555_ = l_Lean_Parser_SyntaxStack_isEmpty(v_stxStack_456_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; 
v___x_556_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_456_);
v___y_525_ = v___x_556_;
goto v___jp_524_;
}
else
{
lean_object* v___x_557_; 
v___x_557_ = lean_box(0);
v___y_525_ = v___x_557_;
goto v___jp_524_;
}
v___jp_459_:
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_468_; 
v___x_464_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_464_, 0, v_pos_457_);
lean_ctor_set(v___x_464_, 1, v___y_463_);
lean_ctor_set_uint8(v___x_464_, sizeof(void*)*2, v___y_462_);
v___x_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_465_, 0, v___x_464_);
lean_ctor_set(v___x_465_, 1, v___y_461_);
v___x_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_466_, 0, v___y_460_);
lean_ctor_set(v___x_466_, 1, v___x_465_);
if (v_isShared_432_ == 0)
{
lean_ctor_set(v___x_431_, 0, v___x_466_);
v___x_468_ = v___x_431_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v___x_466_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
}
}
v___jp_470_:
{
if (v___y_471_ == 0)
{
lean_object* v___x_475_; 
v___x_475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_475_, 0, v_startPos_424_);
v___y_460_ = v___y_472_;
v___y_461_ = v___y_473_;
v___y_462_ = v___y_474_;
v___y_463_ = v___x_475_;
goto v___jp_459_;
}
else
{
lean_object* v___x_476_; 
lean_dec(v_startPos_424_);
v___x_476_ = lean_box(0);
v___y_460_ = v___y_472_;
v___y_461_ = v___y_473_;
v___y_462_ = v___y_474_;
v___y_463_ = v___x_476_;
goto v___jp_459_;
}
}
v___jp_477_:
{
lean_object* v___x_480_; lean_object* v_fst_481_; lean_object* v_snd_482_; lean_object* v___x_483_; uint8_t v___x_484_; 
lean_inc(v_startPos_424_);
v___x_480_ = l___private_Lean_Parser_Module_0__Lean_Parser_setLeadingStart(v___y_478_, v_startPos_424_);
v_fst_481_ = lean_ctor_get(v___x_480_, 0);
lean_inc(v_fst_481_);
v_snd_482_ = lean_ctor_get(v___x_480_, 1);
lean_inc(v_snd_482_);
lean_dec_ref(v___x_480_);
v___x_483_ = lean_box(0);
v___x_484_ = l_instBEqOption_beq___at___00Lean_Parser_parseHeader_spec__0(v_errorMsg_458_, v___x_483_);
lean_dec(v_errorMsg_458_);
if (v___x_484_ == 0)
{
uint8_t v___x_485_; uint8_t v___x_486_; 
v___x_485_ = 1;
v___x_486_ = lean_unbox(v_snd_482_);
lean_dec(v_snd_482_);
v___y_471_ = v___x_486_;
v___y_472_ = v_fst_481_;
v___y_473_ = v_messages_479_;
v___y_474_ = v___x_485_;
goto v___jp_470_;
}
else
{
uint8_t v___x_487_; uint8_t v___x_488_; 
v___x_487_ = 0;
v___x_488_ = lean_unbox(v_snd_482_);
lean_dec(v_snd_482_);
v___y_471_ = v___x_488_;
v___y_472_ = v_fst_481_;
v___y_473_ = v_messages_479_;
v___y_474_ = v___x_487_;
goto v___jp_470_;
}
}
v___jp_489_:
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; size_t v_sz_497_; lean_object* v___x_498_; 
v___x_494_ = lean_unsigned_to_nat(2u);
v___x_495_ = l_Lean_Syntax_getArg(v___y_491_, v___x_494_);
v___x_496_ = l_Lean_Syntax_getArgs(v___x_495_);
lean_dec(v___x_495_);
v_sz_497_ = lean_array_size(v___x_496_);
v___x_498_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2(v_inputCtx_423_, v___y_490_, v___x_496_, v_sz_497_, v___y_493_, v___y_492_);
lean_dec_ref(v___x_496_);
lean_dec(v___y_490_);
if (lean_ptr_tag(v___x_498_) == 0)
{
lean_object* v_a_499_; 
v_a_499_ = lean_ctor_get(v___x_498_, 0);
lean_inc(v_a_499_);
lean_dec_ref_known(v___x_498_, 1);
v___y_478_ = v___y_491_;
v_messages_479_ = v_a_499_;
goto v___jp_477_;
}
else
{
lean_object* v_a_500_; lean_object* v___x_502_; uint8_t v_isShared_503_; uint8_t v_isSharedCheck_507_; 
lean_dec(v___y_491_);
lean_dec(v_errorMsg_458_);
lean_dec(v_pos_457_);
lean_del_object(v___x_431_);
lean_dec(v_startPos_424_);
v_a_500_ = lean_ctor_get(v___x_498_, 0);
v_isSharedCheck_507_ = !lean_is_exclusive(v___x_498_);
if (v_isSharedCheck_507_ == 0)
{
v___x_502_ = v___x_498_;
v_isShared_503_ = v_isSharedCheck_507_;
goto v_resetjp_501_;
}
else
{
lean_inc(v_a_500_);
lean_dec(v___x_498_);
v___x_502_ = lean_box(0);
v_isShared_503_ = v_isSharedCheck_507_;
goto v_resetjp_501_;
}
v_resetjp_501_:
{
lean_object* v___x_505_; 
if (v_isShared_503_ == 0)
{
v___x_505_ = v___x_502_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_a_500_);
v___x_505_ = v_reuseFailAlloc_506_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
return v___x_505_;
}
}
}
}
v___jp_508_:
{
lean_object* v___x_516_; lean_object* v___x_517_; uint8_t v___x_518_; 
v___x_516_ = lean_unsigned_to_nat(1u);
v___x_517_ = l_Lean_Syntax_getArg(v___y_510_, v___x_516_);
v___x_518_ = l_Lean_Syntax_isNone(v___x_517_);
if (v___x_518_ == 0)
{
uint8_t v___x_519_; 
lean_inc(v___x_517_);
v___x_519_ = l_Lean_Syntax_matchesNull(v___x_517_, v___x_516_);
if (v___x_519_ == 0)
{
lean_dec(v___x_517_);
lean_dec(v_moduleTk_x3f_515_);
lean_dec_ref(v_inputCtx_423_);
v___y_478_ = v___y_510_;
v_messages_479_ = v___y_511_;
goto v___jp_477_;
}
else
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; uint8_t v___x_523_; 
v___x_520_ = l_Lean_Syntax_getArg(v___x_517_, v___x_426_);
lean_dec(v___x_517_);
v___x_521_ = ((lean_object*)(l_Lean_Parser_parseHeader___closed__1));
lean_inc_ref(v___y_509_);
lean_inc_ref(v___y_513_);
lean_inc_ref(v___y_512_);
v___x_522_ = l_Lean_Name_mkStr4(v___y_512_, v___y_513_, v___y_509_, v___x_521_);
v___x_523_ = l_Lean_Syntax_isOfKind(v___x_520_, v___x_522_);
lean_dec(v___x_522_);
if (v___x_523_ == 0)
{
lean_dec(v_moduleTk_x3f_515_);
lean_dec_ref(v_inputCtx_423_);
v___y_478_ = v___y_510_;
v_messages_479_ = v___y_511_;
goto v___jp_477_;
}
else
{
v___y_490_ = v_moduleTk_x3f_515_;
v___y_491_ = v___y_510_;
v___y_492_ = v___y_511_;
v___y_493_ = v___y_514_;
goto v___jp_489_;
}
}
}
else
{
lean_dec(v___x_517_);
v___y_490_ = v_moduleTk_x3f_515_;
v___y_491_ = v___y_510_;
v___y_492_ = v___y_511_;
v___y_493_ = v___y_514_;
goto v___jp_489_;
}
}
v___jp_524_:
{
lean_object* v___x_526_; lean_object* v___x_527_; size_t v_sz_528_; size_t v___x_529_; lean_object* v___x_530_; 
v___x_526_ = lean_obj_once(&l_Lean_Parser_parseHeader___closed__4, &l_Lean_Parser_parseHeader___closed__4_once, _init_l_Lean_Parser_parseHeader___closed__4);
v___x_527_ = l_Lean_Parser_ParserState_allErrors(v___x_455_);
v_sz_528_ = lean_array_size(v___x_527_);
v___x_529_ = ((size_t)0ULL);
lean_inc_ref(v_inputCtx_423_);
v___x_530_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__1(v_inputCtx_423_, v___x_527_, v_sz_528_, v___x_529_, v___x_526_);
lean_dec_ref(v___x_527_);
if (lean_ptr_tag(v___x_530_) == 0)
{
lean_object* v_a_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; uint8_t v___x_536_; 
v_a_531_ = lean_ctor_get(v___x_530_, 0);
lean_inc(v_a_531_);
lean_dec_ref_known(v___x_530_, 1);
v___x_532_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__0));
v___x_533_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__1));
v___x_534_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseHeader_spec__2___closed__2));
v___x_535_ = ((lean_object*)(l_Lean_Parser_parseHeader___closed__6));
lean_inc(v___y_525_);
v___x_536_ = l_Lean_Syntax_isOfKind(v___y_525_, v___x_535_);
if (v___x_536_ == 0)
{
lean_dec_ref(v_inputCtx_423_);
v___y_478_ = v___y_525_;
v_messages_479_ = v_a_531_;
goto v___jp_477_;
}
else
{
lean_object* v___x_537_; uint8_t v___x_538_; 
v___x_537_ = l_Lean_Syntax_getArg(v___y_525_, v___x_426_);
v___x_538_ = l_Lean_Syntax_isNone(v___x_537_);
if (v___x_538_ == 0)
{
lean_object* v___x_539_; uint8_t v___x_540_; 
v___x_539_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_537_);
v___x_540_ = l_Lean_Syntax_matchesNull(v___x_537_, v___x_539_);
if (v___x_540_ == 0)
{
lean_dec(v___x_537_);
lean_dec_ref(v_inputCtx_423_);
v___y_478_ = v___y_525_;
v_messages_479_ = v_a_531_;
goto v___jp_477_;
}
else
{
lean_object* v___x_541_; lean_object* v___x_542_; uint8_t v___x_543_; 
v___x_541_ = l_Lean_Syntax_getArg(v___x_537_, v___x_426_);
lean_dec(v___x_537_);
v___x_542_ = ((lean_object*)(l_Lean_Parser_parseHeader___closed__8));
lean_inc(v___x_541_);
v___x_543_ = l_Lean_Syntax_isOfKind(v___x_541_, v___x_542_);
if (v___x_543_ == 0)
{
lean_dec(v___x_541_);
lean_dec_ref(v_inputCtx_423_);
v___y_478_ = v___y_525_;
v_messages_479_ = v_a_531_;
goto v___jp_477_;
}
else
{
lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_544_ = l_Lean_Syntax_getArg(v___x_541_, v___x_426_);
lean_dec(v___x_541_);
v___x_545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_545_, 0, v___x_544_);
v___y_509_ = v___x_534_;
v___y_510_ = v___y_525_;
v___y_511_ = v_a_531_;
v___y_512_ = v___x_532_;
v___y_513_ = v___x_533_;
v___y_514_ = v___x_529_;
v_moduleTk_x3f_515_ = v___x_545_;
goto v___jp_508_;
}
}
}
else
{
lean_object* v___x_546_; 
lean_dec(v___x_537_);
v___x_546_ = lean_box(0);
v___y_509_ = v___x_534_;
v___y_510_ = v___y_525_;
v___y_511_ = v_a_531_;
v___y_512_ = v___x_532_;
v___y_513_ = v___x_533_;
v___y_514_ = v___x_529_;
v_moduleTk_x3f_515_ = v___x_546_;
goto v___jp_508_;
}
}
}
else
{
lean_object* v_a_547_; lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_554_; 
lean_dec(v___y_525_);
lean_dec(v_errorMsg_458_);
lean_dec(v_pos_457_);
lean_del_object(v___x_431_);
lean_dec(v_startPos_424_);
lean_dec_ref(v_inputCtx_423_);
v_a_547_ = lean_ctor_get(v___x_530_, 0);
v_isSharedCheck_554_ = !lean_is_exclusive(v___x_530_);
if (v_isSharedCheck_554_ == 0)
{
v___x_549_ = v___x_530_;
v_isShared_550_ = v_isSharedCheck_554_;
goto v_resetjp_548_;
}
else
{
lean_inc(v_a_547_);
lean_dec(v___x_530_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_554_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_552_; 
if (v_isShared_550_ == 0)
{
v___x_552_ = v___x_549_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v_a_547_);
v___x_552_ = v_reuseFailAlloc_553_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
return v___x_552_;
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
lean_object* v_a_562_; lean_object* v___x_564_; uint8_t v_isShared_565_; uint8_t v_isSharedCheck_569_; 
lean_dec(v_startPos_424_);
lean_dec_ref(v_inputCtx_423_);
v_a_562_ = lean_ctor_get(v___x_428_, 0);
v_isSharedCheck_569_ = !lean_is_exclusive(v___x_428_);
if (v_isSharedCheck_569_ == 0)
{
v___x_564_ = v___x_428_;
v_isShared_565_ = v_isSharedCheck_569_;
goto v_resetjp_563_;
}
else
{
lean_inc(v_a_562_);
lean_dec(v___x_428_);
v___x_564_ = lean_box(0);
v_isShared_565_ = v_isSharedCheck_569_;
goto v_resetjp_563_;
}
v_resetjp_563_:
{
lean_object* v___x_567_; 
if (v_isShared_565_ == 0)
{
v___x_567_ = v___x_564_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_a_562_);
v___x_567_ = v_reuseFailAlloc_568_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
return v___x_567_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parseHeader___boxed(lean_object* v_inputCtx_570_, lean_object* v_startPos_571_, lean_object* v_a_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l_Lean_Parser_parseHeader(v_inputCtx_570_, v_startPos_571_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI(lean_object* v_inputCtx_581_, lean_object* v_pos_582_){
_start:
{
lean_object* v___y_584_; lean_object* v_inputString_594_; lean_object* v_endPos_595_; uint8_t v___x_596_; 
v_inputString_594_ = lean_ctor_get(v_inputCtx_581_, 0);
v_endPos_595_ = lean_ctor_get(v_inputCtx_581_, 3);
v___x_596_ = lean_nat_dec_le(v_pos_582_, v_endPos_595_);
if (v___x_596_ == 0)
{
lean_object* v___x_597_; 
lean_inc(v_endPos_595_);
lean_inc(v_pos_582_);
lean_inc_ref(v_inputString_594_);
v___x_597_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_597_, 0, v_inputString_594_);
lean_ctor_set(v___x_597_, 1, v_pos_582_);
lean_ctor_set(v___x_597_, 2, v_endPos_595_);
v___y_584_ = v___x_597_;
goto v___jp_583_;
}
else
{
lean_object* v___x_598_; 
lean_inc_n(v_pos_582_, 2);
lean_inc_ref(v_inputString_594_);
v___x_598_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_598_, 0, v_inputString_594_);
lean_ctor_set(v___x_598_, 1, v_pos_582_);
lean_ctor_set(v___x_598_, 2, v_pos_582_);
v___y_584_ = v___x_598_;
goto v___jp_583_;
}
v___jp_583_:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v_atom_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; 
lean_inc(v_pos_582_);
lean_inc_ref(v___y_584_);
v___x_585_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_585_, 0, v___y_584_);
lean_ctor_set(v___x_585_, 1, v_pos_582_);
lean_ctor_set(v___x_585_, 2, v___y_584_);
lean_ctor_set(v___x_585_, 3, v_pos_582_);
v___x_586_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage___closed__0));
v_atom_587_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_587_, 0, v___x_585_);
lean_ctor_set(v_atom_587_, 1, v___x_586_);
v___x_588_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2));
v___x_589_ = lean_unsigned_to_nat(1u);
v___x_590_ = lean_mk_empty_array_with_capacity(v___x_589_);
v___x_591_ = lean_array_push(v___x_590_, v_atom_587_);
v___x_592_ = lean_box(2);
v___x_593_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_593_, 0, v___x_592_);
lean_ctor_set(v___x_593_, 1, v___x_588_);
lean_ctor_set(v___x_593_, 2, v___x_591_);
return v___x_593_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___boxed(lean_object* v_inputCtx_599_, lean_object* v_pos_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI(v_inputCtx_599_, v_pos_600_);
lean_dec_ref(v_inputCtx_599_);
return v_res_601_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isTerminalCommand(lean_object* v_s_613_){
_start:
{
lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_614_ = ((lean_object*)(l_Lean_Parser_isTerminalCommand___closed__1));
lean_inc(v_s_613_);
v___x_615_ = l_Lean_Syntax_isOfKind(v_s_613_, v___x_614_);
if (v___x_615_ == 0)
{
lean_object* v___x_616_; uint8_t v___x_617_; 
v___x_616_ = ((lean_object*)(l_Lean_Parser_isTerminalCommand___closed__2));
lean_inc(v_s_613_);
v___x_617_ = l_Lean_Syntax_isOfKind(v_s_613_, v___x_616_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; uint8_t v___x_619_; 
v___x_618_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI___closed__2));
v___x_619_ = l_Lean_Syntax_isOfKind(v_s_613_, v___x_618_);
return v___x_619_;
}
else
{
lean_dec(v_s_613_);
return v___x_617_;
}
}
else
{
lean_dec(v_s_613_);
return v___x_615_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isTerminalCommand___boxed(lean_object* v_s_620_){
_start:
{
uint8_t v_res_621_; lean_object* v_r_622_; 
v_res_621_ = l_Lean_Parser_isTerminalCommand(v_s_620_);
v_r_622_ = lean_box(v_res_621_);
return v_r_622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput(lean_object* v_inputCtx_627_, lean_object* v_pmctx_628_, lean_object* v_pos_629_){
_start:
{
lean_object* v_inputString_630_; lean_object* v_env_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v_s_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v_s_640_; lean_object* v_errorMsg_641_; 
v_inputString_630_ = lean_ctor_get(v_inputCtx_627_, 0);
v_env_631_ = lean_ctor_get(v_pmctx_628_, 0);
v___x_632_ = lean_unsigned_to_nat(0u);
v___x_633_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__0));
v___x_634_ = l_Lean_Parser_SyntaxStack_empty;
v___x_635_ = l_Lean_Parser_initCacheForInput(v_inputString_630_);
v___x_636_ = lean_box(0);
lean_inc(v_pos_629_);
v_s_637_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_s_637_, 0, v___x_634_);
lean_ctor_set(v_s_637_, 1, v___x_632_);
lean_ctor_set(v_s_637_, 2, v_pos_629_);
lean_ctor_set(v_s_637_, 3, v___x_635_);
lean_ctor_set(v_s_637_, 4, v___x_636_);
lean_ctor_set(v_s_637_, 5, v___x_633_);
v___x_638_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__1));
v___x_639_ = l_Lean_Parser_getTokenTable(v_env_631_);
v_s_640_ = l_Lean_Parser_ParserFn_run(v___x_638_, v_inputCtx_627_, v_pmctx_628_, v___x_639_, v_s_637_);
v_errorMsg_641_ = lean_ctor_get(v_s_640_, 4);
if (!lean_is_scalar(v_errorMsg_641_))
{
lean_object* v___x_643_; lean_object* v___x_644_; 
lean_dec_ref(v_s_640_);
v___x_643_ = lean_unsigned_to_nat(1u);
v___x_644_ = lean_nat_add(v_pos_629_, v___x_643_);
lean_dec(v_pos_629_);
return v___x_644_;
}
else
{
lean_object* v_pos_642_; 
lean_dec(v_pos_629_);
v_pos_642_ = lean_ctor_get(v_s_640_, 2);
lean_inc(v_pos_642_);
lean_dec_ref(v_s_640_);
return v_pos_642_;
}
}
}
static lean_object* _init_l_Lean_Parser_topLevelCommandParserFn___closed__2(void){
_start:
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_648_ = lean_unsigned_to_nat(0u);
v___x_649_ = ((lean_object*)(l_Lean_Parser_topLevelCommandParserFn___closed__1));
v___x_650_ = l_Lean_Parser_categoryParser(v___x_649_, v___x_648_);
return v___x_650_;
}
}
static lean_object* _init_l_Lean_Parser_topLevelCommandParserFn___closed__3(void){
_start:
{
lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_651_ = lean_obj_once(&l_Lean_Parser_topLevelCommandParserFn___closed__2, &l_Lean_Parser_topLevelCommandParserFn___closed__2_once, _init_l_Lean_Parser_topLevelCommandParserFn___closed__2);
v___x_652_ = l_Lean_Parser_withPosition(v___x_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_topLevelCommandParserFn(lean_object* v_a_653_, lean_object* v_a_654_){
_start:
{
lean_object* v___x_655_; lean_object* v_fn_656_; lean_object* v___x_657_; 
v___x_655_ = lean_obj_once(&l_Lean_Parser_topLevelCommandParserFn___closed__3, &l_Lean_Parser_topLevelCommandParserFn___closed__3_once, _init_l_Lean_Parser_topLevelCommandParserFn___closed__3);
v_fn_656_ = lean_ctor_get(v___x_655_, 1);
lean_inc_ref(v_fn_656_);
v___x_657_ = lean_apply_2(v_fn_656_, v_a_653_, v_a_654_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseCommand_spec__0(lean_object* v_inputCtx_658_, lean_object* v_as_659_, size_t v_sz_660_, size_t v_i_661_, lean_object* v_b_662_){
_start:
{
uint8_t v___x_663_; 
v___x_663_ = lean_usize_dec_lt(v_i_661_, v_sz_660_);
if (v___x_663_ == 0)
{
lean_dec_ref(v_inputCtx_658_);
return v_b_662_;
}
else
{
lean_object* v_a_664_; lean_object* v_snd_665_; lean_object* v_fst_666_; lean_object* v_fst_667_; lean_object* v_snd_668_; lean_object* v___x_669_; lean_object* v___x_670_; size_t v___x_671_; size_t v___x_672_; 
v_a_664_ = lean_array_uget_borrowed(v_as_659_, v_i_661_);
v_snd_665_ = lean_ctor_get(v_a_664_, 1);
v_fst_666_ = lean_ctor_get(v_a_664_, 0);
v_fst_667_ = lean_ctor_get(v_snd_665_, 0);
v_snd_668_ = lean_ctor_get(v_snd_665_, 1);
lean_inc(v_snd_668_);
lean_inc(v_fst_667_);
lean_inc(v_fst_666_);
lean_inc_ref(v_inputCtx_658_);
v___x_669_ = l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage(v_inputCtx_658_, v_fst_666_, v_fst_667_, v_snd_668_);
v___x_670_ = l_Lean_MessageLog_add(v___x_669_, v_b_662_);
v___x_671_ = ((size_t)1ULL);
v___x_672_ = lean_usize_add(v_i_661_, v___x_671_);
v_i_661_ = v___x_672_;
v_b_662_ = v___x_670_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseCommand_spec__0___boxed(lean_object* v_inputCtx_674_, lean_object* v_as_675_, lean_object* v_sz_676_, lean_object* v_i_677_, lean_object* v_b_678_){
_start:
{
size_t v_sz_boxed_679_; size_t v_i_boxed_680_; lean_object* v_res_681_; 
v_sz_boxed_679_ = lean_unbox_usize(v_sz_676_);
lean_dec(v_sz_676_);
v_i_boxed_680_ = lean_unbox_usize(v_i_677_);
lean_dec(v_i_677_);
v_res_681_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseCommand_spec__0(v_inputCtx_674_, v_as_675_, v_sz_boxed_679_, v_i_boxed_680_, v_b_678_);
lean_dec_ref(v_as_675_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0(lean_object* v_snd_682_, uint8_t v___x_683_, lean_object* v_inputCtx_684_, lean_object* v_pos_685_, lean_object* v_stxStack_686_, lean_object* v_val_687_, lean_object* v___x_688_, lean_object* v_fst_689_, uint8_t v___y_690_, lean_object* v_____r_691_, lean_object* v_pos_692_){
_start:
{
lean_object* v_messages_694_; uint8_t v___y_701_; uint8_t v___y_711_; uint8_t v___x_713_; 
v___x_713_ = l_Lean_Parser_SyntaxStack_isEmpty(v_stxStack_686_);
if (v___x_713_ == 0)
{
lean_object* v___x_714_; lean_object* v___x_715_; 
v___x_714_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_686_);
v___x_715_ = l_Lean_Syntax_getPos_x3f(v___x_714_, v___y_690_);
lean_dec(v___x_714_);
if (!lean_is_scalar(v___x_715_))
{
lean_dec_ref_known(v___x_715_, 1);
v___y_711_ = v___y_690_;
goto v___jp_710_;
}
else
{
v___y_711_ = v___x_683_;
goto v___jp_710_;
}
}
else
{
v___y_711_ = v___x_683_;
goto v___jp_710_;
}
v___jp_693_:
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_695_, 0, v_messages_694_);
lean_ctor_set(v___x_695_, 1, v_snd_682_);
v___x_696_ = lean_box(v___x_683_);
v___x_697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_697_, 0, v___x_696_);
lean_ctor_set(v___x_697_, 1, v___x_695_);
v___x_698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_698_, 0, v_pos_692_);
lean_ctor_set(v___x_698_, 1, v___x_697_);
v___x_699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_699_, 0, v___x_698_);
return v___x_699_;
}
v___jp_700_:
{
lean_object* v___x_702_; lean_object* v___x_703_; 
lean_inc_ref(v_stxStack_686_);
v___x_702_ = l___private_Lean_Parser_Module_0__Lean_Parser_mkErrorMessage(v_inputCtx_684_, v_pos_685_, v_stxStack_686_, v_val_687_);
v___x_703_ = l_Lean_MessageLog_add(v___x_702_, v___x_688_);
if (v___y_701_ == 0)
{
lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; 
lean_dec(v_snd_682_);
v___x_704_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_686_);
lean_dec_ref(v_stxStack_686_);
v___x_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_705_, 0, v___x_703_);
lean_ctor_set(v___x_705_, 1, v___x_704_);
v___x_706_ = lean_box(v___x_683_);
v___x_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_707_, 0, v___x_706_);
lean_ctor_set(v___x_707_, 1, v___x_705_);
v___x_708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_708_, 0, v_pos_692_);
lean_ctor_set(v___x_708_, 1, v___x_707_);
v___x_709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_709_, 0, v___x_708_);
return v___x_709_;
}
else
{
lean_dec_ref(v_stxStack_686_);
v_messages_694_ = v___x_703_;
goto v___jp_693_;
}
}
v___jp_710_:
{
uint8_t v___x_712_; 
v___x_712_ = lean_unbox(v_fst_689_);
if (v___x_712_ == 0)
{
v___y_701_ = v___y_711_;
goto v___jp_700_;
}
else
{
if (v___y_711_ == 0)
{
v___y_701_ = v___y_711_;
goto v___jp_700_;
}
else
{
lean_dec_ref(v_val_687_);
lean_dec_ref(v_stxStack_686_);
lean_dec(v_pos_685_);
lean_dec_ref(v_inputCtx_684_);
v_messages_694_ = v___x_688_;
goto v___jp_693_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0___boxed(lean_object* v_snd_716_, lean_object* v___x_717_, lean_object* v_inputCtx_718_, lean_object* v_pos_719_, lean_object* v_stxStack_720_, lean_object* v_val_721_, lean_object* v___x_722_, lean_object* v_fst_723_, lean_object* v___y_724_, lean_object* v_____r_725_, lean_object* v_pos_726_){
_start:
{
uint8_t v___x_1351__boxed_727_; uint8_t v___y_1354__boxed_728_; lean_object* v_res_729_; 
v___x_1351__boxed_727_ = lean_unbox(v___x_717_);
v___y_1354__boxed_728_ = lean_unbox(v___y_724_);
v_res_729_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0(v_snd_716_, v___x_1351__boxed_727_, v_inputCtx_718_, v_pos_719_, v_stxStack_720_, v_val_721_, v___x_722_, v_fst_723_, v___y_1354__boxed_728_, v_____r_725_, v_pos_726_);
lean_dec(v_fst_723_);
return v_res_729_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; 
v___x_730_ = lean_alloc_closure((void*)(l_Lean_Parser_topLevelCommandParserFn), 2, 0);
v___x_731_ = ((lean_object*)(l_Lean_Parser_parseHeader___closed__0));
v___x_732_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v___x_732_, 0, v___x_731_);
lean_closure_set(v___x_732_, 1, v___x_730_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg(lean_object* v_inputCtx_733_, lean_object* v_pmctx_734_, lean_object* v_a_735_){
_start:
{
lean_object* v___y_737_; lean_object* v_snd_741_; lean_object* v_snd_742_; lean_object* v_fst_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_817_; 
v_snd_741_ = lean_ctor_get(v_a_735_, 1);
lean_inc(v_snd_741_);
v_snd_742_ = lean_ctor_get(v_snd_741_, 1);
lean_inc(v_snd_742_);
v_fst_743_ = lean_ctor_get(v_a_735_, 0);
v_isSharedCheck_817_ = !lean_is_exclusive(v_a_735_);
if (v_isSharedCheck_817_ == 0)
{
lean_object* v_unused_818_; 
v_unused_818_ = lean_ctor_get(v_a_735_, 1);
lean_dec(v_unused_818_);
v___x_745_ = v_a_735_;
v_isShared_746_ = v_isSharedCheck_817_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_fst_743_);
lean_dec(v_a_735_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_817_;
goto v_resetjp_744_;
}
v___jp_736_:
{
if (lean_ptr_tag(v___y_737_) == 0)
{
lean_object* v_a_738_; 
lean_dec_ref(v_pmctx_734_);
lean_dec_ref(v_inputCtx_733_);
v_a_738_ = lean_ctor_get(v___y_737_, 0);
lean_inc(v_a_738_);
lean_dec_ref_known(v___y_737_, 1);
return v_a_738_;
}
else
{
lean_object* v_a_739_; 
v_a_739_ = lean_ctor_get(v___y_737_, 0);
lean_inc(v_a_739_);
lean_dec_ref_known(v___y_737_, 1);
v_a_735_ = v_a_739_;
goto _start;
}
}
v_resetjp_744_:
{
lean_object* v_fst_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_815_; 
v_fst_747_ = lean_ctor_get(v_snd_741_, 0);
v_isSharedCheck_815_ = !lean_is_exclusive(v_snd_741_);
if (v_isSharedCheck_815_ == 0)
{
lean_object* v_unused_816_; 
v_unused_816_ = lean_ctor_get(v_snd_741_, 1);
lean_dec(v_unused_816_);
v___x_749_ = v_snd_741_;
v_isShared_750_ = v_isSharedCheck_815_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_fst_747_);
lean_dec(v_snd_741_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_815_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
lean_object* v_fst_751_; lean_object* v_snd_752_; lean_object* v___x_754_; uint8_t v_isShared_755_; uint8_t v_isSharedCheck_814_; 
v_fst_751_ = lean_ctor_get(v_snd_742_, 0);
v_snd_752_ = lean_ctor_get(v_snd_742_, 1);
v_isSharedCheck_814_ = !lean_is_exclusive(v_snd_742_);
if (v_isSharedCheck_814_ == 0)
{
v___x_754_ = v_snd_742_;
v_isShared_755_ = v_isSharedCheck_814_;
goto v_resetjp_753_;
}
else
{
lean_inc(v_snd_752_);
lean_inc(v_fst_751_);
lean_dec(v_snd_742_);
v___x_754_ = lean_box(0);
v_isShared_755_ = v_isSharedCheck_814_;
goto v_resetjp_753_;
}
v_resetjp_753_:
{
uint8_t v___x_756_; 
v___x_756_ = l_Lean_Parser_InputContext_atEnd(v_inputCtx_733_, v_fst_743_);
if (v___x_756_ == 0)
{
lean_object* v_env_757_; lean_object* v_inputString_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v_stxStack_768_; lean_object* v_pos_769_; lean_object* v_errorMsg_770_; lean_object* v_recoveredErrors_771_; uint8_t v___x_772_; size_t v_sz_773_; size_t v___x_774_; lean_object* v___x_775_; uint8_t v___y_777_; uint8_t v___x_796_; 
v_env_757_ = lean_ctor_get(v_pmctx_734_, 0);
v_inputString_758_ = lean_ctor_get(v_inputCtx_733_, 0);
v___x_759_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___closed__0);
v___x_760_ = l_Lean_Parser_getTokenTable(v_env_757_);
v___x_761_ = l_Lean_Parser_SyntaxStack_empty;
v___x_762_ = lean_unsigned_to_nat(0u);
v___x_763_ = l_Lean_Parser_initCacheForInput(v_inputString_758_);
v___x_764_ = lean_box(0);
v___x_765_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput___closed__0));
lean_inc(v_fst_743_);
v___x_766_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_766_, 0, v___x_761_);
lean_ctor_set(v___x_766_, 1, v___x_762_);
lean_ctor_set(v___x_766_, 2, v_fst_743_);
lean_ctor_set(v___x_766_, 3, v___x_763_);
lean_ctor_set(v___x_766_, 4, v___x_764_);
lean_ctor_set(v___x_766_, 5, v___x_765_);
lean_inc_ref(v_pmctx_734_);
lean_inc_ref_n(v_inputCtx_733_, 2);
v___x_767_ = l_Lean_Parser_ParserFn_run(v___x_759_, v_inputCtx_733_, v_pmctx_734_, v___x_760_, v___x_766_);
v_stxStack_768_ = lean_ctor_get(v___x_767_, 0);
lean_inc_ref(v_stxStack_768_);
v_pos_769_ = lean_ctor_get(v___x_767_, 2);
lean_inc(v_pos_769_);
v_errorMsg_770_ = lean_ctor_get(v___x_767_, 4);
lean_inc(v_errorMsg_770_);
v_recoveredErrors_771_ = lean_ctor_get(v___x_767_, 5);
lean_inc_ref(v_recoveredErrors_771_);
lean_dec_ref(v___x_767_);
v___x_772_ = 1;
v_sz_773_ = lean_array_size(v_recoveredErrors_771_);
v___x_774_ = ((size_t)0ULL);
v___x_775_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Parser_parseCommand_spec__0(v_inputCtx_733_, v_recoveredErrors_771_, v_sz_773_, v___x_774_, v_fst_751_);
lean_dec_ref(v_recoveredErrors_771_);
v___x_796_ = lean_unbox(v_fst_747_);
if (v___x_796_ == 0)
{
v___y_777_ = v___x_756_;
goto v___jp_776_;
}
else
{
uint8_t v___x_797_; 
v___x_797_ = l_Lean_Parser_SyntaxStack_isEmpty(v_stxStack_768_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; uint8_t v___x_799_; 
v___x_798_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_768_);
v___x_799_ = l_Lean_Syntax_isAntiquot(v___x_798_);
lean_dec(v___x_798_);
if (v___x_799_ == 0)
{
v___y_777_ = v___x_799_;
goto v___jp_776_;
}
else
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; 
lean_dec(v_errorMsg_770_);
lean_dec_ref(v_stxStack_768_);
lean_del_object(v___x_754_);
lean_del_object(v___x_749_);
lean_del_object(v___x_745_);
lean_dec(v_fst_743_);
v___x_800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_800_, 0, v___x_775_);
lean_ctor_set(v___x_800_, 1, v_snd_752_);
v___x_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_801_, 0, v_fst_747_);
lean_ctor_set(v___x_801_, 1, v___x_800_);
v___x_802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_802_, 0, v_pos_769_);
lean_ctor_set(v___x_802_, 1, v___x_801_);
v_a_735_ = v___x_802_;
goto _start;
}
}
else
{
v___y_777_ = v___x_756_;
goto v___jp_776_;
}
}
v___jp_776_:
{
if (!lean_is_scalar(v_errorMsg_770_))
{
lean_object* v_val_789_; uint8_t v_decide_790_; 
lean_del_object(v___x_754_);
lean_del_object(v___x_749_);
lean_del_object(v___x_745_);
v_val_789_ = lean_ctor_get(v_errorMsg_770_, 0);
lean_inc(v_val_789_);
lean_dec_ref_known(v_errorMsg_770_, 1);
v_decide_790_ = lean_nat_dec_eq(v_pos_769_, v_fst_743_);
lean_dec(v_fst_743_);
if (v_decide_790_ == 0)
{
lean_object* v___x_791_; lean_object* v___x_792_; 
v___x_791_ = lean_box(0);
lean_inc(v_pos_769_);
lean_inc_ref(v_inputCtx_733_);
v___x_792_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0(v_snd_752_, v___x_772_, v_inputCtx_733_, v_pos_769_, v_stxStack_768_, v_val_789_, v___x_775_, v_fst_747_, v___y_777_, v___x_791_, v_pos_769_);
lean_dec(v_fst_747_);
v___y_737_ = v___x_792_;
goto v___jp_736_;
}
else
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
lean_inc(v_pos_769_);
lean_inc_ref(v_pmctx_734_);
lean_inc_ref_n(v_inputCtx_733_, 2);
v___x_793_ = l___private_Lean_Parser_Module_0__Lean_Parser_consumeInput(v_inputCtx_733_, v_pmctx_734_, v_pos_769_);
v___x_794_ = lean_box(0);
v___x_795_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg___lam__0(v_snd_752_, v___x_772_, v_inputCtx_733_, v_pos_769_, v_stxStack_768_, v_val_789_, v___x_775_, v_fst_747_, v___y_777_, v___x_794_, v___x_793_);
lean_dec(v_fst_747_);
v___y_737_ = v___x_795_;
goto v___jp_736_;
}
}
else
{
lean_object* v___x_778_; lean_object* v___x_780_; 
lean_dec(v_snd_752_);
lean_dec(v_fst_747_);
lean_dec(v_fst_743_);
lean_dec_ref(v_pmctx_734_);
lean_dec_ref(v_inputCtx_733_);
v___x_778_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_768_);
lean_dec_ref(v_stxStack_768_);
if (v_isShared_755_ == 0)
{
lean_ctor_set(v___x_754_, 1, v___x_778_);
lean_ctor_set(v___x_754_, 0, v___x_775_);
v___x_780_ = v___x_754_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v___x_775_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v___x_778_);
v___x_780_ = v_reuseFailAlloc_788_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
lean_object* v___x_781_; lean_object* v___x_783_; 
v___x_781_ = lean_box(v___y_777_);
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 1, v___x_780_);
lean_ctor_set(v___x_749_, 0, v___x_781_);
v___x_783_ = v___x_749_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v___x_781_);
lean_ctor_set(v_reuseFailAlloc_787_, 1, v___x_780_);
v___x_783_ = v_reuseFailAlloc_787_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
lean_object* v___x_785_; 
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 1, v___x_783_);
lean_ctor_set(v___x_745_, 0, v_pos_769_);
v___x_785_ = v___x_745_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v_pos_769_);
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
else
{
lean_object* v___x_804_; lean_object* v___x_806_; 
lean_dec(v_snd_752_);
lean_dec_ref(v_pmctx_734_);
lean_inc(v_fst_743_);
v___x_804_ = l___private_Lean_Parser_Module_0__Lean_Parser_mkEOI(v_inputCtx_733_, v_fst_743_);
lean_dec_ref(v_inputCtx_733_);
if (v_isShared_755_ == 0)
{
lean_ctor_set(v___x_754_, 1, v___x_804_);
v___x_806_ = v___x_754_;
goto v_reusejp_805_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v_fst_751_);
lean_ctor_set(v_reuseFailAlloc_813_, 1, v___x_804_);
v___x_806_ = v_reuseFailAlloc_813_;
goto v_reusejp_805_;
}
v_reusejp_805_:
{
lean_object* v___x_808_; 
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 1, v___x_806_);
v___x_808_ = v___x_749_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v_fst_747_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v___x_806_);
v___x_808_ = v_reuseFailAlloc_812_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
lean_object* v___x_810_; 
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 1, v___x_808_);
v___x_810_ = v___x_745_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v_fst_743_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v___x_808_);
v___x_810_ = v_reuseFailAlloc_811_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
return v___x_810_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_parseCommand(lean_object* v_inputCtx_819_, lean_object* v_pmctx_820_, lean_object* v_mps_821_, lean_object* v_messages_822_){
_start:
{
lean_object* v_pos_823_; uint8_t v_recovering_824_; lean_object* v_leadingStartPos_x3f_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_866_; 
v_pos_823_ = lean_ctor_get(v_mps_821_, 0);
v_recovering_824_ = lean_ctor_get_uint8(v_mps_821_, sizeof(void*)*2);
v_leadingStartPos_x3f_825_ = lean_ctor_get(v_mps_821_, 1);
v_isSharedCheck_866_ = !lean_is_exclusive(v_mps_821_);
if (v_isSharedCheck_866_ == 0)
{
v___x_827_ = v_mps_821_;
v_isShared_828_ = v_isSharedCheck_866_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_leadingStartPos_x3f_825_);
lean_inc(v_pos_823_);
lean_dec(v_mps_821_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_866_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v_stx_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v_snd_835_; lean_object* v_snd_836_; lean_object* v_fst_837_; lean_object* v_fst_838_; lean_object* v___x_840_; uint8_t v_isShared_841_; uint8_t v_isSharedCheck_864_; 
v_stx_829_ = lean_box(0);
v___x_830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_830_, 0, v_messages_822_);
lean_ctor_set(v___x_830_, 1, v_stx_829_);
v___x_831_ = lean_box(v_recovering_824_);
v___x_832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
lean_ctor_set(v___x_832_, 1, v___x_830_);
v___x_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_833_, 0, v_pos_823_);
lean_ctor_set(v___x_833_, 1, v___x_832_);
v___x_834_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg(v_inputCtx_819_, v_pmctx_820_, v___x_833_);
v_snd_835_ = lean_ctor_get(v___x_834_, 1);
lean_inc(v_snd_835_);
v_snd_836_ = lean_ctor_get(v_snd_835_, 1);
lean_inc(v_snd_836_);
v_fst_837_ = lean_ctor_get(v___x_834_, 0);
lean_inc(v_fst_837_);
lean_dec_ref(v___x_834_);
v_fst_838_ = lean_ctor_get(v_snd_835_, 0);
v_isSharedCheck_864_ = !lean_is_exclusive(v_snd_835_);
if (v_isSharedCheck_864_ == 0)
{
lean_object* v_unused_865_; 
v_unused_865_ = lean_ctor_get(v_snd_835_, 1);
lean_dec(v_unused_865_);
v___x_840_ = v_snd_835_;
v_isShared_841_ = v_isSharedCheck_864_;
goto v_resetjp_839_;
}
else
{
lean_inc(v_fst_838_);
lean_dec(v_snd_835_);
v___x_840_ = lean_box(0);
v_isShared_841_ = v_isSharedCheck_864_;
goto v_resetjp_839_;
}
v_resetjp_839_:
{
lean_object* v_fst_842_; lean_object* v_snd_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_863_; 
v_fst_842_ = lean_ctor_get(v_snd_836_, 0);
v_snd_843_ = lean_ctor_get(v_snd_836_, 1);
v_isSharedCheck_863_ = !lean_is_exclusive(v_snd_836_);
if (v_isSharedCheck_863_ == 0)
{
v___x_845_ = v_snd_836_;
v_isShared_846_ = v_isSharedCheck_863_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_snd_843_);
lean_inc(v_fst_842_);
lean_dec(v_snd_836_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_863_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v_stx_848_; 
if (lean_obj_tag(v_leadingStartPos_x3f_825_) == 1)
{
lean_object* v_val_860_; lean_object* v___x_861_; lean_object* v_fst_862_; 
v_val_860_ = lean_ctor_get(v_leadingStartPos_x3f_825_, 0);
lean_inc(v_val_860_);
lean_dec_ref_known(v_leadingStartPos_x3f_825_, 1);
v___x_861_ = l___private_Lean_Parser_Module_0__Lean_Parser_setLeadingStart(v_snd_843_, v_val_860_);
v_fst_862_ = lean_ctor_get(v___x_861_, 0);
lean_inc(v_fst_862_);
lean_dec_ref(v___x_861_);
v_stx_848_ = v_fst_862_;
goto v___jp_847_;
}
else
{
lean_dec(v_leadingStartPos_x3f_825_);
v_stx_848_ = v_snd_843_;
goto v___jp_847_;
}
v___jp_847_:
{
lean_object* v___x_849_; lean_object* v___x_851_; 
v___x_849_ = lean_box(0);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 1, v___x_849_);
lean_ctor_set(v___x_827_, 0, v_fst_837_);
v___x_851_ = v___x_827_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_859_; 
v_reuseFailAlloc_859_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_859_, 0, v_fst_837_);
lean_ctor_set(v_reuseFailAlloc_859_, 1, v___x_849_);
v___x_851_ = v_reuseFailAlloc_859_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
uint8_t v___x_852_; lean_object* v___x_854_; 
v___x_852_ = lean_unbox(v_fst_838_);
lean_dec(v_fst_838_);
lean_ctor_set_uint8(v___x_851_, sizeof(void*)*2, v___x_852_);
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 1, v_fst_842_);
lean_ctor_set(v___x_845_, 0, v___x_851_);
v___x_854_ = v___x_845_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v___x_851_);
lean_ctor_set(v_reuseFailAlloc_858_, 1, v_fst_842_);
v___x_854_ = v_reuseFailAlloc_858_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
lean_object* v___x_856_; 
if (v_isShared_841_ == 0)
{
lean_ctor_set(v___x_840_, 1, v___x_854_);
lean_ctor_set(v___x_840_, 0, v_stx_848_);
v___x_856_ = v___x_840_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_stx_848_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v___x_854_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
return v___x_856_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1(lean_object* v_inputCtx_867_, lean_object* v_pmctx_868_, lean_object* v_inst_869_, lean_object* v_a_870_){
_start:
{
lean_object* v___x_871_; 
v___x_871_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Parser_parseCommand_spec__1___redArg(v_inputCtx_867_, v_pmctx_868_, v_a_870_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0(lean_object* v_s_872_){
_start:
{
lean_object* v___x_874_; lean_object* v_putStr_875_; lean_object* v___x_876_; 
v___x_874_ = lean_get_stdout();
v_putStr_875_ = lean_ctor_get(v___x_874_, 4);
lean_inc_ref(v_putStr_875_);
lean_dec_ref(v___x_874_);
v___x_876_ = lean_apply_2(v_putStr_875_, v_s_872_, lean_box(0));
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0___boxed(lean_object* v_s_877_, lean_object* v_a_878_){
_start:
{
lean_object* v_res_879_; 
v_res_879_ = l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0(v_s_877_);
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0(lean_object* v_s_880_){
_start:
{
uint32_t v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_882_ = 10;
v___x_883_ = lean_string_push(v_s_880_, v___x_882_);
v___x_884_ = l_IO_print___at___00IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0_spec__0(v___x_883_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0___boxed(lean_object* v_s_885_, lean_object* v_a_886_){
_start:
{
lean_object* v_res_887_; 
v_res_887_ = l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0(v_s_885_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0(uint8_t v___x_888_, lean_object* v_msg_889_){
_start:
{
lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_891_ = l_Lean_Message_toString(v_msg_889_, v___x_888_);
v___x_892_ = l_IO_println___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__0(v___x_891_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0___boxed(lean_object* v___x_893_, lean_object* v_msg_894_, lean_object* v___y_895_){
_start:
{
uint8_t v___x_1052__boxed_896_; lean_object* v_res_897_; 
v___x_1052__boxed_896_ = lean_unbox(v___x_893_);
v_res_897_ = l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___lam__0(v___x_1052__boxed_896_, v_msg_894_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(lean_object* v_f_898_, lean_object* v_as_899_, size_t v_i_900_, size_t v_stop_901_, lean_object* v_b_902_){
_start:
{
uint8_t v___x_904_; 
v___x_904_ = lean_usize_dec_eq(v_i_900_, v_stop_901_);
if (v___x_904_ == 0)
{
lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_905_ = lean_array_uget_borrowed(v_as_899_, v_i_900_);
lean_inc_ref(v_f_898_);
lean_inc(v___x_905_);
v___x_906_ = lean_apply_2(v_f_898_, v___x_905_, lean_box(0));
if (lean_ptr_tag(v___x_906_) == 0)
{
lean_object* v_a_907_; size_t v___x_908_; size_t v___x_909_; 
v_a_907_ = lean_ctor_get(v___x_906_, 0);
lean_inc(v_a_907_);
lean_dec_ref_known(v___x_906_, 1);
v___x_908_ = ((size_t)1ULL);
v___x_909_ = lean_usize_add(v_i_900_, v___x_908_);
v_i_900_ = v___x_909_;
v_b_902_ = v_a_907_;
goto _start;
}
else
{
lean_dec_ref(v_f_898_);
return v___x_906_;
}
}
else
{
lean_object* v___x_911_; 
lean_dec_ref(v_f_898_);
v___x_911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_911_, 0, v_b_902_);
return v___x_911_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4___boxed(lean_object* v_f_912_, lean_object* v_as_913_, lean_object* v_i_914_, lean_object* v_stop_915_, lean_object* v_b_916_, lean_object* v___y_917_){
_start:
{
size_t v_i_boxed_918_; size_t v_stop_boxed_919_; lean_object* v_res_920_; 
v_i_boxed_918_ = lean_unbox_usize(v_i_914_);
lean_dec(v_i_914_);
v_stop_boxed_919_ = lean_unbox_usize(v_stop_915_);
lean_dec(v_stop_915_);
v_res_920_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_912_, v_as_913_, v_i_boxed_918_, v_stop_boxed_919_, v_b_916_);
lean_dec_ref(v_as_913_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4(lean_object* v_f_921_, lean_object* v_x_922_){
_start:
{
if (lean_ptr_tag(v_x_922_) == 0)
{
lean_object* v_cs_924_; lean_object* v___x_926_; uint8_t v_isShared_927_; uint8_t v_isSharedCheck_938_; 
v_cs_924_ = lean_ctor_get(v_x_922_, 0);
v_isSharedCheck_938_ = !lean_is_exclusive(v_x_922_);
if (v_isSharedCheck_938_ == 0)
{
v___x_926_ = v_x_922_;
v_isShared_927_ = v_isSharedCheck_938_;
goto v_resetjp_925_;
}
else
{
lean_inc(v_cs_924_);
lean_dec(v_x_922_);
v___x_926_ = lean_box(0);
v_isShared_927_ = v_isSharedCheck_938_;
goto v_resetjp_925_;
}
v_resetjp_925_:
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; uint8_t v___x_931_; 
v___x_928_ = lean_unsigned_to_nat(0u);
v___x_929_ = lean_array_get_size(v_cs_924_);
v___x_930_ = lean_box(0);
v___x_931_ = lean_nat_dec_lt(v___x_928_, v___x_929_);
if (v___x_931_ == 0)
{
lean_object* v___x_933_; 
lean_dec_ref(v_cs_924_);
lean_dec_ref(v_f_921_);
if (v_isShared_927_ == 0)
{
lean_ctor_set(v___x_926_, 0, v___x_930_);
v___x_933_ = v___x_926_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_930_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
return v___x_933_;
}
}
else
{
size_t v___x_935_; size_t v___x_936_; lean_object* v___x_937_; 
lean_del_object(v___x_926_);
v___x_935_ = ((size_t)0ULL);
v___x_936_ = lean_usize_of_nat(v___x_929_);
v___x_937_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5(v_f_921_, v_cs_924_, v___x_935_, v___x_936_, v___x_930_);
lean_dec_ref(v_cs_924_);
return v___x_937_;
}
}
}
else
{
lean_object* v_vs_939_; lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_953_; 
v_vs_939_ = lean_ctor_get(v_x_922_, 0);
v_isSharedCheck_953_ = !lean_is_exclusive(v_x_922_);
if (v_isSharedCheck_953_ == 0)
{
v___x_941_ = v_x_922_;
v_isShared_942_ = v_isSharedCheck_953_;
goto v_resetjp_940_;
}
else
{
lean_inc(v_vs_939_);
lean_dec(v_x_922_);
v___x_941_ = lean_box(0);
v_isShared_942_ = v_isSharedCheck_953_;
goto v_resetjp_940_;
}
v_resetjp_940_:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
v___x_943_ = lean_unsigned_to_nat(0u);
v___x_944_ = lean_array_get_size(v_vs_939_);
v___x_945_ = lean_box(0);
v___x_946_ = lean_nat_dec_lt(v___x_943_, v___x_944_);
if (v___x_946_ == 0)
{
lean_object* v___x_948_; 
lean_dec_ref(v_vs_939_);
lean_dec_ref(v_f_921_);
if (v_isShared_942_ == 0)
{
lean_ctor_set_tag(v___x_941_, 0);
lean_ctor_set(v___x_941_, 0, v___x_945_);
v___x_948_ = v___x_941_;
goto v_reusejp_947_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v___x_945_);
v___x_948_ = v_reuseFailAlloc_949_;
goto v_reusejp_947_;
}
v_reusejp_947_:
{
return v___x_948_;
}
}
else
{
size_t v___x_950_; size_t v___x_951_; lean_object* v___x_952_; 
lean_del_object(v___x_941_);
v___x_950_ = ((size_t)0ULL);
v___x_951_ = lean_usize_of_nat(v___x_944_);
v___x_952_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_921_, v_vs_939_, v___x_950_, v___x_951_, v___x_945_);
lean_dec_ref(v_vs_939_);
return v___x_952_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5(lean_object* v_f_954_, lean_object* v_as_955_, size_t v_i_956_, size_t v_stop_957_, lean_object* v_b_958_){
_start:
{
uint8_t v___x_960_; 
v___x_960_ = lean_usize_dec_eq(v_i_956_, v_stop_957_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; lean_object* v___x_962_; 
v___x_961_ = lean_array_uget_borrowed(v_as_955_, v_i_956_);
lean_inc(v___x_961_);
lean_inc_ref(v_f_954_);
v___x_962_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4(v_f_954_, v___x_961_);
if (lean_ptr_tag(v___x_962_) == 0)
{
lean_object* v_a_963_; size_t v___x_964_; size_t v___x_965_; 
v_a_963_ = lean_ctor_get(v___x_962_, 0);
lean_inc(v_a_963_);
lean_dec_ref_known(v___x_962_, 1);
v___x_964_ = ((size_t)1ULL);
v___x_965_ = lean_usize_add(v_i_956_, v___x_964_);
v_i_956_ = v___x_965_;
v_b_958_ = v_a_963_;
goto _start;
}
else
{
lean_dec_ref(v_f_954_);
return v___x_962_;
}
}
else
{
lean_object* v___x_967_; 
lean_dec_ref(v_f_954_);
v___x_967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_967_, 0, v_b_958_);
return v___x_967_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5___boxed(lean_object* v_f_968_, lean_object* v_as_969_, lean_object* v_i_970_, lean_object* v_stop_971_, lean_object* v_b_972_, lean_object* v___y_973_){
_start:
{
size_t v_i_boxed_974_; size_t v_stop_boxed_975_; lean_object* v_res_976_; 
v_i_boxed_974_ = lean_unbox_usize(v_i_970_);
lean_dec(v_i_970_);
v_stop_boxed_975_ = lean_unbox_usize(v_stop_971_);
lean_dec(v_stop_971_);
v_res_976_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5(v_f_968_, v_as_969_, v_i_boxed_974_, v_stop_boxed_975_, v_b_972_);
lean_dec_ref(v_as_969_);
return v_res_976_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4___boxed(lean_object* v_f_977_, lean_object* v_x_978_, lean_object* v___y_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4(v_f_977_, v_x_978_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5(lean_object* v_f_981_, lean_object* v_t_982_){
_start:
{
lean_object* v_root_984_; lean_object* v_tail_985_; lean_object* v___x_986_; 
v_root_984_ = lean_ctor_get(v_t_982_, 0);
lean_inc_ref(v_root_984_);
v_tail_985_ = lean_ctor_get(v_t_982_, 1);
lean_inc_ref(v_tail_985_);
lean_dec_ref(v_t_982_);
lean_inc_ref(v_f_981_);
v___x_986_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__4(v_f_981_, v_root_984_);
if (lean_ptr_tag(v___x_986_) == 0)
{
lean_object* v___x_988_; uint8_t v_isShared_989_; uint8_t v_isSharedCheck_1000_; 
v_isSharedCheck_1000_ = !lean_is_exclusive(v___x_986_);
if (v_isSharedCheck_1000_ == 0)
{
lean_object* v_unused_1001_; 
v_unused_1001_ = lean_ctor_get(v___x_986_, 0);
lean_dec(v_unused_1001_);
v___x_988_ = v___x_986_;
v_isShared_989_ = v_isSharedCheck_1000_;
goto v_resetjp_987_;
}
else
{
lean_dec(v___x_986_);
v___x_988_ = lean_box(0);
v_isShared_989_ = v_isSharedCheck_1000_;
goto v_resetjp_987_;
}
v_resetjp_987_:
{
lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; uint8_t v___x_993_; 
v___x_990_ = lean_unsigned_to_nat(0u);
v___x_991_ = lean_array_get_size(v_tail_985_);
v___x_992_ = lean_box(0);
v___x_993_ = lean_nat_dec_lt(v___x_990_, v___x_991_);
if (v___x_993_ == 0)
{
lean_object* v___x_995_; 
lean_dec_ref(v_tail_985_);
lean_dec_ref(v_f_981_);
if (v_isShared_989_ == 0)
{
lean_ctor_set(v___x_988_, 0, v___x_992_);
v___x_995_ = v___x_988_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v___x_992_);
v___x_995_ = v_reuseFailAlloc_996_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return v___x_995_;
}
}
else
{
size_t v___x_997_; size_t v___x_998_; lean_object* v___x_999_; 
lean_del_object(v___x_988_);
v___x_997_ = ((size_t)0ULL);
v___x_998_ = lean_usize_of_nat(v___x_991_);
v___x_999_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_981_, v_tail_985_, v___x_997_, v___x_998_, v___x_992_);
lean_dec_ref(v_tail_985_);
return v___x_999_;
}
}
}
else
{
lean_dec_ref(v_tail_985_);
lean_dec_ref(v_f_981_);
return v___x_986_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5___boxed(lean_object* v_f_1002_, lean_object* v_t_1003_, lean_object* v___y_1004_){
_start:
{
lean_object* v_res_1005_; 
v_res_1005_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5(v_f_1002_, v_t_1003_);
return v_res_1005_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1006_; 
v___x_1006_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1006_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3(lean_object* v_f_1007_, lean_object* v_x_1008_, size_t v_x_1009_, size_t v_x_1010_){
_start:
{
if (lean_ptr_tag(v_x_1008_) == 0)
{
lean_object* v_cs_1012_; lean_object* v___x_1013_; size_t v___x_1014_; lean_object* v_j_1015_; lean_object* v___x_1016_; size_t v___x_1017_; size_t v___x_1018_; size_t v___x_1019_; size_t v___x_1020_; size_t v___x_1021_; size_t v___x_1022_; lean_object* v___x_1023_; 
v_cs_1012_ = lean_ctor_get(v_x_1008_, 0);
lean_inc_ref(v_cs_1012_);
lean_dec_ref_known(v_x_1008_, 1);
v___x_1013_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___closed__0);
v___x_1014_ = lean_usize_shift_right(v_x_1009_, v_x_1010_);
v_j_1015_ = lean_usize_to_nat(v___x_1014_);
v___x_1016_ = lean_array_get_borrowed(v___x_1013_, v_cs_1012_, v_j_1015_);
v___x_1017_ = ((size_t)1ULL);
v___x_1018_ = lean_usize_shift_left(v___x_1017_, v_x_1010_);
v___x_1019_ = lean_usize_sub(v___x_1018_, v___x_1017_);
v___x_1020_ = lean_usize_land(v_x_1009_, v___x_1019_);
v___x_1021_ = ((size_t)5ULL);
v___x_1022_ = lean_usize_sub(v_x_1010_, v___x_1021_);
lean_inc(v___x_1016_);
lean_inc_ref(v_f_1007_);
v___x_1023_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3(v_f_1007_, v___x_1016_, v___x_1020_, v___x_1022_);
if (lean_ptr_tag(v___x_1023_) == 0)
{
lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1038_; 
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_1023_);
if (v_isSharedCheck_1038_ == 0)
{
lean_object* v_unused_1039_; 
v_unused_1039_ = lean_ctor_get(v___x_1023_, 0);
lean_dec(v_unused_1039_);
v___x_1025_ = v___x_1023_;
v_isShared_1026_ = v_isSharedCheck_1038_;
goto v_resetjp_1024_;
}
else
{
lean_dec(v___x_1023_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1038_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; uint8_t v___x_1031_; 
v___x_1027_ = lean_unsigned_to_nat(1u);
v___x_1028_ = lean_nat_add(v_j_1015_, v___x_1027_);
lean_dec(v_j_1015_);
v___x_1029_ = lean_array_get_size(v_cs_1012_);
v___x_1030_ = lean_box(0);
v___x_1031_ = lean_nat_dec_lt(v___x_1028_, v___x_1029_);
if (v___x_1031_ == 0)
{
lean_object* v___x_1033_; 
lean_dec(v___x_1028_);
lean_dec_ref(v_cs_1012_);
lean_dec_ref(v_f_1007_);
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 0, v___x_1030_);
v___x_1033_ = v___x_1025_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v___x_1030_);
v___x_1033_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
return v___x_1033_;
}
}
else
{
size_t v___x_1035_; size_t v___x_1036_; lean_object* v___x_1037_; 
lean_del_object(v___x_1025_);
v___x_1035_ = lean_usize_of_nat(v___x_1028_);
lean_dec(v___x_1028_);
v___x_1036_ = lean_usize_of_nat(v___x_1029_);
v___x_1037_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3_spec__5(v_f_1007_, v_cs_1012_, v___x_1035_, v___x_1036_, v___x_1030_);
lean_dec_ref(v_cs_1012_);
return v___x_1037_;
}
}
}
else
{
lean_dec(v_j_1015_);
lean_dec_ref(v_cs_1012_);
lean_dec_ref(v_f_1007_);
return v___x_1023_;
}
}
else
{
lean_object* v_vs_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1054_; 
v_vs_1040_ = lean_ctor_get(v_x_1008_, 0);
v_isSharedCheck_1054_ = !lean_is_exclusive(v_x_1008_);
if (v_isSharedCheck_1054_ == 0)
{
v___x_1042_ = v_x_1008_;
v_isShared_1043_ = v_isSharedCheck_1054_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_vs_1040_);
lean_dec(v_x_1008_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1054_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; uint8_t v___x_1047_; 
v___x_1044_ = lean_usize_to_nat(v_x_1009_);
v___x_1045_ = lean_array_get_size(v_vs_1040_);
v___x_1046_ = lean_box(0);
v___x_1047_ = lean_nat_dec_lt(v___x_1044_, v___x_1045_);
if (v___x_1047_ == 0)
{
lean_object* v___x_1049_; 
lean_dec(v___x_1044_);
lean_dec_ref(v_vs_1040_);
lean_dec_ref(v_f_1007_);
if (v_isShared_1043_ == 0)
{
lean_ctor_set_tag(v___x_1042_, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1046_);
v___x_1049_ = v___x_1042_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v___x_1046_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
return v___x_1049_;
}
}
else
{
size_t v___x_1051_; size_t v___x_1052_; lean_object* v___x_1053_; 
lean_del_object(v___x_1042_);
v___x_1051_ = lean_usize_of_nat(v___x_1044_);
lean_dec(v___x_1044_);
v___x_1052_ = lean_usize_of_nat(v___x_1045_);
v___x_1053_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_1007_, v_vs_1040_, v___x_1051_, v___x_1052_, v___x_1046_);
lean_dec_ref(v_vs_1040_);
return v___x_1053_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3___boxed(lean_object* v_f_1055_, lean_object* v_x_1056_, lean_object* v_x_1057_, lean_object* v_x_1058_, lean_object* v___y_1059_){
_start:
{
size_t v_x_1208__boxed_1060_; size_t v_x_1209__boxed_1061_; lean_object* v_res_1062_; 
v_x_1208__boxed_1060_ = lean_unbox_usize(v_x_1057_);
lean_dec(v_x_1057_);
v_x_1209__boxed_1061_ = lean_unbox_usize(v_x_1058_);
lean_dec(v_x_1058_);
v_res_1062_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3(v_f_1055_, v_x_1056_, v_x_1208__boxed_1060_, v_x_1209__boxed_1061_);
return v_res_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2(lean_object* v_f_1063_, lean_object* v_t_1064_, lean_object* v_start_1065_){
_start:
{
lean_object* v___x_1067_; uint8_t v___x_1068_; 
v___x_1067_ = lean_unsigned_to_nat(0u);
v___x_1068_ = lean_nat_dec_eq(v_start_1065_, v___x_1067_);
if (v___x_1068_ == 0)
{
lean_object* v_root_1069_; lean_object* v_tail_1070_; size_t v_shift_1071_; lean_object* v_tailOff_1072_; uint8_t v___x_1073_; 
v_root_1069_ = lean_ctor_get(v_t_1064_, 0);
lean_inc_ref(v_root_1069_);
v_tail_1070_ = lean_ctor_get(v_t_1064_, 1);
lean_inc_ref(v_tail_1070_);
v_shift_1071_ = lean_ctor_get_usize(v_t_1064_, 4);
v_tailOff_1072_ = lean_ctor_get(v_t_1064_, 3);
lean_inc(v_tailOff_1072_);
lean_dec_ref(v_t_1064_);
v___x_1073_ = lean_nat_dec_le(v_tailOff_1072_, v_start_1065_);
if (v___x_1073_ == 0)
{
size_t v___x_1074_; lean_object* v___x_1075_; 
lean_dec(v_tailOff_1072_);
v___x_1074_ = lean_usize_of_nat(v_start_1065_);
lean_inc_ref(v_f_1063_);
v___x_1075_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__3(v_f_1063_, v_root_1069_, v___x_1074_, v_shift_1071_);
if (lean_ptr_tag(v___x_1075_) == 0)
{
lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1088_; 
v_isSharedCheck_1088_ = !lean_is_exclusive(v___x_1075_);
if (v_isSharedCheck_1088_ == 0)
{
lean_object* v_unused_1089_; 
v_unused_1089_ = lean_ctor_get(v___x_1075_, 0);
lean_dec(v_unused_1089_);
v___x_1077_ = v___x_1075_;
v_isShared_1078_ = v_isSharedCheck_1088_;
goto v_resetjp_1076_;
}
else
{
lean_dec(v___x_1075_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1088_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
lean_object* v___x_1079_; lean_object* v___x_1080_; uint8_t v___x_1081_; 
v___x_1079_ = lean_array_get_size(v_tail_1070_);
v___x_1080_ = lean_box(0);
v___x_1081_ = lean_nat_dec_lt(v___x_1067_, v___x_1079_);
if (v___x_1081_ == 0)
{
lean_object* v___x_1083_; 
lean_dec_ref(v_tail_1070_);
lean_dec_ref(v_f_1063_);
if (v_isShared_1078_ == 0)
{
lean_ctor_set(v___x_1077_, 0, v___x_1080_);
v___x_1083_ = v___x_1077_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v___x_1080_);
v___x_1083_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
return v___x_1083_;
}
}
else
{
size_t v___x_1085_; size_t v___x_1086_; lean_object* v___x_1087_; 
lean_del_object(v___x_1077_);
v___x_1085_ = ((size_t)0ULL);
v___x_1086_ = lean_usize_of_nat(v___x_1079_);
v___x_1087_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_1063_, v_tail_1070_, v___x_1085_, v___x_1086_, v___x_1080_);
lean_dec_ref(v_tail_1070_);
return v___x_1087_;
}
}
}
else
{
lean_dec_ref(v_tail_1070_);
lean_dec_ref(v_f_1063_);
return v___x_1075_;
}
}
else
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; uint8_t v___x_1093_; 
lean_dec_ref(v_root_1069_);
v___x_1090_ = lean_nat_sub(v_start_1065_, v_tailOff_1072_);
lean_dec(v_tailOff_1072_);
v___x_1091_ = lean_array_get_size(v_tail_1070_);
v___x_1092_ = lean_box(0);
v___x_1093_ = lean_nat_dec_lt(v___x_1090_, v___x_1091_);
if (v___x_1093_ == 0)
{
lean_object* v___x_1094_; 
lean_dec(v___x_1090_);
lean_dec_ref(v_tail_1070_);
lean_dec_ref(v_f_1063_);
v___x_1094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1092_);
return v___x_1094_;
}
else
{
size_t v___x_1095_; size_t v___x_1096_; lean_object* v___x_1097_; 
v___x_1095_ = lean_usize_of_nat(v___x_1090_);
lean_dec(v___x_1090_);
v___x_1096_ = lean_usize_of_nat(v___x_1091_);
v___x_1097_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__4(v_f_1063_, v_tail_1070_, v___x_1095_, v___x_1096_, v___x_1092_);
lean_dec_ref(v_tail_1070_);
return v___x_1097_;
}
}
}
else
{
lean_object* v___x_1098_; 
v___x_1098_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2_spec__5(v_f_1063_, v_t_1064_);
return v___x_1098_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2___boxed(lean_object* v_f_1099_, lean_object* v_t_1100_, lean_object* v_start_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2(v_f_1099_, v_t_1100_, v_start_1101_);
lean_dec(v_start_1101_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1(lean_object* v_log_1104_, lean_object* v_f_1105_){
_start:
{
lean_object* v_unreported_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v_unreported_1107_ = lean_ctor_get(v_log_1104_, 1);
lean_inc_ref(v_unreported_1107_);
lean_dec_ref(v_log_1104_);
v___x_1108_ = lean_unsigned_to_nat(0u);
v___x_1109_ = l_Lean_PersistentArray_forM___at___00Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1_spec__2(v_f_1105_, v_unreported_1107_, v___x_1108_);
return v___x_1109_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1___boxed(lean_object* v_log_1110_, lean_object* v_f_1111_, lean_object* v___y_1112_){
_start:
{
lean_object* v_res_1113_; 
v_res_1113_ = l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1(v_log_1110_, v_f_1111_);
return v_res_1113_;
}
}
static lean_object* _init_l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2(void){
_start:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1118_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__1));
v___x_1119_ = lean_mk_io_user_error(v___x_1118_);
return v___x_1119_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse(lean_object* v_env_1120_, lean_object* v_inputCtx_1121_, lean_object* v_state_1122_, lean_object* v_msgs_1123_, lean_object* v_stxs_1124_){
_start:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v_snd_1131_; lean_object* v_fst_1132_; lean_object* v_fst_1133_; lean_object* v_snd_1134_; uint8_t v___x_1135_; 
v___x_1126_ = l_Lean_Options_empty;
v___x_1127_ = lean_box(0);
v___x_1128_ = lean_box(0);
lean_inc_ref(v_env_1120_);
v___x_1129_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1129_, 0, v_env_1120_);
lean_ctor_set(v___x_1129_, 1, v___x_1126_);
lean_ctor_set(v___x_1129_, 2, v___x_1127_);
lean_ctor_set(v___x_1129_, 3, v___x_1128_);
lean_inc_ref(v_inputCtx_1121_);
v___x_1130_ = l_Lean_Parser_parseCommand(v_inputCtx_1121_, v___x_1129_, v_state_1122_, v_msgs_1123_);
v_snd_1131_ = lean_ctor_get(v___x_1130_, 1);
lean_inc(v_snd_1131_);
v_fst_1132_ = lean_ctor_get(v___x_1130_, 0);
lean_inc_n(v_fst_1132_, 2);
lean_dec_ref(v___x_1130_);
v_fst_1133_ = lean_ctor_get(v_snd_1131_, 0);
lean_inc(v_fst_1133_);
v_snd_1134_ = lean_ctor_get(v_snd_1131_, 1);
lean_inc(v_snd_1134_);
lean_dec(v_snd_1131_);
v___x_1135_ = l_Lean_Parser_isTerminalCommand(v_fst_1132_);
if (v___x_1135_ == 0)
{
lean_object* v___x_1136_; 
v___x_1136_ = lean_array_push(v_stxs_1124_, v_fst_1132_);
v_state_1122_ = v_fst_1133_;
v_msgs_1123_ = v_snd_1134_;
v_stxs_1124_ = v___x_1136_;
goto _start;
}
else
{
uint8_t v___x_1138_; 
lean_dec(v_fst_1133_);
lean_dec_ref(v_inputCtx_1121_);
lean_dec_ref(v_env_1120_);
v___x_1138_ = l_Lean_MessageLog_hasUnreported(v_snd_1134_);
if (v___x_1138_ == 0)
{
lean_object* v___x_1139_; lean_object* v___x_1140_; 
lean_dec(v_snd_1134_);
v___x_1139_ = lean_array_push(v_stxs_1124_, v_fst_1132_);
v___x_1140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1139_);
return v___x_1140_;
}
else
{
lean_object* v___f_1141_; lean_object* v___x_1142_; 
lean_dec(v_fst_1132_);
lean_dec_ref(v_stxs_1124_);
v___f_1141_ = ((lean_object*)(l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__0));
v___x_1142_ = l_Lean_MessageLog_forM___at___00__private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse_spec__1(v_snd_1134_, v___f_1141_);
if (lean_ptr_tag(v___x_1142_) == 0)
{
lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1150_; 
v_isSharedCheck_1150_ = !lean_is_exclusive(v___x_1142_);
if (v_isSharedCheck_1150_ == 0)
{
lean_object* v_unused_1151_; 
v_unused_1151_ = lean_ctor_get(v___x_1142_, 0);
lean_dec(v_unused_1151_);
v___x_1144_ = v___x_1142_;
v_isShared_1145_ = v_isSharedCheck_1150_;
goto v_resetjp_1143_;
}
else
{
lean_dec(v___x_1142_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1150_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v___x_1146_; lean_object* v___x_1148_; 
v___x_1146_ = lean_obj_once(&l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2, &l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2_once, _init_l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___closed__2);
if (v_isShared_1145_ == 0)
{
lean_ctor_set_tag(v___x_1144_, 1);
lean_ctor_set(v___x_1144_, 0, v___x_1146_);
v___x_1148_ = v___x_1144_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1149_; 
v_reuseFailAlloc_1149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1149_, 0, v___x_1146_);
v___x_1148_ = v_reuseFailAlloc_1149_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
return v___x_1148_;
}
}
}
else
{
lean_object* v_a_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1159_; 
v_a_1152_ = lean_ctor_get(v___x_1142_, 0);
v_isSharedCheck_1159_ = !lean_is_exclusive(v___x_1142_);
if (v_isSharedCheck_1159_ == 0)
{
v___x_1154_ = v___x_1142_;
v_isShared_1155_ = v_isSharedCheck_1159_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_a_1152_);
lean_dec(v___x_1142_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1159_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v___x_1157_; 
if (v_isShared_1155_ == 0)
{
v___x_1157_ = v___x_1154_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v_a_1152_);
v___x_1157_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
return v___x_1157_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse___boxed(lean_object* v_env_1160_, lean_object* v_inputCtx_1161_, lean_object* v_state_1162_, lean_object* v_msgs_1163_, lean_object* v_stxs_1164_, lean_object* v_a_1165_){
_start:
{
lean_object* v_res_1166_; 
v_res_1166_ = l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse(v_env_1160_, v_inputCtx_1161_, v_state_1162_, v_msgs_1163_, v_stxs_1164_);
return v_res_1166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_testParseModuleAux(lean_object* v_env_1167_, lean_object* v_inputCtx_1168_, lean_object* v_s_1169_, lean_object* v_msgs_1170_, lean_object* v_stxs_1171_){
_start:
{
lean_object* v___x_1173_; 
v___x_1173_ = l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse(v_env_1167_, v_inputCtx_1168_, v_s_1169_, v_msgs_1170_, v_stxs_1171_);
return v___x_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_testParseModuleAux___boxed(lean_object* v_env_1174_, lean_object* v_inputCtx_1175_, lean_object* v_s_1176_, lean_object* v_msgs_1177_, lean_object* v_stxs_1178_, lean_object* v_a_1179_){
_start:
{
lean_object* v_res_1180_; 
v_res_1180_ = l_Lean_Parser_testParseModuleAux(v_env_1174_, v_inputCtx_1175_, v_s_1176_, v_msgs_1177_, v_stxs_1178_);
return v_res_1180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_testParseModule(lean_object* v_env_1189_, lean_object* v_fname_1190_, lean_object* v_contents_1191_){
_start:
{
uint8_t v___x_1193_; lean_object* v___x_1194_; lean_object* v_inputCtx_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1193_ = 1;
v___x_1194_ = lean_string_utf8_byte_size(v_contents_1191_);
v_inputCtx_1195_ = l_Lean_Parser_mkInputContext___redArg(v_contents_1191_, v_fname_1190_, v___x_1193_, v___x_1194_);
v___x_1196_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_inputCtx_1195_);
v___x_1197_ = l_Lean_Parser_parseHeader(v_inputCtx_1195_, v___x_1196_);
if (lean_ptr_tag(v___x_1197_) == 0)
{
lean_object* v_a_1198_; lean_object* v_snd_1199_; lean_object* v_fst_1200_; lean_object* v_fst_1201_; lean_object* v_snd_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
v_a_1198_ = lean_ctor_get(v___x_1197_, 0);
lean_inc(v_a_1198_);
lean_dec_ref_known(v___x_1197_, 1);
v_snd_1199_ = lean_ctor_get(v_a_1198_, 1);
lean_inc(v_snd_1199_);
v_fst_1200_ = lean_ctor_get(v_a_1198_, 0);
lean_inc(v_fst_1200_);
lean_dec(v_a_1198_);
v_fst_1201_ = lean_ctor_get(v_snd_1199_, 0);
lean_inc(v_fst_1201_);
v_snd_1202_ = lean_ctor_get(v_snd_1199_, 1);
lean_inc(v_snd_1202_);
lean_dec(v_snd_1199_);
v___x_1203_ = ((lean_object*)(l_Lean_Parser_testParseModule___closed__0));
v___x_1204_ = l___private_Lean_Parser_Module_0__Lean_Parser_testParseModuleAux_parse(v_env_1189_, v_inputCtx_1195_, v_fst_1201_, v_snd_1202_, v___x_1203_);
if (lean_ptr_tag(v___x_1204_) == 0)
{
lean_object* v_a_1205_; lean_object* v___x_1207_; uint8_t v_isShared_1208_; uint8_t v_isSharedCheck_1220_; 
v_a_1205_ = lean_ctor_get(v___x_1204_, 0);
v_isSharedCheck_1220_ = !lean_is_exclusive(v___x_1204_);
if (v_isSharedCheck_1220_ == 0)
{
v___x_1207_ = v___x_1204_;
v_isShared_1208_ = v_isSharedCheck_1220_;
goto v_resetjp_1206_;
}
else
{
lean_inc(v_a_1205_);
lean_dec(v___x_1204_);
v___x_1207_ = lean_box(0);
v_isShared_1208_ = v_isSharedCheck_1220_;
goto v_resetjp_1206_;
}
v_resetjp_1206_:
{
lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1218_; 
v___x_1209_ = ((lean_object*)(l_Lean_Parser_testParseModule___closed__2));
v___x_1210_ = l_Lean_mkListNode(v_a_1205_);
v___x_1211_ = lean_unsigned_to_nat(2u);
v___x_1212_ = lean_mk_empty_array_with_capacity(v___x_1211_);
v___x_1213_ = lean_array_push(v___x_1212_, v_fst_1200_);
v___x_1214_ = lean_array_push(v___x_1213_, v___x_1210_);
v___x_1215_ = lean_box(2);
v___x_1216_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1216_, 0, v___x_1215_);
lean_ctor_set(v___x_1216_, 1, v___x_1209_);
lean_ctor_set(v___x_1216_, 2, v___x_1214_);
if (v_isShared_1208_ == 0)
{
lean_ctor_set(v___x_1207_, 0, v___x_1216_);
v___x_1218_ = v___x_1207_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v___x_1216_);
v___x_1218_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
return v___x_1218_;
}
}
}
else
{
lean_object* v_a_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1228_; 
lean_dec(v_fst_1200_);
v_a_1221_ = lean_ctor_get(v___x_1204_, 0);
v_isSharedCheck_1228_ = !lean_is_exclusive(v___x_1204_);
if (v_isSharedCheck_1228_ == 0)
{
v___x_1223_ = v___x_1204_;
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_a_1221_);
lean_dec(v___x_1204_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1226_; 
if (v_isShared_1224_ == 0)
{
v___x_1226_ = v___x_1223_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v_a_1221_);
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
lean_object* v_a_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1236_; 
lean_dec_ref(v_inputCtx_1195_);
lean_dec_ref(v_env_1189_);
v_a_1229_ = lean_ctor_get(v___x_1197_, 0);
v_isSharedCheck_1236_ = !lean_is_exclusive(v___x_1197_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1231_ = v___x_1197_;
v_isShared_1232_ = v_isSharedCheck_1236_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_a_1229_);
lean_dec(v___x_1197_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1236_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v___x_1234_; 
if (v_isShared_1232_ == 0)
{
v___x_1234_ = v___x_1231_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_a_1229_);
v___x_1234_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
return v___x_1234_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_testParseModule___boxed(lean_object* v_env_1237_, lean_object* v_fname_1238_, lean_object* v_contents_1239_, lean_object* v_a_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Lean_Parser_testParseModule(v_env_1237_, v_fname_1238_, v_contents_1239_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_testParseFile(lean_object* v_env_1242_, lean_object* v_fname_1243_){
_start:
{
lean_object* v___x_1245_; 
v___x_1245_ = l_IO_FS_readFile(v_fname_1243_);
if (lean_ptr_tag(v___x_1245_) == 0)
{
lean_object* v_a_1246_; lean_object* v___x_1247_; 
v_a_1246_ = lean_ctor_get(v___x_1245_, 0);
lean_inc(v_a_1246_);
lean_dec_ref_known(v___x_1245_, 1);
v___x_1247_ = l_Lean_Parser_testParseModule(v_env_1242_, v_fname_1243_, v_a_1246_);
return v___x_1247_;
}
else
{
lean_object* v_a_1248_; lean_object* v___x_1250_; uint8_t v_isShared_1251_; uint8_t v_isSharedCheck_1255_; 
lean_dec_ref(v_fname_1243_);
lean_dec_ref(v_env_1242_);
v_a_1248_ = lean_ctor_get(v___x_1245_, 0);
v_isSharedCheck_1255_ = !lean_is_exclusive(v___x_1245_);
if (v_isSharedCheck_1255_ == 0)
{
v___x_1250_ = v___x_1245_;
v_isShared_1251_ = v_isSharedCheck_1255_;
goto v_resetjp_1249_;
}
else
{
lean_inc(v_a_1248_);
lean_dec(v___x_1245_);
v___x_1250_ = lean_box(0);
v_isShared_1251_ = v_isSharedCheck_1255_;
goto v_resetjp_1249_;
}
v_resetjp_1249_:
{
lean_object* v___x_1253_; 
if (v_isShared_1251_ == 0)
{
v___x_1253_ = v___x_1250_;
goto v_reusejp_1252_;
}
else
{
lean_object* v_reuseFailAlloc_1254_; 
v_reuseFailAlloc_1254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1254_, 0, v_a_1248_);
v___x_1253_ = v_reuseFailAlloc_1254_;
goto v_reusejp_1252_;
}
v_reusejp_1252_:
{
return v___x_1253_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_testParseFile___boxed(lean_object* v_env_1256_, lean_object* v_fname_1257_, lean_object* v_a_1258_){
_start:
{
lean_object* v_res_1259_; 
v_res_1259_ = l_Lean_Parser_testParseFile(v_env_1256_, v_fname_1257_);
return v_res_1259_;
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
