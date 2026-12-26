// Lean compiler output
// Module: Lean.Elab.DocString.Builtin.Parsing
// Imports: public import Lean.Parser.Extension public import Lean.DocString.Syntax public import Lean.DocString.View public import Init.While import Init.Data.Array.Attach import Init.Data.Array.Mem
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
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
lean_object* l_Lean_Parser_mkInputContext___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Parser_mkParserState(lean_object*);
lean_object* l_Lean_Parser_ParserState_setPos(lean_object*, lean_object*);
lean_object* l_Lean_Parser_getTokenTable(lean_object*);
lean_object* l_Lean_Parser_ParserFn_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_allErrors(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_toErrorMsg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Parser_InputContext_atEnd(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_mkError(lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_back(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_string_utf8_prev(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l___private_Init_While_0__repeatM_erased___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getString(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Doc_InlineView_of(lean_object*);
lean_object* l_Lean_Doc_VersoText_view(lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Char_isWhitespace___boxed(lean_object*);
lean_object* l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(lean_object*);
lean_object* l_String_Slice_Pos_skipWhile___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Doc_RoleView_of(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getVersoCode(lean_object*);
lean_object* l_Lean_logError___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getVersoCodeBlock(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCodes___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Doc_onlyCodes___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Expected code"};
static const lean_object* l_Lean_Doc_onlyCodes___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Doc_onlyCodes___redArg___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Doc_onlyCodes___redArg___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_onlyCodes___redArg___lam__2___closed__1;
static const lean_closure_object l_Lean_Doc_onlyCodes___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Char_isWhitespace___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Doc_onlyCodes___redArg___lam__2___closed__2 = (const lean_object*)&l_Lean_Doc_onlyCodes___redArg___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_Doc_onlyCodes___redArg___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_onlyCodes___redArg___lam__2___closed__3;
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCodes___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCodes___redArg___lam__1(lean_object*, lean_object*);
static const lean_array_object l_Lean_Doc_onlyCodes___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Doc_onlyCodes___redArg___closed__0 = (const lean_object*)&l_Lean_Doc_onlyCodes___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCodes___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCodes(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__1___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__0_value;
static const lean_closure_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__1_value;
static const lean_closure_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__2_value;
static const lean_closure_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__3_value;
static const lean_closure_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__4_value;
static const lean_closure_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__5_value;
static const lean_closure_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__0_value),((lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__1_value)}};
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__7 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__7_value),((lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__3_value),((lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__4_value),((lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__8 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__8_value),((lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__6_value)}};
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__9 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__9_value;
static const lean_string_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__10 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__10_value;
static const lean_ctor_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__10_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__11 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__11_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Doc_onlyCode___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Expected precisely 1 code argument"};
static const lean_object* l_Lean_Doc_onlyCode___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Doc_onlyCode___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Doc_onlyCode___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_onlyCode___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__2 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "end of input"};
static const lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__5(lean_object*, lean_object*);
static const lean_string_object l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Not a quoted string literal"};
static const lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__0 = (const lean_object*)&l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__0_value;
static lean_once_cell_t l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1;
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__1(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__7(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__9(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCodeBlock___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCodeBlock(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCodes___redArg___lam__0(lean_object* v___y_1_, lean_object* v_toPure_2_, lean_object* v_____r_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4_, 0, v___y_1_);
v___x_5_ = lean_apply_2(v_toPure_2_, lean_box(0), v___x_4_);
return v___x_5_;
}
}
static lean_object* _init_l_Lean_Doc_onlyCodes___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_7_ = ((lean_object*)(l_Lean_Doc_onlyCodes___redArg___lam__2___closed__0));
v___x_8_ = l_Lean_stringToMessageData(v___x_7_);
return v___x_8_;
}
}
static lean_object* _init_l_Lean_Doc_onlyCodes___redArg___lam__2___closed__3(void){
_start:
{
lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_10_ = ((lean_object*)(l_Lean_Doc_onlyCodes___redArg___lam__2___closed__2));
v___x_11_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v___x_10_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCodes___redArg___lam__2(lean_object* v_toPure_12_, lean_object* v_inst_13_, lean_object* v_inst_14_, lean_object* v_toBind_15_, lean_object* v___x_16_, lean_object* v_a_17_, lean_object* v_x_18_, lean_object* v___y_19_){
_start:
{
lean_object* v___f_20_; lean_object* v___x_25_; 
lean_inc(v_toPure_12_);
lean_inc_ref(v___y_19_);
v___f_20_ = lean_alloc_closure((void*)(l_Lean_Doc_onlyCodes___redArg___lam__0), 3, 2);
lean_closure_set(v___f_20_, 0, v___y_19_);
lean_closure_set(v___f_20_, 1, v_toPure_12_);
lean_inc(v_a_17_);
v___x_25_ = l_Lean_Doc_InlineView_of(v_a_17_);
if (lean_obj_tag(v___x_25_) == 1)
{
lean_object* v_val_26_; 
v_val_26_ = lean_ctor_get(v___x_25_, 0);
lean_inc(v_val_26_);
lean_dec_ref_known(v___x_25_, 1);
switch(lean_obj_tag(v_val_26_))
{
case 3:
{
lean_object* v_view_27_; lean_object* v___x_29_; uint8_t v_isShared_30_; uint8_t v_isSharedCheck_37_; 
lean_dec_ref(v___f_20_);
lean_dec(v_a_17_);
lean_dec(v___x_16_);
lean_dec(v_toBind_15_);
lean_dec_ref(v_inst_14_);
lean_dec_ref(v_inst_13_);
v_view_27_ = lean_ctor_get(v_val_26_, 0);
v_isSharedCheck_37_ = !lean_is_exclusive(v_val_26_);
if (v_isSharedCheck_37_ == 0)
{
v___x_29_ = v_val_26_;
v_isShared_30_ = v_isSharedCheck_37_;
goto v_resetjp_28_;
}
else
{
lean_inc(v_view_27_);
lean_dec(v_val_26_);
v___x_29_ = lean_box(0);
v_isShared_30_ = v_isSharedCheck_37_;
goto v_resetjp_28_;
}
v_resetjp_28_:
{
lean_object* v_content_31_; lean_object* v___x_32_; lean_object* v___x_34_; 
v_content_31_ = lean_ctor_get(v_view_27_, 2);
lean_inc(v_content_31_);
lean_dec_ref(v_view_27_);
v___x_32_ = lean_array_push(v___y_19_, v_content_31_);
if (v_isShared_30_ == 0)
{
lean_ctor_set_tag(v___x_29_, 1);
lean_ctor_set(v___x_29_, 0, v___x_32_);
v___x_34_ = v___x_29_;
goto v_reusejp_33_;
}
else
{
lean_object* v_reuseFailAlloc_36_; 
v_reuseFailAlloc_36_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_36_, 0, v___x_32_);
v___x_34_ = v_reuseFailAlloc_36_;
goto v_reusejp_33_;
}
v_reusejp_33_:
{
lean_object* v___x_35_; 
v___x_35_ = lean_apply_2(v_toPure_12_, lean_box(0), v___x_34_);
return v___x_35_;
}
}
}
case 0:
{
lean_object* v_view_38_; lean_object* v___x_40_; uint8_t v_isShared_41_; uint8_t v_isSharedCheck_56_; 
v_view_38_ = lean_ctor_get(v_val_26_, 0);
v_isSharedCheck_56_ = !lean_is_exclusive(v_val_26_);
if (v_isSharedCheck_56_ == 0)
{
v___x_40_ = v_val_26_;
v_isShared_41_ = v_isSharedCheck_56_;
goto v_resetjp_39_;
}
else
{
lean_inc(v_view_38_);
lean_dec(v_val_26_);
v___x_40_ = lean_box(0);
v_isShared_41_ = v_isSharedCheck_56_;
goto v_resetjp_39_;
}
v_resetjp_39_:
{
lean_object* v_content_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; uint8_t v_decide_48_; 
v_content_42_ = lean_ctor_get(v_view_38_, 1);
lean_inc(v_content_42_);
lean_dec_ref(v_view_38_);
v___x_43_ = l_Lean_Doc_VersoText_view(v_content_42_);
lean_dec(v_content_42_);
v___x_44_ = lean_obj_once(&l_Lean_Doc_onlyCodes___redArg___lam__2___closed__3, &l_Lean_Doc_onlyCodes___redArg___lam__2___closed__3_once, _init_l_Lean_Doc_onlyCodes___redArg___lam__2___closed__3);
v___x_45_ = lean_string_utf8_byte_size(v___x_43_);
lean_inc(v___x_16_);
v___x_46_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_46_, 0, v___x_43_);
lean_ctor_set(v___x_46_, 1, v___x_16_);
lean_ctor_set(v___x_46_, 2, v___x_45_);
v___x_47_ = l_String_Slice_Pos_skipWhile___redArg(v___x_46_, v___x_16_, v___x_44_);
lean_dec_ref_known(v___x_46_, 3);
v_decide_48_ = lean_nat_dec_eq(v___x_47_, v___x_45_);
lean_dec(v___x_47_);
if (v_decide_48_ == 0)
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
lean_del_object(v___x_40_);
lean_dec_ref(v___y_19_);
lean_dec(v_toPure_12_);
v___x_49_ = lean_obj_once(&l_Lean_Doc_onlyCodes___redArg___lam__2___closed__1, &l_Lean_Doc_onlyCodes___redArg___lam__2___closed__1_once, _init_l_Lean_Doc_onlyCodes___redArg___lam__2___closed__1);
v___x_50_ = l_Lean_throwErrorAt___redArg(v_inst_13_, v_inst_14_, v_a_17_, v___x_49_);
v___x_51_ = lean_apply_4(v_toBind_15_, lean_box(0), lean_box(0), v___x_50_, v___f_20_);
return v___x_51_;
}
else
{
lean_object* v___x_53_; 
lean_dec_ref(v___f_20_);
lean_dec(v_a_17_);
lean_dec(v_toBind_15_);
lean_dec_ref(v_inst_14_);
lean_dec_ref(v_inst_13_);
if (v_isShared_41_ == 0)
{
lean_ctor_set_tag(v___x_40_, 1);
lean_ctor_set(v___x_40_, 0, v___y_19_);
v___x_53_ = v___x_40_;
goto v_reusejp_52_;
}
else
{
lean_object* v_reuseFailAlloc_55_; 
v_reuseFailAlloc_55_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_55_, 0, v___y_19_);
v___x_53_ = v_reuseFailAlloc_55_;
goto v_reusejp_52_;
}
v_reusejp_52_:
{
lean_object* v___x_54_; 
v___x_54_ = lean_apply_2(v_toPure_12_, lean_box(0), v___x_53_);
return v___x_54_;
}
}
}
}
default: 
{
lean_dec(v_val_26_);
lean_dec_ref(v___y_19_);
lean_dec(v___x_16_);
lean_dec(v_toPure_12_);
goto v___jp_21_;
}
}
}
else
{
lean_dec(v___x_25_);
lean_dec_ref(v___y_19_);
lean_dec(v___x_16_);
lean_dec(v_toPure_12_);
goto v___jp_21_;
}
v___jp_21_:
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v___x_22_ = lean_obj_once(&l_Lean_Doc_onlyCodes___redArg___lam__2___closed__1, &l_Lean_Doc_onlyCodes___redArg___lam__2___closed__1_once, _init_l_Lean_Doc_onlyCodes___redArg___lam__2___closed__1);
v___x_23_ = l_Lean_throwErrorAt___redArg(v_inst_13_, v_inst_14_, v_a_17_, v___x_22_);
v___x_24_ = lean_apply_4(v_toBind_15_, lean_box(0), lean_box(0), v___x_23_, v___f_20_);
return v___x_24_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCodes___redArg___lam__1(lean_object* v_toPure_57_, lean_object* v_____s_58_){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = lean_apply_2(v_toPure_57_, lean_box(0), v_____s_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCodes___redArg(lean_object* v_inst_62_, lean_object* v_inst_63_, lean_object* v_xs_64_){
_start:
{
lean_object* v_toApplicative_65_; lean_object* v_toBind_66_; lean_object* v_toPure_67_; lean_object* v___x_68_; lean_object* v_codes_69_; lean_object* v___f_70_; lean_object* v___f_71_; size_t v_sz_72_; size_t v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v_toApplicative_65_ = lean_ctor_get(v_inst_62_, 0);
v_toBind_66_ = lean_ctor_get(v_inst_62_, 1);
lean_inc_n(v_toBind_66_, 2);
v_toPure_67_ = lean_ctor_get(v_toApplicative_65_, 1);
v___x_68_ = lean_unsigned_to_nat(0u);
v_codes_69_ = ((lean_object*)(l_Lean_Doc_onlyCodes___redArg___closed__0));
lean_inc_ref(v_inst_62_);
lean_inc_n(v_toPure_67_, 2);
v___f_70_ = lean_alloc_closure((void*)(l_Lean_Doc_onlyCodes___redArg___lam__2), 8, 5);
lean_closure_set(v___f_70_, 0, v_toPure_67_);
lean_closure_set(v___f_70_, 1, v_inst_62_);
lean_closure_set(v___f_70_, 2, v_inst_63_);
lean_closure_set(v___f_70_, 3, v_toBind_66_);
lean_closure_set(v___f_70_, 4, v___x_68_);
v___f_71_ = lean_alloc_closure((void*)(l_Lean_Doc_onlyCodes___redArg___lam__1), 2, 1);
lean_closure_set(v___f_71_, 0, v_toPure_67_);
v_sz_72_ = lean_array_size(v_xs_64_);
v___x_73_ = ((size_t)0ULL);
v___x_74_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_62_, v_xs_64_, v___f_70_, v_sz_72_, v___x_73_, v_codes_69_);
v___x_75_ = lean_apply_4(v_toBind_66_, lean_box(0), lean_box(0), v___x_74_, v___f_71_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCodes(lean_object* v_m_76_, lean_object* v_inst_77_, lean_object* v_inst_78_, lean_object* v_xs_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = l_Lean_Doc_onlyCodes___redArg(v_inst_77_, v_inst_78_, v_xs_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank_spec__0(lean_object* v_s_81_, lean_object* v_pos_82_){
_start:
{
lean_object* v_str_83_; lean_object* v_startInclusive_84_; lean_object* v_endExclusive_85_; lean_object* v___x_86_; lean_object* v___x_95_; lean_object* v___x_96_; uint8_t v_decide_97_; 
v_str_83_ = lean_ctor_get(v_s_81_, 0);
v_startInclusive_84_ = lean_ctor_get(v_s_81_, 1);
v_endExclusive_85_ = lean_ctor_get(v_s_81_, 2);
v___x_86_ = lean_nat_add(v_startInclusive_84_, v_pos_82_);
v___x_95_ = lean_unsigned_to_nat(0u);
v___x_96_ = lean_nat_sub(v_endExclusive_85_, v___x_86_);
v_decide_97_ = lean_nat_dec_eq(v___x_95_, v___x_96_);
lean_dec(v___x_96_);
if (v_decide_97_ == 0)
{
uint32_t v___x_98_; uint32_t v___x_99_; uint8_t v___x_100_; 
v___x_98_ = lean_string_utf8_get_fast(v_str_83_, v___x_86_);
v___x_99_ = 32;
v___x_100_ = lean_uint32_dec_eq(v___x_98_, v___x_99_);
if (v___x_100_ == 0)
{
uint32_t v___x_101_; uint8_t v___x_102_; 
v___x_101_ = 9;
v___x_102_ = lean_uint32_dec_eq(v___x_98_, v___x_101_);
if (v___x_102_ == 0)
{
uint32_t v___x_103_; uint8_t v___x_104_; 
v___x_103_ = 13;
v___x_104_ = lean_uint32_dec_eq(v___x_98_, v___x_103_);
if (v___x_104_ == 0)
{
uint32_t v___x_105_; uint8_t v___x_106_; 
v___x_105_ = 10;
v___x_106_ = lean_uint32_dec_eq(v___x_98_, v___x_105_);
if (v___x_106_ == 0)
{
lean_dec(v___x_86_);
return v_pos_82_;
}
else
{
goto v___jp_87_;
}
}
else
{
goto v___jp_87_;
}
}
else
{
goto v___jp_87_;
}
}
else
{
goto v___jp_87_;
}
}
else
{
lean_dec(v___x_86_);
return v_pos_82_;
}
v___jp_87_:
{
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; uint8_t v___x_93_; 
v___x_88_ = lean_string_utf8_next_fast(v_str_83_, v___x_86_);
v___x_89_ = lean_nat_sub(v___x_88_, v___x_86_);
lean_dec(v___x_86_);
v___x_90_ = lean_nat_add(v_pos_82_, v___x_89_);
lean_dec(v___x_89_);
v___x_91_ = lean_unsigned_to_nat(1u);
v___x_92_ = lean_nat_add(v_pos_82_, v___x_91_);
v___x_93_ = lean_nat_dec_le(v___x_92_, v___x_90_);
lean_dec(v___x_92_);
if (v___x_93_ == 0)
{
lean_dec(v___x_90_);
return v_pos_82_;
}
else
{
lean_dec(v_pos_82_);
v_pos_82_ = v___x_90_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank_spec__0___boxed(lean_object* v_s_107_, lean_object* v_pos_108_){
_start:
{
lean_object* v_res_109_; 
v_res_109_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank_spec__0(v_s_107_, v_pos_108_);
lean_dec_ref(v_s_107_);
return v_res_109_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank(lean_object* v_x_110_){
_start:
{
lean_object* v___x_111_; 
v___x_111_ = l_Lean_Doc_InlineView_of(v_x_110_);
if (lean_obj_tag(v___x_111_) == 1)
{
lean_object* v_val_112_; 
v_val_112_ = lean_ctor_get(v___x_111_, 0);
lean_inc(v_val_112_);
lean_dec_ref_known(v___x_111_, 1);
if (lean_obj_tag(v_val_112_) == 0)
{
lean_object* v_view_113_; lean_object* v_content_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; uint8_t v_decide_120_; 
v_view_113_ = lean_ctor_get(v_val_112_, 0);
lean_inc_ref(v_view_113_);
lean_dec_ref_known(v_val_112_, 1);
v_content_114_ = lean_ctor_get(v_view_113_, 1);
lean_inc(v_content_114_);
lean_dec_ref(v_view_113_);
v___x_115_ = l_Lean_Doc_VersoText_view(v_content_114_);
lean_dec(v_content_114_);
v___x_116_ = lean_unsigned_to_nat(0u);
v___x_117_ = lean_string_utf8_byte_size(v___x_115_);
v___x_118_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_118_, 0, v___x_115_);
lean_ctor_set(v___x_118_, 1, v___x_116_);
lean_ctor_set(v___x_118_, 2, v___x_117_);
v___x_119_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank_spec__0(v___x_118_, v___x_116_);
lean_dec_ref_known(v___x_118_, 3);
v_decide_120_ = lean_nat_dec_eq(v___x_119_, v___x_117_);
lean_dec(v___x_119_);
return v_decide_120_;
}
else
{
uint8_t v___x_121_; 
lean_dec(v_val_112_);
v___x_121_ = 0;
return v___x_121_;
}
}
else
{
uint8_t v___x_122_; 
lean_dec(v___x_111_);
v___x_122_ = 0;
return v___x_122_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank___boxed(lean_object* v_x_123_){
_start:
{
uint8_t v_res_124_; lean_object* v_r_125_; 
v_res_124_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank(v_x_123_);
v_r_125_ = lean_box(v_res_124_);
return v_r_125_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__0(lean_object* v_x_126_){
_start:
{
lean_inc(v_x_126_);
return v_x_126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__0___boxed(lean_object* v_x_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__0(v_x_127_);
lean_dec(v_x_127_);
return v_res_128_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__1(lean_object* v_v_129_){
_start:
{
uint8_t v___x_130_; 
v___x_130_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank(v_v_129_);
if (v___x_130_ == 0)
{
uint8_t v___x_131_; 
v___x_131_ = 1;
return v___x_131_;
}
else
{
uint8_t v___x_132_; 
v___x_132_ = 0;
return v___x_132_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__1___boxed(lean_object* v_v_133_){
_start:
{
uint8_t v_res_134_; lean_object* v_r_135_; 
v_res_134_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__1(v_v_133_);
v_r_135_ = lean_box(v_res_134_);
return v_r_135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3(lean_object* v_xs_158_, lean_object* v_toPure_159_, lean_object* v___f_160_, lean_object* v___f_161_, lean_object* v___f_162_, lean_object* v_ref_163_){
_start:
{
lean_object* v___x_182_; 
lean_inc(v_ref_163_);
v___x_182_ = l_Lean_Doc_RoleView_of(v_ref_163_);
if (lean_obj_tag(v___x_182_) == 1)
{
lean_object* v_val_183_; lean_object* v_brackets_184_; 
v_val_183_ = lean_ctor_get(v___x_182_, 0);
lean_inc(v_val_183_);
lean_dec_ref_known(v___x_182_, 1);
v_brackets_184_ = lean_ctor_get(v_val_183_, 5);
lean_inc(v_brackets_184_);
lean_dec(v_val_183_);
if (lean_obj_tag(v_brackets_184_) == 1)
{
lean_object* v_val_185_; lean_object* v_fst_186_; lean_object* v_snd_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; size_t v_sz_192_; size_t v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
lean_dec(v_ref_163_);
lean_dec_ref(v___f_161_);
lean_dec_ref(v___f_160_);
v_val_185_ = lean_ctor_get(v_brackets_184_, 0);
lean_inc(v_val_185_);
lean_dec_ref_known(v_brackets_184_, 1);
v_fst_186_ = lean_ctor_get(v_val_185_, 0);
lean_inc(v_fst_186_);
v_snd_187_ = lean_ctor_get(v_val_185_, 1);
lean_inc(v_snd_187_);
lean_dec(v_val_185_);
v___x_188_ = lean_unsigned_to_nat(1u);
v___x_189_ = lean_mk_empty_array_with_capacity(v___x_188_);
lean_inc_ref(v___x_189_);
v___x_190_ = lean_array_push(v___x_189_, v_fst_186_);
v___x_191_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__9));
v_sz_192_ = lean_array_size(v_xs_158_);
v___x_193_ = ((size_t)0ULL);
v___x_194_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_191_, v___f_162_, v_sz_192_, v___x_193_, v_xs_158_);
v___x_195_ = l_Array_append___redArg(v___x_190_, v___x_194_);
lean_dec(v___x_194_);
v___x_196_ = lean_array_push(v___x_189_, v_snd_187_);
v___x_197_ = l_Array_append___redArg(v___x_195_, v___x_196_);
lean_dec_ref(v___x_196_);
v___x_198_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__11));
v___x_199_ = lean_box(2);
v___x_200_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v___x_198_);
lean_ctor_set(v___x_200_, 2, v___x_197_);
v___x_201_ = lean_apply_2(v_toPure_159_, lean_box(0), v___x_200_);
return v___x_201_;
}
else
{
lean_dec(v_brackets_184_);
lean_dec_ref(v___f_162_);
goto v___jp_164_;
}
}
else
{
lean_dec(v___x_182_);
lean_dec_ref(v___f_162_);
goto v___jp_164_;
}
v___jp_164_:
{
lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; uint8_t v___x_168_; 
v___x_165_ = lean_unsigned_to_nat(0u);
v___x_166_ = lean_array_get_size(v_xs_158_);
v___x_167_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__9));
v___x_168_ = lean_nat_dec_lt(v___x_165_, v___x_166_);
if (v___x_168_ == 0)
{
lean_object* v___x_169_; 
lean_dec_ref(v___f_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v_xs_158_);
v___x_169_ = lean_apply_2(v_toPure_159_, lean_box(0), v_ref_163_);
return v___x_169_;
}
else
{
if (v___x_168_ == 0)
{
lean_object* v___x_170_; 
lean_dec_ref(v___f_161_);
lean_dec_ref(v___f_160_);
lean_dec_ref(v_xs_158_);
v___x_170_ = lean_apply_2(v_toPure_159_, lean_box(0), v_ref_163_);
return v___x_170_;
}
else
{
size_t v___x_171_; size_t v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
v___x_171_ = ((size_t)0ULL);
v___x_172_ = lean_usize_of_nat(v___x_166_);
lean_inc_ref(v_xs_158_);
v___x_173_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_167_, v___f_160_, v_xs_158_, v___x_171_, v___x_172_);
v___x_174_ = lean_unbox(v___x_173_);
lean_dec(v___x_173_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; 
lean_dec_ref(v___f_161_);
lean_dec_ref(v_xs_158_);
v___x_175_ = lean_apply_2(v_toPure_159_, lean_box(0), v_ref_163_);
return v___x_175_;
}
else
{
size_t v_sz_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
lean_dec(v_ref_163_);
v_sz_176_ = lean_array_size(v_xs_158_);
v___x_177_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_167_, v___f_161_, v_sz_176_, v___x_171_, v_xs_158_);
v___x_178_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__11));
v___x_179_ = lean_box(2);
v___x_180_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_180_, 0, v___x_179_);
lean_ctor_set(v___x_180_, 1, v___x_178_);
lean_ctor_set(v___x_180_, 2, v___x_177_);
v___x_181_ = lean_apply_2(v_toPure_159_, lean_box(0), v___x_180_);
return v___x_181_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg(lean_object* v_inst_204_, lean_object* v_inst_205_, lean_object* v_xs_206_){
_start:
{
lean_object* v_toApplicative_207_; lean_object* v_toBind_208_; lean_object* v_getRef_209_; lean_object* v_toPure_210_; lean_object* v___f_211_; lean_object* v___f_212_; lean_object* v___f_213_; lean_object* v___x_214_; 
v_toApplicative_207_ = lean_ctor_get(v_inst_204_, 0);
lean_inc_ref(v_toApplicative_207_);
v_toBind_208_ = lean_ctor_get(v_inst_204_, 1);
lean_inc(v_toBind_208_);
lean_dec_ref(v_inst_204_);
v_getRef_209_ = lean_ctor_get(v_inst_205_, 0);
lean_inc(v_getRef_209_);
lean_dec_ref(v_inst_205_);
v_toPure_210_ = lean_ctor_get(v_toApplicative_207_, 1);
lean_inc(v_toPure_210_);
lean_dec_ref(v_toApplicative_207_);
v___f_211_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___closed__0));
v___f_212_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___closed__1));
v___f_213_ = lean_alloc_closure((void*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3), 6, 5);
lean_closure_set(v___f_213_, 0, v_xs_206_);
lean_closure_set(v___f_213_, 1, v_toPure_210_);
lean_closure_set(v___f_213_, 2, v___f_212_);
lean_closure_set(v___f_213_, 3, v___f_211_);
lean_closure_set(v___f_213_, 4, v___f_211_);
v___x_214_ = lean_apply_4(v_toBind_208_, lean_box(0), lean_box(0), v_getRef_209_, v___f_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange(lean_object* v_m_215_, lean_object* v_inst_216_, lean_object* v_inst_217_, lean_object* v_xs_218_){
_start:
{
lean_object* v___x_219_; 
v___x_219_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg(v_inst_216_, v_inst_217_, v_xs_218_);
return v___x_219_;
}
}
static lean_object* _init_l_Lean_Doc_onlyCode___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_221_ = ((lean_object*)(l_Lean_Doc_onlyCode___redArg___lam__0___closed__0));
v___x_222_ = l_Lean_stringToMessageData(v___x_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg___lam__0(lean_object* v_inst_223_, lean_object* v_inst_224_, lean_object* v_____do__lift_225_){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = lean_obj_once(&l_Lean_Doc_onlyCode___redArg___lam__0___closed__1, &l_Lean_Doc_onlyCode___redArg___lam__0___closed__1_once, _init_l_Lean_Doc_onlyCode___redArg___lam__0___closed__1);
v___x_227_ = l_Lean_throwErrorAt___redArg(v_inst_223_, v_inst_224_, v_____do__lift_225_, v___x_226_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg___lam__1(lean_object* v_inst_228_, lean_object* v_toMonadRef_229_, lean_object* v_xs_230_, lean_object* v_toBind_231_, lean_object* v___f_232_, lean_object* v_toPure_233_, lean_object* v_codes_234_){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; uint8_t v___x_237_; 
v___x_235_ = lean_array_get_size(v_codes_234_);
v___x_236_ = lean_unsigned_to_nat(1u);
v___x_237_ = lean_nat_dec_eq(v___x_235_, v___x_236_);
if (v___x_237_ == 0)
{
lean_object* v___x_238_; lean_object* v___x_239_; 
lean_dec(v_toPure_233_);
v___x_238_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg(v_inst_228_, v_toMonadRef_229_, v_xs_230_);
v___x_239_ = lean_apply_4(v_toBind_231_, lean_box(0), lean_box(0), v___x_238_, v___f_232_);
return v___x_239_;
}
else
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
lean_dec(v___f_232_);
lean_dec(v_toBind_231_);
lean_dec_ref(v_xs_230_);
lean_dec_ref(v_toMonadRef_229_);
lean_dec_ref(v_inst_228_);
v___x_240_ = lean_unsigned_to_nat(0u);
v___x_241_ = lean_array_fget_borrowed(v_codes_234_, v___x_240_);
lean_inc(v___x_241_);
v___x_242_ = lean_apply_2(v_toPure_233_, lean_box(0), v___x_241_);
return v___x_242_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg___lam__1___boxed(lean_object* v_inst_243_, lean_object* v_toMonadRef_244_, lean_object* v_xs_245_, lean_object* v_toBind_246_, lean_object* v___f_247_, lean_object* v_toPure_248_, lean_object* v_codes_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l_Lean_Doc_onlyCode___redArg___lam__1(v_inst_243_, v_toMonadRef_244_, v_xs_245_, v_toBind_246_, v___f_247_, v_toPure_248_, v_codes_249_);
lean_dec_ref(v_codes_249_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg(lean_object* v_inst_251_, lean_object* v_inst_252_, lean_object* v_xs_253_){
_start:
{
lean_object* v_toApplicative_254_; lean_object* v_toBind_255_; lean_object* v_toMonadRef_256_; lean_object* v_toPure_257_; lean_object* v___f_258_; lean_object* v___x_259_; lean_object* v___f_260_; lean_object* v___x_261_; 
v_toApplicative_254_ = lean_ctor_get(v_inst_251_, 0);
v_toBind_255_ = lean_ctor_get(v_inst_251_, 1);
lean_inc_n(v_toBind_255_, 2);
v_toMonadRef_256_ = lean_ctor_get(v_inst_252_, 1);
lean_inc_ref(v_toMonadRef_256_);
v_toPure_257_ = lean_ctor_get(v_toApplicative_254_, 1);
lean_inc(v_toPure_257_);
lean_inc_ref(v_inst_252_);
lean_inc_ref_n(v_inst_251_, 2);
v___f_258_ = lean_alloc_closure((void*)(l_Lean_Doc_onlyCode___redArg___lam__0), 3, 2);
lean_closure_set(v___f_258_, 0, v_inst_251_);
lean_closure_set(v___f_258_, 1, v_inst_252_);
lean_inc_ref(v_xs_253_);
v___x_259_ = l_Lean_Doc_onlyCodes___redArg(v_inst_251_, v_inst_252_, v_xs_253_);
v___f_260_ = lean_alloc_closure((void*)(l_Lean_Doc_onlyCode___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_260_, 0, v_inst_251_);
lean_closure_set(v___f_260_, 1, v_toMonadRef_256_);
lean_closure_set(v___f_260_, 2, v_xs_253_);
lean_closure_set(v___f_260_, 3, v_toBind_255_);
lean_closure_set(v___f_260_, 4, v___f_258_);
lean_closure_set(v___f_260_, 5, v_toPure_257_);
v___x_261_ = lean_apply_4(v_toBind_255_, lean_box(0), lean_box(0), v___x_259_, v___f_260_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode(lean_object* v_m_262_, lean_object* v_inst_263_, lean_object* v_inst_264_, lean_object* v_xs_265_){
_start:
{
lean_object* v___x_266_; 
v___x_266_ = l_Lean_Doc_onlyCode___redArg(v_inst_263_, v_inst_264_, v_xs_265_);
return v___x_266_;
}
}
static lean_object* _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3(void){
_start:
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_270_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__2));
v___x_271_ = lean_unsigned_to_nat(14u);
v___x_272_ = lean_unsigned_to_nat(22u);
v___x_273_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__1));
v___x_274_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__0));
v___x_275_ = l_mkPanicMessageWithDecl(v___x_274_, v___x_273_, v___x_272_, v___x_271_, v___x_270_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(lean_object* v_inst_276_, lean_object* v_s_277_){
_start:
{
lean_object* v___y_279_; lean_object* v___y_280_; lean_object* v___x_292_; uint8_t v___x_293_; lean_object* v___y_295_; lean_object* v___x_300_; 
v___x_292_ = lean_unsigned_to_nat(0u);
v___x_293_ = 1;
v___x_300_ = l_Lean_Syntax_getPos_x3f(v_s_277_, v___x_293_);
if (lean_obj_tag(v___x_300_) == 0)
{
lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_301_ = lean_obj_once(&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3, &l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3_once, _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3);
v___x_302_ = l_panic___redArg(v___x_292_, v___x_301_);
v___y_295_ = v___x_302_;
goto v___jp_294_;
}
else
{
lean_object* v_val_303_; 
v_val_303_ = lean_ctor_get(v___x_300_, 0);
lean_inc(v_val_303_);
lean_dec_ref_known(v___x_300_, 1);
v___y_295_ = v_val_303_;
goto v___jp_294_;
}
v___jp_278_:
{
lean_object* v_toApplicative_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_290_; 
v_toApplicative_281_ = lean_ctor_get(v_inst_276_, 0);
v_isSharedCheck_290_ = !lean_is_exclusive(v_inst_276_);
if (v_isSharedCheck_290_ == 0)
{
lean_object* v_unused_291_; 
v_unused_291_ = lean_ctor_get(v_inst_276_, 1);
lean_dec(v_unused_291_);
v___x_283_ = v_inst_276_;
v_isShared_284_ = v_isSharedCheck_290_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_toApplicative_281_);
lean_dec(v_inst_276_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_290_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v_toPure_285_; lean_object* v___x_287_; 
v_toPure_285_ = lean_ctor_get(v_toApplicative_281_, 1);
lean_inc(v_toPure_285_);
lean_dec_ref(v_toApplicative_281_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 1, v___y_280_);
lean_ctor_set(v___x_283_, 0, v___y_279_);
v___x_287_ = v___x_283_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v___y_279_);
lean_ctor_set(v_reuseFailAlloc_289_, 1, v___y_280_);
v___x_287_ = v_reuseFailAlloc_289_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
lean_object* v___x_288_; 
v___x_288_ = lean_apply_2(v_toPure_285_, lean_box(0), v___x_287_);
return v___x_288_;
}
}
}
v___jp_294_:
{
lean_object* v___x_296_; 
v___x_296_ = l_Lean_Syntax_getTailPos_x3f(v_s_277_, v___x_293_);
if (lean_obj_tag(v___x_296_) == 0)
{
lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_297_ = lean_obj_once(&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3, &l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3_once, _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3);
v___x_298_ = l_panic___redArg(v___x_292_, v___x_297_);
v___y_279_ = v___y_295_;
v___y_280_ = v___x_298_;
goto v___jp_278_;
}
else
{
lean_object* v_val_299_; 
v_val_299_ = lean_ctor_get(v___x_296_, 0);
lean_inc(v_val_299_);
lean_dec_ref_known(v___x_296_, 1);
v___y_279_ = v___y_295_;
v___y_280_ = v_val_299_;
goto v___jp_278_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___boxed(lean_object* v_inst_304_, lean_object* v_s_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(v_inst_304_, v_s_305_);
lean_dec(v_s_305_);
return v_res_306_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange(lean_object* v_m_307_, lean_object* v_inst_308_, lean_object* v_inst_309_, lean_object* v_s_310_){
_start:
{
lean_object* v___x_311_; 
v___x_311_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(v_inst_308_, v_s_310_);
return v___x_311_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___boxed(lean_object* v_m_312_, lean_object* v_inst_313_, lean_object* v_inst_314_, lean_object* v_s_315_){
_start:
{
lean_object* v_res_316_; 
v_res_316_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange(v_m_312_, v_inst_313_, v_inst_314_, v_s_315_);
lean_dec(v_s_315_);
lean_dec(v_inst_314_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0(lean_object* v_env_318_, lean_object* v_contents_319_, lean_object* v_p_320_, lean_object* v_ictx_321_, lean_object* v_inst_322_, lean_object* v_inst_323_, lean_object* v_toPure_324_, lean_object* v_____do__lift_325_){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v_s_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; uint8_t v___x_335_; 
v___x_326_ = lean_box(0);
v___x_327_ = lean_box(0);
lean_inc_ref(v_env_318_);
v___x_328_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_328_, 0, v_env_318_);
lean_ctor_set(v___x_328_, 1, v_____do__lift_325_);
lean_ctor_set(v___x_328_, 2, v___x_326_);
lean_ctor_set(v___x_328_, 3, v___x_327_);
v___x_329_ = l_Lean_Parser_getTokenTable(v_env_318_);
lean_dec_ref(v_env_318_);
v___x_330_ = l_Lean_Parser_mkParserState(v_contents_319_);
lean_inc_ref(v_ictx_321_);
v_s_331_ = l_Lean_Parser_ParserFn_run(v_p_320_, v_ictx_321_, v___x_328_, v___x_329_, v___x_330_);
lean_inc_ref(v_s_331_);
v___x_332_ = l_Lean_Parser_ParserState_allErrors(v_s_331_);
v___x_333_ = lean_array_get_size(v___x_332_);
lean_dec_ref(v___x_332_);
v___x_334_ = lean_unsigned_to_nat(0u);
v___x_335_ = lean_nat_dec_eq(v___x_333_, v___x_334_);
if (v___x_335_ == 0)
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
lean_dec(v_toPure_324_);
v___x_336_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_321_, v_s_331_);
v___x_337_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
v___x_338_ = l_Lean_MessageData_ofFormat(v___x_337_);
v___x_339_ = l_Lean_throwError___redArg(v_inst_322_, v_inst_323_, v___x_338_);
return v___x_339_;
}
else
{
lean_object* v_stxStack_340_; lean_object* v_pos_341_; uint8_t v___x_342_; 
v_stxStack_340_ = lean_ctor_get(v_s_331_, 0);
v_pos_341_ = lean_ctor_get(v_s_331_, 2);
v___x_342_ = l_Lean_Parser_InputContext_atEnd(v_ictx_321_, v_pos_341_);
if (v___x_342_ == 0)
{
lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; 
lean_dec(v_toPure_324_);
v___x_343_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_344_ = l_Lean_Parser_ParserState_mkError(v_s_331_, v___x_343_);
v___x_345_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_321_, v___x_344_);
v___x_346_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_346_, 0, v___x_345_);
v___x_347_ = l_Lean_MessageData_ofFormat(v___x_346_);
v___x_348_ = l_Lean_throwError___redArg(v_inst_322_, v_inst_323_, v___x_347_);
return v___x_348_;
}
else
{
lean_object* v___x_349_; lean_object* v___x_350_; 
lean_inc_ref(v_stxStack_340_);
lean_dec_ref(v_s_331_);
lean_dec_ref(v_inst_323_);
lean_dec_ref(v_inst_322_);
lean_dec_ref(v_ictx_321_);
v___x_349_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_340_);
lean_dec_ref(v_stxStack_340_);
v___x_350_ = lean_apply_2(v_toPure_324_, lean_box(0), v___x_349_);
return v___x_350_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___boxed(lean_object* v_env_351_, lean_object* v_contents_352_, lean_object* v_p_353_, lean_object* v_ictx_354_, lean_object* v_inst_355_, lean_object* v_inst_356_, lean_object* v_toPure_357_, lean_object* v_____do__lift_358_){
_start:
{
lean_object* v_res_359_; 
v_res_359_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0(v_env_351_, v_contents_352_, v_p_353_, v_ictx_354_, v_inst_355_, v_inst_356_, v_toPure_357_, v_____do__lift_358_);
lean_dec_ref(v_contents_352_);
return v_res_359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__1(lean_object* v_inst_360_, lean_object* v_contents_361_, lean_object* v_env_362_, lean_object* v_p_363_, lean_object* v_inst_364_, lean_object* v_inst_365_, lean_object* v_toPure_366_, lean_object* v_toBind_367_, lean_object* v_____do__lift_368_){
_start:
{
lean_object* v_getOptions_369_; lean_object* v___x_370_; uint8_t v___x_371_; lean_object* v_ictx_372_; lean_object* v___f_373_; lean_object* v___x_374_; 
v_getOptions_369_ = lean_ctor_get(v_inst_360_, 0);
lean_inc(v_getOptions_369_);
lean_dec_ref(v_inst_360_);
v___x_370_ = lean_string_utf8_byte_size(v_contents_361_);
v___x_371_ = 1;
lean_inc_ref(v_contents_361_);
v_ictx_372_ = l_Lean_Parser_mkInputContext___redArg(v_contents_361_, v_____do__lift_368_, v___x_371_, v___x_370_);
v___f_373_ = lean_alloc_closure((void*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_373_, 0, v_env_362_);
lean_closure_set(v___f_373_, 1, v_contents_361_);
lean_closure_set(v___f_373_, 2, v_p_363_);
lean_closure_set(v___f_373_, 3, v_ictx_372_);
lean_closure_set(v___f_373_, 4, v_inst_364_);
lean_closure_set(v___f_373_, 5, v_inst_365_);
lean_closure_set(v___f_373_, 6, v_toPure_366_);
v___x_374_ = lean_apply_4(v_toBind_367_, lean_box(0), lean_box(0), v_getOptions_369_, v___f_373_);
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__2(lean_object* v_inst_375_, lean_object* v_inst_376_, lean_object* v_contents_377_, lean_object* v_p_378_, lean_object* v_inst_379_, lean_object* v_inst_380_, lean_object* v_toPure_381_, lean_object* v_toBind_382_, lean_object* v_env_383_){
_start:
{
lean_object* v_getFileName_384_; lean_object* v___f_385_; lean_object* v___x_386_; 
v_getFileName_384_ = lean_ctor_get(v_inst_375_, 2);
lean_inc(v_getFileName_384_);
lean_dec_ref(v_inst_375_);
lean_inc(v_toBind_382_);
v___f_385_ = lean_alloc_closure((void*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__1), 9, 8);
lean_closure_set(v___f_385_, 0, v_inst_376_);
lean_closure_set(v___f_385_, 1, v_contents_377_);
lean_closure_set(v___f_385_, 2, v_env_383_);
lean_closure_set(v___f_385_, 3, v_p_378_);
lean_closure_set(v___f_385_, 4, v_inst_379_);
lean_closure_set(v___f_385_, 5, v_inst_380_);
lean_closure_set(v___f_385_, 6, v_toPure_381_);
lean_closure_set(v___f_385_, 7, v_toBind_382_);
v___x_386_ = lean_apply_4(v_toBind_382_, lean_box(0), lean_box(0), v_getFileName_384_, v___f_385_);
return v___x_386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg(lean_object* v_inst_387_, lean_object* v_inst_388_, lean_object* v_inst_389_, lean_object* v_inst_390_, lean_object* v_inst_391_, lean_object* v_p_392_, lean_object* v_contents_393_){
_start:
{
lean_object* v_toApplicative_394_; lean_object* v_toBind_395_; lean_object* v_getEnv_396_; lean_object* v_toPure_397_; lean_object* v___f_398_; lean_object* v___x_399_; 
v_toApplicative_394_ = lean_ctor_get(v_inst_387_, 0);
v_toBind_395_ = lean_ctor_get(v_inst_387_, 1);
lean_inc_n(v_toBind_395_, 2);
v_getEnv_396_ = lean_ctor_get(v_inst_388_, 0);
lean_inc(v_getEnv_396_);
lean_dec_ref(v_inst_388_);
v_toPure_397_ = lean_ctor_get(v_toApplicative_394_, 1);
lean_inc(v_toPure_397_);
v___f_398_ = lean_alloc_closure((void*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__2), 9, 8);
lean_closure_set(v___f_398_, 0, v_inst_390_);
lean_closure_set(v___f_398_, 1, v_inst_391_);
lean_closure_set(v___f_398_, 2, v_contents_393_);
lean_closure_set(v___f_398_, 3, v_p_392_);
lean_closure_set(v___f_398_, 4, v_inst_387_);
lean_closure_set(v___f_398_, 5, v_inst_389_);
lean_closure_set(v___f_398_, 6, v_toPure_397_);
lean_closure_set(v___f_398_, 7, v_toBind_395_);
v___x_399_ = lean_apply_4(v_toBind_395_, lean_box(0), lean_box(0), v_getEnv_396_, v___f_398_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents(lean_object* v_m_400_, lean_object* v_inst_401_, lean_object* v_inst_402_, lean_object* v_inst_403_, lean_object* v_inst_404_, lean_object* v_inst_405_, lean_object* v_p_406_, lean_object* v_contents_407_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg(v_inst_401_, v_inst_402_, v_inst_403_, v_inst_404_, v_inst_405_, v_p_406_, v_contents_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__0(lean_object* v_env_409_, lean_object* v_p_410_, lean_object* v_ictx_411_, lean_object* v_s_412_, lean_object* v_inst_413_, lean_object* v_inst_414_, lean_object* v_toPure_415_, lean_object* v_____do__lift_416_){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v_s_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; uint8_t v___x_425_; 
v___x_417_ = lean_box(0);
v___x_418_ = lean_box(0);
lean_inc_ref(v_env_409_);
v___x_419_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_419_, 0, v_env_409_);
lean_ctor_set(v___x_419_, 1, v_____do__lift_416_);
lean_ctor_set(v___x_419_, 2, v___x_417_);
lean_ctor_set(v___x_419_, 3, v___x_418_);
v___x_420_ = l_Lean_Parser_getTokenTable(v_env_409_);
lean_dec_ref(v_env_409_);
lean_inc_ref(v_ictx_411_);
v_s_421_ = l_Lean_Parser_ParserFn_run(v_p_410_, v_ictx_411_, v___x_419_, v___x_420_, v_s_412_);
lean_inc_ref(v_s_421_);
v___x_422_ = l_Lean_Parser_ParserState_allErrors(v_s_421_);
v___x_423_ = lean_array_get_size(v___x_422_);
lean_dec_ref(v___x_422_);
v___x_424_ = lean_unsigned_to_nat(0u);
v___x_425_ = lean_nat_dec_eq(v___x_423_, v___x_424_);
if (v___x_425_ == 0)
{
lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
lean_dec(v_toPure_415_);
v___x_426_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_411_, v_s_421_);
v___x_427_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
v___x_428_ = l_Lean_MessageData_ofFormat(v___x_427_);
v___x_429_ = l_Lean_throwError___redArg(v_inst_413_, v_inst_414_, v___x_428_);
return v___x_429_;
}
else
{
lean_object* v_stxStack_430_; lean_object* v_pos_431_; uint8_t v___x_432_; 
v_stxStack_430_ = lean_ctor_get(v_s_421_, 0);
v_pos_431_ = lean_ctor_get(v_s_421_, 2);
v___x_432_ = l_Lean_Parser_InputContext_atEnd(v_ictx_411_, v_pos_431_);
if (v___x_432_ == 0)
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
lean_dec(v_toPure_415_);
v___x_433_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_434_ = l_Lean_Parser_ParserState_mkError(v_s_421_, v___x_433_);
v___x_435_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_411_, v___x_434_);
v___x_436_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
v___x_437_ = l_Lean_MessageData_ofFormat(v___x_436_);
v___x_438_ = l_Lean_throwError___redArg(v_inst_413_, v_inst_414_, v___x_437_);
return v___x_438_;
}
else
{
lean_object* v___x_439_; lean_object* v___x_440_; 
lean_inc_ref(v_stxStack_430_);
lean_dec_ref(v_s_421_);
lean_dec_ref(v_inst_414_);
lean_dec_ref(v_inst_413_);
lean_dec_ref(v_ictx_411_);
v___x_439_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_430_);
lean_dec_ref(v_stxStack_430_);
v___x_440_ = lean_apply_2(v_toPure_415_, lean_box(0), v___x_439_);
return v___x_440_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__1(lean_object* v_inst_441_, lean_object* v_source_442_, uint8_t v___x_443_, lean_object* v___y_444_, lean_object* v_start_445_, lean_object* v_env_446_, lean_object* v_p_447_, lean_object* v_inst_448_, lean_object* v_inst_449_, lean_object* v_toPure_450_, lean_object* v_toBind_451_, lean_object* v_____do__lift_452_){
_start:
{
lean_object* v_getOptions_453_; lean_object* v_ictx_454_; lean_object* v___x_455_; lean_object* v_s_456_; lean_object* v___f_457_; lean_object* v___x_458_; 
v_getOptions_453_ = lean_ctor_get(v_inst_441_, 0);
lean_inc(v_getOptions_453_);
lean_dec_ref(v_inst_441_);
lean_inc_ref(v_source_442_);
v_ictx_454_ = l_Lean_Parser_mkInputContext___redArg(v_source_442_, v_____do__lift_452_, v___x_443_, v___y_444_);
v___x_455_ = l_Lean_Parser_mkParserState(v_source_442_);
lean_dec_ref(v_source_442_);
v_s_456_ = l_Lean_Parser_ParserState_setPos(v___x_455_, v_start_445_);
v___f_457_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent___redArg___lam__0), 8, 7);
lean_closure_set(v___f_457_, 0, v_env_446_);
lean_closure_set(v___f_457_, 1, v_p_447_);
lean_closure_set(v___f_457_, 2, v_ictx_454_);
lean_closure_set(v___f_457_, 3, v_s_456_);
lean_closure_set(v___f_457_, 4, v_inst_448_);
lean_closure_set(v___f_457_, 5, v_inst_449_);
lean_closure_set(v___f_457_, 6, v_toPure_450_);
v___x_458_ = lean_apply_4(v_toBind_451_, lean_box(0), lean_box(0), v_getOptions_453_, v___f_457_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__1___boxed(lean_object* v_inst_459_, lean_object* v_source_460_, lean_object* v___x_461_, lean_object* v___y_462_, lean_object* v_start_463_, lean_object* v_env_464_, lean_object* v_p_465_, lean_object* v_inst_466_, lean_object* v_inst_467_, lean_object* v_toPure_468_, lean_object* v_toBind_469_, lean_object* v_____do__lift_470_){
_start:
{
uint8_t v___x_363__boxed_471_; lean_object* v_res_472_; 
v___x_363__boxed_471_ = lean_unbox(v___x_461_);
v_res_472_ = l_Lean_Doc_parseContent___redArg___lam__1(v_inst_459_, v_source_460_, v___x_363__boxed_471_, v___y_462_, v_start_463_, v_env_464_, v_p_465_, v_inst_466_, v_inst_467_, v_toPure_468_, v_toBind_469_, v_____do__lift_470_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__2(lean_object* v_text_473_, lean_object* v_inst_474_, lean_object* v_inst_475_, uint8_t v___x_476_, lean_object* v_env_477_, lean_object* v_p_478_, lean_object* v_inst_479_, lean_object* v_inst_480_, lean_object* v_toPure_481_, lean_object* v_toBind_482_, lean_object* v_____x_483_){
_start:
{
lean_object* v_start_484_; lean_object* v_stop_485_; lean_object* v_source_486_; lean_object* v___y_488_; lean_object* v___x_493_; uint8_t v___x_494_; 
v_start_484_ = lean_ctor_get(v_____x_483_, 0);
lean_inc(v_start_484_);
v_stop_485_ = lean_ctor_get(v_____x_483_, 1);
lean_inc(v_stop_485_);
lean_dec_ref(v_____x_483_);
v_source_486_ = lean_ctor_get(v_text_473_, 0);
lean_inc_ref(v_source_486_);
lean_dec_ref(v_text_473_);
v___x_493_ = lean_string_utf8_byte_size(v_source_486_);
v___x_494_ = lean_nat_dec_le(v_stop_485_, v___x_493_);
if (v___x_494_ == 0)
{
lean_dec(v_stop_485_);
v___y_488_ = v___x_493_;
goto v___jp_487_;
}
else
{
v___y_488_ = v_stop_485_;
goto v___jp_487_;
}
v___jp_487_:
{
lean_object* v_getFileName_489_; lean_object* v___x_490_; lean_object* v___f_491_; lean_object* v___x_492_; 
v_getFileName_489_ = lean_ctor_get(v_inst_474_, 2);
lean_inc(v_getFileName_489_);
lean_dec_ref(v_inst_474_);
v___x_490_ = lean_box(v___x_476_);
lean_inc(v_toBind_482_);
v___f_491_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent___redArg___lam__1___boxed), 12, 11);
lean_closure_set(v___f_491_, 0, v_inst_475_);
lean_closure_set(v___f_491_, 1, v_source_486_);
lean_closure_set(v___f_491_, 2, v___x_490_);
lean_closure_set(v___f_491_, 3, v___y_488_);
lean_closure_set(v___f_491_, 4, v_start_484_);
lean_closure_set(v___f_491_, 5, v_env_477_);
lean_closure_set(v___f_491_, 6, v_p_478_);
lean_closure_set(v___f_491_, 7, v_inst_479_);
lean_closure_set(v___f_491_, 8, v_inst_480_);
lean_closure_set(v___f_491_, 9, v_toPure_481_);
lean_closure_set(v___f_491_, 10, v_toBind_482_);
v___x_492_ = lean_apply_4(v_toBind_482_, lean_box(0), lean_box(0), v_getFileName_489_, v___f_491_);
return v___x_492_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__2___boxed(lean_object* v_text_495_, lean_object* v_inst_496_, lean_object* v_inst_497_, lean_object* v___x_498_, lean_object* v_env_499_, lean_object* v_p_500_, lean_object* v_inst_501_, lean_object* v_inst_502_, lean_object* v_toPure_503_, lean_object* v_toBind_504_, lean_object* v_____x_505_){
_start:
{
uint8_t v___x_391__boxed_506_; lean_object* v_res_507_; 
v___x_391__boxed_506_ = lean_unbox(v___x_498_);
v_res_507_ = l_Lean_Doc_parseContent___redArg___lam__2(v_text_495_, v_inst_496_, v_inst_497_, v___x_391__boxed_506_, v_env_499_, v_p_500_, v_inst_501_, v_inst_502_, v_toPure_503_, v_toBind_504_, v_____x_505_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__3(lean_object* v_text_508_, lean_object* v_inst_509_, lean_object* v_inst_510_, uint8_t v___x_511_, lean_object* v_p_512_, lean_object* v_inst_513_, lean_object* v_inst_514_, lean_object* v_toPure_515_, lean_object* v_toBind_516_, lean_object* v_tok_517_, lean_object* v_env_518_){
_start:
{
lean_object* v___x_519_; lean_object* v___f_520_; lean_object* v___x_521_; lean_object* v___x_522_; 
v___x_519_ = lean_box(v___x_511_);
lean_inc(v_toBind_516_);
lean_inc_ref(v_inst_513_);
v___f_520_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent___redArg___lam__2___boxed), 11, 10);
lean_closure_set(v___f_520_, 0, v_text_508_);
lean_closure_set(v___f_520_, 1, v_inst_509_);
lean_closure_set(v___f_520_, 2, v_inst_510_);
lean_closure_set(v___f_520_, 3, v___x_519_);
lean_closure_set(v___f_520_, 4, v_env_518_);
lean_closure_set(v___f_520_, 5, v_p_512_);
lean_closure_set(v___f_520_, 6, v_inst_513_);
lean_closure_set(v___f_520_, 7, v_inst_514_);
lean_closure_set(v___f_520_, 8, v_toPure_515_);
lean_closure_set(v___f_520_, 9, v_toBind_516_);
v___x_521_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(v_inst_513_, v_tok_517_);
v___x_522_ = lean_apply_4(v_toBind_516_, lean_box(0), lean_box(0), v___x_521_, v___f_520_);
return v___x_522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__3___boxed(lean_object* v_text_523_, lean_object* v_inst_524_, lean_object* v_inst_525_, lean_object* v___x_526_, lean_object* v_p_527_, lean_object* v_inst_528_, lean_object* v_inst_529_, lean_object* v_toPure_530_, lean_object* v_toBind_531_, lean_object* v_tok_532_, lean_object* v_env_533_){
_start:
{
uint8_t v___x_427__boxed_534_; lean_object* v_res_535_; 
v___x_427__boxed_534_ = lean_unbox(v___x_526_);
v_res_535_ = l_Lean_Doc_parseContent___redArg___lam__3(v_text_523_, v_inst_524_, v_inst_525_, v___x_427__boxed_534_, v_p_527_, v_inst_528_, v_inst_529_, v_toPure_530_, v_toBind_531_, v_tok_532_, v_env_533_);
lean_dec(v_tok_532_);
return v_res_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__4(lean_object* v_inst_536_, lean_object* v_inst_537_, lean_object* v_inst_538_, uint8_t v___x_539_, lean_object* v_p_540_, lean_object* v_inst_541_, lean_object* v_inst_542_, lean_object* v_toPure_543_, lean_object* v_toBind_544_, lean_object* v_tok_545_, lean_object* v_text_546_){
_start:
{
lean_object* v_getEnv_547_; lean_object* v___x_548_; lean_object* v___f_549_; lean_object* v___x_550_; 
v_getEnv_547_ = lean_ctor_get(v_inst_536_, 0);
lean_inc(v_getEnv_547_);
lean_dec_ref(v_inst_536_);
v___x_548_ = lean_box(v___x_539_);
lean_inc(v_toBind_544_);
v___f_549_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent___redArg___lam__3___boxed), 11, 10);
lean_closure_set(v___f_549_, 0, v_text_546_);
lean_closure_set(v___f_549_, 1, v_inst_537_);
lean_closure_set(v___f_549_, 2, v_inst_538_);
lean_closure_set(v___f_549_, 3, v___x_548_);
lean_closure_set(v___f_549_, 4, v_p_540_);
lean_closure_set(v___f_549_, 5, v_inst_541_);
lean_closure_set(v___f_549_, 6, v_inst_542_);
lean_closure_set(v___f_549_, 7, v_toPure_543_);
lean_closure_set(v___f_549_, 8, v_toBind_544_);
lean_closure_set(v___f_549_, 9, v_tok_545_);
v___x_550_ = lean_apply_4(v_toBind_544_, lean_box(0), lean_box(0), v_getEnv_547_, v___f_549_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__4___boxed(lean_object* v_inst_551_, lean_object* v_inst_552_, lean_object* v_inst_553_, lean_object* v___x_554_, lean_object* v_p_555_, lean_object* v_inst_556_, lean_object* v_inst_557_, lean_object* v_toPure_558_, lean_object* v_toBind_559_, lean_object* v_tok_560_, lean_object* v_text_561_){
_start:
{
uint8_t v___x_451__boxed_562_; lean_object* v_res_563_; 
v___x_451__boxed_562_ = lean_unbox(v___x_554_);
v_res_563_ = l_Lean_Doc_parseContent___redArg___lam__4(v_inst_551_, v_inst_552_, v_inst_553_, v___x_451__boxed_562_, v_p_555_, v_inst_556_, v_inst_557_, v_toPure_558_, v_toBind_559_, v_tok_560_, v_text_561_);
return v_res_563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg(lean_object* v_inst_564_, lean_object* v_inst_565_, lean_object* v_inst_566_, lean_object* v_inst_567_, lean_object* v_inst_568_, lean_object* v_inst_569_, lean_object* v_p_570_, lean_object* v_tok_571_, lean_object* v_contents_572_){
_start:
{
uint8_t v___x_573_; uint8_t v___y_575_; lean_object* v___x_583_; 
v___x_573_ = 1;
v___x_583_ = l_Lean_Syntax_getPos_x3f(v_tok_571_, v___x_573_);
if (lean_obj_tag(v___x_583_) == 0)
{
v___y_575_ = v___x_573_;
goto v___jp_574_;
}
else
{
uint8_t v___x_584_; 
lean_dec_ref_known(v___x_583_, 1);
v___x_584_ = 0;
v___y_575_ = v___x_584_;
goto v___jp_574_;
}
v___jp_574_:
{
if (v___y_575_ == 0)
{
lean_object* v_toApplicative_576_; lean_object* v_toBind_577_; lean_object* v_toPure_578_; lean_object* v___x_579_; lean_object* v___f_580_; lean_object* v___x_581_; 
v_toApplicative_576_ = lean_ctor_get(v_inst_564_, 0);
lean_dec_ref(v_contents_572_);
v_toBind_577_ = lean_ctor_get(v_inst_564_, 1);
lean_inc_n(v_toBind_577_, 2);
v_toPure_578_ = lean_ctor_get(v_toApplicative_576_, 1);
lean_inc(v_toPure_578_);
v___x_579_ = lean_box(v___x_573_);
v___f_580_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent___redArg___lam__4___boxed), 11, 10);
lean_closure_set(v___f_580_, 0, v_inst_566_);
lean_closure_set(v___f_580_, 1, v_inst_568_);
lean_closure_set(v___f_580_, 2, v_inst_569_);
lean_closure_set(v___f_580_, 3, v___x_579_);
lean_closure_set(v___f_580_, 4, v_p_570_);
lean_closure_set(v___f_580_, 5, v_inst_564_);
lean_closure_set(v___f_580_, 6, v_inst_567_);
lean_closure_set(v___f_580_, 7, v_toPure_578_);
lean_closure_set(v___f_580_, 8, v_toBind_577_);
lean_closure_set(v___f_580_, 9, v_tok_571_);
v___x_581_ = lean_apply_4(v_toBind_577_, lean_box(0), lean_box(0), v_inst_565_, v___f_580_);
return v___x_581_;
}
else
{
lean_object* v___x_582_; 
lean_dec(v_tok_571_);
lean_dec(v_inst_565_);
v___x_582_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg(v_inst_564_, v_inst_566_, v_inst_567_, v_inst_568_, v_inst_569_, v_p_570_, v_contents_572_);
return v___x_582_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent(lean_object* v_m_585_, lean_object* v_inst_586_, lean_object* v_inst_587_, lean_object* v_inst_588_, lean_object* v_inst_589_, lean_object* v_inst_590_, lean_object* v_inst_591_, lean_object* v_p_592_, lean_object* v_tok_593_, lean_object* v_contents_594_){
_start:
{
lean_object* v___x_595_; 
v___x_595_ = l_Lean_Doc_parseContent___redArg(v_inst_586_, v_inst_587_, v_inst_588_, v_inst_589_, v_inst_590_, v_inst_591_, v_p_592_, v_tok_593_, v_contents_594_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg(lean_object* v_str_596_, lean_object* v_a_597_){
_start:
{
lean_object* v_fst_598_; lean_object* v_snd_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_614_; 
v_fst_598_ = lean_ctor_get(v_a_597_, 0);
v_snd_599_ = lean_ctor_get(v_a_597_, 1);
v_isSharedCheck_614_ = !lean_is_exclusive(v_a_597_);
if (v_isSharedCheck_614_ == 0)
{
v___x_601_ = v_a_597_;
v_isShared_602_ = v_isSharedCheck_614_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_snd_599_);
lean_inc(v_fst_598_);
lean_dec(v_a_597_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_614_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_603_ = lean_unsigned_to_nat(1u);
v___x_604_ = lean_nat_dec_le(v___x_603_, v_fst_598_);
if (v___x_604_ == 0)
{
lean_object* v___x_606_; 
if (v_isShared_602_ == 0)
{
v___x_606_ = v___x_601_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_fst_598_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v_snd_599_);
v___x_606_ = v_reuseFailAlloc_607_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
return v___x_606_;
}
}
else
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_611_; 
v___x_608_ = lean_string_utf8_prev(v_str_596_, v_fst_598_);
lean_dec(v_fst_598_);
v___x_609_ = lean_nat_add(v_snd_599_, v___x_603_);
lean_dec(v_snd_599_);
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 1, v___x_609_);
lean_ctor_set(v___x_601_, 0, v___x_608_);
v___x_611_ = v___x_601_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_613_, 1, v___x_609_);
v___x_611_ = v_reuseFailAlloc_613_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
v_a_597_ = v___x_611_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg___boxed(lean_object* v_str_615_, lean_object* v_a_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg(v_str_615_, v_a_616_);
lean_dec_ref(v_str_615_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex(lean_object* v_str_618_, lean_object* v_p_619_){
_start:
{
lean_object* v_n_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v_snd_623_; 
v_n_620_ = lean_unsigned_to_nat(0u);
v___x_621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_621_, 0, v_p_619_);
lean_ctor_set(v___x_621_, 1, v_n_620_);
v___x_622_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg(v_str_618_, v___x_621_);
v_snd_623_ = lean_ctor_get(v___x_622_, 1);
lean_inc(v_snd_623_);
lean_dec_ref(v___x_622_);
return v_snd_623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex___boxed(lean_object* v_str_624_, lean_object* v_p_625_){
_start:
{
lean_object* v_res_626_; 
v_res_626_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex(v_str_624_, v_p_625_);
lean_dec_ref(v_str_624_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0(lean_object* v_str_627_, lean_object* v_inst_628_, lean_object* v_a_629_){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg(v_str_627_, v_a_629_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___boxed(lean_object* v_str_631_, lean_object* v_inst_632_, lean_object* v_a_633_){
_start:
{
lean_object* v_res_634_; 
v_res_634_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0(v_str_631_, v_inst_632_, v_a_633_);
lean_dec_ref(v_str_631_);
return v_res_634_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg(lean_object* v_str_635_, lean_object* v_p_636_, lean_object* v_j_637_, lean_object* v_a_638_){
_start:
{
lean_object* v_zero_639_; uint8_t v_isZero_640_; 
v_zero_639_ = lean_unsigned_to_nat(0u);
v_isZero_640_ = lean_nat_dec_eq(v_j_637_, v_zero_639_);
if (v_isZero_640_ == 1)
{
lean_dec(v_j_637_);
return v_a_638_;
}
else
{
lean_object* v_one_641_; lean_object* v_n_642_; lean_object* v___x_643_; 
lean_dec(v_a_638_);
v_one_641_ = lean_unsigned_to_nat(1u);
v_n_642_ = lean_nat_sub(v_j_637_, v_one_641_);
lean_dec(v_j_637_);
v___x_643_ = lean_string_utf8_next(v_str_635_, v_p_636_);
v_j_637_ = v_n_642_;
v_a_638_ = v___x_643_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg___boxed(lean_object* v_str_645_, lean_object* v_p_646_, lean_object* v_j_647_, lean_object* v_a_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg(v_str_645_, v_p_646_, v_j_647_, v_a_648_);
lean_dec(v_p_646_);
lean_dec_ref(v_str_645_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn(lean_object* v_str_650_, lean_object* v_n_651_, lean_object* v_p_652_){
_start:
{
lean_object* v___x_653_; 
lean_inc(v_p_652_);
v___x_653_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg(v_str_650_, v_p_652_, v_n_651_, v_p_652_);
lean_dec(v_p_652_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn___boxed(lean_object* v_str_654_, lean_object* v_n_655_, lean_object* v_p_656_){
_start:
{
lean_object* v_res_657_; 
v_res_657_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn(v_str_654_, v_n_655_, v_p_656_);
lean_dec_ref(v_str_654_);
return v_res_657_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0(lean_object* v_str_658_, lean_object* v_p_659_, lean_object* v_n_660_, lean_object* v_j_661_, lean_object* v_a_662_, lean_object* v_a_663_){
_start:
{
lean_object* v___x_664_; 
v___x_664_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg(v_str_658_, v_p_659_, v_j_661_, v_a_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___boxed(lean_object* v_str_665_, lean_object* v_p_666_, lean_object* v_n_667_, lean_object* v_j_668_, lean_object* v_a_669_, lean_object* v_a_670_){
_start:
{
lean_object* v_res_671_; 
v_res_671_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0(v_str_665_, v_p_666_, v_n_667_, v_j_668_, v_a_669_, v_a_670_);
lean_dec(v_n_667_);
lean_dec(v_p_666_);
lean_dec_ref(v_str_665_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(lean_object* v_text_672_, lean_object* v_posOfStr_673_, lean_object* v_str_674_, lean_object* v_posInStr_675_){
_start:
{
lean_object* v_source_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
v_source_676_ = lean_ctor_get(v_text_672_, 0);
v___x_677_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex(v_str_674_, v_posInStr_675_);
lean_inc(v_posOfStr_673_);
v___x_678_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg(v_source_676_, v_posOfStr_673_, v___x_677_, v_posOfStr_673_);
lean_dec(v_posOfStr_673_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition___boxed(lean_object* v_text_679_, lean_object* v_posOfStr_680_, lean_object* v_str_681_, lean_object* v_posInStr_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_679_, v_posOfStr_680_, v_str_681_, v_posInStr_682_);
lean_dec_ref(v_str_681_);
lean_dec_ref(v_text_679_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo(lean_object* v_text_684_, lean_object* v_posOfStr_685_, lean_object* v_str_686_, lean_object* v_a_687_){
_start:
{
switch(lean_obj_tag(v_a_687_))
{
case 0:
{
lean_object* v_pos_688_; lean_object* v_endPos_689_; lean_object* v___x_690_; lean_object* v___x_691_; uint8_t v___x_692_; lean_object* v___x_693_; 
v_pos_688_ = lean_ctor_get(v_a_687_, 1);
lean_inc(v_pos_688_);
v_endPos_689_ = lean_ctor_get(v_a_687_, 3);
lean_inc(v_endPos_689_);
lean_dec_ref_known(v_a_687_, 4);
lean_inc(v_posOfStr_685_);
v___x_690_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_684_, v_posOfStr_685_, v_str_686_, v_pos_688_);
v___x_691_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_684_, v_posOfStr_685_, v_str_686_, v_endPos_689_);
v___x_692_ = 1;
v___x_693_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_693_, 0, v___x_690_);
lean_ctor_set(v___x_693_, 1, v___x_691_);
lean_ctor_set_uint8(v___x_693_, sizeof(void*)*2, v___x_692_);
return v___x_693_;
}
case 1:
{
lean_object* v_pos_694_; lean_object* v_endPos_695_; uint8_t v_canonical_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_705_; 
v_pos_694_ = lean_ctor_get(v_a_687_, 0);
v_endPos_695_ = lean_ctor_get(v_a_687_, 1);
v_canonical_696_ = lean_ctor_get_uint8(v_a_687_, sizeof(void*)*2);
v_isSharedCheck_705_ = !lean_is_exclusive(v_a_687_);
if (v_isSharedCheck_705_ == 0)
{
v___x_698_ = v_a_687_;
v_isShared_699_ = v_isSharedCheck_705_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_endPos_695_);
lean_inc(v_pos_694_);
lean_dec(v_a_687_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_705_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_703_; 
lean_inc(v_posOfStr_685_);
v___x_700_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_684_, v_posOfStr_685_, v_str_686_, v_pos_694_);
v___x_701_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_684_, v_posOfStr_685_, v_str_686_, v_endPos_695_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 1, v___x_701_);
lean_ctor_set(v___x_698_, 0, v___x_700_);
v___x_703_ = v___x_698_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v___x_700_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v___x_701_);
lean_ctor_set_uint8(v_reuseFailAlloc_704_, sizeof(void*)*2, v_canonical_696_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
}
default: 
{
lean_dec(v_posOfStr_685_);
return v_a_687_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo___boxed(lean_object* v_text_706_, lean_object* v_posOfStr_707_, lean_object* v_str_708_, lean_object* v_a_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo(v_text_706_, v_posOfStr_707_, v_str_708_, v_a_709_);
lean_dec_ref(v_str_708_);
lean_dec_ref(v_text_706_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(lean_object* v_text_711_, lean_object* v_posOfStr_712_, lean_object* v_str_713_, lean_object* v_a_714_){
_start:
{
switch(lean_obj_tag(v_a_714_))
{
case 0:
{
lean_dec(v_posOfStr_712_);
return v_a_714_;
}
case 1:
{
lean_object* v_info_715_; lean_object* v_kind_716_; lean_object* v_args_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_728_; 
v_info_715_ = lean_ctor_get(v_a_714_, 0);
v_kind_716_ = lean_ctor_get(v_a_714_, 1);
v_args_717_ = lean_ctor_get(v_a_714_, 2);
v_isSharedCheck_728_ = !lean_is_exclusive(v_a_714_);
if (v_isSharedCheck_728_ == 0)
{
v___x_719_ = v_a_714_;
v_isShared_720_ = v_isSharedCheck_728_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_args_717_);
lean_inc(v_kind_716_);
lean_inc(v_info_715_);
lean_dec(v_a_714_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_728_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_721_; size_t v_sz_722_; size_t v___x_723_; lean_object* v___x_724_; lean_object* v___x_726_; 
lean_inc(v_posOfStr_712_);
v___x_721_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo(v_text_711_, v_posOfStr_712_, v_str_713_, v_info_715_);
v_sz_722_ = lean_array_size(v_args_717_);
v___x_723_ = ((size_t)0ULL);
v___x_724_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_spec__0(v_text_711_, v_posOfStr_712_, v_str_713_, v_sz_722_, v___x_723_, v_args_717_);
if (v_isShared_720_ == 0)
{
lean_ctor_set(v___x_719_, 2, v___x_724_);
lean_ctor_set(v___x_719_, 0, v___x_721_);
v___x_726_ = v___x_719_;
goto v_reusejp_725_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v___x_721_);
lean_ctor_set(v_reuseFailAlloc_727_, 1, v_kind_716_);
lean_ctor_set(v_reuseFailAlloc_727_, 2, v___x_724_);
v___x_726_ = v_reuseFailAlloc_727_;
goto v_reusejp_725_;
}
v_reusejp_725_:
{
return v___x_726_;
}
}
}
case 2:
{
lean_object* v_info_729_; lean_object* v_val_730_; lean_object* v___x_732_; uint8_t v_isShared_733_; uint8_t v_isSharedCheck_738_; 
v_info_729_ = lean_ctor_get(v_a_714_, 0);
v_val_730_ = lean_ctor_get(v_a_714_, 1);
v_isSharedCheck_738_ = !lean_is_exclusive(v_a_714_);
if (v_isSharedCheck_738_ == 0)
{
v___x_732_ = v_a_714_;
v_isShared_733_ = v_isSharedCheck_738_;
goto v_resetjp_731_;
}
else
{
lean_inc(v_val_730_);
lean_inc(v_info_729_);
lean_dec(v_a_714_);
v___x_732_ = lean_box(0);
v_isShared_733_ = v_isSharedCheck_738_;
goto v_resetjp_731_;
}
v_resetjp_731_:
{
lean_object* v___x_734_; lean_object* v___x_736_; 
v___x_734_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo(v_text_711_, v_posOfStr_712_, v_str_713_, v_info_729_);
if (v_isShared_733_ == 0)
{
lean_ctor_set(v___x_732_, 0, v___x_734_);
v___x_736_ = v___x_732_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_734_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_val_730_);
v___x_736_ = v_reuseFailAlloc_737_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
return v___x_736_;
}
}
}
default: 
{
lean_object* v_info_739_; lean_object* v_rawVal_740_; lean_object* v_val_741_; lean_object* v_preresolved_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_750_; 
v_info_739_ = lean_ctor_get(v_a_714_, 0);
v_rawVal_740_ = lean_ctor_get(v_a_714_, 1);
v_val_741_ = lean_ctor_get(v_a_714_, 2);
v_preresolved_742_ = lean_ctor_get(v_a_714_, 3);
v_isSharedCheck_750_ = !lean_is_exclusive(v_a_714_);
if (v_isSharedCheck_750_ == 0)
{
v___x_744_ = v_a_714_;
v_isShared_745_ = v_isSharedCheck_750_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_preresolved_742_);
lean_inc(v_val_741_);
lean_inc(v_rawVal_740_);
lean_inc(v_info_739_);
lean_dec(v_a_714_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_750_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_746_; lean_object* v___x_748_; 
v___x_746_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo(v_text_711_, v_posOfStr_712_, v_str_713_, v_info_739_);
if (v_isShared_745_ == 0)
{
lean_ctor_set(v___x_744_, 0, v___x_746_);
v___x_748_ = v___x_744_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_746_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_rawVal_740_);
lean_ctor_set(v_reuseFailAlloc_749_, 2, v_val_741_);
lean_ctor_set(v_reuseFailAlloc_749_, 3, v_preresolved_742_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_spec__0(lean_object* v_text_751_, lean_object* v_posOfStr_752_, lean_object* v_str_753_, size_t v_sz_754_, size_t v_i_755_, lean_object* v_bs_756_){
_start:
{
uint8_t v___x_757_; 
v___x_757_ = lean_usize_dec_lt(v_i_755_, v_sz_754_);
if (v___x_757_ == 0)
{
lean_dec(v_posOfStr_752_);
return v_bs_756_;
}
else
{
lean_object* v_v_758_; lean_object* v___x_759_; lean_object* v_bs_x27_760_; lean_object* v___x_761_; size_t v___x_762_; size_t v___x_763_; lean_object* v___x_764_; 
v_v_758_ = lean_array_uget(v_bs_756_, v_i_755_);
v___x_759_ = lean_unsigned_to_nat(0u);
v_bs_x27_760_ = lean_array_uset(v_bs_756_, v_i_755_, v___x_759_);
lean_inc(v_posOfStr_752_);
v___x_761_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(v_text_751_, v_posOfStr_752_, v_str_753_, v_v_758_);
v___x_762_ = ((size_t)1ULL);
v___x_763_ = lean_usize_add(v_i_755_, v___x_762_);
v___x_764_ = lean_array_uset(v_bs_x27_760_, v_i_755_, v___x_761_);
v_i_755_ = v___x_763_;
v_bs_756_ = v___x_764_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_spec__0___boxed(lean_object* v_text_766_, lean_object* v_posOfStr_767_, lean_object* v_str_768_, lean_object* v_sz_769_, lean_object* v_i_770_, lean_object* v_bs_771_){
_start:
{
size_t v_sz_boxed_772_; size_t v_i_boxed_773_; lean_object* v_res_774_; 
v_sz_boxed_772_ = lean_unbox_usize(v_sz_769_);
lean_dec(v_sz_769_);
v_i_boxed_773_ = lean_unbox_usize(v_i_770_);
lean_dec(v_i_770_);
v_res_774_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_spec__0(v_text_766_, v_posOfStr_767_, v_str_768_, v_sz_boxed_772_, v_i_boxed_773_, v_bs_771_);
lean_dec_ref(v_str_768_);
lean_dec_ref(v_text_766_);
return v_res_774_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax___boxed(lean_object* v_text_775_, lean_object* v_posOfStr_776_, lean_object* v_str_777_, lean_object* v_a_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(v_text_775_, v_posOfStr_776_, v_str_777_, v_a_778_);
lean_dec_ref(v_str_777_);
lean_dec_ref(v_text_775_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__0(lean_object* v_toPure_780_, lean_object* v_____do__lift_781_){
_start:
{
if (lean_obj_tag(v_____do__lift_781_) == 0)
{
lean_object* v_a_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_790_; 
v_a_782_ = lean_ctor_get(v_____do__lift_781_, 0);
v_isSharedCheck_790_ = !lean_is_exclusive(v_____do__lift_781_);
if (v_isSharedCheck_790_ == 0)
{
v___x_784_ = v_____do__lift_781_;
v_isShared_785_ = v_isSharedCheck_790_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_a_782_);
lean_dec(v_____do__lift_781_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_790_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v___x_787_; 
if (v_isShared_785_ == 0)
{
lean_ctor_set_tag(v___x_784_, 1);
v___x_787_ = v___x_784_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v_a_782_);
v___x_787_ = v_reuseFailAlloc_789_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
lean_object* v___x_788_; 
v___x_788_ = lean_apply_2(v_toPure_780_, lean_box(0), v___x_787_);
return v___x_788_;
}
}
}
else
{
lean_object* v_a_791_; lean_object* v___x_793_; uint8_t v_isShared_794_; uint8_t v_isSharedCheck_799_; 
v_a_791_ = lean_ctor_get(v_____do__lift_781_, 0);
v_isSharedCheck_799_ = !lean_is_exclusive(v_____do__lift_781_);
if (v_isSharedCheck_799_ == 0)
{
v___x_793_ = v_____do__lift_781_;
v_isShared_794_ = v_isSharedCheck_799_;
goto v_resetjp_792_;
}
else
{
lean_inc(v_a_791_);
lean_dec(v_____do__lift_781_);
v___x_793_ = lean_box(0);
v_isShared_794_ = v_isSharedCheck_799_;
goto v_resetjp_792_;
}
v_resetjp_792_:
{
lean_object* v___x_796_; 
if (v_isShared_794_ == 0)
{
lean_ctor_set_tag(v___x_793_, 0);
v___x_796_ = v___x_793_;
goto v_reusejp_795_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v_a_791_);
v___x_796_ = v_reuseFailAlloc_798_;
goto v_reusejp_795_;
}
v_reusejp_795_:
{
lean_object* v___x_797_; 
v___x_797_ = lean_apply_2(v_toPure_780_, lean_box(0), v___x_796_);
return v___x_797_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__1(lean_object* v_text_800_, lean_object* v_pos_801_, lean_object* v_str_802_, lean_object* v_x_803_){
_start:
{
lean_object* v_fst_804_; lean_object* v_snd_805_; lean_object* v___x_807_; uint8_t v_isShared_808_; uint8_t v_isSharedCheck_813_; 
v_fst_804_ = lean_ctor_get(v_x_803_, 0);
v_snd_805_ = lean_ctor_get(v_x_803_, 1);
v_isSharedCheck_813_ = !lean_is_exclusive(v_x_803_);
if (v_isSharedCheck_813_ == 0)
{
v___x_807_ = v_x_803_;
v_isShared_808_ = v_isSharedCheck_813_;
goto v_resetjp_806_;
}
else
{
lean_inc(v_snd_805_);
lean_inc(v_fst_804_);
lean_dec(v_x_803_);
v___x_807_ = lean_box(0);
v_isShared_808_ = v_isSharedCheck_813_;
goto v_resetjp_806_;
}
v_resetjp_806_:
{
lean_object* v___x_809_; lean_object* v___x_811_; 
v___x_809_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_800_, v_pos_801_, v_str_802_, v_fst_804_);
if (v_isShared_808_ == 0)
{
lean_ctor_set(v___x_807_, 0, v___x_809_);
v___x_811_ = v___x_807_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v___x_809_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v_snd_805_);
v___x_811_ = v_reuseFailAlloc_812_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
return v___x_811_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__1___boxed(lean_object* v_text_814_, lean_object* v_pos_815_, lean_object* v_str_816_, lean_object* v_x_817_){
_start:
{
lean_object* v_res_818_; 
v_res_818_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__1(v_text_814_, v_pos_815_, v_str_816_, v_x_817_);
lean_dec_ref(v_str_816_);
lean_dec_ref(v_text_814_);
return v_res_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__2(lean_object* v_env_819_, lean_object* v_p_820_, lean_object* v_ictx_821_, lean_object* v_s_822_, lean_object* v_text_823_, lean_object* v_pos_824_, lean_object* v_str_825_, lean_object* v___f_826_, lean_object* v_inst_827_, lean_object* v_inst_828_, lean_object* v_toPure_829_, lean_object* v_____do__lift_830_){
_start:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v_s_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; uint8_t v___x_839_; 
v___x_831_ = lean_box(0);
v___x_832_ = lean_box(0);
lean_inc_ref(v_env_819_);
v___x_833_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_833_, 0, v_env_819_);
lean_ctor_set(v___x_833_, 1, v_____do__lift_830_);
lean_ctor_set(v___x_833_, 2, v___x_831_);
lean_ctor_set(v___x_833_, 3, v___x_832_);
v___x_834_ = l_Lean_Parser_getTokenTable(v_env_819_);
lean_dec_ref(v_env_819_);
lean_inc_ref(v_ictx_821_);
v_s_835_ = l_Lean_Parser_ParserFn_run(v_p_820_, v_ictx_821_, v___x_833_, v___x_834_, v_s_822_);
lean_inc_ref(v_s_835_);
v___x_836_ = l_Lean_Parser_ParserState_allErrors(v_s_835_);
v___x_837_ = lean_array_get_size(v___x_836_);
lean_dec_ref(v___x_836_);
v___x_838_ = lean_unsigned_to_nat(0u);
v___x_839_ = lean_nat_dec_eq(v___x_837_, v___x_838_);
if (v___x_839_ == 0)
{
lean_object* v_stxStack_840_; lean_object* v_lhsPrec_841_; lean_object* v_pos_842_; lean_object* v_cache_843_; lean_object* v_errorMsg_844_; lean_object* v_recoveredErrors_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_882_; 
lean_dec(v_toPure_829_);
v_stxStack_840_ = lean_ctor_get(v_s_835_, 0);
v_lhsPrec_841_ = lean_ctor_get(v_s_835_, 1);
v_pos_842_ = lean_ctor_get(v_s_835_, 2);
v_cache_843_ = lean_ctor_get(v_s_835_, 3);
v_errorMsg_844_ = lean_ctor_get(v_s_835_, 4);
v_recoveredErrors_845_ = lean_ctor_get(v_s_835_, 5);
v_isSharedCheck_882_ = !lean_is_exclusive(v_s_835_);
if (v_isSharedCheck_882_ == 0)
{
v___x_847_ = v_s_835_;
v_isShared_848_ = v_isSharedCheck_882_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_recoveredErrors_845_);
lean_inc(v_errorMsg_844_);
lean_inc(v_cache_843_);
lean_inc(v_pos_842_);
lean_inc(v_lhsPrec_841_);
lean_inc(v_stxStack_840_);
lean_dec(v_s_835_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_882_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_849_; lean_object* v___y_851_; 
lean_inc(v_pos_824_);
v___x_849_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_823_, v_pos_824_, v_str_825_, v_pos_842_);
if (lean_obj_tag(v_errorMsg_844_) == 0)
{
lean_dec(v_pos_824_);
v___y_851_ = v_errorMsg_844_;
goto v___jp_850_;
}
else
{
lean_object* v_val_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_881_; 
v_val_863_ = lean_ctor_get(v_errorMsg_844_, 0);
v_isSharedCheck_881_ = !lean_is_exclusive(v_errorMsg_844_);
if (v_isSharedCheck_881_ == 0)
{
v___x_865_ = v_errorMsg_844_;
v_isShared_866_ = v_isSharedCheck_881_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_val_863_);
lean_dec(v_errorMsg_844_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_881_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v_unexpectedTk_867_; lean_object* v_unexpected_868_; lean_object* v_expected_869_; lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_880_; 
v_unexpectedTk_867_ = lean_ctor_get(v_val_863_, 0);
v_unexpected_868_ = lean_ctor_get(v_val_863_, 1);
v_expected_869_ = lean_ctor_get(v_val_863_, 2);
v_isSharedCheck_880_ = !lean_is_exclusive(v_val_863_);
if (v_isSharedCheck_880_ == 0)
{
v___x_871_ = v_val_863_;
v_isShared_872_ = v_isSharedCheck_880_;
goto v_resetjp_870_;
}
else
{
lean_inc(v_expected_869_);
lean_inc(v_unexpected_868_);
lean_inc(v_unexpectedTk_867_);
lean_dec(v_val_863_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_880_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
lean_object* v___x_873_; lean_object* v___x_875_; 
v___x_873_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(v_text_823_, v_pos_824_, v_str_825_, v_unexpectedTk_867_);
if (v_isShared_872_ == 0)
{
lean_ctor_set(v___x_871_, 0, v___x_873_);
v___x_875_ = v___x_871_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v___x_873_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v_unexpected_868_);
lean_ctor_set(v_reuseFailAlloc_879_, 2, v_expected_869_);
v___x_875_ = v_reuseFailAlloc_879_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
lean_object* v___x_877_; 
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 0, v___x_875_);
v___x_877_ = v___x_865_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_875_);
v___x_877_ = v_reuseFailAlloc_878_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
v___y_851_ = v___x_877_;
goto v___jp_850_;
}
}
}
}
}
v___jp_850_:
{
lean_object* v___x_852_; size_t v_sz_853_; size_t v___x_854_; lean_object* v___x_855_; lean_object* v_s_857_; 
v___x_852_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__9));
v_sz_853_ = lean_array_size(v_recoveredErrors_845_);
v___x_854_ = ((size_t)0ULL);
v___x_855_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_852_, v___f_826_, v_sz_853_, v___x_854_, v_recoveredErrors_845_);
if (v_isShared_848_ == 0)
{
lean_ctor_set(v___x_847_, 5, v___x_855_);
lean_ctor_set(v___x_847_, 4, v___y_851_);
lean_ctor_set(v___x_847_, 2, v___x_849_);
v_s_857_ = v___x_847_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v_stxStack_840_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v_lhsPrec_841_);
lean_ctor_set(v_reuseFailAlloc_862_, 2, v___x_849_);
lean_ctor_set(v_reuseFailAlloc_862_, 3, v_cache_843_);
lean_ctor_set(v_reuseFailAlloc_862_, 4, v___y_851_);
lean_ctor_set(v_reuseFailAlloc_862_, 5, v___x_855_);
v_s_857_ = v_reuseFailAlloc_862_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_858_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_821_, v_s_857_);
v___x_859_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_859_, 0, v___x_858_);
v___x_860_ = l_Lean_MessageData_ofFormat(v___x_859_);
v___x_861_ = l_Lean_throwError___redArg(v_inst_827_, v_inst_828_, v___x_860_);
return v___x_861_;
}
}
}
}
else
{
lean_object* v_stxStack_883_; lean_object* v_pos_884_; uint8_t v___x_885_; 
lean_dec_ref(v___f_826_);
v_stxStack_883_ = lean_ctor_get(v_s_835_, 0);
v_pos_884_ = lean_ctor_get(v_s_835_, 2);
v___x_885_ = l_Lean_Parser_InputContext_atEnd(v_ictx_821_, v_pos_884_);
if (v___x_885_ == 0)
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
lean_dec(v_toPure_829_);
lean_dec(v_pos_824_);
v___x_886_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_887_ = l_Lean_Parser_ParserState_mkError(v_s_835_, v___x_886_);
v___x_888_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_821_, v___x_887_);
v___x_889_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_889_, 0, v___x_888_);
v___x_890_ = l_Lean_MessageData_ofFormat(v___x_889_);
v___x_891_ = l_Lean_throwError___redArg(v_inst_827_, v_inst_828_, v___x_890_);
return v___x_891_;
}
else
{
lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; 
lean_inc_ref(v_stxStack_883_);
lean_dec_ref(v_s_835_);
lean_dec_ref(v_inst_828_);
lean_dec_ref(v_inst_827_);
lean_dec_ref(v_ictx_821_);
v___x_892_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_883_);
lean_dec_ref(v_stxStack_883_);
v___x_893_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(v_text_823_, v_pos_824_, v_str_825_, v___x_892_);
v___x_894_ = lean_apply_2(v_toPure_829_, lean_box(0), v___x_893_);
return v___x_894_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__2___boxed(lean_object* v_env_895_, lean_object* v_p_896_, lean_object* v_ictx_897_, lean_object* v_s_898_, lean_object* v_text_899_, lean_object* v_pos_900_, lean_object* v_str_901_, lean_object* v___f_902_, lean_object* v_inst_903_, lean_object* v_inst_904_, lean_object* v_toPure_905_, lean_object* v_____do__lift_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__2(v_env_895_, v_p_896_, v_ictx_897_, v_s_898_, v_text_899_, v_pos_900_, v_str_901_, v___f_902_, v_inst_903_, v_inst_904_, v_toPure_905_, v_____do__lift_906_);
lean_dec_ref(v_str_901_);
lean_dec_ref(v_text_899_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__3(lean_object* v_inst_908_, lean_object* v_str_909_, uint8_t v___x_910_, lean_object* v_env_911_, lean_object* v_p_912_, lean_object* v_text_913_, lean_object* v_pos_914_, lean_object* v___f_915_, lean_object* v_inst_916_, lean_object* v_inst_917_, lean_object* v_toPure_918_, lean_object* v_toBind_919_, lean_object* v_____do__lift_920_){
_start:
{
lean_object* v_getOptions_921_; lean_object* v___x_922_; lean_object* v_ictx_923_; lean_object* v_s_924_; lean_object* v___f_925_; lean_object* v___x_926_; 
v_getOptions_921_ = lean_ctor_get(v_inst_908_, 0);
lean_inc(v_getOptions_921_);
lean_dec_ref(v_inst_908_);
v___x_922_ = lean_string_utf8_byte_size(v_str_909_);
lean_inc_ref(v_str_909_);
v_ictx_923_ = l_Lean_Parser_mkInputContext___redArg(v_str_909_, v_____do__lift_920_, v___x_910_, v___x_922_);
v_s_924_ = l_Lean_Parser_mkParserState(v_str_909_);
v___f_925_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_925_, 0, v_env_911_);
lean_closure_set(v___f_925_, 1, v_p_912_);
lean_closure_set(v___f_925_, 2, v_ictx_923_);
lean_closure_set(v___f_925_, 3, v_s_924_);
lean_closure_set(v___f_925_, 4, v_text_913_);
lean_closure_set(v___f_925_, 5, v_pos_914_);
lean_closure_set(v___f_925_, 6, v_str_909_);
lean_closure_set(v___f_925_, 7, v___f_915_);
lean_closure_set(v___f_925_, 8, v_inst_916_);
lean_closure_set(v___f_925_, 9, v_inst_917_);
lean_closure_set(v___f_925_, 10, v_toPure_918_);
v___x_926_ = lean_apply_4(v_toBind_919_, lean_box(0), lean_box(0), v_getOptions_921_, v___f_925_);
return v___x_926_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__3___boxed(lean_object* v_inst_927_, lean_object* v_str_928_, lean_object* v___x_929_, lean_object* v_env_930_, lean_object* v_p_931_, lean_object* v_text_932_, lean_object* v_pos_933_, lean_object* v___f_934_, lean_object* v_inst_935_, lean_object* v_inst_936_, lean_object* v_toPure_937_, lean_object* v_toBind_938_, lean_object* v_____do__lift_939_){
_start:
{
uint8_t v___x_1027__boxed_940_; lean_object* v_res_941_; 
v___x_1027__boxed_940_ = lean_unbox(v___x_929_);
v_res_941_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__3(v_inst_927_, v_str_928_, v___x_1027__boxed_940_, v_env_930_, v_p_931_, v_text_932_, v_pos_933_, v___f_934_, v_inst_935_, v_inst_936_, v_toPure_937_, v_toBind_938_, v_____do__lift_939_);
return v_res_941_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__4(lean_object* v_inst_942_, lean_object* v_strLit_943_, lean_object* v_text_944_, lean_object* v_inst_945_, uint8_t v___x_946_, lean_object* v_env_947_, lean_object* v_p_948_, lean_object* v_inst_949_, lean_object* v_inst_950_, lean_object* v_toPure_951_, lean_object* v_toBind_952_, lean_object* v_pos_953_){
_start:
{
lean_object* v_getFileName_954_; lean_object* v_str_955_; lean_object* v___f_956_; lean_object* v___x_957_; lean_object* v___f_958_; lean_object* v___x_959_; 
v_getFileName_954_ = lean_ctor_get(v_inst_942_, 2);
lean_inc(v_getFileName_954_);
lean_dec_ref(v_inst_942_);
v_str_955_ = l_Lean_TSyntax_getString(v_strLit_943_);
lean_inc_ref(v_str_955_);
lean_inc(v_pos_953_);
lean_inc_ref(v_text_944_);
v___f_956_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_956_, 0, v_text_944_);
lean_closure_set(v___f_956_, 1, v_pos_953_);
lean_closure_set(v___f_956_, 2, v_str_955_);
v___x_957_ = lean_box(v___x_946_);
lean_inc(v_toBind_952_);
v___f_958_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__3___boxed), 13, 12);
lean_closure_set(v___f_958_, 0, v_inst_945_);
lean_closure_set(v___f_958_, 1, v_str_955_);
lean_closure_set(v___f_958_, 2, v___x_957_);
lean_closure_set(v___f_958_, 3, v_env_947_);
lean_closure_set(v___f_958_, 4, v_p_948_);
lean_closure_set(v___f_958_, 5, v_text_944_);
lean_closure_set(v___f_958_, 6, v_pos_953_);
lean_closure_set(v___f_958_, 7, v___f_956_);
lean_closure_set(v___f_958_, 8, v_inst_949_);
lean_closure_set(v___f_958_, 9, v_inst_950_);
lean_closure_set(v___f_958_, 10, v_toPure_951_);
lean_closure_set(v___f_958_, 11, v_toBind_952_);
v___x_959_ = lean_apply_4(v_toBind_952_, lean_box(0), lean_box(0), v_getFileName_954_, v___f_958_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__4___boxed(lean_object* v_inst_960_, lean_object* v_strLit_961_, lean_object* v_text_962_, lean_object* v_inst_963_, lean_object* v___x_964_, lean_object* v_env_965_, lean_object* v_p_966_, lean_object* v_inst_967_, lean_object* v_inst_968_, lean_object* v_toPure_969_, lean_object* v_toBind_970_, lean_object* v_pos_971_){
_start:
{
uint8_t v___x_1052__boxed_972_; lean_object* v_res_973_; 
v___x_1052__boxed_972_ = lean_unbox(v___x_964_);
v_res_973_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__4(v_inst_960_, v_strLit_961_, v_text_962_, v_inst_963_, v___x_1052__boxed_972_, v_env_965_, v_p_966_, v_inst_967_, v_inst_968_, v_toPure_969_, v_toBind_970_, v_pos_971_);
lean_dec(v_strLit_961_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__5(lean_object* v___f_974_, lean_object* v_pos_975_){
_start:
{
lean_object* v___x_976_; 
v___x_976_ = lean_apply_1(v___f_974_, v_pos_975_);
return v___x_976_;
}
}
static lean_object* _init_l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1(void){
_start:
{
lean_object* v___x_978_; lean_object* v___x_979_; 
v___x_978_ = ((lean_object*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__0));
v___x_979_ = l_Lean_stringToMessageData(v___x_978_);
return v___x_979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__7(lean_object* v_text_980_, lean_object* v_inst_981_, lean_object* v_inst_982_, lean_object* v_strLit_983_, lean_object* v_toBind_984_, lean_object* v___f_985_, lean_object* v_toPure_986_, lean_object* v___f_987_, lean_object* v_____r_988_, lean_object* v_pos_989_){
_start:
{
lean_object* v_source_990_; uint32_t v___x_991_; uint32_t v___x_992_; uint8_t v___x_993_; 
v_source_990_ = lean_ctor_get(v_text_980_, 0);
v___x_991_ = lean_string_utf8_get(v_source_990_, v_pos_989_);
v___x_992_ = 34;
v___x_993_ = lean_uint32_dec_eq(v___x_991_, v___x_992_);
if (v___x_993_ == 0)
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
lean_dec(v___f_987_);
lean_dec(v_toPure_986_);
v___x_994_ = lean_obj_once(&l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1, &l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1_once, _init_l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1);
v___x_995_ = l_Lean_throwErrorAt___redArg(v_inst_981_, v_inst_982_, v_strLit_983_, v___x_994_);
v___x_996_ = lean_apply_4(v_toBind_984_, lean_box(0), lean_box(0), v___x_995_, v___f_985_);
return v___x_996_;
}
else
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
lean_dec(v___f_985_);
lean_dec(v_strLit_983_);
lean_dec_ref(v_inst_982_);
lean_dec_ref(v_inst_981_);
v___x_997_ = lean_string_utf8_next(v_source_990_, v_pos_989_);
v___x_998_ = lean_apply_2(v_toPure_986_, lean_box(0), v___x_997_);
v___x_999_ = lean_apply_4(v_toBind_984_, lean_box(0), lean_box(0), v___x_998_, v___f_987_);
return v___x_999_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___boxed(lean_object* v_text_1000_, lean_object* v_inst_1001_, lean_object* v_inst_1002_, lean_object* v_strLit_1003_, lean_object* v_toBind_1004_, lean_object* v___f_1005_, lean_object* v_toPure_1006_, lean_object* v___f_1007_, lean_object* v_____r_1008_, lean_object* v_pos_1009_){
_start:
{
lean_object* v_res_1010_; 
v_res_1010_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__7(v_text_1000_, v_inst_1001_, v_inst_1002_, v_strLit_1003_, v_toBind_1004_, v___f_1005_, v_toPure_1006_, v___f_1007_, v_____r_1008_, v_pos_1009_);
lean_dec(v_pos_1009_);
lean_dec_ref(v_text_1000_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__6(lean_object* v___f_1011_, lean_object* v_____s_1012_){
_start:
{
lean_object* v___x_1013_; lean_object* v___x_1014_; 
v___x_1013_ = lean_box(0);
v___x_1014_ = lean_apply_2(v___f_1011_, v___x_1013_, v_____s_1012_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__8(lean_object* v_source_1015_, lean_object* v_toPure_1016_, lean_object* v_toBind_1017_, lean_object* v___f_1018_, lean_object* v_b_1019_){
_start:
{
uint32_t v___x_1020_; uint32_t v___x_1021_; uint8_t v___x_1022_; 
v___x_1020_ = lean_string_utf8_get(v_source_1015_, v_b_1019_);
v___x_1021_ = 35;
v___x_1022_ = lean_uint32_dec_eq(v___x_1020_, v___x_1021_);
if (v___x_1022_ == 0)
{
lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1023_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1023_, 0, v_b_1019_);
v___x_1024_ = lean_apply_2(v_toPure_1016_, lean_box(0), v___x_1023_);
v___x_1025_ = lean_apply_4(v_toBind_1017_, lean_box(0), lean_box(0), v___x_1024_, v___f_1018_);
return v___x_1025_;
}
else
{
lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1026_ = lean_string_utf8_next(v_source_1015_, v_b_1019_);
lean_dec(v_b_1019_);
v___x_1027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1026_);
v___x_1028_ = lean_apply_2(v_toPure_1016_, lean_box(0), v___x_1027_);
v___x_1029_ = lean_apply_4(v_toBind_1017_, lean_box(0), lean_box(0), v___x_1028_, v___f_1018_);
return v___x_1029_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__8___boxed(lean_object* v_source_1030_, lean_object* v_toPure_1031_, lean_object* v_toBind_1032_, lean_object* v___f_1033_, lean_object* v_b_1034_){
_start:
{
lean_object* v_res_1035_; 
v_res_1035_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__8(v_source_1030_, v_toPure_1031_, v_toBind_1032_, v___f_1033_, v_b_1034_);
lean_dec_ref(v_source_1030_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__9(lean_object* v_text_1036_, lean_object* v___f_1037_, lean_object* v_toPure_1038_, lean_object* v_toBind_1039_, lean_object* v___f_1040_, lean_object* v_inst_1041_, lean_object* v___f_1042_, lean_object* v_____x_1043_){
_start:
{
lean_object* v_start_1044_; lean_object* v_source_1045_; uint32_t v___x_1046_; uint32_t v___x_1047_; uint8_t v___x_1048_; 
v_start_1044_ = lean_ctor_get(v_____x_1043_, 0);
lean_inc(v_start_1044_);
lean_dec_ref(v_____x_1043_);
v_source_1045_ = lean_ctor_get(v_text_1036_, 0);
lean_inc_ref(v_source_1045_);
lean_dec_ref(v_text_1036_);
v___x_1046_ = lean_string_utf8_get(v_source_1045_, v_start_1044_);
v___x_1047_ = 114;
v___x_1048_ = lean_uint32_dec_eq(v___x_1046_, v___x_1047_);
if (v___x_1048_ == 0)
{
lean_object* v___x_1049_; lean_object* v___x_1050_; 
lean_dec_ref(v_source_1045_);
lean_dec(v___f_1042_);
lean_dec_ref(v_inst_1041_);
lean_dec(v___f_1040_);
lean_dec(v_toBind_1039_);
lean_dec(v_toPure_1038_);
v___x_1049_ = lean_box(0);
v___x_1050_ = lean_apply_2(v___f_1037_, v___x_1049_, v_start_1044_);
return v___x_1050_;
}
else
{
lean_object* v___f_1051_; lean_object* v_pos_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; 
lean_dec(v___f_1037_);
lean_inc(v_toBind_1039_);
lean_inc_ref(v_source_1045_);
v___f_1051_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__8___boxed), 5, 4);
lean_closure_set(v___f_1051_, 0, v_source_1045_);
lean_closure_set(v___f_1051_, 1, v_toPure_1038_);
lean_closure_set(v___f_1051_, 2, v_toBind_1039_);
lean_closure_set(v___f_1051_, 3, v___f_1040_);
v_pos_1052_ = lean_string_utf8_next(v_source_1045_, v_start_1044_);
lean_dec(v_start_1044_);
lean_dec_ref(v_source_1045_);
v___x_1053_ = l___private_Init_While_0__repeatM_erased___redArg(v_inst_1041_, v___f_1051_, v_pos_1052_);
v___x_1054_ = lean_apply_4(v_toBind_1039_, lean_box(0), lean_box(0), v___x_1053_, v___f_1042_);
return v___x_1054_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__10(lean_object* v_inst_1055_, lean_object* v_strLit_1056_, lean_object* v_text_1057_, lean_object* v_inst_1058_, uint8_t v___x_1059_, lean_object* v_p_1060_, lean_object* v_inst_1061_, lean_object* v_inst_1062_, lean_object* v_toPure_1063_, lean_object* v_toBind_1064_, lean_object* v___f_1065_, lean_object* v_env_1066_){
_start:
{
lean_object* v___x_1067_; lean_object* v___f_1068_; lean_object* v___f_1069_; lean_object* v___f_1070_; lean_object* v___f_1071_; lean_object* v___f_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1067_ = lean_box(v___x_1059_);
lean_inc_n(v_toBind_1064_, 3);
lean_inc_n(v_toPure_1063_, 2);
lean_inc_ref(v_inst_1062_);
lean_inc_ref_n(v_inst_1061_, 3);
lean_inc_ref_n(v_text_1057_, 2);
lean_inc_n(v_strLit_1056_, 2);
v___f_1068_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__4___boxed), 12, 11);
lean_closure_set(v___f_1068_, 0, v_inst_1055_);
lean_closure_set(v___f_1068_, 1, v_strLit_1056_);
lean_closure_set(v___f_1068_, 2, v_text_1057_);
lean_closure_set(v___f_1068_, 3, v_inst_1058_);
lean_closure_set(v___f_1068_, 4, v___x_1067_);
lean_closure_set(v___f_1068_, 5, v_env_1066_);
lean_closure_set(v___f_1068_, 6, v_p_1060_);
lean_closure_set(v___f_1068_, 7, v_inst_1061_);
lean_closure_set(v___f_1068_, 8, v_inst_1062_);
lean_closure_set(v___f_1068_, 9, v_toPure_1063_);
lean_closure_set(v___f_1068_, 10, v_toBind_1064_);
v___f_1069_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1069_, 0, v___f_1068_);
lean_inc_ref(v___f_1069_);
v___f_1070_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_1070_, 0, v_text_1057_);
lean_closure_set(v___f_1070_, 1, v_inst_1061_);
lean_closure_set(v___f_1070_, 2, v_inst_1062_);
lean_closure_set(v___f_1070_, 3, v_strLit_1056_);
lean_closure_set(v___f_1070_, 4, v_toBind_1064_);
lean_closure_set(v___f_1070_, 5, v___f_1069_);
lean_closure_set(v___f_1070_, 6, v_toPure_1063_);
lean_closure_set(v___f_1070_, 7, v___f_1069_);
lean_inc_ref(v___f_1070_);
v___f_1071_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__6), 2, 1);
lean_closure_set(v___f_1071_, 0, v___f_1070_);
v___f_1072_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__9), 8, 7);
lean_closure_set(v___f_1072_, 0, v_text_1057_);
lean_closure_set(v___f_1072_, 1, v___f_1070_);
lean_closure_set(v___f_1072_, 2, v_toPure_1063_);
lean_closure_set(v___f_1072_, 3, v_toBind_1064_);
lean_closure_set(v___f_1072_, 4, v___f_1065_);
lean_closure_set(v___f_1072_, 5, v_inst_1061_);
lean_closure_set(v___f_1072_, 6, v___f_1071_);
v___x_1073_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(v_inst_1061_, v_strLit_1056_);
lean_dec(v_strLit_1056_);
v___x_1074_ = lean_apply_4(v_toBind_1064_, lean_box(0), lean_box(0), v___x_1073_, v___f_1072_);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__10___boxed(lean_object* v_inst_1075_, lean_object* v_strLit_1076_, lean_object* v_text_1077_, lean_object* v_inst_1078_, lean_object* v___x_1079_, lean_object* v_p_1080_, lean_object* v_inst_1081_, lean_object* v_inst_1082_, lean_object* v_toPure_1083_, lean_object* v_toBind_1084_, lean_object* v___f_1085_, lean_object* v_env_1086_){
_start:
{
uint8_t v___x_1180__boxed_1087_; lean_object* v_res_1088_; 
v___x_1180__boxed_1087_ = lean_unbox(v___x_1079_);
v_res_1088_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__10(v_inst_1075_, v_strLit_1076_, v_text_1077_, v_inst_1078_, v___x_1180__boxed_1087_, v_p_1080_, v_inst_1081_, v_inst_1082_, v_toPure_1083_, v_toBind_1084_, v___f_1085_, v_env_1086_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__11(lean_object* v_inst_1089_, lean_object* v_inst_1090_, lean_object* v_strLit_1091_, lean_object* v_inst_1092_, uint8_t v___x_1093_, lean_object* v_p_1094_, lean_object* v_inst_1095_, lean_object* v_inst_1096_, lean_object* v_toPure_1097_, lean_object* v_toBind_1098_, lean_object* v___f_1099_, lean_object* v_text_1100_){
_start:
{
lean_object* v_getEnv_1101_; lean_object* v___x_1102_; lean_object* v___f_1103_; lean_object* v___x_1104_; 
v_getEnv_1101_ = lean_ctor_get(v_inst_1089_, 0);
lean_inc(v_getEnv_1101_);
lean_dec_ref(v_inst_1089_);
v___x_1102_ = lean_box(v___x_1093_);
lean_inc(v_toBind_1098_);
v___f_1103_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__10___boxed), 12, 11);
lean_closure_set(v___f_1103_, 0, v_inst_1090_);
lean_closure_set(v___f_1103_, 1, v_strLit_1091_);
lean_closure_set(v___f_1103_, 2, v_text_1100_);
lean_closure_set(v___f_1103_, 3, v_inst_1092_);
lean_closure_set(v___f_1103_, 4, v___x_1102_);
lean_closure_set(v___f_1103_, 5, v_p_1094_);
lean_closure_set(v___f_1103_, 6, v_inst_1095_);
lean_closure_set(v___f_1103_, 7, v_inst_1096_);
lean_closure_set(v___f_1103_, 8, v_toPure_1097_);
lean_closure_set(v___f_1103_, 9, v_toBind_1098_);
lean_closure_set(v___f_1103_, 10, v___f_1099_);
v___x_1104_ = lean_apply_4(v_toBind_1098_, lean_box(0), lean_box(0), v_getEnv_1101_, v___f_1103_);
return v___x_1104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__11___boxed(lean_object* v_inst_1105_, lean_object* v_inst_1106_, lean_object* v_strLit_1107_, lean_object* v_inst_1108_, lean_object* v___x_1109_, lean_object* v_p_1110_, lean_object* v_inst_1111_, lean_object* v_inst_1112_, lean_object* v_toPure_1113_, lean_object* v_toBind_1114_, lean_object* v___f_1115_, lean_object* v_text_1116_){
_start:
{
uint8_t v___x_1215__boxed_1117_; lean_object* v_res_1118_; 
v___x_1215__boxed_1117_ = lean_unbox(v___x_1109_);
v_res_1118_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__11(v_inst_1105_, v_inst_1106_, v_strLit_1107_, v_inst_1108_, v___x_1215__boxed_1117_, v_p_1110_, v_inst_1111_, v_inst_1112_, v_toPure_1113_, v_toBind_1114_, v___f_1115_, v_text_1116_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg(lean_object* v_inst_1119_, lean_object* v_inst_1120_, lean_object* v_inst_1121_, lean_object* v_inst_1122_, lean_object* v_inst_1123_, lean_object* v_inst_1124_, lean_object* v_p_1125_, lean_object* v_strLit_1126_){
_start:
{
uint8_t v___x_1127_; uint8_t v___y_1129_; lean_object* v___x_1139_; 
v___x_1127_ = 1;
v___x_1139_ = l_Lean_Syntax_getPos_x3f(v_strLit_1126_, v___x_1127_);
if (lean_obj_tag(v___x_1139_) == 0)
{
v___y_1129_ = v___x_1127_;
goto v___jp_1128_;
}
else
{
uint8_t v___x_1140_; 
lean_dec_ref_known(v___x_1139_, 1);
v___x_1140_ = 0;
v___y_1129_ = v___x_1140_;
goto v___jp_1128_;
}
v___jp_1128_:
{
if (v___y_1129_ == 0)
{
lean_object* v_toApplicative_1130_; lean_object* v_toBind_1131_; lean_object* v_toPure_1132_; lean_object* v___f_1133_; lean_object* v___x_1134_; lean_object* v___f_1135_; lean_object* v___x_1136_; 
v_toApplicative_1130_ = lean_ctor_get(v_inst_1119_, 0);
v_toBind_1131_ = lean_ctor_get(v_inst_1119_, 1);
lean_inc_n(v_toBind_1131_, 2);
v_toPure_1132_ = lean_ctor_get(v_toApplicative_1130_, 1);
lean_inc_n(v_toPure_1132_, 2);
v___f_1133_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1133_, 0, v_toPure_1132_);
v___x_1134_ = lean_box(v___x_1127_);
v___f_1135_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__11___boxed), 12, 11);
lean_closure_set(v___f_1135_, 0, v_inst_1121_);
lean_closure_set(v___f_1135_, 1, v_inst_1123_);
lean_closure_set(v___f_1135_, 2, v_strLit_1126_);
lean_closure_set(v___f_1135_, 3, v_inst_1124_);
lean_closure_set(v___f_1135_, 4, v___x_1134_);
lean_closure_set(v___f_1135_, 5, v_p_1125_);
lean_closure_set(v___f_1135_, 6, v_inst_1119_);
lean_closure_set(v___f_1135_, 7, v_inst_1122_);
lean_closure_set(v___f_1135_, 8, v_toPure_1132_);
lean_closure_set(v___f_1135_, 9, v_toBind_1131_);
lean_closure_set(v___f_1135_, 10, v___f_1133_);
v___x_1136_ = lean_apply_4(v_toBind_1131_, lean_box(0), lean_box(0), v_inst_1120_, v___f_1135_);
return v___x_1136_;
}
else
{
lean_object* v___x_1137_; lean_object* v___x_1138_; 
lean_dec(v_inst_1120_);
v___x_1137_ = l_Lean_TSyntax_getString(v_strLit_1126_);
lean_dec(v_strLit_1126_);
v___x_1138_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg(v_inst_1119_, v_inst_1121_, v_inst_1122_, v_inst_1123_, v_inst_1124_, v_p_1125_, v___x_1137_);
return v___x_1138_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit(lean_object* v_m_1141_, lean_object* v_inst_1142_, lean_object* v_inst_1143_, lean_object* v_inst_1144_, lean_object* v_inst_1145_, lean_object* v_inst_1146_, lean_object* v_inst_1147_, lean_object* v_p_1148_, lean_object* v_strLit_1149_){
_start:
{
lean_object* v___x_1150_; 
v___x_1150_ = l_Lean_Doc_parseQuotedStrLit___redArg(v_inst_1142_, v_inst_1143_, v_inst_1144_, v_inst_1145_, v_inst_1146_, v_inst_1147_, v_p_1148_, v_strLit_1149_);
return v___x_1150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__0(lean_object* v_s_1151_, lean_object* v_toPure_1152_, uint8_t v_err_1153_){
_start:
{
lean_object* v_stxStack_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
v_stxStack_1154_ = lean_ctor_get(v_s_1151_, 0);
v___x_1155_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1154_);
v___x_1156_ = lean_box(v_err_1153_);
v___x_1157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1155_);
lean_ctor_set(v___x_1157_, 1, v___x_1156_);
v___x_1158_ = lean_apply_2(v_toPure_1152_, lean_box(0), v___x_1157_);
return v___x_1158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__0___boxed(lean_object* v_s_1159_, lean_object* v_toPure_1160_, lean_object* v_err_1161_){
_start:
{
uint8_t v_err_boxed_1162_; lean_object* v_res_1163_; 
v_err_boxed_1162_ = lean_unbox(v_err_1161_);
v_res_1163_ = l_Lean_Doc_parseContent_x27___redArg___lam__0(v_s_1159_, v_toPure_1160_, v_err_boxed_1162_);
lean_dec_ref(v_s_1159_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__1(lean_object* v___f_1164_, uint8_t v_err_1165_){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1166_ = lean_box(v_err_1165_);
v___x_1167_ = lean_apply_1(v___f_1164_, v___x_1166_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed(lean_object* v___f_1168_, lean_object* v_err_1169_){
_start:
{
uint8_t v_err_boxed_1170_; lean_object* v_res_1171_; 
v_err_boxed_1170_ = lean_unbox(v_err_1169_);
v_res_1171_ = l_Lean_Doc_parseContent_x27___redArg___lam__1(v___f_1168_, v_err_boxed_1170_);
return v_res_1171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__2(lean_object* v_toPure_1172_, uint8_t v___x_1173_, lean_object* v_toBind_1174_, lean_object* v___f_1175_, lean_object* v_____r_1176_){
_start:
{
lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; 
v___x_1177_ = lean_box(v___x_1173_);
v___x_1178_ = lean_apply_2(v_toPure_1172_, lean_box(0), v___x_1177_);
v___x_1179_ = lean_apply_4(v_toBind_1174_, lean_box(0), lean_box(0), v___x_1178_, v___f_1175_);
return v___x_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed(lean_object* v_toPure_1180_, lean_object* v___x_1181_, lean_object* v_toBind_1182_, lean_object* v___f_1183_, lean_object* v_____r_1184_){
_start:
{
uint8_t v___x_798__boxed_1185_; lean_object* v_res_1186_; 
v___x_798__boxed_1185_ = lean_unbox(v___x_1181_);
v_res_1186_ = l_Lean_Doc_parseContent_x27___redArg___lam__2(v_toPure_1180_, v___x_798__boxed_1185_, v_toBind_1182_, v___f_1183_, v_____r_1184_);
return v_res_1186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__6(lean_object* v_env_1187_, lean_object* v_p_1188_, lean_object* v_ictx_1189_, lean_object* v_s_1190_, lean_object* v_toPure_1191_, uint8_t v___x_1192_, lean_object* v_toBind_1193_, lean_object* v_inst_1194_, lean_object* v_inst_1195_, lean_object* v_inst_1196_, lean_object* v_inst_1197_, uint8_t v___y_1198_, lean_object* v_____do__lift_1199_){
_start:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v_s_1204_; lean_object* v___f_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; uint8_t v___x_1209_; 
v___x_1200_ = lean_box(0);
v___x_1201_ = lean_box(0);
lean_inc_ref(v_env_1187_);
v___x_1202_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1202_, 0, v_env_1187_);
lean_ctor_set(v___x_1202_, 1, v_____do__lift_1199_);
lean_ctor_set(v___x_1202_, 2, v___x_1200_);
lean_ctor_set(v___x_1202_, 3, v___x_1201_);
v___x_1203_ = l_Lean_Parser_getTokenTable(v_env_1187_);
lean_dec_ref(v_env_1187_);
lean_inc_ref(v_ictx_1189_);
v_s_1204_ = l_Lean_Parser_ParserFn_run(v_p_1188_, v_ictx_1189_, v___x_1202_, v___x_1203_, v_s_1190_);
lean_inc(v_toPure_1191_);
lean_inc_ref_n(v_s_1204_, 2);
v___f_1205_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1205_, 0, v_s_1204_);
lean_closure_set(v___f_1205_, 1, v_toPure_1191_);
v___x_1206_ = l_Lean_Parser_ParserState_allErrors(v_s_1204_);
v___x_1207_ = lean_array_get_size(v___x_1206_);
lean_dec_ref(v___x_1206_);
v___x_1208_ = lean_unsigned_to_nat(0u);
v___x_1209_ = lean_nat_dec_eq(v___x_1207_, v___x_1208_);
if (v___x_1209_ == 0)
{
lean_object* v___f_1210_; lean_object* v___x_1211_; lean_object* v___f_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; 
v___f_1210_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1210_, 0, v___f_1205_);
v___x_1211_ = lean_box(v___x_1192_);
lean_inc(v_toBind_1193_);
v___f_1212_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1212_, 0, v_toPure_1191_);
lean_closure_set(v___f_1212_, 1, v___x_1211_);
lean_closure_set(v___f_1212_, 2, v_toBind_1193_);
lean_closure_set(v___f_1212_, 3, v___f_1210_);
v___x_1213_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1189_, v_s_1204_);
v___x_1214_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1214_, 0, v___x_1213_);
v___x_1215_ = l_Lean_MessageData_ofFormat(v___x_1214_);
v___x_1216_ = l_Lean_logError___redArg(v_inst_1194_, v_inst_1195_, v_inst_1196_, v_inst_1197_, v___x_1215_);
v___x_1217_ = lean_apply_4(v_toBind_1193_, lean_box(0), lean_box(0), v___x_1216_, v___f_1212_);
return v___x_1217_;
}
else
{
lean_object* v_pos_1218_; uint8_t v___x_1219_; 
v_pos_1218_ = lean_ctor_get(v_s_1204_, 2);
v___x_1219_ = l_Lean_Parser_InputContext_atEnd(v_ictx_1189_, v_pos_1218_);
if (v___x_1219_ == 0)
{
lean_object* v___f_1220_; lean_object* v___x_1221_; lean_object* v___f_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___f_1220_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1220_, 0, v___f_1205_);
v___x_1221_ = lean_box(v___x_1192_);
lean_inc(v_toBind_1193_);
v___f_1222_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1222_, 0, v_toPure_1191_);
lean_closure_set(v___f_1222_, 1, v___x_1221_);
lean_closure_set(v___f_1222_, 2, v_toBind_1193_);
lean_closure_set(v___f_1222_, 3, v___f_1220_);
v___x_1223_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_1224_ = l_Lean_Parser_ParserState_mkError(v_s_1204_, v___x_1223_);
v___x_1225_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1189_, v___x_1224_);
v___x_1226_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1226_, 0, v___x_1225_);
v___x_1227_ = l_Lean_MessageData_ofFormat(v___x_1226_);
v___x_1228_ = l_Lean_logError___redArg(v_inst_1194_, v_inst_1195_, v_inst_1196_, v_inst_1197_, v___x_1227_);
v___x_1229_ = lean_apply_4(v_toBind_1193_, lean_box(0), lean_box(0), v___x_1228_, v___f_1222_);
return v___x_1229_;
}
else
{
lean_object* v___f_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
lean_dec_ref(v_s_1204_);
lean_dec_ref(v_inst_1197_);
lean_dec(v_inst_1196_);
lean_dec_ref(v_inst_1195_);
lean_dec_ref(v_inst_1194_);
lean_dec_ref(v_ictx_1189_);
v___f_1230_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1230_, 0, v___f_1205_);
v___x_1231_ = lean_box(v___y_1198_);
v___x_1232_ = lean_apply_2(v_toPure_1191_, lean_box(0), v___x_1231_);
v___x_1233_ = lean_apply_4(v_toBind_1193_, lean_box(0), lean_box(0), v___x_1232_, v___f_1230_);
return v___x_1233_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__6___boxed(lean_object* v_env_1234_, lean_object* v_p_1235_, lean_object* v_ictx_1236_, lean_object* v_s_1237_, lean_object* v_toPure_1238_, lean_object* v___x_1239_, lean_object* v_toBind_1240_, lean_object* v_inst_1241_, lean_object* v_inst_1242_, lean_object* v_inst_1243_, lean_object* v_inst_1244_, lean_object* v___y_1245_, lean_object* v_____do__lift_1246_){
_start:
{
uint8_t v___x_814__boxed_1247_; uint8_t v___y_819__boxed_1248_; lean_object* v_res_1249_; 
v___x_814__boxed_1247_ = lean_unbox(v___x_1239_);
v___y_819__boxed_1248_ = lean_unbox(v___y_1245_);
v_res_1249_ = l_Lean_Doc_parseContent_x27___redArg___lam__6(v_env_1234_, v_p_1235_, v_ictx_1236_, v_s_1237_, v_toPure_1238_, v___x_814__boxed_1247_, v_toBind_1240_, v_inst_1241_, v_inst_1242_, v_inst_1243_, v_inst_1244_, v___y_819__boxed_1248_, v_____do__lift_1246_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__3(lean_object* v_source_1250_, uint8_t v___x_1251_, lean_object* v___y_1252_, lean_object* v_inst_1253_, lean_object* v_env_1254_, lean_object* v_p_1255_, lean_object* v_toPure_1256_, lean_object* v_toBind_1257_, lean_object* v_inst_1258_, lean_object* v_inst_1259_, lean_object* v_inst_1260_, uint8_t v___y_1261_, lean_object* v_tok_1262_, lean_object* v___x_1263_, lean_object* v_____do__lift_1264_){
_start:
{
lean_object* v_ictx_1265_; lean_object* v___x_1266_; lean_object* v___y_1268_; lean_object* v___x_1275_; 
lean_inc_ref(v_source_1250_);
v_ictx_1265_ = l_Lean_Parser_mkInputContext___redArg(v_source_1250_, v_____do__lift_1264_, v___x_1251_, v___y_1252_);
v___x_1266_ = l_Lean_Parser_mkParserState(v_source_1250_);
lean_dec_ref(v_source_1250_);
v___x_1275_ = l_Lean_Syntax_getPos_x3f(v_tok_1262_, v___x_1251_);
if (lean_obj_tag(v___x_1275_) == 0)
{
lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1276_ = lean_obj_once(&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3, &l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3_once, _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3);
v___x_1277_ = l_panic___redArg(v___x_1263_, v___x_1276_);
v___y_1268_ = v___x_1277_;
goto v___jp_1267_;
}
else
{
lean_object* v_val_1278_; 
v_val_1278_ = lean_ctor_get(v___x_1275_, 0);
lean_inc(v_val_1278_);
lean_dec_ref_known(v___x_1275_, 1);
v___y_1268_ = v_val_1278_;
goto v___jp_1267_;
}
v___jp_1267_:
{
lean_object* v_getOptions_1269_; lean_object* v_s_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___f_1273_; lean_object* v___x_1274_; 
v_getOptions_1269_ = lean_ctor_get(v_inst_1253_, 0);
lean_inc(v_getOptions_1269_);
v_s_1270_ = l_Lean_Parser_ParserState_setPos(v___x_1266_, v___y_1268_);
v___x_1271_ = lean_box(v___x_1251_);
v___x_1272_ = lean_box(v___y_1261_);
lean_inc(v_toBind_1257_);
v___f_1273_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__6___boxed), 13, 12);
lean_closure_set(v___f_1273_, 0, v_env_1254_);
lean_closure_set(v___f_1273_, 1, v_p_1255_);
lean_closure_set(v___f_1273_, 2, v_ictx_1265_);
lean_closure_set(v___f_1273_, 3, v_s_1270_);
lean_closure_set(v___f_1273_, 4, v_toPure_1256_);
lean_closure_set(v___f_1273_, 5, v___x_1271_);
lean_closure_set(v___f_1273_, 6, v_toBind_1257_);
lean_closure_set(v___f_1273_, 7, v_inst_1258_);
lean_closure_set(v___f_1273_, 8, v_inst_1259_);
lean_closure_set(v___f_1273_, 9, v_inst_1260_);
lean_closure_set(v___f_1273_, 10, v_inst_1253_);
lean_closure_set(v___f_1273_, 11, v___x_1272_);
v___x_1274_ = lean_apply_4(v_toBind_1257_, lean_box(0), lean_box(0), v_getOptions_1269_, v___f_1273_);
return v___x_1274_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__3___boxed(lean_object* v_source_1279_, lean_object* v___x_1280_, lean_object* v___y_1281_, lean_object* v_inst_1282_, lean_object* v_env_1283_, lean_object* v_p_1284_, lean_object* v_toPure_1285_, lean_object* v_toBind_1286_, lean_object* v_inst_1287_, lean_object* v_inst_1288_, lean_object* v_inst_1289_, lean_object* v___y_1290_, lean_object* v_tok_1291_, lean_object* v___x_1292_, lean_object* v_____do__lift_1293_){
_start:
{
uint8_t v___x_908__boxed_1294_; uint8_t v___y_914__boxed_1295_; lean_object* v_res_1296_; 
v___x_908__boxed_1294_ = lean_unbox(v___x_1280_);
v___y_914__boxed_1295_ = lean_unbox(v___y_1290_);
v_res_1296_ = l_Lean_Doc_parseContent_x27___redArg___lam__3(v_source_1279_, v___x_908__boxed_1294_, v___y_1281_, v_inst_1282_, v_env_1283_, v_p_1284_, v_toPure_1285_, v_toBind_1286_, v_inst_1287_, v_inst_1288_, v_inst_1289_, v___y_914__boxed_1295_, v_tok_1291_, v___x_1292_, v_____do__lift_1293_);
lean_dec(v___x_1292_);
lean_dec(v_tok_1291_);
return v_res_1296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__4(lean_object* v_text_1297_, lean_object* v_inst_1298_, uint8_t v___x_1299_, lean_object* v_inst_1300_, lean_object* v_p_1301_, lean_object* v_toPure_1302_, lean_object* v_toBind_1303_, lean_object* v_inst_1304_, lean_object* v_inst_1305_, uint8_t v___y_1306_, lean_object* v_tok_1307_, lean_object* v___x_1308_, lean_object* v_env_1309_){
_start:
{
lean_object* v___y_1311_; lean_object* v___y_1312_; lean_object* v___y_1319_; lean_object* v___x_1323_; 
v___x_1323_ = l_Lean_Syntax_getTailPos_x3f(v_tok_1307_, v___x_1299_);
if (lean_obj_tag(v___x_1323_) == 0)
{
lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1324_ = lean_obj_once(&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3, &l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3_once, _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3);
v___x_1325_ = l_panic___redArg(v___x_1308_, v___x_1324_);
v___y_1319_ = v___x_1325_;
goto v___jp_1318_;
}
else
{
lean_object* v_val_1326_; 
v_val_1326_ = lean_ctor_get(v___x_1323_, 0);
lean_inc(v_val_1326_);
lean_dec_ref_known(v___x_1323_, 1);
v___y_1319_ = v_val_1326_;
goto v___jp_1318_;
}
v___jp_1310_:
{
lean_object* v_getFileName_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___f_1316_; lean_object* v___x_1317_; 
v_getFileName_1313_ = lean_ctor_get(v_inst_1298_, 2);
lean_inc(v_getFileName_1313_);
v___x_1314_ = lean_box(v___x_1299_);
v___x_1315_ = lean_box(v___y_1306_);
lean_inc(v_toBind_1303_);
v___f_1316_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__3___boxed), 15, 14);
lean_closure_set(v___f_1316_, 0, v___y_1311_);
lean_closure_set(v___f_1316_, 1, v___x_1314_);
lean_closure_set(v___f_1316_, 2, v___y_1312_);
lean_closure_set(v___f_1316_, 3, v_inst_1300_);
lean_closure_set(v___f_1316_, 4, v_env_1309_);
lean_closure_set(v___f_1316_, 5, v_p_1301_);
lean_closure_set(v___f_1316_, 6, v_toPure_1302_);
lean_closure_set(v___f_1316_, 7, v_toBind_1303_);
lean_closure_set(v___f_1316_, 8, v_inst_1304_);
lean_closure_set(v___f_1316_, 9, v_inst_1298_);
lean_closure_set(v___f_1316_, 10, v_inst_1305_);
lean_closure_set(v___f_1316_, 11, v___x_1315_);
lean_closure_set(v___f_1316_, 12, v_tok_1307_);
lean_closure_set(v___f_1316_, 13, v___x_1308_);
v___x_1317_ = lean_apply_4(v_toBind_1303_, lean_box(0), lean_box(0), v_getFileName_1313_, v___f_1316_);
return v___x_1317_;
}
v___jp_1318_:
{
lean_object* v_source_1320_; lean_object* v___x_1321_; uint8_t v___x_1322_; 
v_source_1320_ = lean_ctor_get(v_text_1297_, 0);
lean_inc_ref(v_source_1320_);
lean_dec_ref(v_text_1297_);
v___x_1321_ = lean_string_utf8_byte_size(v_source_1320_);
v___x_1322_ = lean_nat_dec_le(v___y_1319_, v___x_1321_);
if (v___x_1322_ == 0)
{
lean_dec(v___y_1319_);
v___y_1311_ = v_source_1320_;
v___y_1312_ = v___x_1321_;
goto v___jp_1310_;
}
else
{
v___y_1311_ = v_source_1320_;
v___y_1312_ = v___y_1319_;
goto v___jp_1310_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__4___boxed(lean_object* v_text_1327_, lean_object* v_inst_1328_, lean_object* v___x_1329_, lean_object* v_inst_1330_, lean_object* v_p_1331_, lean_object* v_toPure_1332_, lean_object* v_toBind_1333_, lean_object* v_inst_1334_, lean_object* v_inst_1335_, lean_object* v___y_1336_, lean_object* v_tok_1337_, lean_object* v___x_1338_, lean_object* v_env_1339_){
_start:
{
uint8_t v___x_973__boxed_1340_; uint8_t v___y_977__boxed_1341_; lean_object* v_res_1342_; 
v___x_973__boxed_1340_ = lean_unbox(v___x_1329_);
v___y_977__boxed_1341_ = lean_unbox(v___y_1336_);
v_res_1342_ = l_Lean_Doc_parseContent_x27___redArg___lam__4(v_text_1327_, v_inst_1328_, v___x_973__boxed_1340_, v_inst_1330_, v_p_1331_, v_toPure_1332_, v_toBind_1333_, v_inst_1334_, v_inst_1335_, v___y_977__boxed_1341_, v_tok_1337_, v___x_1338_, v_env_1339_);
return v_res_1342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__5(lean_object* v_inst_1343_, lean_object* v_inst_1344_, uint8_t v___x_1345_, lean_object* v_inst_1346_, lean_object* v_p_1347_, lean_object* v_toPure_1348_, lean_object* v_toBind_1349_, lean_object* v_inst_1350_, lean_object* v_inst_1351_, uint8_t v___y_1352_, lean_object* v_tok_1353_, lean_object* v___x_1354_, lean_object* v_text_1355_){
_start:
{
lean_object* v_getEnv_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___f_1359_; lean_object* v___x_1360_; 
v_getEnv_1356_ = lean_ctor_get(v_inst_1343_, 0);
lean_inc(v_getEnv_1356_);
lean_dec_ref(v_inst_1343_);
v___x_1357_ = lean_box(v___x_1345_);
v___x_1358_ = lean_box(v___y_1352_);
lean_inc(v_toBind_1349_);
v___f_1359_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__4___boxed), 13, 12);
lean_closure_set(v___f_1359_, 0, v_text_1355_);
lean_closure_set(v___f_1359_, 1, v_inst_1344_);
lean_closure_set(v___f_1359_, 2, v___x_1357_);
lean_closure_set(v___f_1359_, 3, v_inst_1346_);
lean_closure_set(v___f_1359_, 4, v_p_1347_);
lean_closure_set(v___f_1359_, 5, v_toPure_1348_);
lean_closure_set(v___f_1359_, 6, v_toBind_1349_);
lean_closure_set(v___f_1359_, 7, v_inst_1350_);
lean_closure_set(v___f_1359_, 8, v_inst_1351_);
lean_closure_set(v___f_1359_, 9, v___x_1358_);
lean_closure_set(v___f_1359_, 10, v_tok_1353_);
lean_closure_set(v___f_1359_, 11, v___x_1354_);
v___x_1360_ = lean_apply_4(v_toBind_1349_, lean_box(0), lean_box(0), v_getEnv_1356_, v___f_1359_);
return v___x_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__5___boxed(lean_object* v_inst_1361_, lean_object* v_inst_1362_, lean_object* v___x_1363_, lean_object* v_inst_1364_, lean_object* v_p_1365_, lean_object* v_toPure_1366_, lean_object* v_toBind_1367_, lean_object* v_inst_1368_, lean_object* v_inst_1369_, lean_object* v___y_1370_, lean_object* v_tok_1371_, lean_object* v___x_1372_, lean_object* v_text_1373_){
_start:
{
uint8_t v___x_1030__boxed_1374_; uint8_t v___y_1034__boxed_1375_; lean_object* v_res_1376_; 
v___x_1030__boxed_1374_ = lean_unbox(v___x_1363_);
v___y_1034__boxed_1375_ = lean_unbox(v___y_1370_);
v_res_1376_ = l_Lean_Doc_parseContent_x27___redArg___lam__5(v_inst_1361_, v_inst_1362_, v___x_1030__boxed_1374_, v_inst_1364_, v_p_1365_, v_toPure_1366_, v_toBind_1367_, v_inst_1368_, v_inst_1369_, v___y_1034__boxed_1375_, v_tok_1371_, v___x_1372_, v_text_1373_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__7(lean_object* v_st_1377_, lean_object* v_toPure_1378_, uint8_t v_err_1379_){
_start:
{
lean_object* v_stxStack_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
v_stxStack_1380_ = lean_ctor_get(v_st_1377_, 0);
v___x_1381_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1380_);
v___x_1382_ = lean_box(v_err_1379_);
v___x_1383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1381_);
lean_ctor_set(v___x_1383_, 1, v___x_1382_);
v___x_1384_ = lean_apply_2(v_toPure_1378_, lean_box(0), v___x_1383_);
return v___x_1384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__7___boxed(lean_object* v_st_1385_, lean_object* v_toPure_1386_, lean_object* v_err_1387_){
_start:
{
uint8_t v_err_boxed_1388_; lean_object* v_res_1389_; 
v_err_boxed_1388_ = lean_unbox(v_err_1387_);
v_res_1389_ = l_Lean_Doc_parseContent_x27___redArg___lam__7(v_st_1385_, v_toPure_1386_, v_err_boxed_1388_);
lean_dec_ref(v_st_1385_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__13(lean_object* v_env_1390_, lean_object* v_contents_1391_, lean_object* v_p_1392_, lean_object* v_ictx_1393_, lean_object* v_toPure_1394_, uint8_t v___x_1395_, lean_object* v_toBind_1396_, lean_object* v_inst_1397_, lean_object* v_inst_1398_, lean_object* v_inst_1399_, lean_object* v_inst_1400_, lean_object* v_____do__lift_1401_){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v_st_1407_; lean_object* v___f_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; 
v___x_1402_ = lean_box(0);
v___x_1403_ = lean_box(0);
lean_inc_ref(v_env_1390_);
v___x_1404_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1404_, 0, v_env_1390_);
lean_ctor_set(v___x_1404_, 1, v_____do__lift_1401_);
lean_ctor_set(v___x_1404_, 2, v___x_1402_);
lean_ctor_set(v___x_1404_, 3, v___x_1403_);
v___x_1405_ = l_Lean_Parser_getTokenTable(v_env_1390_);
lean_dec_ref(v_env_1390_);
v___x_1406_ = l_Lean_Parser_mkParserState(v_contents_1391_);
lean_inc_ref(v_ictx_1393_);
v_st_1407_ = l_Lean_Parser_ParserFn_run(v_p_1392_, v_ictx_1393_, v___x_1404_, v___x_1405_, v___x_1406_);
lean_inc(v_toPure_1394_);
lean_inc_ref_n(v_st_1407_, 2);
v___f_1408_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_1408_, 0, v_st_1407_);
lean_closure_set(v___f_1408_, 1, v_toPure_1394_);
v___x_1409_ = l_Lean_Parser_ParserState_allErrors(v_st_1407_);
v___x_1410_ = lean_array_get_size(v___x_1409_);
lean_dec_ref(v___x_1409_);
v___x_1411_ = lean_unsigned_to_nat(0u);
v___x_1412_ = lean_nat_dec_eq(v___x_1410_, v___x_1411_);
if (v___x_1412_ == 0)
{
lean_object* v___f_1413_; lean_object* v___x_1414_; lean_object* v___f_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; 
v___f_1413_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1413_, 0, v___f_1408_);
v___x_1414_ = lean_box(v___x_1395_);
lean_inc(v_toBind_1396_);
v___f_1415_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1415_, 0, v_toPure_1394_);
lean_closure_set(v___f_1415_, 1, v___x_1414_);
lean_closure_set(v___f_1415_, 2, v_toBind_1396_);
lean_closure_set(v___f_1415_, 3, v___f_1413_);
v___x_1416_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1393_, v_st_1407_);
v___x_1417_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1417_, 0, v___x_1416_);
v___x_1418_ = l_Lean_MessageData_ofFormat(v___x_1417_);
v___x_1419_ = l_Lean_logError___redArg(v_inst_1397_, v_inst_1398_, v_inst_1399_, v_inst_1400_, v___x_1418_);
v___x_1420_ = lean_apply_4(v_toBind_1396_, lean_box(0), lean_box(0), v___x_1419_, v___f_1415_);
return v___x_1420_;
}
else
{
lean_object* v_pos_1421_; uint8_t v___x_1422_; 
v_pos_1421_ = lean_ctor_get(v_st_1407_, 2);
v___x_1422_ = l_Lean_Parser_InputContext_atEnd(v_ictx_1393_, v_pos_1421_);
if (v___x_1422_ == 0)
{
lean_object* v___f_1423_; lean_object* v___x_1424_; lean_object* v___f_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; 
v___f_1423_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1423_, 0, v___f_1408_);
v___x_1424_ = lean_box(v___x_1395_);
lean_inc(v_toBind_1396_);
v___f_1425_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1425_, 0, v_toPure_1394_);
lean_closure_set(v___f_1425_, 1, v___x_1424_);
lean_closure_set(v___f_1425_, 2, v_toBind_1396_);
lean_closure_set(v___f_1425_, 3, v___f_1423_);
v___x_1426_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_1427_ = l_Lean_Parser_ParserState_mkError(v_st_1407_, v___x_1426_);
v___x_1428_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1393_, v___x_1427_);
v___x_1429_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1429_, 0, v___x_1428_);
v___x_1430_ = l_Lean_MessageData_ofFormat(v___x_1429_);
v___x_1431_ = l_Lean_logError___redArg(v_inst_1397_, v_inst_1398_, v_inst_1399_, v_inst_1400_, v___x_1430_);
v___x_1432_ = lean_apply_4(v_toBind_1396_, lean_box(0), lean_box(0), v___x_1431_, v___f_1425_);
return v___x_1432_;
}
else
{
lean_object* v___f_1433_; uint8_t v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; 
lean_dec_ref(v_st_1407_);
lean_dec_ref(v_inst_1400_);
lean_dec(v_inst_1399_);
lean_dec_ref(v_inst_1398_);
lean_dec_ref(v_inst_1397_);
lean_dec_ref(v_ictx_1393_);
v___f_1433_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1433_, 0, v___f_1408_);
v___x_1434_ = 0;
v___x_1435_ = lean_box(v___x_1434_);
v___x_1436_ = lean_apply_2(v_toPure_1394_, lean_box(0), v___x_1435_);
v___x_1437_ = lean_apply_4(v_toBind_1396_, lean_box(0), lean_box(0), v___x_1436_, v___f_1433_);
return v___x_1437_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__13___boxed(lean_object* v_env_1438_, lean_object* v_contents_1439_, lean_object* v_p_1440_, lean_object* v_ictx_1441_, lean_object* v_toPure_1442_, lean_object* v___x_1443_, lean_object* v_toBind_1444_, lean_object* v_inst_1445_, lean_object* v_inst_1446_, lean_object* v_inst_1447_, lean_object* v_inst_1448_, lean_object* v_____do__lift_1449_){
_start:
{
uint8_t v___x_1069__boxed_1450_; lean_object* v_res_1451_; 
v___x_1069__boxed_1450_ = lean_unbox(v___x_1443_);
v_res_1451_ = l_Lean_Doc_parseContent_x27___redArg___lam__13(v_env_1438_, v_contents_1439_, v_p_1440_, v_ictx_1441_, v_toPure_1442_, v___x_1069__boxed_1450_, v_toBind_1444_, v_inst_1445_, v_inst_1446_, v_inst_1447_, v_inst_1448_, v_____do__lift_1449_);
lean_dec_ref(v_contents_1439_);
return v_res_1451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__8(lean_object* v_inst_1452_, lean_object* v_contents_1453_, uint8_t v___x_1454_, lean_object* v_env_1455_, lean_object* v_p_1456_, lean_object* v_toPure_1457_, lean_object* v_toBind_1458_, lean_object* v_inst_1459_, lean_object* v_inst_1460_, lean_object* v_inst_1461_, lean_object* v_____do__lift_1462_){
_start:
{
lean_object* v_getOptions_1463_; lean_object* v___x_1464_; lean_object* v_ictx_1465_; lean_object* v___x_1466_; lean_object* v___f_1467_; lean_object* v___x_1468_; 
v_getOptions_1463_ = lean_ctor_get(v_inst_1452_, 0);
lean_inc(v_getOptions_1463_);
v___x_1464_ = lean_string_utf8_byte_size(v_contents_1453_);
lean_inc_ref(v_contents_1453_);
v_ictx_1465_ = l_Lean_Parser_mkInputContext___redArg(v_contents_1453_, v_____do__lift_1462_, v___x_1454_, v___x_1464_);
v___x_1466_ = lean_box(v___x_1454_);
lean_inc(v_toBind_1458_);
v___f_1467_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__13___boxed), 12, 11);
lean_closure_set(v___f_1467_, 0, v_env_1455_);
lean_closure_set(v___f_1467_, 1, v_contents_1453_);
lean_closure_set(v___f_1467_, 2, v_p_1456_);
lean_closure_set(v___f_1467_, 3, v_ictx_1465_);
lean_closure_set(v___f_1467_, 4, v_toPure_1457_);
lean_closure_set(v___f_1467_, 5, v___x_1466_);
lean_closure_set(v___f_1467_, 6, v_toBind_1458_);
lean_closure_set(v___f_1467_, 7, v_inst_1459_);
lean_closure_set(v___f_1467_, 8, v_inst_1460_);
lean_closure_set(v___f_1467_, 9, v_inst_1461_);
lean_closure_set(v___f_1467_, 10, v_inst_1452_);
v___x_1468_ = lean_apply_4(v_toBind_1458_, lean_box(0), lean_box(0), v_getOptions_1463_, v___f_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__8___boxed(lean_object* v_inst_1469_, lean_object* v_contents_1470_, lean_object* v___x_1471_, lean_object* v_env_1472_, lean_object* v_p_1473_, lean_object* v_toPure_1474_, lean_object* v_toBind_1475_, lean_object* v_inst_1476_, lean_object* v_inst_1477_, lean_object* v_inst_1478_, lean_object* v_____do__lift_1479_){
_start:
{
uint8_t v___x_1156__boxed_1480_; lean_object* v_res_1481_; 
v___x_1156__boxed_1480_ = lean_unbox(v___x_1471_);
v_res_1481_ = l_Lean_Doc_parseContent_x27___redArg___lam__8(v_inst_1469_, v_contents_1470_, v___x_1156__boxed_1480_, v_env_1472_, v_p_1473_, v_toPure_1474_, v_toBind_1475_, v_inst_1476_, v_inst_1477_, v_inst_1478_, v_____do__lift_1479_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__9(lean_object* v_inst_1482_, lean_object* v_inst_1483_, lean_object* v_contents_1484_, uint8_t v___x_1485_, lean_object* v_p_1486_, lean_object* v_toPure_1487_, lean_object* v_toBind_1488_, lean_object* v_inst_1489_, lean_object* v_inst_1490_, lean_object* v_env_1491_){
_start:
{
lean_object* v_getFileName_1492_; lean_object* v___x_1493_; lean_object* v___f_1494_; lean_object* v___x_1495_; 
v_getFileName_1492_ = lean_ctor_get(v_inst_1482_, 2);
lean_inc(v_getFileName_1492_);
v___x_1493_ = lean_box(v___x_1485_);
lean_inc(v_toBind_1488_);
v___f_1494_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__8___boxed), 11, 10);
lean_closure_set(v___f_1494_, 0, v_inst_1483_);
lean_closure_set(v___f_1494_, 1, v_contents_1484_);
lean_closure_set(v___f_1494_, 2, v___x_1493_);
lean_closure_set(v___f_1494_, 3, v_env_1491_);
lean_closure_set(v___f_1494_, 4, v_p_1486_);
lean_closure_set(v___f_1494_, 5, v_toPure_1487_);
lean_closure_set(v___f_1494_, 6, v_toBind_1488_);
lean_closure_set(v___f_1494_, 7, v_inst_1489_);
lean_closure_set(v___f_1494_, 8, v_inst_1482_);
lean_closure_set(v___f_1494_, 9, v_inst_1490_);
v___x_1495_ = lean_apply_4(v_toBind_1488_, lean_box(0), lean_box(0), v_getFileName_1492_, v___f_1494_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__9___boxed(lean_object* v_inst_1496_, lean_object* v_inst_1497_, lean_object* v_contents_1498_, lean_object* v___x_1499_, lean_object* v_p_1500_, lean_object* v_toPure_1501_, lean_object* v_toBind_1502_, lean_object* v_inst_1503_, lean_object* v_inst_1504_, lean_object* v_env_1505_){
_start:
{
uint8_t v___x_1183__boxed_1506_; lean_object* v_res_1507_; 
v___x_1183__boxed_1506_ = lean_unbox(v___x_1499_);
v_res_1507_ = l_Lean_Doc_parseContent_x27___redArg___lam__9(v_inst_1496_, v_inst_1497_, v_contents_1498_, v___x_1183__boxed_1506_, v_p_1500_, v_toPure_1501_, v_toBind_1502_, v_inst_1503_, v_inst_1504_, v_env_1505_);
return v_res_1507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg(lean_object* v_inst_1508_, lean_object* v_inst_1509_, lean_object* v_inst_1510_, lean_object* v_inst_1511_, lean_object* v_inst_1512_, lean_object* v_inst_1513_, lean_object* v_p_1514_, lean_object* v_tok_1515_, lean_object* v_contents_1516_){
_start:
{
lean_object* v___x_1517_; uint8_t v___x_1518_; uint8_t v___y_1520_; lean_object* v___x_1535_; 
v___x_1517_ = lean_unsigned_to_nat(0u);
v___x_1518_ = 1;
v___x_1535_ = l_Lean_Syntax_getPos_x3f(v_tok_1515_, v___x_1518_);
if (lean_obj_tag(v___x_1535_) == 0)
{
v___y_1520_ = v___x_1518_;
goto v___jp_1519_;
}
else
{
uint8_t v___x_1536_; 
lean_dec_ref_known(v___x_1535_, 1);
v___x_1536_ = 0;
v___y_1520_ = v___x_1536_;
goto v___jp_1519_;
}
v___jp_1519_:
{
if (v___y_1520_ == 0)
{
lean_object* v_toApplicative_1521_; lean_object* v_toBind_1522_; lean_object* v_toPure_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___f_1526_; lean_object* v___x_1527_; 
v_toApplicative_1521_ = lean_ctor_get(v_inst_1508_, 0);
lean_dec_ref(v_contents_1516_);
v_toBind_1522_ = lean_ctor_get(v_inst_1508_, 1);
lean_inc_n(v_toBind_1522_, 2);
v_toPure_1523_ = lean_ctor_get(v_toApplicative_1521_, 1);
lean_inc(v_toPure_1523_);
v___x_1524_ = lean_box(v___x_1518_);
v___x_1525_ = lean_box(v___y_1520_);
v___f_1526_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__5___boxed), 13, 12);
lean_closure_set(v___f_1526_, 0, v_inst_1510_);
lean_closure_set(v___f_1526_, 1, v_inst_1512_);
lean_closure_set(v___f_1526_, 2, v___x_1524_);
lean_closure_set(v___f_1526_, 3, v_inst_1513_);
lean_closure_set(v___f_1526_, 4, v_p_1514_);
lean_closure_set(v___f_1526_, 5, v_toPure_1523_);
lean_closure_set(v___f_1526_, 6, v_toBind_1522_);
lean_closure_set(v___f_1526_, 7, v_inst_1508_);
lean_closure_set(v___f_1526_, 8, v_inst_1511_);
lean_closure_set(v___f_1526_, 9, v___x_1525_);
lean_closure_set(v___f_1526_, 10, v_tok_1515_);
lean_closure_set(v___f_1526_, 11, v___x_1517_);
v___x_1527_ = lean_apply_4(v_toBind_1522_, lean_box(0), lean_box(0), v_inst_1509_, v___f_1526_);
return v___x_1527_;
}
else
{
lean_object* v_toApplicative_1528_; lean_object* v_toBind_1529_; lean_object* v_toPure_1530_; lean_object* v_getEnv_1531_; lean_object* v___x_1532_; lean_object* v___f_1533_; lean_object* v___x_1534_; 
v_toApplicative_1528_ = lean_ctor_get(v_inst_1508_, 0);
lean_dec(v_tok_1515_);
lean_dec(v_inst_1509_);
v_toBind_1529_ = lean_ctor_get(v_inst_1508_, 1);
lean_inc_n(v_toBind_1529_, 2);
v_toPure_1530_ = lean_ctor_get(v_toApplicative_1528_, 1);
lean_inc(v_toPure_1530_);
v_getEnv_1531_ = lean_ctor_get(v_inst_1510_, 0);
lean_inc(v_getEnv_1531_);
lean_dec_ref(v_inst_1510_);
v___x_1532_ = lean_box(v___x_1518_);
v___f_1533_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__9___boxed), 10, 9);
lean_closure_set(v___f_1533_, 0, v_inst_1512_);
lean_closure_set(v___f_1533_, 1, v_inst_1513_);
lean_closure_set(v___f_1533_, 2, v_contents_1516_);
lean_closure_set(v___f_1533_, 3, v___x_1532_);
lean_closure_set(v___f_1533_, 4, v_p_1514_);
lean_closure_set(v___f_1533_, 5, v_toPure_1530_);
lean_closure_set(v___f_1533_, 6, v_toBind_1529_);
lean_closure_set(v___f_1533_, 7, v_inst_1508_);
lean_closure_set(v___f_1533_, 8, v_inst_1511_);
v___x_1534_ = lean_apply_4(v_toBind_1529_, lean_box(0), lean_box(0), v_getEnv_1531_, v___f_1533_);
return v___x_1534_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27(lean_object* v_m_1537_, lean_object* v_inst_1538_, lean_object* v_inst_1539_, lean_object* v_inst_1540_, lean_object* v_inst_1541_, lean_object* v_inst_1542_, lean_object* v_inst_1543_, lean_object* v_p_1544_, lean_object* v_tok_1545_, lean_object* v_contents_1546_){
_start:
{
lean_object* v___x_1547_; 
v___x_1547_ = l_Lean_Doc_parseContent_x27___redArg(v_inst_1538_, v_inst_1539_, v_inst_1540_, v_inst_1541_, v_inst_1542_, v_inst_1543_, v_p_1544_, v_tok_1545_, v_contents_1546_);
return v___x_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode___redArg(lean_object* v_inst_1548_, lean_object* v_inst_1549_, lean_object* v_inst_1550_, lean_object* v_inst_1551_, lean_object* v_inst_1552_, lean_object* v_inst_1553_, lean_object* v_p_1554_, lean_object* v_c_1555_){
_start:
{
lean_object* v___x_1556_; lean_object* v___x_1557_; 
v___x_1556_ = l_Lean_TSyntax_getVersoCode(v_c_1555_);
v___x_1557_ = l_Lean_Doc_parseContent___redArg(v_inst_1548_, v_inst_1549_, v_inst_1550_, v_inst_1551_, v_inst_1552_, v_inst_1553_, v_p_1554_, v_c_1555_, v___x_1556_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode(lean_object* v_m_1558_, lean_object* v_inst_1559_, lean_object* v_inst_1560_, lean_object* v_inst_1561_, lean_object* v_inst_1562_, lean_object* v_inst_1563_, lean_object* v_inst_1564_, lean_object* v_p_1565_, lean_object* v_c_1566_){
_start:
{
lean_object* v___x_1567_; 
v___x_1567_ = l_Lean_Doc_parseVersoCode___redArg(v_inst_1559_, v_inst_1560_, v_inst_1561_, v_inst_1562_, v_inst_1563_, v_inst_1564_, v_p_1565_, v_c_1566_);
return v___x_1567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCodeBlock___redArg(lean_object* v_inst_1568_, lean_object* v_inst_1569_, lean_object* v_inst_1570_, lean_object* v_inst_1571_, lean_object* v_inst_1572_, lean_object* v_inst_1573_, lean_object* v_p_1574_, lean_object* v_c_1575_){
_start:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; 
v___x_1576_ = l_Lean_TSyntax_getVersoCodeBlock(v_c_1575_);
v___x_1577_ = l_Lean_Doc_parseContent___redArg(v_inst_1568_, v_inst_1569_, v_inst_1570_, v_inst_1571_, v_inst_1572_, v_inst_1573_, v_p_1574_, v_c_1575_, v___x_1576_);
return v___x_1577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCodeBlock(lean_object* v_m_1578_, lean_object* v_inst_1579_, lean_object* v_inst_1580_, lean_object* v_inst_1581_, lean_object* v_inst_1582_, lean_object* v_inst_1583_, lean_object* v_inst_1584_, lean_object* v_p_1585_, lean_object* v_c_1586_){
_start:
{
lean_object* v___x_1587_; 
v___x_1587_ = l_Lean_Doc_parseVersoCodeBlock___redArg(v_inst_1579_, v_inst_1580_, v_inst_1581_, v_inst_1582_, v_inst_1583_, v_inst_1584_, v_p_1585_, v_c_1586_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode_x27___redArg(lean_object* v_inst_1588_, lean_object* v_inst_1589_, lean_object* v_inst_1590_, lean_object* v_inst_1591_, lean_object* v_inst_1592_, lean_object* v_inst_1593_, lean_object* v_p_1594_, lean_object* v_c_1595_){
_start:
{
lean_object* v___x_1596_; lean_object* v___x_1597_; 
v___x_1596_ = l_Lean_TSyntax_getVersoCode(v_c_1595_);
v___x_1597_ = l_Lean_Doc_parseContent_x27___redArg(v_inst_1588_, v_inst_1589_, v_inst_1590_, v_inst_1591_, v_inst_1592_, v_inst_1593_, v_p_1594_, v_c_1595_, v___x_1596_);
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode_x27(lean_object* v_m_1598_, lean_object* v_inst_1599_, lean_object* v_inst_1600_, lean_object* v_inst_1601_, lean_object* v_inst_1602_, lean_object* v_inst_1603_, lean_object* v_inst_1604_, lean_object* v_p_1605_, lean_object* v_c_1606_){
_start:
{
lean_object* v___x_1607_; 
v___x_1607_ = l_Lean_Doc_parseVersoCode_x27___redArg(v_inst_1599_, v_inst_1600_, v_inst_1601_, v_inst_1602_, v_inst_1603_, v_inst_1604_, v_p_1605_, v_c_1606_);
return v___x_1607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit___redArg(lean_object* v_inst_1608_, lean_object* v_inst_1609_, lean_object* v_inst_1610_, lean_object* v_inst_1611_, lean_object* v_inst_1612_, lean_object* v_inst_1613_, lean_object* v_p_1614_, lean_object* v_s_1615_){
_start:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; 
v___x_1616_ = l_Lean_TSyntax_getString(v_s_1615_);
v___x_1617_ = l_Lean_Doc_parseContent___redArg(v_inst_1608_, v_inst_1609_, v_inst_1610_, v_inst_1611_, v_inst_1612_, v_inst_1613_, v_p_1614_, v_s_1615_, v___x_1616_);
return v___x_1617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit(lean_object* v_m_1618_, lean_object* v_inst_1619_, lean_object* v_inst_1620_, lean_object* v_inst_1621_, lean_object* v_inst_1622_, lean_object* v_inst_1623_, lean_object* v_inst_1624_, lean_object* v_p_1625_, lean_object* v_s_1626_){
_start:
{
lean_object* v___x_1627_; 
v___x_1627_ = l_Lean_Doc_parseStrLit___redArg(v_inst_1619_, v_inst_1620_, v_inst_1621_, v_inst_1622_, v_inst_1623_, v_inst_1624_, v_p_1625_, v_s_1626_);
return v___x_1627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit_x27___redArg(lean_object* v_inst_1628_, lean_object* v_inst_1629_, lean_object* v_inst_1630_, lean_object* v_inst_1631_, lean_object* v_inst_1632_, lean_object* v_inst_1633_, lean_object* v_p_1634_, lean_object* v_s_1635_){
_start:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; 
v___x_1636_ = l_Lean_TSyntax_getString(v_s_1635_);
v___x_1637_ = l_Lean_Doc_parseContent_x27___redArg(v_inst_1628_, v_inst_1629_, v_inst_1630_, v_inst_1631_, v_inst_1632_, v_inst_1633_, v_p_1634_, v_s_1635_, v___x_1636_);
return v___x_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit_x27(lean_object* v_m_1638_, lean_object* v_inst_1639_, lean_object* v_inst_1640_, lean_object* v_inst_1641_, lean_object* v_inst_1642_, lean_object* v_inst_1643_, lean_object* v_inst_1644_, lean_object* v_p_1645_, lean_object* v_s_1646_){
_start:
{
lean_object* v___x_1647_; 
v___x_1647_ = l_Lean_Doc_parseStrLit_x27___redArg(v_inst_1639_, v_inst_1640_, v_inst_1641_, v_inst_1642_, v_inst_1643_, v_inst_1644_, v_p_1645_, v_s_1646_);
return v___x_1647_;
}
}
lean_object* runtime_initialize_Lean_Parser_Extension(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_View(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Attach(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Mem(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_DocString_Builtin_Parsing(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Parser_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_View(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Mem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_DocString_Builtin_Parsing(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Parser_Extension(uint8_t builtin);
lean_object* initialize_Lean_DocString_Syntax(uint8_t builtin);
lean_object* initialize_Lean_DocString_View(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Attach(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Mem(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_DocString_Builtin_Parsing(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Parser_Extension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_View(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Mem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_DocString_Builtin_Parsing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_DocString_Builtin_Parsing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_DocString_Builtin_Parsing(builtin);
}
#ifdef __cplusplus
}
#endif
