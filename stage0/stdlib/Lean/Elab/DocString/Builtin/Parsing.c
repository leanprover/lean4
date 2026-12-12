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
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_match__1_splitter___redArg(lean_object* v_x_780_, lean_object* v_h__1_781_, lean_object* v_h__2_782_, lean_object* v_h__3_783_, lean_object* v_h__4_784_){
_start:
{
switch(lean_obj_tag(v_x_780_))
{
case 0:
{
lean_object* v___x_785_; lean_object* v___x_786_; 
lean_dec(v_h__3_783_);
lean_dec(v_h__2_782_);
lean_dec(v_h__1_781_);
v___x_785_ = lean_box(0);
v___x_786_ = lean_apply_1(v_h__4_784_, v___x_785_);
return v___x_786_;
}
case 1:
{
lean_object* v_info_787_; lean_object* v_kind_788_; lean_object* v_args_789_; lean_object* v___x_790_; 
lean_dec(v_h__4_784_);
lean_dec(v_h__3_783_);
lean_dec(v_h__2_782_);
v_info_787_ = lean_ctor_get(v_x_780_, 0);
lean_inc(v_info_787_);
v_kind_788_ = lean_ctor_get(v_x_780_, 1);
lean_inc(v_kind_788_);
v_args_789_ = lean_ctor_get(v_x_780_, 2);
lean_inc_ref(v_args_789_);
lean_dec_ref_known(v_x_780_, 3);
v___x_790_ = lean_apply_3(v_h__1_781_, v_info_787_, v_kind_788_, v_args_789_);
return v___x_790_;
}
case 2:
{
lean_object* v_info_791_; lean_object* v_val_792_; lean_object* v___x_793_; 
lean_dec(v_h__4_784_);
lean_dec(v_h__2_782_);
lean_dec(v_h__1_781_);
v_info_791_ = lean_ctor_get(v_x_780_, 0);
lean_inc(v_info_791_);
v_val_792_ = lean_ctor_get(v_x_780_, 1);
lean_inc_ref(v_val_792_);
lean_dec_ref_known(v_x_780_, 2);
v___x_793_ = lean_apply_2(v_h__3_783_, v_info_791_, v_val_792_);
return v___x_793_;
}
default: 
{
lean_object* v_info_794_; lean_object* v_rawVal_795_; lean_object* v_val_796_; lean_object* v_preresolved_797_; lean_object* v___x_798_; 
lean_dec(v_h__4_784_);
lean_dec(v_h__3_783_);
lean_dec(v_h__1_781_);
v_info_794_ = lean_ctor_get(v_x_780_, 0);
lean_inc(v_info_794_);
v_rawVal_795_ = lean_ctor_get(v_x_780_, 1);
lean_inc_ref(v_rawVal_795_);
v_val_796_ = lean_ctor_get(v_x_780_, 2);
lean_inc(v_val_796_);
v_preresolved_797_ = lean_ctor_get(v_x_780_, 3);
lean_inc(v_preresolved_797_);
lean_dec_ref_known(v_x_780_, 4);
v___x_798_ = lean_apply_4(v_h__2_782_, v_info_794_, v_rawVal_795_, v_val_796_, v_preresolved_797_);
return v___x_798_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_match__1_splitter(lean_object* v_motive_799_, lean_object* v_x_800_, lean_object* v_h__1_801_, lean_object* v_h__2_802_, lean_object* v_h__3_803_, lean_object* v_h__4_804_){
_start:
{
switch(lean_obj_tag(v_x_800_))
{
case 0:
{
lean_object* v___x_805_; lean_object* v___x_806_; 
lean_dec(v_h__3_803_);
lean_dec(v_h__2_802_);
lean_dec(v_h__1_801_);
v___x_805_ = lean_box(0);
v___x_806_ = lean_apply_1(v_h__4_804_, v___x_805_);
return v___x_806_;
}
case 1:
{
lean_object* v_info_807_; lean_object* v_kind_808_; lean_object* v_args_809_; lean_object* v___x_810_; 
lean_dec(v_h__4_804_);
lean_dec(v_h__3_803_);
lean_dec(v_h__2_802_);
v_info_807_ = lean_ctor_get(v_x_800_, 0);
lean_inc(v_info_807_);
v_kind_808_ = lean_ctor_get(v_x_800_, 1);
lean_inc(v_kind_808_);
v_args_809_ = lean_ctor_get(v_x_800_, 2);
lean_inc_ref(v_args_809_);
lean_dec_ref_known(v_x_800_, 3);
v___x_810_ = lean_apply_3(v_h__1_801_, v_info_807_, v_kind_808_, v_args_809_);
return v___x_810_;
}
case 2:
{
lean_object* v_info_811_; lean_object* v_val_812_; lean_object* v___x_813_; 
lean_dec(v_h__4_804_);
lean_dec(v_h__2_802_);
lean_dec(v_h__1_801_);
v_info_811_ = lean_ctor_get(v_x_800_, 0);
lean_inc(v_info_811_);
v_val_812_ = lean_ctor_get(v_x_800_, 1);
lean_inc_ref(v_val_812_);
lean_dec_ref_known(v_x_800_, 2);
v___x_813_ = lean_apply_2(v_h__3_803_, v_info_811_, v_val_812_);
return v___x_813_;
}
default: 
{
lean_object* v_info_814_; lean_object* v_rawVal_815_; lean_object* v_val_816_; lean_object* v_preresolved_817_; lean_object* v___x_818_; 
lean_dec(v_h__4_804_);
lean_dec(v_h__3_803_);
lean_dec(v_h__1_801_);
v_info_814_ = lean_ctor_get(v_x_800_, 0);
lean_inc(v_info_814_);
v_rawVal_815_ = lean_ctor_get(v_x_800_, 1);
lean_inc_ref(v_rawVal_815_);
v_val_816_ = lean_ctor_get(v_x_800_, 2);
lean_inc(v_val_816_);
v_preresolved_817_ = lean_ctor_get(v_x_800_, 3);
lean_inc(v_preresolved_817_);
lean_dec_ref_known(v_x_800_, 4);
v___x_818_ = lean_apply_4(v_h__2_802_, v_info_814_, v_rawVal_815_, v_val_816_, v_preresolved_817_);
return v___x_818_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__0(lean_object* v_toPure_819_, lean_object* v_____do__lift_820_){
_start:
{
if (lean_obj_tag(v_____do__lift_820_) == 0)
{
lean_object* v_a_821_; lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_829_; 
v_a_821_ = lean_ctor_get(v_____do__lift_820_, 0);
v_isSharedCheck_829_ = !lean_is_exclusive(v_____do__lift_820_);
if (v_isSharedCheck_829_ == 0)
{
v___x_823_ = v_____do__lift_820_;
v_isShared_824_ = v_isSharedCheck_829_;
goto v_resetjp_822_;
}
else
{
lean_inc(v_a_821_);
lean_dec(v_____do__lift_820_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_829_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
lean_object* v___x_826_; 
if (v_isShared_824_ == 0)
{
lean_ctor_set_tag(v___x_823_, 1);
v___x_826_ = v___x_823_;
goto v_reusejp_825_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_a_821_);
v___x_826_ = v_reuseFailAlloc_828_;
goto v_reusejp_825_;
}
v_reusejp_825_:
{
lean_object* v___x_827_; 
v___x_827_ = lean_apply_2(v_toPure_819_, lean_box(0), v___x_826_);
return v___x_827_;
}
}
}
else
{
lean_object* v_a_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_838_; 
v_a_830_ = lean_ctor_get(v_____do__lift_820_, 0);
v_isSharedCheck_838_ = !lean_is_exclusive(v_____do__lift_820_);
if (v_isSharedCheck_838_ == 0)
{
v___x_832_ = v_____do__lift_820_;
v_isShared_833_ = v_isSharedCheck_838_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_a_830_);
lean_dec(v_____do__lift_820_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_838_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
lean_object* v___x_835_; 
if (v_isShared_833_ == 0)
{
lean_ctor_set_tag(v___x_832_, 0);
v___x_835_ = v___x_832_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v_a_830_);
v___x_835_ = v_reuseFailAlloc_837_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
lean_object* v___x_836_; 
v___x_836_ = lean_apply_2(v_toPure_819_, lean_box(0), v___x_835_);
return v___x_836_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__1(lean_object* v_text_839_, lean_object* v_pos_840_, lean_object* v_str_841_, lean_object* v_x_842_){
_start:
{
lean_object* v_fst_843_; lean_object* v_snd_844_; lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_852_; 
v_fst_843_ = lean_ctor_get(v_x_842_, 0);
v_snd_844_ = lean_ctor_get(v_x_842_, 1);
v_isSharedCheck_852_ = !lean_is_exclusive(v_x_842_);
if (v_isSharedCheck_852_ == 0)
{
v___x_846_ = v_x_842_;
v_isShared_847_ = v_isSharedCheck_852_;
goto v_resetjp_845_;
}
else
{
lean_inc(v_snd_844_);
lean_inc(v_fst_843_);
lean_dec(v_x_842_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_852_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
lean_object* v___x_848_; lean_object* v___x_850_; 
v___x_848_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_839_, v_pos_840_, v_str_841_, v_fst_843_);
if (v_isShared_847_ == 0)
{
lean_ctor_set(v___x_846_, 0, v___x_848_);
v___x_850_ = v___x_846_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v___x_848_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v_snd_844_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__1___boxed(lean_object* v_text_853_, lean_object* v_pos_854_, lean_object* v_str_855_, lean_object* v_x_856_){
_start:
{
lean_object* v_res_857_; 
v_res_857_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__1(v_text_853_, v_pos_854_, v_str_855_, v_x_856_);
lean_dec_ref(v_str_855_);
lean_dec_ref(v_text_853_);
return v_res_857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__2(lean_object* v_env_858_, lean_object* v_p_859_, lean_object* v_ictx_860_, lean_object* v_s_861_, lean_object* v_text_862_, lean_object* v_pos_863_, lean_object* v_str_864_, lean_object* v___f_865_, lean_object* v_inst_866_, lean_object* v_inst_867_, lean_object* v_toPure_868_, lean_object* v_____do__lift_869_){
_start:
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v_s_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; uint8_t v___x_878_; 
v___x_870_ = lean_box(0);
v___x_871_ = lean_box(0);
lean_inc_ref(v_env_858_);
v___x_872_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_872_, 0, v_env_858_);
lean_ctor_set(v___x_872_, 1, v_____do__lift_869_);
lean_ctor_set(v___x_872_, 2, v___x_870_);
lean_ctor_set(v___x_872_, 3, v___x_871_);
v___x_873_ = l_Lean_Parser_getTokenTable(v_env_858_);
lean_inc_ref(v_ictx_860_);
v_s_874_ = l_Lean_Parser_ParserFn_run(v_p_859_, v_ictx_860_, v___x_872_, v___x_873_, v_s_861_);
lean_inc_ref(v_s_874_);
v___x_875_ = l_Lean_Parser_ParserState_allErrors(v_s_874_);
v___x_876_ = lean_array_get_size(v___x_875_);
lean_dec_ref(v___x_875_);
v___x_877_ = lean_unsigned_to_nat(0u);
v___x_878_ = lean_nat_dec_eq(v___x_876_, v___x_877_);
if (v___x_878_ == 0)
{
lean_object* v_stxStack_879_; lean_object* v_lhsPrec_880_; lean_object* v_pos_881_; lean_object* v_cache_882_; lean_object* v_errorMsg_883_; lean_object* v_recoveredErrors_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_921_; 
lean_dec(v_toPure_868_);
v_stxStack_879_ = lean_ctor_get(v_s_874_, 0);
v_lhsPrec_880_ = lean_ctor_get(v_s_874_, 1);
v_pos_881_ = lean_ctor_get(v_s_874_, 2);
v_cache_882_ = lean_ctor_get(v_s_874_, 3);
v_errorMsg_883_ = lean_ctor_get(v_s_874_, 4);
v_recoveredErrors_884_ = lean_ctor_get(v_s_874_, 5);
v_isSharedCheck_921_ = !lean_is_exclusive(v_s_874_);
if (v_isSharedCheck_921_ == 0)
{
v___x_886_ = v_s_874_;
v_isShared_887_ = v_isSharedCheck_921_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_recoveredErrors_884_);
lean_inc(v_errorMsg_883_);
lean_inc(v_cache_882_);
lean_inc(v_pos_881_);
lean_inc(v_lhsPrec_880_);
lean_inc(v_stxStack_879_);
lean_dec(v_s_874_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_921_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v___x_888_; lean_object* v___y_890_; 
lean_inc(v_pos_863_);
v___x_888_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_862_, v_pos_863_, v_str_864_, v_pos_881_);
if (lean_obj_tag(v_errorMsg_883_) == 0)
{
lean_dec(v_pos_863_);
v___y_890_ = v_errorMsg_883_;
goto v___jp_889_;
}
else
{
lean_object* v_val_902_; lean_object* v___x_904_; uint8_t v_isShared_905_; uint8_t v_isSharedCheck_920_; 
v_val_902_ = lean_ctor_get(v_errorMsg_883_, 0);
v_isSharedCheck_920_ = !lean_is_exclusive(v_errorMsg_883_);
if (v_isSharedCheck_920_ == 0)
{
v___x_904_ = v_errorMsg_883_;
v_isShared_905_ = v_isSharedCheck_920_;
goto v_resetjp_903_;
}
else
{
lean_inc(v_val_902_);
lean_dec(v_errorMsg_883_);
v___x_904_ = lean_box(0);
v_isShared_905_ = v_isSharedCheck_920_;
goto v_resetjp_903_;
}
v_resetjp_903_:
{
lean_object* v_unexpectedTk_906_; lean_object* v_unexpected_907_; lean_object* v_expected_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_919_; 
v_unexpectedTk_906_ = lean_ctor_get(v_val_902_, 0);
v_unexpected_907_ = lean_ctor_get(v_val_902_, 1);
v_expected_908_ = lean_ctor_get(v_val_902_, 2);
v_isSharedCheck_919_ = !lean_is_exclusive(v_val_902_);
if (v_isSharedCheck_919_ == 0)
{
v___x_910_ = v_val_902_;
v_isShared_911_ = v_isSharedCheck_919_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_expected_908_);
lean_inc(v_unexpected_907_);
lean_inc(v_unexpectedTk_906_);
lean_dec(v_val_902_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_919_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v___x_912_; lean_object* v___x_914_; 
v___x_912_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(v_text_862_, v_pos_863_, v_str_864_, v_unexpectedTk_906_);
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 0, v___x_912_);
v___x_914_ = v___x_910_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v___x_912_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v_unexpected_907_);
lean_ctor_set(v_reuseFailAlloc_918_, 2, v_expected_908_);
v___x_914_ = v_reuseFailAlloc_918_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
lean_object* v___x_916_; 
if (v_isShared_905_ == 0)
{
lean_ctor_set(v___x_904_, 0, v___x_914_);
v___x_916_ = v___x_904_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v___x_914_);
v___x_916_ = v_reuseFailAlloc_917_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
v___y_890_ = v___x_916_;
goto v___jp_889_;
}
}
}
}
}
v___jp_889_:
{
lean_object* v___x_891_; size_t v_sz_892_; size_t v___x_893_; lean_object* v___x_894_; lean_object* v_s_896_; 
v___x_891_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__9));
v_sz_892_ = lean_array_size(v_recoveredErrors_884_);
v___x_893_ = ((size_t)0ULL);
v___x_894_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_891_, v___f_865_, v_sz_892_, v___x_893_, v_recoveredErrors_884_);
if (v_isShared_887_ == 0)
{
lean_ctor_set(v___x_886_, 5, v___x_894_);
lean_ctor_set(v___x_886_, 4, v___y_890_);
lean_ctor_set(v___x_886_, 2, v___x_888_);
v_s_896_ = v___x_886_;
goto v_reusejp_895_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_stxStack_879_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v_lhsPrec_880_);
lean_ctor_set(v_reuseFailAlloc_901_, 2, v___x_888_);
lean_ctor_set(v_reuseFailAlloc_901_, 3, v_cache_882_);
lean_ctor_set(v_reuseFailAlloc_901_, 4, v___y_890_);
lean_ctor_set(v_reuseFailAlloc_901_, 5, v___x_894_);
v_s_896_ = v_reuseFailAlloc_901_;
goto v_reusejp_895_;
}
v_reusejp_895_:
{
lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; 
v___x_897_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_860_, v_s_896_);
v___x_898_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_898_, 0, v___x_897_);
v___x_899_ = l_Lean_MessageData_ofFormat(v___x_898_);
v___x_900_ = l_Lean_throwError___redArg(v_inst_866_, v_inst_867_, v___x_899_);
return v___x_900_;
}
}
}
}
else
{
lean_object* v_stxStack_922_; lean_object* v_pos_923_; uint8_t v___x_924_; 
lean_dec_ref(v___f_865_);
v_stxStack_922_ = lean_ctor_get(v_s_874_, 0);
v_pos_923_ = lean_ctor_get(v_s_874_, 2);
v___x_924_ = l_Lean_Parser_InputContext_atEnd(v_ictx_860_, v_pos_923_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
lean_dec(v_toPure_868_);
lean_dec(v_pos_863_);
v___x_925_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_926_ = l_Lean_Parser_ParserState_mkError(v_s_874_, v___x_925_);
v___x_927_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_860_, v___x_926_);
v___x_928_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
v___x_929_ = l_Lean_MessageData_ofFormat(v___x_928_);
v___x_930_ = l_Lean_throwError___redArg(v_inst_866_, v_inst_867_, v___x_929_);
return v___x_930_;
}
else
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
lean_inc_ref(v_stxStack_922_);
lean_dec_ref(v_s_874_);
lean_dec_ref(v_inst_867_);
lean_dec_ref(v_inst_866_);
lean_dec_ref(v_ictx_860_);
v___x_931_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_922_);
lean_dec_ref(v_stxStack_922_);
v___x_932_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(v_text_862_, v_pos_863_, v_str_864_, v___x_931_);
v___x_933_ = lean_apply_2(v_toPure_868_, lean_box(0), v___x_932_);
return v___x_933_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__2___boxed(lean_object* v_env_934_, lean_object* v_p_935_, lean_object* v_ictx_936_, lean_object* v_s_937_, lean_object* v_text_938_, lean_object* v_pos_939_, lean_object* v_str_940_, lean_object* v___f_941_, lean_object* v_inst_942_, lean_object* v_inst_943_, lean_object* v_toPure_944_, lean_object* v_____do__lift_945_){
_start:
{
lean_object* v_res_946_; 
v_res_946_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__2(v_env_934_, v_p_935_, v_ictx_936_, v_s_937_, v_text_938_, v_pos_939_, v_str_940_, v___f_941_, v_inst_942_, v_inst_943_, v_toPure_944_, v_____do__lift_945_);
lean_dec_ref(v_str_940_);
lean_dec_ref(v_text_938_);
return v_res_946_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__3(lean_object* v_inst_947_, lean_object* v_str_948_, uint8_t v___x_949_, lean_object* v_env_950_, lean_object* v_p_951_, lean_object* v_text_952_, lean_object* v_pos_953_, lean_object* v___f_954_, lean_object* v_inst_955_, lean_object* v_inst_956_, lean_object* v_toPure_957_, lean_object* v_toBind_958_, lean_object* v_____do__lift_959_){
_start:
{
lean_object* v_getOptions_960_; lean_object* v___x_961_; lean_object* v_ictx_962_; lean_object* v_s_963_; lean_object* v___f_964_; lean_object* v___x_965_; 
v_getOptions_960_ = lean_ctor_get(v_inst_947_, 0);
lean_inc(v_getOptions_960_);
lean_dec_ref(v_inst_947_);
v___x_961_ = lean_string_utf8_byte_size(v_str_948_);
lean_inc_ref(v_str_948_);
v_ictx_962_ = l_Lean_Parser_mkInputContext___redArg(v_str_948_, v_____do__lift_959_, v___x_949_, v___x_961_);
v_s_963_ = l_Lean_Parser_mkParserState(v_str_948_);
v___f_964_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_964_, 0, v_env_950_);
lean_closure_set(v___f_964_, 1, v_p_951_);
lean_closure_set(v___f_964_, 2, v_ictx_962_);
lean_closure_set(v___f_964_, 3, v_s_963_);
lean_closure_set(v___f_964_, 4, v_text_952_);
lean_closure_set(v___f_964_, 5, v_pos_953_);
lean_closure_set(v___f_964_, 6, v_str_948_);
lean_closure_set(v___f_964_, 7, v___f_954_);
lean_closure_set(v___f_964_, 8, v_inst_955_);
lean_closure_set(v___f_964_, 9, v_inst_956_);
lean_closure_set(v___f_964_, 10, v_toPure_957_);
v___x_965_ = lean_apply_4(v_toBind_958_, lean_box(0), lean_box(0), v_getOptions_960_, v___f_964_);
return v___x_965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__3___boxed(lean_object* v_inst_966_, lean_object* v_str_967_, lean_object* v___x_968_, lean_object* v_env_969_, lean_object* v_p_970_, lean_object* v_text_971_, lean_object* v_pos_972_, lean_object* v___f_973_, lean_object* v_inst_974_, lean_object* v_inst_975_, lean_object* v_toPure_976_, lean_object* v_toBind_977_, lean_object* v_____do__lift_978_){
_start:
{
uint8_t v___x_1027__boxed_979_; lean_object* v_res_980_; 
v___x_1027__boxed_979_ = lean_unbox(v___x_968_);
v_res_980_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__3(v_inst_966_, v_str_967_, v___x_1027__boxed_979_, v_env_969_, v_p_970_, v_text_971_, v_pos_972_, v___f_973_, v_inst_974_, v_inst_975_, v_toPure_976_, v_toBind_977_, v_____do__lift_978_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__4(lean_object* v_inst_981_, lean_object* v_strLit_982_, lean_object* v_text_983_, lean_object* v_inst_984_, uint8_t v___x_985_, lean_object* v_env_986_, lean_object* v_p_987_, lean_object* v_inst_988_, lean_object* v_inst_989_, lean_object* v_toPure_990_, lean_object* v_toBind_991_, lean_object* v_pos_992_){
_start:
{
lean_object* v_getFileName_993_; lean_object* v_str_994_; lean_object* v___f_995_; lean_object* v___x_996_; lean_object* v___f_997_; lean_object* v___x_998_; 
v_getFileName_993_ = lean_ctor_get(v_inst_981_, 2);
lean_inc(v_getFileName_993_);
lean_dec_ref(v_inst_981_);
v_str_994_ = l_Lean_TSyntax_getString(v_strLit_982_);
lean_inc_ref(v_str_994_);
lean_inc(v_pos_992_);
lean_inc_ref(v_text_983_);
v___f_995_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_995_, 0, v_text_983_);
lean_closure_set(v___f_995_, 1, v_pos_992_);
lean_closure_set(v___f_995_, 2, v_str_994_);
v___x_996_ = lean_box(v___x_985_);
lean_inc(v_toBind_991_);
v___f_997_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__3___boxed), 13, 12);
lean_closure_set(v___f_997_, 0, v_inst_984_);
lean_closure_set(v___f_997_, 1, v_str_994_);
lean_closure_set(v___f_997_, 2, v___x_996_);
lean_closure_set(v___f_997_, 3, v_env_986_);
lean_closure_set(v___f_997_, 4, v_p_987_);
lean_closure_set(v___f_997_, 5, v_text_983_);
lean_closure_set(v___f_997_, 6, v_pos_992_);
lean_closure_set(v___f_997_, 7, v___f_995_);
lean_closure_set(v___f_997_, 8, v_inst_988_);
lean_closure_set(v___f_997_, 9, v_inst_989_);
lean_closure_set(v___f_997_, 10, v_toPure_990_);
lean_closure_set(v___f_997_, 11, v_toBind_991_);
v___x_998_ = lean_apply_4(v_toBind_991_, lean_box(0), lean_box(0), v_getFileName_993_, v___f_997_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__4___boxed(lean_object* v_inst_999_, lean_object* v_strLit_1000_, lean_object* v_text_1001_, lean_object* v_inst_1002_, lean_object* v___x_1003_, lean_object* v_env_1004_, lean_object* v_p_1005_, lean_object* v_inst_1006_, lean_object* v_inst_1007_, lean_object* v_toPure_1008_, lean_object* v_toBind_1009_, lean_object* v_pos_1010_){
_start:
{
uint8_t v___x_1052__boxed_1011_; lean_object* v_res_1012_; 
v___x_1052__boxed_1011_ = lean_unbox(v___x_1003_);
v_res_1012_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__4(v_inst_999_, v_strLit_1000_, v_text_1001_, v_inst_1002_, v___x_1052__boxed_1011_, v_env_1004_, v_p_1005_, v_inst_1006_, v_inst_1007_, v_toPure_1008_, v_toBind_1009_, v_pos_1010_);
lean_dec(v_strLit_1000_);
return v_res_1012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__5(lean_object* v___f_1013_, lean_object* v_pos_1014_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = lean_apply_1(v___f_1013_, v_pos_1014_);
return v___x_1015_;
}
}
static lean_object* _init_l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1(void){
_start:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1017_ = ((lean_object*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__0));
v___x_1018_ = l_Lean_stringToMessageData(v___x_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__7(lean_object* v_text_1019_, lean_object* v_inst_1020_, lean_object* v_inst_1021_, lean_object* v_strLit_1022_, lean_object* v_toBind_1023_, lean_object* v___f_1024_, lean_object* v_toPure_1025_, lean_object* v___f_1026_, lean_object* v_____r_1027_, lean_object* v_pos_1028_){
_start:
{
lean_object* v_source_1029_; uint32_t v___x_1030_; uint32_t v___x_1031_; uint8_t v___x_1032_; 
v_source_1029_ = lean_ctor_get(v_text_1019_, 0);
v___x_1030_ = lean_string_utf8_get(v_source_1029_, v_pos_1028_);
v___x_1031_ = 34;
v___x_1032_ = lean_uint32_dec_eq(v___x_1030_, v___x_1031_);
if (v___x_1032_ == 0)
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
lean_dec(v___f_1026_);
lean_dec(v_toPure_1025_);
v___x_1033_ = lean_obj_once(&l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1, &l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1_once, _init_l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1);
v___x_1034_ = l_Lean_throwErrorAt___redArg(v_inst_1020_, v_inst_1021_, v_strLit_1022_, v___x_1033_);
v___x_1035_ = lean_apply_4(v_toBind_1023_, lean_box(0), lean_box(0), v___x_1034_, v___f_1024_);
return v___x_1035_;
}
else
{
lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; 
lean_dec(v___f_1024_);
lean_dec(v_strLit_1022_);
lean_dec_ref(v_inst_1021_);
lean_dec_ref(v_inst_1020_);
v___x_1036_ = lean_string_utf8_next(v_source_1029_, v_pos_1028_);
v___x_1037_ = lean_apply_2(v_toPure_1025_, lean_box(0), v___x_1036_);
v___x_1038_ = lean_apply_4(v_toBind_1023_, lean_box(0), lean_box(0), v___x_1037_, v___f_1026_);
return v___x_1038_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___boxed(lean_object* v_text_1039_, lean_object* v_inst_1040_, lean_object* v_inst_1041_, lean_object* v_strLit_1042_, lean_object* v_toBind_1043_, lean_object* v___f_1044_, lean_object* v_toPure_1045_, lean_object* v___f_1046_, lean_object* v_____r_1047_, lean_object* v_pos_1048_){
_start:
{
lean_object* v_res_1049_; 
v_res_1049_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__7(v_text_1039_, v_inst_1040_, v_inst_1041_, v_strLit_1042_, v_toBind_1043_, v___f_1044_, v_toPure_1045_, v___f_1046_, v_____r_1047_, v_pos_1048_);
lean_dec(v_pos_1048_);
lean_dec_ref(v_text_1039_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__6(lean_object* v___f_1050_, lean_object* v_____s_1051_){
_start:
{
lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1052_ = lean_box(0);
v___x_1053_ = lean_apply_2(v___f_1050_, v___x_1052_, v_____s_1051_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__8(lean_object* v_source_1054_, lean_object* v_toPure_1055_, lean_object* v_toBind_1056_, lean_object* v___f_1057_, lean_object* v_b_1058_){
_start:
{
uint32_t v___x_1059_; uint32_t v___x_1060_; uint8_t v___x_1061_; 
v___x_1059_ = lean_string_utf8_get(v_source_1054_, v_b_1058_);
v___x_1060_ = 35;
v___x_1061_ = lean_uint32_dec_eq(v___x_1059_, v___x_1060_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1062_, 0, v_b_1058_);
v___x_1063_ = lean_apply_2(v_toPure_1055_, lean_box(0), v___x_1062_);
v___x_1064_ = lean_apply_4(v_toBind_1056_, lean_box(0), lean_box(0), v___x_1063_, v___f_1057_);
return v___x_1064_;
}
else
{
lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; 
v___x_1065_ = lean_string_utf8_next(v_source_1054_, v_b_1058_);
lean_dec(v_b_1058_);
v___x_1066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1065_);
v___x_1067_ = lean_apply_2(v_toPure_1055_, lean_box(0), v___x_1066_);
v___x_1068_ = lean_apply_4(v_toBind_1056_, lean_box(0), lean_box(0), v___x_1067_, v___f_1057_);
return v___x_1068_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__8___boxed(lean_object* v_source_1069_, lean_object* v_toPure_1070_, lean_object* v_toBind_1071_, lean_object* v___f_1072_, lean_object* v_b_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__8(v_source_1069_, v_toPure_1070_, v_toBind_1071_, v___f_1072_, v_b_1073_);
lean_dec_ref(v_source_1069_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__9(lean_object* v_text_1075_, lean_object* v___f_1076_, lean_object* v_toPure_1077_, lean_object* v_toBind_1078_, lean_object* v___f_1079_, lean_object* v_inst_1080_, lean_object* v___f_1081_, lean_object* v_____x_1082_){
_start:
{
lean_object* v_start_1083_; lean_object* v_source_1084_; uint32_t v___x_1085_; uint32_t v___x_1086_; uint8_t v___x_1087_; 
v_start_1083_ = lean_ctor_get(v_____x_1082_, 0);
lean_inc(v_start_1083_);
lean_dec_ref(v_____x_1082_);
v_source_1084_ = lean_ctor_get(v_text_1075_, 0);
lean_inc_ref(v_source_1084_);
lean_dec_ref(v_text_1075_);
v___x_1085_ = lean_string_utf8_get(v_source_1084_, v_start_1083_);
v___x_1086_ = 114;
v___x_1087_ = lean_uint32_dec_eq(v___x_1085_, v___x_1086_);
if (v___x_1087_ == 0)
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
lean_dec_ref(v_source_1084_);
lean_dec(v___f_1081_);
lean_dec_ref(v_inst_1080_);
lean_dec(v___f_1079_);
lean_dec(v_toBind_1078_);
lean_dec(v_toPure_1077_);
v___x_1088_ = lean_box(0);
v___x_1089_ = lean_apply_2(v___f_1076_, v___x_1088_, v_start_1083_);
return v___x_1089_;
}
else
{
lean_object* v___f_1090_; lean_object* v_pos_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; 
lean_dec(v___f_1076_);
lean_inc(v_toBind_1078_);
lean_inc_ref(v_source_1084_);
v___f_1090_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__8___boxed), 5, 4);
lean_closure_set(v___f_1090_, 0, v_source_1084_);
lean_closure_set(v___f_1090_, 1, v_toPure_1077_);
lean_closure_set(v___f_1090_, 2, v_toBind_1078_);
lean_closure_set(v___f_1090_, 3, v___f_1079_);
v_pos_1091_ = lean_string_utf8_next(v_source_1084_, v_start_1083_);
lean_dec(v_start_1083_);
lean_dec_ref(v_source_1084_);
v___x_1092_ = l___private_Init_While_0__repeatM_erased___redArg(v_inst_1080_, v___f_1090_, v_pos_1091_);
v___x_1093_ = lean_apply_4(v_toBind_1078_, lean_box(0), lean_box(0), v___x_1092_, v___f_1081_);
return v___x_1093_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__10(lean_object* v_inst_1094_, lean_object* v_strLit_1095_, lean_object* v_text_1096_, lean_object* v_inst_1097_, uint8_t v___x_1098_, lean_object* v_p_1099_, lean_object* v_inst_1100_, lean_object* v_inst_1101_, lean_object* v_toPure_1102_, lean_object* v_toBind_1103_, lean_object* v___f_1104_, lean_object* v_env_1105_){
_start:
{
lean_object* v___x_1106_; lean_object* v___f_1107_; lean_object* v___f_1108_; lean_object* v___f_1109_; lean_object* v___f_1110_; lean_object* v___f_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v___x_1106_ = lean_box(v___x_1098_);
lean_inc_n(v_toBind_1103_, 3);
lean_inc_n(v_toPure_1102_, 2);
lean_inc_ref(v_inst_1101_);
lean_inc_ref_n(v_inst_1100_, 3);
lean_inc_ref_n(v_text_1096_, 2);
lean_inc_n(v_strLit_1095_, 2);
v___f_1107_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__4___boxed), 12, 11);
lean_closure_set(v___f_1107_, 0, v_inst_1094_);
lean_closure_set(v___f_1107_, 1, v_strLit_1095_);
lean_closure_set(v___f_1107_, 2, v_text_1096_);
lean_closure_set(v___f_1107_, 3, v_inst_1097_);
lean_closure_set(v___f_1107_, 4, v___x_1106_);
lean_closure_set(v___f_1107_, 5, v_env_1105_);
lean_closure_set(v___f_1107_, 6, v_p_1099_);
lean_closure_set(v___f_1107_, 7, v_inst_1100_);
lean_closure_set(v___f_1107_, 8, v_inst_1101_);
lean_closure_set(v___f_1107_, 9, v_toPure_1102_);
lean_closure_set(v___f_1107_, 10, v_toBind_1103_);
v___f_1108_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1108_, 0, v___f_1107_);
lean_inc_ref(v___f_1108_);
v___f_1109_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_1109_, 0, v_text_1096_);
lean_closure_set(v___f_1109_, 1, v_inst_1100_);
lean_closure_set(v___f_1109_, 2, v_inst_1101_);
lean_closure_set(v___f_1109_, 3, v_strLit_1095_);
lean_closure_set(v___f_1109_, 4, v_toBind_1103_);
lean_closure_set(v___f_1109_, 5, v___f_1108_);
lean_closure_set(v___f_1109_, 6, v_toPure_1102_);
lean_closure_set(v___f_1109_, 7, v___f_1108_);
lean_inc_ref(v___f_1109_);
v___f_1110_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__6), 2, 1);
lean_closure_set(v___f_1110_, 0, v___f_1109_);
v___f_1111_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__9), 8, 7);
lean_closure_set(v___f_1111_, 0, v_text_1096_);
lean_closure_set(v___f_1111_, 1, v___f_1109_);
lean_closure_set(v___f_1111_, 2, v_toPure_1102_);
lean_closure_set(v___f_1111_, 3, v_toBind_1103_);
lean_closure_set(v___f_1111_, 4, v___f_1104_);
lean_closure_set(v___f_1111_, 5, v_inst_1100_);
lean_closure_set(v___f_1111_, 6, v___f_1110_);
v___x_1112_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(v_inst_1100_, v_strLit_1095_);
lean_dec(v_strLit_1095_);
v___x_1113_ = lean_apply_4(v_toBind_1103_, lean_box(0), lean_box(0), v___x_1112_, v___f_1111_);
return v___x_1113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__10___boxed(lean_object* v_inst_1114_, lean_object* v_strLit_1115_, lean_object* v_text_1116_, lean_object* v_inst_1117_, lean_object* v___x_1118_, lean_object* v_p_1119_, lean_object* v_inst_1120_, lean_object* v_inst_1121_, lean_object* v_toPure_1122_, lean_object* v_toBind_1123_, lean_object* v___f_1124_, lean_object* v_env_1125_){
_start:
{
uint8_t v___x_1180__boxed_1126_; lean_object* v_res_1127_; 
v___x_1180__boxed_1126_ = lean_unbox(v___x_1118_);
v_res_1127_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__10(v_inst_1114_, v_strLit_1115_, v_text_1116_, v_inst_1117_, v___x_1180__boxed_1126_, v_p_1119_, v_inst_1120_, v_inst_1121_, v_toPure_1122_, v_toBind_1123_, v___f_1124_, v_env_1125_);
return v_res_1127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__11(lean_object* v_inst_1128_, lean_object* v_inst_1129_, lean_object* v_strLit_1130_, lean_object* v_inst_1131_, uint8_t v___x_1132_, lean_object* v_p_1133_, lean_object* v_inst_1134_, lean_object* v_inst_1135_, lean_object* v_toPure_1136_, lean_object* v_toBind_1137_, lean_object* v___f_1138_, lean_object* v_text_1139_){
_start:
{
lean_object* v_getEnv_1140_; lean_object* v___x_1141_; lean_object* v___f_1142_; lean_object* v___x_1143_; 
v_getEnv_1140_ = lean_ctor_get(v_inst_1128_, 0);
lean_inc(v_getEnv_1140_);
lean_dec_ref(v_inst_1128_);
v___x_1141_ = lean_box(v___x_1132_);
lean_inc(v_toBind_1137_);
v___f_1142_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__10___boxed), 12, 11);
lean_closure_set(v___f_1142_, 0, v_inst_1129_);
lean_closure_set(v___f_1142_, 1, v_strLit_1130_);
lean_closure_set(v___f_1142_, 2, v_text_1139_);
lean_closure_set(v___f_1142_, 3, v_inst_1131_);
lean_closure_set(v___f_1142_, 4, v___x_1141_);
lean_closure_set(v___f_1142_, 5, v_p_1133_);
lean_closure_set(v___f_1142_, 6, v_inst_1134_);
lean_closure_set(v___f_1142_, 7, v_inst_1135_);
lean_closure_set(v___f_1142_, 8, v_toPure_1136_);
lean_closure_set(v___f_1142_, 9, v_toBind_1137_);
lean_closure_set(v___f_1142_, 10, v___f_1138_);
v___x_1143_ = lean_apply_4(v_toBind_1137_, lean_box(0), lean_box(0), v_getEnv_1140_, v___f_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__11___boxed(lean_object* v_inst_1144_, lean_object* v_inst_1145_, lean_object* v_strLit_1146_, lean_object* v_inst_1147_, lean_object* v___x_1148_, lean_object* v_p_1149_, lean_object* v_inst_1150_, lean_object* v_inst_1151_, lean_object* v_toPure_1152_, lean_object* v_toBind_1153_, lean_object* v___f_1154_, lean_object* v_text_1155_){
_start:
{
uint8_t v___x_1215__boxed_1156_; lean_object* v_res_1157_; 
v___x_1215__boxed_1156_ = lean_unbox(v___x_1148_);
v_res_1157_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__11(v_inst_1144_, v_inst_1145_, v_strLit_1146_, v_inst_1147_, v___x_1215__boxed_1156_, v_p_1149_, v_inst_1150_, v_inst_1151_, v_toPure_1152_, v_toBind_1153_, v___f_1154_, v_text_1155_);
return v_res_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg(lean_object* v_inst_1158_, lean_object* v_inst_1159_, lean_object* v_inst_1160_, lean_object* v_inst_1161_, lean_object* v_inst_1162_, lean_object* v_inst_1163_, lean_object* v_p_1164_, lean_object* v_strLit_1165_){
_start:
{
uint8_t v___x_1166_; uint8_t v___y_1168_; lean_object* v___x_1178_; 
v___x_1166_ = 1;
v___x_1178_ = l_Lean_Syntax_getPos_x3f(v_strLit_1165_, v___x_1166_);
if (lean_obj_tag(v___x_1178_) == 0)
{
v___y_1168_ = v___x_1166_;
goto v___jp_1167_;
}
else
{
uint8_t v___x_1179_; 
lean_dec_ref_known(v___x_1178_, 1);
v___x_1179_ = 0;
v___y_1168_ = v___x_1179_;
goto v___jp_1167_;
}
v___jp_1167_:
{
if (v___y_1168_ == 0)
{
lean_object* v_toApplicative_1169_; lean_object* v_toBind_1170_; lean_object* v_toPure_1171_; lean_object* v___f_1172_; lean_object* v___x_1173_; lean_object* v___f_1174_; lean_object* v___x_1175_; 
v_toApplicative_1169_ = lean_ctor_get(v_inst_1158_, 0);
v_toBind_1170_ = lean_ctor_get(v_inst_1158_, 1);
lean_inc_n(v_toBind_1170_, 2);
v_toPure_1171_ = lean_ctor_get(v_toApplicative_1169_, 1);
lean_inc_n(v_toPure_1171_, 2);
v___f_1172_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1172_, 0, v_toPure_1171_);
v___x_1173_ = lean_box(v___x_1166_);
v___f_1174_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__11___boxed), 12, 11);
lean_closure_set(v___f_1174_, 0, v_inst_1160_);
lean_closure_set(v___f_1174_, 1, v_inst_1162_);
lean_closure_set(v___f_1174_, 2, v_strLit_1165_);
lean_closure_set(v___f_1174_, 3, v_inst_1163_);
lean_closure_set(v___f_1174_, 4, v___x_1173_);
lean_closure_set(v___f_1174_, 5, v_p_1164_);
lean_closure_set(v___f_1174_, 6, v_inst_1158_);
lean_closure_set(v___f_1174_, 7, v_inst_1161_);
lean_closure_set(v___f_1174_, 8, v_toPure_1171_);
lean_closure_set(v___f_1174_, 9, v_toBind_1170_);
lean_closure_set(v___f_1174_, 10, v___f_1172_);
v___x_1175_ = lean_apply_4(v_toBind_1170_, lean_box(0), lean_box(0), v_inst_1159_, v___f_1174_);
return v___x_1175_;
}
else
{
lean_object* v___x_1176_; lean_object* v___x_1177_; 
lean_dec(v_inst_1159_);
v___x_1176_ = l_Lean_TSyntax_getString(v_strLit_1165_);
lean_dec(v_strLit_1165_);
v___x_1177_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg(v_inst_1158_, v_inst_1160_, v_inst_1161_, v_inst_1162_, v_inst_1163_, v_p_1164_, v___x_1176_);
return v___x_1177_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit(lean_object* v_m_1180_, lean_object* v_inst_1181_, lean_object* v_inst_1182_, lean_object* v_inst_1183_, lean_object* v_inst_1184_, lean_object* v_inst_1185_, lean_object* v_inst_1186_, lean_object* v_p_1187_, lean_object* v_strLit_1188_){
_start:
{
lean_object* v___x_1189_; 
v___x_1189_ = l_Lean_Doc_parseQuotedStrLit___redArg(v_inst_1181_, v_inst_1182_, v_inst_1183_, v_inst_1184_, v_inst_1185_, v_inst_1186_, v_p_1187_, v_strLit_1188_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__0(lean_object* v_s_1190_, lean_object* v_toPure_1191_, uint8_t v_err_1192_){
_start:
{
lean_object* v_stxStack_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; 
v_stxStack_1193_ = lean_ctor_get(v_s_1190_, 0);
v___x_1194_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1193_);
v___x_1195_ = lean_box(v_err_1192_);
v___x_1196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1194_);
lean_ctor_set(v___x_1196_, 1, v___x_1195_);
v___x_1197_ = lean_apply_2(v_toPure_1191_, lean_box(0), v___x_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__0___boxed(lean_object* v_s_1198_, lean_object* v_toPure_1199_, lean_object* v_err_1200_){
_start:
{
uint8_t v_err_boxed_1201_; lean_object* v_res_1202_; 
v_err_boxed_1201_ = lean_unbox(v_err_1200_);
v_res_1202_ = l_Lean_Doc_parseContent_x27___redArg___lam__0(v_s_1198_, v_toPure_1199_, v_err_boxed_1201_);
lean_dec_ref(v_s_1198_);
return v_res_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__1(lean_object* v___f_1203_, uint8_t v_err_1204_){
_start:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; 
v___x_1205_ = lean_box(v_err_1204_);
v___x_1206_ = lean_apply_1(v___f_1203_, v___x_1205_);
return v___x_1206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed(lean_object* v___f_1207_, lean_object* v_err_1208_){
_start:
{
uint8_t v_err_boxed_1209_; lean_object* v_res_1210_; 
v_err_boxed_1209_ = lean_unbox(v_err_1208_);
v_res_1210_ = l_Lean_Doc_parseContent_x27___redArg___lam__1(v___f_1207_, v_err_boxed_1209_);
return v_res_1210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__2(lean_object* v_toPure_1211_, uint8_t v___x_1212_, lean_object* v_toBind_1213_, lean_object* v___f_1214_, lean_object* v_____r_1215_){
_start:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1216_ = lean_box(v___x_1212_);
v___x_1217_ = lean_apply_2(v_toPure_1211_, lean_box(0), v___x_1216_);
v___x_1218_ = lean_apply_4(v_toBind_1213_, lean_box(0), lean_box(0), v___x_1217_, v___f_1214_);
return v___x_1218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed(lean_object* v_toPure_1219_, lean_object* v___x_1220_, lean_object* v_toBind_1221_, lean_object* v___f_1222_, lean_object* v_____r_1223_){
_start:
{
uint8_t v___x_798__boxed_1224_; lean_object* v_res_1225_; 
v___x_798__boxed_1224_ = lean_unbox(v___x_1220_);
v_res_1225_ = l_Lean_Doc_parseContent_x27___redArg___lam__2(v_toPure_1219_, v___x_798__boxed_1224_, v_toBind_1221_, v___f_1222_, v_____r_1223_);
return v_res_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__6(lean_object* v_env_1226_, lean_object* v_p_1227_, lean_object* v_ictx_1228_, lean_object* v_s_1229_, lean_object* v_toPure_1230_, uint8_t v___x_1231_, lean_object* v_toBind_1232_, lean_object* v_inst_1233_, lean_object* v_inst_1234_, lean_object* v_inst_1235_, lean_object* v_inst_1236_, uint8_t v___y_1237_, lean_object* v_____do__lift_1238_){
_start:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v_s_1243_; lean_object* v___f_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; uint8_t v___x_1248_; 
v___x_1239_ = lean_box(0);
v___x_1240_ = lean_box(0);
lean_inc_ref(v_env_1226_);
v___x_1241_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1241_, 0, v_env_1226_);
lean_ctor_set(v___x_1241_, 1, v_____do__lift_1238_);
lean_ctor_set(v___x_1241_, 2, v___x_1239_);
lean_ctor_set(v___x_1241_, 3, v___x_1240_);
v___x_1242_ = l_Lean_Parser_getTokenTable(v_env_1226_);
lean_inc_ref(v_ictx_1228_);
v_s_1243_ = l_Lean_Parser_ParserFn_run(v_p_1227_, v_ictx_1228_, v___x_1241_, v___x_1242_, v_s_1229_);
lean_inc(v_toPure_1230_);
lean_inc_ref_n(v_s_1243_, 2);
v___f_1244_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1244_, 0, v_s_1243_);
lean_closure_set(v___f_1244_, 1, v_toPure_1230_);
v___x_1245_ = l_Lean_Parser_ParserState_allErrors(v_s_1243_);
v___x_1246_ = lean_array_get_size(v___x_1245_);
lean_dec_ref(v___x_1245_);
v___x_1247_ = lean_unsigned_to_nat(0u);
v___x_1248_ = lean_nat_dec_eq(v___x_1246_, v___x_1247_);
if (v___x_1248_ == 0)
{
lean_object* v___f_1249_; lean_object* v___x_1250_; lean_object* v___f_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___f_1249_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1249_, 0, v___f_1244_);
v___x_1250_ = lean_box(v___x_1231_);
lean_inc(v_toBind_1232_);
v___f_1251_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1251_, 0, v_toPure_1230_);
lean_closure_set(v___f_1251_, 1, v___x_1250_);
lean_closure_set(v___f_1251_, 2, v_toBind_1232_);
lean_closure_set(v___f_1251_, 3, v___f_1249_);
v___x_1252_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1228_, v_s_1243_);
v___x_1253_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1252_);
v___x_1254_ = l_Lean_MessageData_ofFormat(v___x_1253_);
v___x_1255_ = l_Lean_logError___redArg(v_inst_1233_, v_inst_1234_, v_inst_1235_, v_inst_1236_, v___x_1254_);
v___x_1256_ = lean_apply_4(v_toBind_1232_, lean_box(0), lean_box(0), v___x_1255_, v___f_1251_);
return v___x_1256_;
}
else
{
lean_object* v_pos_1257_; uint8_t v___x_1258_; 
v_pos_1257_ = lean_ctor_get(v_s_1243_, 2);
v___x_1258_ = l_Lean_Parser_InputContext_atEnd(v_ictx_1228_, v_pos_1257_);
if (v___x_1258_ == 0)
{
lean_object* v___f_1259_; lean_object* v___x_1260_; lean_object* v___f_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___f_1259_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1259_, 0, v___f_1244_);
v___x_1260_ = lean_box(v___x_1231_);
lean_inc(v_toBind_1232_);
v___f_1261_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1261_, 0, v_toPure_1230_);
lean_closure_set(v___f_1261_, 1, v___x_1260_);
lean_closure_set(v___f_1261_, 2, v_toBind_1232_);
lean_closure_set(v___f_1261_, 3, v___f_1259_);
v___x_1262_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_1263_ = l_Lean_Parser_ParserState_mkError(v_s_1243_, v___x_1262_);
v___x_1264_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1228_, v___x_1263_);
v___x_1265_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1265_, 0, v___x_1264_);
v___x_1266_ = l_Lean_MessageData_ofFormat(v___x_1265_);
v___x_1267_ = l_Lean_logError___redArg(v_inst_1233_, v_inst_1234_, v_inst_1235_, v_inst_1236_, v___x_1266_);
v___x_1268_ = lean_apply_4(v_toBind_1232_, lean_box(0), lean_box(0), v___x_1267_, v___f_1261_);
return v___x_1268_;
}
else
{
lean_object* v___f_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; 
lean_dec_ref(v_s_1243_);
lean_dec_ref(v_inst_1236_);
lean_dec(v_inst_1235_);
lean_dec_ref(v_inst_1234_);
lean_dec_ref(v_inst_1233_);
lean_dec_ref(v_ictx_1228_);
v___f_1269_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1269_, 0, v___f_1244_);
v___x_1270_ = lean_box(v___y_1237_);
v___x_1271_ = lean_apply_2(v_toPure_1230_, lean_box(0), v___x_1270_);
v___x_1272_ = lean_apply_4(v_toBind_1232_, lean_box(0), lean_box(0), v___x_1271_, v___f_1269_);
return v___x_1272_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__6___boxed(lean_object* v_env_1273_, lean_object* v_p_1274_, lean_object* v_ictx_1275_, lean_object* v_s_1276_, lean_object* v_toPure_1277_, lean_object* v___x_1278_, lean_object* v_toBind_1279_, lean_object* v_inst_1280_, lean_object* v_inst_1281_, lean_object* v_inst_1282_, lean_object* v_inst_1283_, lean_object* v___y_1284_, lean_object* v_____do__lift_1285_){
_start:
{
uint8_t v___x_814__boxed_1286_; uint8_t v___y_819__boxed_1287_; lean_object* v_res_1288_; 
v___x_814__boxed_1286_ = lean_unbox(v___x_1278_);
v___y_819__boxed_1287_ = lean_unbox(v___y_1284_);
v_res_1288_ = l_Lean_Doc_parseContent_x27___redArg___lam__6(v_env_1273_, v_p_1274_, v_ictx_1275_, v_s_1276_, v_toPure_1277_, v___x_814__boxed_1286_, v_toBind_1279_, v_inst_1280_, v_inst_1281_, v_inst_1282_, v_inst_1283_, v___y_819__boxed_1287_, v_____do__lift_1285_);
return v_res_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__3(lean_object* v_source_1289_, uint8_t v___x_1290_, lean_object* v___y_1291_, lean_object* v_inst_1292_, lean_object* v_env_1293_, lean_object* v_p_1294_, lean_object* v_toPure_1295_, lean_object* v_toBind_1296_, lean_object* v_inst_1297_, lean_object* v_inst_1298_, lean_object* v_inst_1299_, uint8_t v___y_1300_, lean_object* v_tok_1301_, lean_object* v___x_1302_, lean_object* v_____do__lift_1303_){
_start:
{
lean_object* v_ictx_1304_; lean_object* v___x_1305_; lean_object* v___y_1307_; lean_object* v___x_1314_; 
lean_inc_ref(v_source_1289_);
v_ictx_1304_ = l_Lean_Parser_mkInputContext___redArg(v_source_1289_, v_____do__lift_1303_, v___x_1290_, v___y_1291_);
v___x_1305_ = l_Lean_Parser_mkParserState(v_source_1289_);
lean_dec_ref(v_source_1289_);
v___x_1314_ = l_Lean_Syntax_getPos_x3f(v_tok_1301_, v___x_1290_);
if (lean_obj_tag(v___x_1314_) == 0)
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1315_ = lean_obj_once(&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3, &l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3_once, _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3);
v___x_1316_ = l_panic___redArg(v___x_1302_, v___x_1315_);
v___y_1307_ = v___x_1316_;
goto v___jp_1306_;
}
else
{
lean_object* v_val_1317_; 
v_val_1317_ = lean_ctor_get(v___x_1314_, 0);
lean_inc(v_val_1317_);
lean_dec_ref_known(v___x_1314_, 1);
v___y_1307_ = v_val_1317_;
goto v___jp_1306_;
}
v___jp_1306_:
{
lean_object* v_getOptions_1308_; lean_object* v_s_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___f_1312_; lean_object* v___x_1313_; 
v_getOptions_1308_ = lean_ctor_get(v_inst_1292_, 0);
lean_inc(v_getOptions_1308_);
v_s_1309_ = l_Lean_Parser_ParserState_setPos(v___x_1305_, v___y_1307_);
v___x_1310_ = lean_box(v___x_1290_);
v___x_1311_ = lean_box(v___y_1300_);
lean_inc(v_toBind_1296_);
v___f_1312_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__6___boxed), 13, 12);
lean_closure_set(v___f_1312_, 0, v_env_1293_);
lean_closure_set(v___f_1312_, 1, v_p_1294_);
lean_closure_set(v___f_1312_, 2, v_ictx_1304_);
lean_closure_set(v___f_1312_, 3, v_s_1309_);
lean_closure_set(v___f_1312_, 4, v_toPure_1295_);
lean_closure_set(v___f_1312_, 5, v___x_1310_);
lean_closure_set(v___f_1312_, 6, v_toBind_1296_);
lean_closure_set(v___f_1312_, 7, v_inst_1297_);
lean_closure_set(v___f_1312_, 8, v_inst_1298_);
lean_closure_set(v___f_1312_, 9, v_inst_1299_);
lean_closure_set(v___f_1312_, 10, v_inst_1292_);
lean_closure_set(v___f_1312_, 11, v___x_1311_);
v___x_1313_ = lean_apply_4(v_toBind_1296_, lean_box(0), lean_box(0), v_getOptions_1308_, v___f_1312_);
return v___x_1313_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__3___boxed(lean_object* v_source_1318_, lean_object* v___x_1319_, lean_object* v___y_1320_, lean_object* v_inst_1321_, lean_object* v_env_1322_, lean_object* v_p_1323_, lean_object* v_toPure_1324_, lean_object* v_toBind_1325_, lean_object* v_inst_1326_, lean_object* v_inst_1327_, lean_object* v_inst_1328_, lean_object* v___y_1329_, lean_object* v_tok_1330_, lean_object* v___x_1331_, lean_object* v_____do__lift_1332_){
_start:
{
uint8_t v___x_908__boxed_1333_; uint8_t v___y_914__boxed_1334_; lean_object* v_res_1335_; 
v___x_908__boxed_1333_ = lean_unbox(v___x_1319_);
v___y_914__boxed_1334_ = lean_unbox(v___y_1329_);
v_res_1335_ = l_Lean_Doc_parseContent_x27___redArg___lam__3(v_source_1318_, v___x_908__boxed_1333_, v___y_1320_, v_inst_1321_, v_env_1322_, v_p_1323_, v_toPure_1324_, v_toBind_1325_, v_inst_1326_, v_inst_1327_, v_inst_1328_, v___y_914__boxed_1334_, v_tok_1330_, v___x_1331_, v_____do__lift_1332_);
lean_dec(v___x_1331_);
lean_dec(v_tok_1330_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__4(lean_object* v_text_1336_, lean_object* v_inst_1337_, uint8_t v___x_1338_, lean_object* v_inst_1339_, lean_object* v_p_1340_, lean_object* v_toPure_1341_, lean_object* v_toBind_1342_, lean_object* v_inst_1343_, lean_object* v_inst_1344_, uint8_t v___y_1345_, lean_object* v_tok_1346_, lean_object* v___x_1347_, lean_object* v_env_1348_){
_start:
{
lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___y_1358_; lean_object* v___x_1362_; 
v___x_1362_ = l_Lean_Syntax_getTailPos_x3f(v_tok_1346_, v___x_1338_);
if (lean_obj_tag(v___x_1362_) == 0)
{
lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1363_ = lean_obj_once(&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3, &l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3_once, _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3);
v___x_1364_ = l_panic___redArg(v___x_1347_, v___x_1363_);
v___y_1358_ = v___x_1364_;
goto v___jp_1357_;
}
else
{
lean_object* v_val_1365_; 
v_val_1365_ = lean_ctor_get(v___x_1362_, 0);
lean_inc(v_val_1365_);
lean_dec_ref_known(v___x_1362_, 1);
v___y_1358_ = v_val_1365_;
goto v___jp_1357_;
}
v___jp_1349_:
{
lean_object* v_getFileName_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___f_1355_; lean_object* v___x_1356_; 
v_getFileName_1352_ = lean_ctor_get(v_inst_1337_, 2);
lean_inc(v_getFileName_1352_);
v___x_1353_ = lean_box(v___x_1338_);
v___x_1354_ = lean_box(v___y_1345_);
lean_inc(v_toBind_1342_);
v___f_1355_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__3___boxed), 15, 14);
lean_closure_set(v___f_1355_, 0, v___y_1350_);
lean_closure_set(v___f_1355_, 1, v___x_1353_);
lean_closure_set(v___f_1355_, 2, v___y_1351_);
lean_closure_set(v___f_1355_, 3, v_inst_1339_);
lean_closure_set(v___f_1355_, 4, v_env_1348_);
lean_closure_set(v___f_1355_, 5, v_p_1340_);
lean_closure_set(v___f_1355_, 6, v_toPure_1341_);
lean_closure_set(v___f_1355_, 7, v_toBind_1342_);
lean_closure_set(v___f_1355_, 8, v_inst_1343_);
lean_closure_set(v___f_1355_, 9, v_inst_1337_);
lean_closure_set(v___f_1355_, 10, v_inst_1344_);
lean_closure_set(v___f_1355_, 11, v___x_1354_);
lean_closure_set(v___f_1355_, 12, v_tok_1346_);
lean_closure_set(v___f_1355_, 13, v___x_1347_);
v___x_1356_ = lean_apply_4(v_toBind_1342_, lean_box(0), lean_box(0), v_getFileName_1352_, v___f_1355_);
return v___x_1356_;
}
v___jp_1357_:
{
lean_object* v_source_1359_; lean_object* v___x_1360_; uint8_t v___x_1361_; 
v_source_1359_ = lean_ctor_get(v_text_1336_, 0);
lean_inc_ref(v_source_1359_);
lean_dec_ref(v_text_1336_);
v___x_1360_ = lean_string_utf8_byte_size(v_source_1359_);
v___x_1361_ = lean_nat_dec_le(v___y_1358_, v___x_1360_);
if (v___x_1361_ == 0)
{
lean_dec(v___y_1358_);
v___y_1350_ = v_source_1359_;
v___y_1351_ = v___x_1360_;
goto v___jp_1349_;
}
else
{
v___y_1350_ = v_source_1359_;
v___y_1351_ = v___y_1358_;
goto v___jp_1349_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__4___boxed(lean_object* v_text_1366_, lean_object* v_inst_1367_, lean_object* v___x_1368_, lean_object* v_inst_1369_, lean_object* v_p_1370_, lean_object* v_toPure_1371_, lean_object* v_toBind_1372_, lean_object* v_inst_1373_, lean_object* v_inst_1374_, lean_object* v___y_1375_, lean_object* v_tok_1376_, lean_object* v___x_1377_, lean_object* v_env_1378_){
_start:
{
uint8_t v___x_973__boxed_1379_; uint8_t v___y_977__boxed_1380_; lean_object* v_res_1381_; 
v___x_973__boxed_1379_ = lean_unbox(v___x_1368_);
v___y_977__boxed_1380_ = lean_unbox(v___y_1375_);
v_res_1381_ = l_Lean_Doc_parseContent_x27___redArg___lam__4(v_text_1366_, v_inst_1367_, v___x_973__boxed_1379_, v_inst_1369_, v_p_1370_, v_toPure_1371_, v_toBind_1372_, v_inst_1373_, v_inst_1374_, v___y_977__boxed_1380_, v_tok_1376_, v___x_1377_, v_env_1378_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__5(lean_object* v_inst_1382_, lean_object* v_inst_1383_, uint8_t v___x_1384_, lean_object* v_inst_1385_, lean_object* v_p_1386_, lean_object* v_toPure_1387_, lean_object* v_toBind_1388_, lean_object* v_inst_1389_, lean_object* v_inst_1390_, uint8_t v___y_1391_, lean_object* v_tok_1392_, lean_object* v___x_1393_, lean_object* v_text_1394_){
_start:
{
lean_object* v_getEnv_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___f_1398_; lean_object* v___x_1399_; 
v_getEnv_1395_ = lean_ctor_get(v_inst_1382_, 0);
lean_inc(v_getEnv_1395_);
lean_dec_ref(v_inst_1382_);
v___x_1396_ = lean_box(v___x_1384_);
v___x_1397_ = lean_box(v___y_1391_);
lean_inc(v_toBind_1388_);
v___f_1398_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__4___boxed), 13, 12);
lean_closure_set(v___f_1398_, 0, v_text_1394_);
lean_closure_set(v___f_1398_, 1, v_inst_1383_);
lean_closure_set(v___f_1398_, 2, v___x_1396_);
lean_closure_set(v___f_1398_, 3, v_inst_1385_);
lean_closure_set(v___f_1398_, 4, v_p_1386_);
lean_closure_set(v___f_1398_, 5, v_toPure_1387_);
lean_closure_set(v___f_1398_, 6, v_toBind_1388_);
lean_closure_set(v___f_1398_, 7, v_inst_1389_);
lean_closure_set(v___f_1398_, 8, v_inst_1390_);
lean_closure_set(v___f_1398_, 9, v___x_1397_);
lean_closure_set(v___f_1398_, 10, v_tok_1392_);
lean_closure_set(v___f_1398_, 11, v___x_1393_);
v___x_1399_ = lean_apply_4(v_toBind_1388_, lean_box(0), lean_box(0), v_getEnv_1395_, v___f_1398_);
return v___x_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__5___boxed(lean_object* v_inst_1400_, lean_object* v_inst_1401_, lean_object* v___x_1402_, lean_object* v_inst_1403_, lean_object* v_p_1404_, lean_object* v_toPure_1405_, lean_object* v_toBind_1406_, lean_object* v_inst_1407_, lean_object* v_inst_1408_, lean_object* v___y_1409_, lean_object* v_tok_1410_, lean_object* v___x_1411_, lean_object* v_text_1412_){
_start:
{
uint8_t v___x_1030__boxed_1413_; uint8_t v___y_1034__boxed_1414_; lean_object* v_res_1415_; 
v___x_1030__boxed_1413_ = lean_unbox(v___x_1402_);
v___y_1034__boxed_1414_ = lean_unbox(v___y_1409_);
v_res_1415_ = l_Lean_Doc_parseContent_x27___redArg___lam__5(v_inst_1400_, v_inst_1401_, v___x_1030__boxed_1413_, v_inst_1403_, v_p_1404_, v_toPure_1405_, v_toBind_1406_, v_inst_1407_, v_inst_1408_, v___y_1034__boxed_1414_, v_tok_1410_, v___x_1411_, v_text_1412_);
return v_res_1415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__7(lean_object* v_st_1416_, lean_object* v_toPure_1417_, uint8_t v_err_1418_){
_start:
{
lean_object* v_stxStack_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; 
v_stxStack_1419_ = lean_ctor_get(v_st_1416_, 0);
v___x_1420_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1419_);
v___x_1421_ = lean_box(v_err_1418_);
v___x_1422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1422_, 0, v___x_1420_);
lean_ctor_set(v___x_1422_, 1, v___x_1421_);
v___x_1423_ = lean_apply_2(v_toPure_1417_, lean_box(0), v___x_1422_);
return v___x_1423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__7___boxed(lean_object* v_st_1424_, lean_object* v_toPure_1425_, lean_object* v_err_1426_){
_start:
{
uint8_t v_err_boxed_1427_; lean_object* v_res_1428_; 
v_err_boxed_1427_ = lean_unbox(v_err_1426_);
v_res_1428_ = l_Lean_Doc_parseContent_x27___redArg___lam__7(v_st_1424_, v_toPure_1425_, v_err_boxed_1427_);
lean_dec_ref(v_st_1424_);
return v_res_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__13(lean_object* v_env_1429_, lean_object* v_contents_1430_, lean_object* v_p_1431_, lean_object* v_ictx_1432_, lean_object* v_toPure_1433_, uint8_t v___x_1434_, lean_object* v_toBind_1435_, lean_object* v_inst_1436_, lean_object* v_inst_1437_, lean_object* v_inst_1438_, lean_object* v_inst_1439_, lean_object* v_____do__lift_1440_){
_start:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v_st_1446_; lean_object* v___f_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; uint8_t v___x_1451_; 
v___x_1441_ = lean_box(0);
v___x_1442_ = lean_box(0);
lean_inc_ref(v_env_1429_);
v___x_1443_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1443_, 0, v_env_1429_);
lean_ctor_set(v___x_1443_, 1, v_____do__lift_1440_);
lean_ctor_set(v___x_1443_, 2, v___x_1441_);
lean_ctor_set(v___x_1443_, 3, v___x_1442_);
v___x_1444_ = l_Lean_Parser_getTokenTable(v_env_1429_);
v___x_1445_ = l_Lean_Parser_mkParserState(v_contents_1430_);
lean_inc_ref(v_ictx_1432_);
v_st_1446_ = l_Lean_Parser_ParserFn_run(v_p_1431_, v_ictx_1432_, v___x_1443_, v___x_1444_, v___x_1445_);
lean_inc(v_toPure_1433_);
lean_inc_ref_n(v_st_1446_, 2);
v___f_1447_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_1447_, 0, v_st_1446_);
lean_closure_set(v___f_1447_, 1, v_toPure_1433_);
v___x_1448_ = l_Lean_Parser_ParserState_allErrors(v_st_1446_);
v___x_1449_ = lean_array_get_size(v___x_1448_);
lean_dec_ref(v___x_1448_);
v___x_1450_ = lean_unsigned_to_nat(0u);
v___x_1451_ = lean_nat_dec_eq(v___x_1449_, v___x_1450_);
if (v___x_1451_ == 0)
{
lean_object* v___f_1452_; lean_object* v___x_1453_; lean_object* v___f_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; 
v___f_1452_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1452_, 0, v___f_1447_);
v___x_1453_ = lean_box(v___x_1434_);
lean_inc(v_toBind_1435_);
v___f_1454_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1454_, 0, v_toPure_1433_);
lean_closure_set(v___f_1454_, 1, v___x_1453_);
lean_closure_set(v___f_1454_, 2, v_toBind_1435_);
lean_closure_set(v___f_1454_, 3, v___f_1452_);
v___x_1455_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1432_, v_st_1446_);
v___x_1456_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1455_);
v___x_1457_ = l_Lean_MessageData_ofFormat(v___x_1456_);
v___x_1458_ = l_Lean_logError___redArg(v_inst_1436_, v_inst_1437_, v_inst_1438_, v_inst_1439_, v___x_1457_);
v___x_1459_ = lean_apply_4(v_toBind_1435_, lean_box(0), lean_box(0), v___x_1458_, v___f_1454_);
return v___x_1459_;
}
else
{
lean_object* v_pos_1460_; uint8_t v___x_1461_; 
v_pos_1460_ = lean_ctor_get(v_st_1446_, 2);
v___x_1461_ = l_Lean_Parser_InputContext_atEnd(v_ictx_1432_, v_pos_1460_);
if (v___x_1461_ == 0)
{
lean_object* v___f_1462_; lean_object* v___x_1463_; lean_object* v___f_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___f_1462_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1462_, 0, v___f_1447_);
v___x_1463_ = lean_box(v___x_1434_);
lean_inc(v_toBind_1435_);
v___f_1464_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1464_, 0, v_toPure_1433_);
lean_closure_set(v___f_1464_, 1, v___x_1463_);
lean_closure_set(v___f_1464_, 2, v_toBind_1435_);
lean_closure_set(v___f_1464_, 3, v___f_1462_);
v___x_1465_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_1466_ = l_Lean_Parser_ParserState_mkError(v_st_1446_, v___x_1465_);
v___x_1467_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1432_, v___x_1466_);
v___x_1468_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
v___x_1469_ = l_Lean_MessageData_ofFormat(v___x_1468_);
v___x_1470_ = l_Lean_logError___redArg(v_inst_1436_, v_inst_1437_, v_inst_1438_, v_inst_1439_, v___x_1469_);
v___x_1471_ = lean_apply_4(v_toBind_1435_, lean_box(0), lean_box(0), v___x_1470_, v___f_1464_);
return v___x_1471_;
}
else
{
lean_object* v___f_1472_; uint8_t v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; 
lean_dec_ref(v_st_1446_);
lean_dec_ref(v_inst_1439_);
lean_dec(v_inst_1438_);
lean_dec_ref(v_inst_1437_);
lean_dec_ref(v_inst_1436_);
lean_dec_ref(v_ictx_1432_);
v___f_1472_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1472_, 0, v___f_1447_);
v___x_1473_ = 0;
v___x_1474_ = lean_box(v___x_1473_);
v___x_1475_ = lean_apply_2(v_toPure_1433_, lean_box(0), v___x_1474_);
v___x_1476_ = lean_apply_4(v_toBind_1435_, lean_box(0), lean_box(0), v___x_1475_, v___f_1472_);
return v___x_1476_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__13___boxed(lean_object* v_env_1477_, lean_object* v_contents_1478_, lean_object* v_p_1479_, lean_object* v_ictx_1480_, lean_object* v_toPure_1481_, lean_object* v___x_1482_, lean_object* v_toBind_1483_, lean_object* v_inst_1484_, lean_object* v_inst_1485_, lean_object* v_inst_1486_, lean_object* v_inst_1487_, lean_object* v_____do__lift_1488_){
_start:
{
uint8_t v___x_1069__boxed_1489_; lean_object* v_res_1490_; 
v___x_1069__boxed_1489_ = lean_unbox(v___x_1482_);
v_res_1490_ = l_Lean_Doc_parseContent_x27___redArg___lam__13(v_env_1477_, v_contents_1478_, v_p_1479_, v_ictx_1480_, v_toPure_1481_, v___x_1069__boxed_1489_, v_toBind_1483_, v_inst_1484_, v_inst_1485_, v_inst_1486_, v_inst_1487_, v_____do__lift_1488_);
lean_dec_ref(v_contents_1478_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__8(lean_object* v_inst_1491_, lean_object* v_contents_1492_, uint8_t v___x_1493_, lean_object* v_env_1494_, lean_object* v_p_1495_, lean_object* v_toPure_1496_, lean_object* v_toBind_1497_, lean_object* v_inst_1498_, lean_object* v_inst_1499_, lean_object* v_inst_1500_, lean_object* v_____do__lift_1501_){
_start:
{
lean_object* v_getOptions_1502_; lean_object* v___x_1503_; lean_object* v_ictx_1504_; lean_object* v___x_1505_; lean_object* v___f_1506_; lean_object* v___x_1507_; 
v_getOptions_1502_ = lean_ctor_get(v_inst_1491_, 0);
lean_inc(v_getOptions_1502_);
v___x_1503_ = lean_string_utf8_byte_size(v_contents_1492_);
lean_inc_ref(v_contents_1492_);
v_ictx_1504_ = l_Lean_Parser_mkInputContext___redArg(v_contents_1492_, v_____do__lift_1501_, v___x_1493_, v___x_1503_);
v___x_1505_ = lean_box(v___x_1493_);
lean_inc(v_toBind_1497_);
v___f_1506_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__13___boxed), 12, 11);
lean_closure_set(v___f_1506_, 0, v_env_1494_);
lean_closure_set(v___f_1506_, 1, v_contents_1492_);
lean_closure_set(v___f_1506_, 2, v_p_1495_);
lean_closure_set(v___f_1506_, 3, v_ictx_1504_);
lean_closure_set(v___f_1506_, 4, v_toPure_1496_);
lean_closure_set(v___f_1506_, 5, v___x_1505_);
lean_closure_set(v___f_1506_, 6, v_toBind_1497_);
lean_closure_set(v___f_1506_, 7, v_inst_1498_);
lean_closure_set(v___f_1506_, 8, v_inst_1499_);
lean_closure_set(v___f_1506_, 9, v_inst_1500_);
lean_closure_set(v___f_1506_, 10, v_inst_1491_);
v___x_1507_ = lean_apply_4(v_toBind_1497_, lean_box(0), lean_box(0), v_getOptions_1502_, v___f_1506_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__8___boxed(lean_object* v_inst_1508_, lean_object* v_contents_1509_, lean_object* v___x_1510_, lean_object* v_env_1511_, lean_object* v_p_1512_, lean_object* v_toPure_1513_, lean_object* v_toBind_1514_, lean_object* v_inst_1515_, lean_object* v_inst_1516_, lean_object* v_inst_1517_, lean_object* v_____do__lift_1518_){
_start:
{
uint8_t v___x_1156__boxed_1519_; lean_object* v_res_1520_; 
v___x_1156__boxed_1519_ = lean_unbox(v___x_1510_);
v_res_1520_ = l_Lean_Doc_parseContent_x27___redArg___lam__8(v_inst_1508_, v_contents_1509_, v___x_1156__boxed_1519_, v_env_1511_, v_p_1512_, v_toPure_1513_, v_toBind_1514_, v_inst_1515_, v_inst_1516_, v_inst_1517_, v_____do__lift_1518_);
return v_res_1520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__9(lean_object* v_inst_1521_, lean_object* v_inst_1522_, lean_object* v_contents_1523_, uint8_t v___x_1524_, lean_object* v_p_1525_, lean_object* v_toPure_1526_, lean_object* v_toBind_1527_, lean_object* v_inst_1528_, lean_object* v_inst_1529_, lean_object* v_env_1530_){
_start:
{
lean_object* v_getFileName_1531_; lean_object* v___x_1532_; lean_object* v___f_1533_; lean_object* v___x_1534_; 
v_getFileName_1531_ = lean_ctor_get(v_inst_1521_, 2);
lean_inc(v_getFileName_1531_);
v___x_1532_ = lean_box(v___x_1524_);
lean_inc(v_toBind_1527_);
v___f_1533_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__8___boxed), 11, 10);
lean_closure_set(v___f_1533_, 0, v_inst_1522_);
lean_closure_set(v___f_1533_, 1, v_contents_1523_);
lean_closure_set(v___f_1533_, 2, v___x_1532_);
lean_closure_set(v___f_1533_, 3, v_env_1530_);
lean_closure_set(v___f_1533_, 4, v_p_1525_);
lean_closure_set(v___f_1533_, 5, v_toPure_1526_);
lean_closure_set(v___f_1533_, 6, v_toBind_1527_);
lean_closure_set(v___f_1533_, 7, v_inst_1528_);
lean_closure_set(v___f_1533_, 8, v_inst_1521_);
lean_closure_set(v___f_1533_, 9, v_inst_1529_);
v___x_1534_ = lean_apply_4(v_toBind_1527_, lean_box(0), lean_box(0), v_getFileName_1531_, v___f_1533_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__9___boxed(lean_object* v_inst_1535_, lean_object* v_inst_1536_, lean_object* v_contents_1537_, lean_object* v___x_1538_, lean_object* v_p_1539_, lean_object* v_toPure_1540_, lean_object* v_toBind_1541_, lean_object* v_inst_1542_, lean_object* v_inst_1543_, lean_object* v_env_1544_){
_start:
{
uint8_t v___x_1183__boxed_1545_; lean_object* v_res_1546_; 
v___x_1183__boxed_1545_ = lean_unbox(v___x_1538_);
v_res_1546_ = l_Lean_Doc_parseContent_x27___redArg___lam__9(v_inst_1535_, v_inst_1536_, v_contents_1537_, v___x_1183__boxed_1545_, v_p_1539_, v_toPure_1540_, v_toBind_1541_, v_inst_1542_, v_inst_1543_, v_env_1544_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg(lean_object* v_inst_1547_, lean_object* v_inst_1548_, lean_object* v_inst_1549_, lean_object* v_inst_1550_, lean_object* v_inst_1551_, lean_object* v_inst_1552_, lean_object* v_p_1553_, lean_object* v_tok_1554_, lean_object* v_contents_1555_){
_start:
{
lean_object* v___x_1556_; uint8_t v___x_1557_; uint8_t v___y_1559_; lean_object* v___x_1574_; 
v___x_1556_ = lean_unsigned_to_nat(0u);
v___x_1557_ = 1;
v___x_1574_ = l_Lean_Syntax_getPos_x3f(v_tok_1554_, v___x_1557_);
if (lean_obj_tag(v___x_1574_) == 0)
{
v___y_1559_ = v___x_1557_;
goto v___jp_1558_;
}
else
{
uint8_t v___x_1575_; 
lean_dec_ref_known(v___x_1574_, 1);
v___x_1575_ = 0;
v___y_1559_ = v___x_1575_;
goto v___jp_1558_;
}
v___jp_1558_:
{
if (v___y_1559_ == 0)
{
lean_object* v_toApplicative_1560_; lean_object* v_toBind_1561_; lean_object* v_toPure_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___f_1565_; lean_object* v___x_1566_; 
v_toApplicative_1560_ = lean_ctor_get(v_inst_1547_, 0);
lean_dec_ref(v_contents_1555_);
v_toBind_1561_ = lean_ctor_get(v_inst_1547_, 1);
lean_inc_n(v_toBind_1561_, 2);
v_toPure_1562_ = lean_ctor_get(v_toApplicative_1560_, 1);
lean_inc(v_toPure_1562_);
v___x_1563_ = lean_box(v___x_1557_);
v___x_1564_ = lean_box(v___y_1559_);
v___f_1565_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__5___boxed), 13, 12);
lean_closure_set(v___f_1565_, 0, v_inst_1549_);
lean_closure_set(v___f_1565_, 1, v_inst_1551_);
lean_closure_set(v___f_1565_, 2, v___x_1563_);
lean_closure_set(v___f_1565_, 3, v_inst_1552_);
lean_closure_set(v___f_1565_, 4, v_p_1553_);
lean_closure_set(v___f_1565_, 5, v_toPure_1562_);
lean_closure_set(v___f_1565_, 6, v_toBind_1561_);
lean_closure_set(v___f_1565_, 7, v_inst_1547_);
lean_closure_set(v___f_1565_, 8, v_inst_1550_);
lean_closure_set(v___f_1565_, 9, v___x_1564_);
lean_closure_set(v___f_1565_, 10, v_tok_1554_);
lean_closure_set(v___f_1565_, 11, v___x_1556_);
v___x_1566_ = lean_apply_4(v_toBind_1561_, lean_box(0), lean_box(0), v_inst_1548_, v___f_1565_);
return v___x_1566_;
}
else
{
lean_object* v_toApplicative_1567_; lean_object* v_toBind_1568_; lean_object* v_toPure_1569_; lean_object* v_getEnv_1570_; lean_object* v___x_1571_; lean_object* v___f_1572_; lean_object* v___x_1573_; 
v_toApplicative_1567_ = lean_ctor_get(v_inst_1547_, 0);
lean_dec(v_tok_1554_);
lean_dec(v_inst_1548_);
v_toBind_1568_ = lean_ctor_get(v_inst_1547_, 1);
lean_inc_n(v_toBind_1568_, 2);
v_toPure_1569_ = lean_ctor_get(v_toApplicative_1567_, 1);
lean_inc(v_toPure_1569_);
v_getEnv_1570_ = lean_ctor_get(v_inst_1549_, 0);
lean_inc(v_getEnv_1570_);
lean_dec_ref(v_inst_1549_);
v___x_1571_ = lean_box(v___x_1557_);
v___f_1572_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__9___boxed), 10, 9);
lean_closure_set(v___f_1572_, 0, v_inst_1551_);
lean_closure_set(v___f_1572_, 1, v_inst_1552_);
lean_closure_set(v___f_1572_, 2, v_contents_1555_);
lean_closure_set(v___f_1572_, 3, v___x_1571_);
lean_closure_set(v___f_1572_, 4, v_p_1553_);
lean_closure_set(v___f_1572_, 5, v_toPure_1569_);
lean_closure_set(v___f_1572_, 6, v_toBind_1568_);
lean_closure_set(v___f_1572_, 7, v_inst_1547_);
lean_closure_set(v___f_1572_, 8, v_inst_1550_);
v___x_1573_ = lean_apply_4(v_toBind_1568_, lean_box(0), lean_box(0), v_getEnv_1570_, v___f_1572_);
return v___x_1573_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27(lean_object* v_m_1576_, lean_object* v_inst_1577_, lean_object* v_inst_1578_, lean_object* v_inst_1579_, lean_object* v_inst_1580_, lean_object* v_inst_1581_, lean_object* v_inst_1582_, lean_object* v_p_1583_, lean_object* v_tok_1584_, lean_object* v_contents_1585_){
_start:
{
lean_object* v___x_1586_; 
v___x_1586_ = l_Lean_Doc_parseContent_x27___redArg(v_inst_1577_, v_inst_1578_, v_inst_1579_, v_inst_1580_, v_inst_1581_, v_inst_1582_, v_p_1583_, v_tok_1584_, v_contents_1585_);
return v___x_1586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode___redArg(lean_object* v_inst_1587_, lean_object* v_inst_1588_, lean_object* v_inst_1589_, lean_object* v_inst_1590_, lean_object* v_inst_1591_, lean_object* v_inst_1592_, lean_object* v_p_1593_, lean_object* v_c_1594_){
_start:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = l_Lean_TSyntax_getVersoCode(v_c_1594_);
v___x_1596_ = l_Lean_Doc_parseContent___redArg(v_inst_1587_, v_inst_1588_, v_inst_1589_, v_inst_1590_, v_inst_1591_, v_inst_1592_, v_p_1593_, v_c_1594_, v___x_1595_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode(lean_object* v_m_1597_, lean_object* v_inst_1598_, lean_object* v_inst_1599_, lean_object* v_inst_1600_, lean_object* v_inst_1601_, lean_object* v_inst_1602_, lean_object* v_inst_1603_, lean_object* v_p_1604_, lean_object* v_c_1605_){
_start:
{
lean_object* v___x_1606_; 
v___x_1606_ = l_Lean_Doc_parseVersoCode___redArg(v_inst_1598_, v_inst_1599_, v_inst_1600_, v_inst_1601_, v_inst_1602_, v_inst_1603_, v_p_1604_, v_c_1605_);
return v___x_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCodeBlock___redArg(lean_object* v_inst_1607_, lean_object* v_inst_1608_, lean_object* v_inst_1609_, lean_object* v_inst_1610_, lean_object* v_inst_1611_, lean_object* v_inst_1612_, lean_object* v_p_1613_, lean_object* v_c_1614_){
_start:
{
lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1615_ = l_Lean_TSyntax_getVersoCodeBlock(v_c_1614_);
v___x_1616_ = l_Lean_Doc_parseContent___redArg(v_inst_1607_, v_inst_1608_, v_inst_1609_, v_inst_1610_, v_inst_1611_, v_inst_1612_, v_p_1613_, v_c_1614_, v___x_1615_);
return v___x_1616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCodeBlock(lean_object* v_m_1617_, lean_object* v_inst_1618_, lean_object* v_inst_1619_, lean_object* v_inst_1620_, lean_object* v_inst_1621_, lean_object* v_inst_1622_, lean_object* v_inst_1623_, lean_object* v_p_1624_, lean_object* v_c_1625_){
_start:
{
lean_object* v___x_1626_; 
v___x_1626_ = l_Lean_Doc_parseVersoCodeBlock___redArg(v_inst_1618_, v_inst_1619_, v_inst_1620_, v_inst_1621_, v_inst_1622_, v_inst_1623_, v_p_1624_, v_c_1625_);
return v___x_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode_x27___redArg(lean_object* v_inst_1627_, lean_object* v_inst_1628_, lean_object* v_inst_1629_, lean_object* v_inst_1630_, lean_object* v_inst_1631_, lean_object* v_inst_1632_, lean_object* v_p_1633_, lean_object* v_c_1634_){
_start:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; 
v___x_1635_ = l_Lean_TSyntax_getVersoCode(v_c_1634_);
v___x_1636_ = l_Lean_Doc_parseContent_x27___redArg(v_inst_1627_, v_inst_1628_, v_inst_1629_, v_inst_1630_, v_inst_1631_, v_inst_1632_, v_p_1633_, v_c_1634_, v___x_1635_);
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode_x27(lean_object* v_m_1637_, lean_object* v_inst_1638_, lean_object* v_inst_1639_, lean_object* v_inst_1640_, lean_object* v_inst_1641_, lean_object* v_inst_1642_, lean_object* v_inst_1643_, lean_object* v_p_1644_, lean_object* v_c_1645_){
_start:
{
lean_object* v___x_1646_; 
v___x_1646_ = l_Lean_Doc_parseVersoCode_x27___redArg(v_inst_1638_, v_inst_1639_, v_inst_1640_, v_inst_1641_, v_inst_1642_, v_inst_1643_, v_p_1644_, v_c_1645_);
return v___x_1646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit___redArg(lean_object* v_inst_1647_, lean_object* v_inst_1648_, lean_object* v_inst_1649_, lean_object* v_inst_1650_, lean_object* v_inst_1651_, lean_object* v_inst_1652_, lean_object* v_p_1653_, lean_object* v_s_1654_){
_start:
{
lean_object* v___x_1655_; lean_object* v___x_1656_; 
v___x_1655_ = l_Lean_TSyntax_getString(v_s_1654_);
v___x_1656_ = l_Lean_Doc_parseContent___redArg(v_inst_1647_, v_inst_1648_, v_inst_1649_, v_inst_1650_, v_inst_1651_, v_inst_1652_, v_p_1653_, v_s_1654_, v___x_1655_);
return v___x_1656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit(lean_object* v_m_1657_, lean_object* v_inst_1658_, lean_object* v_inst_1659_, lean_object* v_inst_1660_, lean_object* v_inst_1661_, lean_object* v_inst_1662_, lean_object* v_inst_1663_, lean_object* v_p_1664_, lean_object* v_s_1665_){
_start:
{
lean_object* v___x_1666_; 
v___x_1666_ = l_Lean_Doc_parseStrLit___redArg(v_inst_1658_, v_inst_1659_, v_inst_1660_, v_inst_1661_, v_inst_1662_, v_inst_1663_, v_p_1664_, v_s_1665_);
return v___x_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit_x27___redArg(lean_object* v_inst_1667_, lean_object* v_inst_1668_, lean_object* v_inst_1669_, lean_object* v_inst_1670_, lean_object* v_inst_1671_, lean_object* v_inst_1672_, lean_object* v_p_1673_, lean_object* v_s_1674_){
_start:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1675_ = l_Lean_TSyntax_getString(v_s_1674_);
v___x_1676_ = l_Lean_Doc_parseContent_x27___redArg(v_inst_1667_, v_inst_1668_, v_inst_1669_, v_inst_1670_, v_inst_1671_, v_inst_1672_, v_p_1673_, v_s_1674_, v___x_1675_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit_x27(lean_object* v_m_1677_, lean_object* v_inst_1678_, lean_object* v_inst_1679_, lean_object* v_inst_1680_, lean_object* v_inst_1681_, lean_object* v_inst_1682_, lean_object* v_inst_1683_, lean_object* v_p_1684_, lean_object* v_s_1685_){
_start:
{
lean_object* v___x_1686_; 
v___x_1686_ = l_Lean_Doc_parseStrLit_x27___redArg(v_inst_1678_, v_inst_1679_, v_inst_1680_, v_inst_1681_, v_inst_1682_, v_inst_1683_, v_p_1684_, v_s_1685_);
return v___x_1686_;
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
