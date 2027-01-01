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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Char_isWhitespace___boxed(lean_object*);
lean_object* l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(lean_object*);
lean_object* l_String_Slice_Pos_skipWhile___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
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
lean_object* v_str_83_; lean_object* v_startInclusive_84_; lean_object* v_endExclusive_85_; lean_object* v___x_86_; lean_object* v___x_93_; lean_object* v___x_94_; uint8_t v_decide_95_; 
v_str_83_ = lean_ctor_get(v_s_81_, 0);
v_startInclusive_84_ = lean_ctor_get(v_s_81_, 1);
v_endExclusive_85_ = lean_ctor_get(v_s_81_, 2);
v___x_86_ = lean_nat_add(v_startInclusive_84_, v_pos_82_);
v___x_93_ = lean_unsigned_to_nat(0u);
v___x_94_ = lean_nat_sub(v_endExclusive_85_, v___x_86_);
v_decide_95_ = lean_nat_dec_eq(v___x_93_, v___x_94_);
lean_dec(v___x_94_);
if (v_decide_95_ == 0)
{
uint32_t v___x_96_; uint32_t v___x_97_; uint8_t v___x_98_; 
v___x_96_ = lean_string_utf8_get_fast(v_str_83_, v___x_86_);
v___x_97_ = 32;
v___x_98_ = lean_uint32_dec_eq(v___x_96_, v___x_97_);
if (v___x_98_ == 0)
{
uint32_t v___x_99_; uint8_t v___x_100_; 
v___x_99_ = 9;
v___x_100_ = lean_uint32_dec_eq(v___x_96_, v___x_99_);
if (v___x_100_ == 0)
{
uint32_t v___x_101_; uint8_t v___x_102_; 
v___x_101_ = 13;
v___x_102_ = lean_uint32_dec_eq(v___x_96_, v___x_101_);
if (v___x_102_ == 0)
{
uint32_t v___x_103_; uint8_t v___x_104_; 
v___x_103_ = 10;
v___x_104_ = lean_uint32_dec_eq(v___x_96_, v___x_103_);
if (v___x_104_ == 0)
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
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v___x_91_; 
v___x_88_ = lean_string_utf8_next_fast(v_str_83_, v___x_86_);
v___x_89_ = lean_nat_sub(v___x_88_, v___x_86_);
lean_dec(v___x_86_);
v___x_90_ = lean_nat_add(v_pos_82_, v___x_89_);
lean_dec(v___x_89_);
v___x_91_ = lean_nat_dec_lt(v_pos_82_, v___x_90_);
if (v___x_91_ == 0)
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
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank_spec__0___boxed(lean_object* v_s_105_, lean_object* v_pos_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank_spec__0(v_s_105_, v_pos_106_);
lean_dec_ref(v_s_105_);
return v_res_107_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank(lean_object* v_x_108_){
_start:
{
lean_object* v___x_109_; 
v___x_109_ = l_Lean_Doc_InlineView_of(v_x_108_);
if (lean_obj_tag(v___x_109_) == 1)
{
lean_object* v_val_110_; 
v_val_110_ = lean_ctor_get(v___x_109_, 0);
lean_inc(v_val_110_);
lean_dec_ref_known(v___x_109_, 1);
if (lean_obj_tag(v_val_110_) == 0)
{
lean_object* v_view_111_; lean_object* v_content_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v_decide_118_; 
v_view_111_ = lean_ctor_get(v_val_110_, 0);
lean_inc_ref(v_view_111_);
lean_dec_ref_known(v_val_110_, 1);
v_content_112_ = lean_ctor_get(v_view_111_, 1);
lean_inc(v_content_112_);
lean_dec_ref(v_view_111_);
v___x_113_ = l_Lean_Doc_VersoText_view(v_content_112_);
lean_dec(v_content_112_);
v___x_114_ = lean_unsigned_to_nat(0u);
v___x_115_ = lean_string_utf8_byte_size(v___x_113_);
v___x_116_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_116_, 0, v___x_113_);
lean_ctor_set(v___x_116_, 1, v___x_114_);
lean_ctor_set(v___x_116_, 2, v___x_115_);
v___x_117_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank_spec__0(v___x_116_, v___x_114_);
lean_dec_ref_known(v___x_116_, 3);
v_decide_118_ = lean_nat_dec_eq(v___x_117_, v___x_115_);
lean_dec(v___x_117_);
return v_decide_118_;
}
else
{
uint8_t v___x_119_; 
lean_dec(v_val_110_);
v___x_119_ = 0;
return v___x_119_;
}
}
else
{
uint8_t v___x_120_; 
lean_dec(v___x_109_);
v___x_120_ = 0;
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank___boxed(lean_object* v_x_121_){
_start:
{
uint8_t v_res_122_; lean_object* v_r_123_; 
v_res_122_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank(v_x_121_);
v_r_123_ = lean_box(v_res_122_);
return v_r_123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__0(lean_object* v_x_124_){
_start:
{
lean_inc(v_x_124_);
return v_x_124_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__0___boxed(lean_object* v_x_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__0(v_x_125_);
lean_dec(v_x_125_);
return v_res_126_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__1(lean_object* v_v_127_){
_start:
{
uint8_t v___x_128_; 
v___x_128_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange_isBlank(v_v_127_);
if (v___x_128_ == 0)
{
uint8_t v___x_129_; 
v___x_129_ = 1;
return v___x_129_;
}
else
{
uint8_t v___x_130_; 
v___x_130_ = 0;
return v___x_130_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__1___boxed(lean_object* v_v_131_){
_start:
{
uint8_t v_res_132_; lean_object* v_r_133_; 
v_res_132_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__1(v_v_131_);
v_r_133_ = lean_box(v_res_132_);
return v_r_133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3(lean_object* v_xs_156_, lean_object* v_toPure_157_, lean_object* v___f_158_, lean_object* v___f_159_, lean_object* v___f_160_, lean_object* v_ref_161_){
_start:
{
lean_object* v___x_180_; 
lean_inc(v_ref_161_);
v___x_180_ = l_Lean_Doc_RoleView_of(v_ref_161_);
if (lean_obj_tag(v___x_180_) == 1)
{
lean_object* v_val_181_; lean_object* v_brackets_182_; 
v_val_181_ = lean_ctor_get(v___x_180_, 0);
lean_inc(v_val_181_);
lean_dec_ref_known(v___x_180_, 1);
v_brackets_182_ = lean_ctor_get(v_val_181_, 5);
lean_inc(v_brackets_182_);
lean_dec(v_val_181_);
if (lean_obj_tag(v_brackets_182_) == 1)
{
lean_object* v_val_183_; lean_object* v_fst_184_; lean_object* v_snd_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; size_t v_sz_190_; size_t v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
lean_dec(v_ref_161_);
lean_dec_ref(v___f_159_);
lean_dec_ref(v___f_158_);
v_val_183_ = lean_ctor_get(v_brackets_182_, 0);
lean_inc(v_val_183_);
lean_dec_ref_known(v_brackets_182_, 1);
v_fst_184_ = lean_ctor_get(v_val_183_, 0);
lean_inc(v_fst_184_);
v_snd_185_ = lean_ctor_get(v_val_183_, 1);
lean_inc(v_snd_185_);
lean_dec(v_val_183_);
v___x_186_ = lean_unsigned_to_nat(1u);
v___x_187_ = lean_mk_empty_array_with_capacity(v___x_186_);
lean_inc_ref(v___x_187_);
v___x_188_ = lean_array_push(v___x_187_, v_fst_184_);
v___x_189_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__9));
v_sz_190_ = lean_array_size(v_xs_156_);
v___x_191_ = ((size_t)0ULL);
v___x_192_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_189_, v___f_160_, v_sz_190_, v___x_191_, v_xs_156_);
v___x_193_ = l_Array_append___redArg(v___x_188_, v___x_192_);
lean_dec(v___x_192_);
v___x_194_ = lean_array_push(v___x_187_, v_snd_185_);
v___x_195_ = l_Array_append___redArg(v___x_193_, v___x_194_);
lean_dec_ref(v___x_194_);
v___x_196_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__11));
v___x_197_ = lean_box(2);
v___x_198_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_198_, 0, v___x_197_);
lean_ctor_set(v___x_198_, 1, v___x_196_);
lean_ctor_set(v___x_198_, 2, v___x_195_);
v___x_199_ = lean_apply_2(v_toPure_157_, lean_box(0), v___x_198_);
return v___x_199_;
}
else
{
lean_dec(v_brackets_182_);
lean_dec_ref(v___f_160_);
goto v___jp_162_;
}
}
else
{
lean_dec(v___x_180_);
lean_dec_ref(v___f_160_);
goto v___jp_162_;
}
v___jp_162_:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; uint8_t v___x_166_; 
v___x_163_ = lean_unsigned_to_nat(0u);
v___x_164_ = lean_array_get_size(v_xs_156_);
v___x_165_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__9));
v___x_166_ = lean_nat_dec_lt(v___x_163_, v___x_164_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; 
lean_dec_ref(v___f_159_);
lean_dec_ref(v___f_158_);
lean_dec_ref(v_xs_156_);
v___x_167_ = lean_apply_2(v_toPure_157_, lean_box(0), v_ref_161_);
return v___x_167_;
}
else
{
if (v___x_166_ == 0)
{
lean_object* v___x_168_; 
lean_dec_ref(v___f_159_);
lean_dec_ref(v___f_158_);
lean_dec_ref(v_xs_156_);
v___x_168_ = lean_apply_2(v_toPure_157_, lean_box(0), v_ref_161_);
return v___x_168_;
}
else
{
size_t v___x_169_; size_t v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_169_ = ((size_t)0ULL);
v___x_170_ = lean_usize_of_nat(v___x_164_);
lean_inc_ref(v_xs_156_);
v___x_171_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any(lean_box(0), lean_box(0), v___x_165_, v___f_158_, v_xs_156_, v___x_169_, v___x_170_);
v___x_172_ = lean_unbox(v___x_171_);
lean_dec(v___x_171_);
if (v___x_172_ == 0)
{
lean_object* v___x_173_; 
lean_dec_ref(v___f_159_);
lean_dec_ref(v_xs_156_);
v___x_173_ = lean_apply_2(v_toPure_157_, lean_box(0), v_ref_161_);
return v___x_173_;
}
else
{
size_t v_sz_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
lean_dec(v_ref_161_);
v_sz_174_ = lean_array_size(v_xs_156_);
v___x_175_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_165_, v___f_159_, v_sz_174_, v___x_169_, v_xs_156_);
v___x_176_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__11));
v___x_177_ = lean_box(2);
v___x_178_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_178_, 0, v___x_177_);
lean_ctor_set(v___x_178_, 1, v___x_176_);
lean_ctor_set(v___x_178_, 2, v___x_175_);
v___x_179_ = lean_apply_2(v_toPure_157_, lean_box(0), v___x_178_);
return v___x_179_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg(lean_object* v_inst_202_, lean_object* v_inst_203_, lean_object* v_xs_204_){
_start:
{
lean_object* v_toApplicative_205_; lean_object* v_toBind_206_; lean_object* v_getRef_207_; lean_object* v_toPure_208_; lean_object* v___f_209_; lean_object* v___f_210_; lean_object* v___f_211_; lean_object* v___x_212_; 
v_toApplicative_205_ = lean_ctor_get(v_inst_202_, 0);
lean_inc_ref(v_toApplicative_205_);
v_toBind_206_ = lean_ctor_get(v_inst_202_, 1);
lean_inc(v_toBind_206_);
lean_dec_ref(v_inst_202_);
v_getRef_207_ = lean_ctor_get(v_inst_203_, 0);
lean_inc(v_getRef_207_);
lean_dec_ref(v_inst_203_);
v_toPure_208_ = lean_ctor_get(v_toApplicative_205_, 1);
lean_inc(v_toPure_208_);
lean_dec_ref(v_toApplicative_205_);
v___f_209_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___closed__0));
v___f_210_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___closed__1));
v___f_211_ = lean_alloc_closure((void*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3), 6, 5);
lean_closure_set(v___f_211_, 0, v_xs_204_);
lean_closure_set(v___f_211_, 1, v_toPure_208_);
lean_closure_set(v___f_211_, 2, v___f_210_);
lean_closure_set(v___f_211_, 3, v___f_209_);
lean_closure_set(v___f_211_, 4, v___f_209_);
v___x_212_ = lean_apply_4(v_toBind_206_, lean_box(0), lean_box(0), v_getRef_207_, v___f_211_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange(lean_object* v_m_213_, lean_object* v_inst_214_, lean_object* v_inst_215_, lean_object* v_xs_216_){
_start:
{
lean_object* v___x_217_; 
v___x_217_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg(v_inst_214_, v_inst_215_, v_xs_216_);
return v___x_217_;
}
}
static lean_object* _init_l_Lean_Doc_onlyCode___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_219_ = ((lean_object*)(l_Lean_Doc_onlyCode___redArg___lam__0___closed__0));
v___x_220_ = l_Lean_stringToMessageData(v___x_219_);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg___lam__0(lean_object* v_inst_221_, lean_object* v_inst_222_, lean_object* v_____do__lift_223_){
_start:
{
lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_224_ = lean_obj_once(&l_Lean_Doc_onlyCode___redArg___lam__0___closed__1, &l_Lean_Doc_onlyCode___redArg___lam__0___closed__1_once, _init_l_Lean_Doc_onlyCode___redArg___lam__0___closed__1);
v___x_225_ = l_Lean_throwErrorAt___redArg(v_inst_221_, v_inst_222_, v_____do__lift_223_, v___x_224_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg___lam__1(lean_object* v_inst_226_, lean_object* v_toMonadRef_227_, lean_object* v_xs_228_, lean_object* v_toBind_229_, lean_object* v___f_230_, lean_object* v_toPure_231_, lean_object* v_codes_232_){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; 
v___x_233_ = lean_array_get_size(v_codes_232_);
v___x_234_ = lean_unsigned_to_nat(1u);
v___x_235_ = lean_nat_dec_eq(v___x_233_, v___x_234_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; lean_object* v___x_237_; 
lean_dec(v_toPure_231_);
v___x_236_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg(v_inst_226_, v_toMonadRef_227_, v_xs_228_);
v___x_237_ = lean_apply_4(v_toBind_229_, lean_box(0), lean_box(0), v___x_236_, v___f_230_);
return v___x_237_;
}
else
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
lean_dec(v___f_230_);
lean_dec(v_toBind_229_);
lean_dec_ref(v_xs_228_);
lean_dec_ref(v_toMonadRef_227_);
lean_dec_ref(v_inst_226_);
v___x_238_ = lean_unsigned_to_nat(0u);
v___x_239_ = lean_array_fget_borrowed(v_codes_232_, v___x_238_);
lean_inc(v___x_239_);
v___x_240_ = lean_apply_2(v_toPure_231_, lean_box(0), v___x_239_);
return v___x_240_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg___lam__1___boxed(lean_object* v_inst_241_, lean_object* v_toMonadRef_242_, lean_object* v_xs_243_, lean_object* v_toBind_244_, lean_object* v___f_245_, lean_object* v_toPure_246_, lean_object* v_codes_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l_Lean_Doc_onlyCode___redArg___lam__1(v_inst_241_, v_toMonadRef_242_, v_xs_243_, v_toBind_244_, v___f_245_, v_toPure_246_, v_codes_247_);
lean_dec_ref(v_codes_247_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode___redArg(lean_object* v_inst_249_, lean_object* v_inst_250_, lean_object* v_xs_251_){
_start:
{
lean_object* v_toApplicative_252_; lean_object* v_toBind_253_; lean_object* v_toMonadRef_254_; lean_object* v_toPure_255_; lean_object* v___f_256_; lean_object* v___x_257_; lean_object* v___f_258_; lean_object* v___x_259_; 
v_toApplicative_252_ = lean_ctor_get(v_inst_249_, 0);
v_toBind_253_ = lean_ctor_get(v_inst_249_, 1);
lean_inc_n(v_toBind_253_, 2);
v_toMonadRef_254_ = lean_ctor_get(v_inst_250_, 1);
lean_inc_ref(v_toMonadRef_254_);
v_toPure_255_ = lean_ctor_get(v_toApplicative_252_, 1);
lean_inc(v_toPure_255_);
lean_inc_ref(v_inst_250_);
lean_inc_ref_n(v_inst_249_, 2);
v___f_256_ = lean_alloc_closure((void*)(l_Lean_Doc_onlyCode___redArg___lam__0), 3, 2);
lean_closure_set(v___f_256_, 0, v_inst_249_);
lean_closure_set(v___f_256_, 1, v_inst_250_);
lean_inc_ref(v_xs_251_);
v___x_257_ = l_Lean_Doc_onlyCodes___redArg(v_inst_249_, v_inst_250_, v_xs_251_);
v___f_258_ = lean_alloc_closure((void*)(l_Lean_Doc_onlyCode___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_258_, 0, v_inst_249_);
lean_closure_set(v___f_258_, 1, v_toMonadRef_254_);
lean_closure_set(v___f_258_, 2, v_xs_251_);
lean_closure_set(v___f_258_, 3, v_toBind_253_);
lean_closure_set(v___f_258_, 4, v___f_256_);
lean_closure_set(v___f_258_, 5, v_toPure_255_);
v___x_259_ = lean_apply_4(v_toBind_253_, lean_box(0), lean_box(0), v___x_257_, v___f_258_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_onlyCode(lean_object* v_m_260_, lean_object* v_inst_261_, lean_object* v_inst_262_, lean_object* v_xs_263_){
_start:
{
lean_object* v___x_264_; 
v___x_264_ = l_Lean_Doc_onlyCode___redArg(v_inst_261_, v_inst_262_, v_xs_263_);
return v___x_264_;
}
}
static lean_object* _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3(void){
_start:
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_268_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__2));
v___x_269_ = lean_unsigned_to_nat(14u);
v___x_270_ = lean_unsigned_to_nat(22u);
v___x_271_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__1));
v___x_272_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__0));
v___x_273_ = l_mkPanicMessageWithDecl(v___x_272_, v___x_271_, v___x_270_, v___x_269_, v___x_268_);
return v___x_273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(lean_object* v_inst_274_, lean_object* v_s_275_){
_start:
{
lean_object* v___y_277_; lean_object* v___y_278_; lean_object* v___x_290_; uint8_t v___x_291_; lean_object* v___y_293_; lean_object* v___x_298_; 
v___x_290_ = lean_unsigned_to_nat(0u);
v___x_291_ = 1;
v___x_298_ = l_Lean_Syntax_getPos_x3f(v_s_275_, v___x_291_);
if (!lean_is_scalar(v___x_298_))
{
lean_object* v_val_301_; 
v_val_301_ = lean_ctor_get(v___x_298_, 0);
lean_inc(v_val_301_);
lean_dec_ref_known(v___x_298_, 1);
v___y_293_ = v_val_301_;
goto v___jp_292_;
}
else
{
lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_299_ = lean_obj_once(&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3, &l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3_once, _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3);
v___x_300_ = l_panic___redArg(v___x_290_, v___x_299_);
v___y_293_ = v___x_300_;
goto v___jp_292_;
}
v___jp_276_:
{
lean_object* v_toApplicative_279_; lean_object* v___x_281_; uint8_t v_isShared_282_; uint8_t v_isSharedCheck_288_; 
v_toApplicative_279_ = lean_ctor_get(v_inst_274_, 0);
v_isSharedCheck_288_ = !lean_is_exclusive(v_inst_274_);
if (v_isSharedCheck_288_ == 0)
{
lean_object* v_unused_289_; 
v_unused_289_ = lean_ctor_get(v_inst_274_, 1);
lean_dec(v_unused_289_);
v___x_281_ = v_inst_274_;
v_isShared_282_ = v_isSharedCheck_288_;
goto v_resetjp_280_;
}
else
{
lean_inc(v_toApplicative_279_);
lean_dec(v_inst_274_);
v___x_281_ = lean_box(0);
v_isShared_282_ = v_isSharedCheck_288_;
goto v_resetjp_280_;
}
v_resetjp_280_:
{
lean_object* v_toPure_283_; lean_object* v___x_285_; 
v_toPure_283_ = lean_ctor_get(v_toApplicative_279_, 1);
lean_inc(v_toPure_283_);
lean_dec_ref(v_toApplicative_279_);
if (v_isShared_282_ == 0)
{
lean_ctor_set(v___x_281_, 1, v___y_278_);
lean_ctor_set(v___x_281_, 0, v___y_277_);
v___x_285_ = v___x_281_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v___y_277_);
lean_ctor_set(v_reuseFailAlloc_287_, 1, v___y_278_);
v___x_285_ = v_reuseFailAlloc_287_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
lean_object* v___x_286_; 
v___x_286_ = lean_apply_2(v_toPure_283_, lean_box(0), v___x_285_);
return v___x_286_;
}
}
}
v___jp_292_:
{
lean_object* v___x_294_; 
v___x_294_ = l_Lean_Syntax_getTailPos_x3f(v_s_275_, v___x_291_);
if (!lean_is_scalar(v___x_294_))
{
lean_object* v_val_297_; 
v_val_297_ = lean_ctor_get(v___x_294_, 0);
lean_inc(v_val_297_);
lean_dec_ref_known(v___x_294_, 1);
v___y_277_ = v___y_293_;
v___y_278_ = v_val_297_;
goto v___jp_276_;
}
else
{
lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_295_ = lean_obj_once(&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3, &l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3_once, _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3);
v___x_296_ = l_panic___redArg(v___x_290_, v___x_295_);
v___y_277_ = v___y_293_;
v___y_278_ = v___x_296_;
goto v___jp_276_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___boxed(lean_object* v_inst_302_, lean_object* v_s_303_){
_start:
{
lean_object* v_res_304_; 
v_res_304_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(v_inst_302_, v_s_303_);
lean_dec(v_s_303_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange(lean_object* v_m_305_, lean_object* v_inst_306_, lean_object* v_inst_307_, lean_object* v_s_308_){
_start:
{
lean_object* v___x_309_; 
v___x_309_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(v_inst_306_, v_s_308_);
return v___x_309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___boxed(lean_object* v_m_310_, lean_object* v_inst_311_, lean_object* v_inst_312_, lean_object* v_s_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange(v_m_310_, v_inst_311_, v_inst_312_, v_s_313_);
lean_dec(v_s_313_);
lean_dec(v_inst_312_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0(lean_object* v_env_316_, lean_object* v_contents_317_, lean_object* v_p_318_, lean_object* v_ictx_319_, lean_object* v_inst_320_, lean_object* v_inst_321_, lean_object* v_toPure_322_, lean_object* v_____do__lift_323_){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v_s_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; uint8_t v___x_333_; 
v___x_324_ = lean_box(0);
v___x_325_ = lean_box(0);
lean_inc_ref(v_env_316_);
v___x_326_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_326_, 0, v_env_316_);
lean_ctor_set(v___x_326_, 1, v_____do__lift_323_);
lean_ctor_set(v___x_326_, 2, v___x_324_);
lean_ctor_set(v___x_326_, 3, v___x_325_);
v___x_327_ = l_Lean_Parser_getTokenTable(v_env_316_);
lean_dec_ref(v_env_316_);
v___x_328_ = l_Lean_Parser_mkParserState(v_contents_317_);
lean_inc_ref(v_ictx_319_);
v_s_329_ = l_Lean_Parser_ParserFn_run(v_p_318_, v_ictx_319_, v___x_326_, v___x_327_, v___x_328_);
lean_inc_ref(v_s_329_);
v___x_330_ = l_Lean_Parser_ParserState_allErrors(v_s_329_);
v___x_331_ = lean_array_get_size(v___x_330_);
lean_dec_ref(v___x_330_);
v___x_332_ = lean_unsigned_to_nat(0u);
v___x_333_ = lean_nat_dec_eq(v___x_331_, v___x_332_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
lean_dec(v_toPure_322_);
v___x_334_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_319_, v_s_329_);
v___x_335_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
v___x_336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_336_, 0, v___x_335_);
v___x_337_ = l_Lean_throwError___redArg(v_inst_320_, v_inst_321_, v___x_336_);
return v___x_337_;
}
else
{
lean_object* v_stxStack_338_; lean_object* v_pos_339_; uint8_t v___x_340_; 
v_stxStack_338_ = lean_ctor_get(v_s_329_, 0);
v_pos_339_ = lean_ctor_get(v_s_329_, 2);
v___x_340_ = l_Lean_Parser_InputContext_atEnd(v_ictx_319_, v_pos_339_);
if (v___x_340_ == 0)
{
lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
lean_dec(v_toPure_322_);
v___x_341_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_342_ = l_Lean_Parser_ParserState_mkError(v_s_329_, v___x_341_);
v___x_343_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_319_, v___x_342_);
v___x_344_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_344_, 0, v___x_343_);
v___x_345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_345_, 0, v___x_344_);
v___x_346_ = l_Lean_throwError___redArg(v_inst_320_, v_inst_321_, v___x_345_);
return v___x_346_;
}
else
{
lean_object* v___x_347_; lean_object* v___x_348_; 
lean_inc_ref(v_stxStack_338_);
lean_dec_ref(v_s_329_);
lean_dec_ref(v_inst_321_);
lean_dec_ref(v_inst_320_);
lean_dec_ref(v_ictx_319_);
v___x_347_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_338_);
lean_dec_ref(v_stxStack_338_);
v___x_348_ = lean_apply_2(v_toPure_322_, lean_box(0), v___x_347_);
return v___x_348_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___boxed(lean_object* v_env_349_, lean_object* v_contents_350_, lean_object* v_p_351_, lean_object* v_ictx_352_, lean_object* v_inst_353_, lean_object* v_inst_354_, lean_object* v_toPure_355_, lean_object* v_____do__lift_356_){
_start:
{
lean_object* v_res_357_; 
v_res_357_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0(v_env_349_, v_contents_350_, v_p_351_, v_ictx_352_, v_inst_353_, v_inst_354_, v_toPure_355_, v_____do__lift_356_);
lean_dec_ref(v_contents_350_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__1(lean_object* v_inst_358_, lean_object* v_contents_359_, lean_object* v_env_360_, lean_object* v_p_361_, lean_object* v_inst_362_, lean_object* v_inst_363_, lean_object* v_toPure_364_, lean_object* v_toBind_365_, lean_object* v_____do__lift_366_){
_start:
{
lean_object* v_getOptions_367_; lean_object* v___x_368_; uint8_t v___x_369_; lean_object* v_ictx_370_; lean_object* v___f_371_; lean_object* v___x_372_; 
v_getOptions_367_ = lean_ctor_get(v_inst_358_, 0);
lean_inc(v_getOptions_367_);
lean_dec_ref(v_inst_358_);
v___x_368_ = lean_string_utf8_byte_size(v_contents_359_);
v___x_369_ = 1;
lean_inc_ref(v_contents_359_);
v_ictx_370_ = l_Lean_Parser_mkInputContext___redArg(v_contents_359_, v_____do__lift_366_, v___x_369_, v___x_368_);
v___f_371_ = lean_alloc_closure((void*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_371_, 0, v_env_360_);
lean_closure_set(v___f_371_, 1, v_contents_359_);
lean_closure_set(v___f_371_, 2, v_p_361_);
lean_closure_set(v___f_371_, 3, v_ictx_370_);
lean_closure_set(v___f_371_, 4, v_inst_362_);
lean_closure_set(v___f_371_, 5, v_inst_363_);
lean_closure_set(v___f_371_, 6, v_toPure_364_);
v___x_372_ = lean_apply_4(v_toBind_365_, lean_box(0), lean_box(0), v_getOptions_367_, v___f_371_);
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__2(lean_object* v_inst_373_, lean_object* v_inst_374_, lean_object* v_contents_375_, lean_object* v_p_376_, lean_object* v_inst_377_, lean_object* v_inst_378_, lean_object* v_toPure_379_, lean_object* v_toBind_380_, lean_object* v_env_381_){
_start:
{
lean_object* v_getFileName_382_; lean_object* v___f_383_; lean_object* v___x_384_; 
v_getFileName_382_ = lean_ctor_get(v_inst_373_, 2);
lean_inc(v_getFileName_382_);
lean_dec_ref(v_inst_373_);
lean_inc(v_toBind_380_);
v___f_383_ = lean_alloc_closure((void*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__1), 9, 8);
lean_closure_set(v___f_383_, 0, v_inst_374_);
lean_closure_set(v___f_383_, 1, v_contents_375_);
lean_closure_set(v___f_383_, 2, v_env_381_);
lean_closure_set(v___f_383_, 3, v_p_376_);
lean_closure_set(v___f_383_, 4, v_inst_377_);
lean_closure_set(v___f_383_, 5, v_inst_378_);
lean_closure_set(v___f_383_, 6, v_toPure_379_);
lean_closure_set(v___f_383_, 7, v_toBind_380_);
v___x_384_ = lean_apply_4(v_toBind_380_, lean_box(0), lean_box(0), v_getFileName_382_, v___f_383_);
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg(lean_object* v_inst_385_, lean_object* v_inst_386_, lean_object* v_inst_387_, lean_object* v_inst_388_, lean_object* v_inst_389_, lean_object* v_p_390_, lean_object* v_contents_391_){
_start:
{
lean_object* v_toApplicative_392_; lean_object* v_toBind_393_; lean_object* v_getEnv_394_; lean_object* v_toPure_395_; lean_object* v___f_396_; lean_object* v___x_397_; 
v_toApplicative_392_ = lean_ctor_get(v_inst_385_, 0);
v_toBind_393_ = lean_ctor_get(v_inst_385_, 1);
lean_inc_n(v_toBind_393_, 2);
v_getEnv_394_ = lean_ctor_get(v_inst_386_, 0);
lean_inc(v_getEnv_394_);
lean_dec_ref(v_inst_386_);
v_toPure_395_ = lean_ctor_get(v_toApplicative_392_, 1);
lean_inc(v_toPure_395_);
v___f_396_ = lean_alloc_closure((void*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__2), 9, 8);
lean_closure_set(v___f_396_, 0, v_inst_388_);
lean_closure_set(v___f_396_, 1, v_inst_389_);
lean_closure_set(v___f_396_, 2, v_contents_391_);
lean_closure_set(v___f_396_, 3, v_p_390_);
lean_closure_set(v___f_396_, 4, v_inst_385_);
lean_closure_set(v___f_396_, 5, v_inst_387_);
lean_closure_set(v___f_396_, 6, v_toPure_395_);
lean_closure_set(v___f_396_, 7, v_toBind_393_);
v___x_397_ = lean_apply_4(v_toBind_393_, lean_box(0), lean_box(0), v_getEnv_394_, v___f_396_);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents(lean_object* v_m_398_, lean_object* v_inst_399_, lean_object* v_inst_400_, lean_object* v_inst_401_, lean_object* v_inst_402_, lean_object* v_inst_403_, lean_object* v_p_404_, lean_object* v_contents_405_){
_start:
{
lean_object* v___x_406_; 
v___x_406_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg(v_inst_399_, v_inst_400_, v_inst_401_, v_inst_402_, v_inst_403_, v_p_404_, v_contents_405_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__0(lean_object* v_env_407_, lean_object* v_p_408_, lean_object* v_ictx_409_, lean_object* v_s_410_, lean_object* v_inst_411_, lean_object* v_inst_412_, lean_object* v_toPure_413_, lean_object* v_____do__lift_414_){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v_s_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v___x_423_; 
v___x_415_ = lean_box(0);
v___x_416_ = lean_box(0);
lean_inc_ref(v_env_407_);
v___x_417_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_417_, 0, v_env_407_);
lean_ctor_set(v___x_417_, 1, v_____do__lift_414_);
lean_ctor_set(v___x_417_, 2, v___x_415_);
lean_ctor_set(v___x_417_, 3, v___x_416_);
v___x_418_ = l_Lean_Parser_getTokenTable(v_env_407_);
lean_dec_ref(v_env_407_);
lean_inc_ref(v_ictx_409_);
v_s_419_ = l_Lean_Parser_ParserFn_run(v_p_408_, v_ictx_409_, v___x_417_, v___x_418_, v_s_410_);
lean_inc_ref(v_s_419_);
v___x_420_ = l_Lean_Parser_ParserState_allErrors(v_s_419_);
v___x_421_ = lean_array_get_size(v___x_420_);
lean_dec_ref(v___x_420_);
v___x_422_ = lean_unsigned_to_nat(0u);
v___x_423_ = lean_nat_dec_eq(v___x_421_, v___x_422_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
lean_dec(v_toPure_413_);
v___x_424_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_409_, v_s_419_);
v___x_425_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
v___x_426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
v___x_427_ = l_Lean_throwError___redArg(v_inst_411_, v_inst_412_, v___x_426_);
return v___x_427_;
}
else
{
lean_object* v_stxStack_428_; lean_object* v_pos_429_; uint8_t v___x_430_; 
v_stxStack_428_ = lean_ctor_get(v_s_419_, 0);
v_pos_429_ = lean_ctor_get(v_s_419_, 2);
v___x_430_ = l_Lean_Parser_InputContext_atEnd(v_ictx_409_, v_pos_429_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
lean_dec(v_toPure_413_);
v___x_431_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_432_ = l_Lean_Parser_ParserState_mkError(v_s_419_, v___x_431_);
v___x_433_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_409_, v___x_432_);
v___x_434_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_434_, 0, v___x_433_);
v___x_435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_435_, 0, v___x_434_);
v___x_436_ = l_Lean_throwError___redArg(v_inst_411_, v_inst_412_, v___x_435_);
return v___x_436_;
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; 
lean_inc_ref(v_stxStack_428_);
lean_dec_ref(v_s_419_);
lean_dec_ref(v_inst_412_);
lean_dec_ref(v_inst_411_);
lean_dec_ref(v_ictx_409_);
v___x_437_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_428_);
lean_dec_ref(v_stxStack_428_);
v___x_438_ = lean_apply_2(v_toPure_413_, lean_box(0), v___x_437_);
return v___x_438_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__1(lean_object* v_inst_439_, lean_object* v_source_440_, uint8_t v___x_441_, lean_object* v___y_442_, lean_object* v_start_443_, lean_object* v_env_444_, lean_object* v_p_445_, lean_object* v_inst_446_, lean_object* v_inst_447_, lean_object* v_toPure_448_, lean_object* v_toBind_449_, lean_object* v_____do__lift_450_){
_start:
{
lean_object* v_getOptions_451_; lean_object* v_ictx_452_; lean_object* v___x_453_; lean_object* v_s_454_; lean_object* v___f_455_; lean_object* v___x_456_; 
v_getOptions_451_ = lean_ctor_get(v_inst_439_, 0);
lean_inc(v_getOptions_451_);
lean_dec_ref(v_inst_439_);
lean_inc_ref(v_source_440_);
v_ictx_452_ = l_Lean_Parser_mkInputContext___redArg(v_source_440_, v_____do__lift_450_, v___x_441_, v___y_442_);
v___x_453_ = l_Lean_Parser_mkParserState(v_source_440_);
lean_dec_ref(v_source_440_);
v_s_454_ = l_Lean_Parser_ParserState_setPos(v___x_453_, v_start_443_);
v___f_455_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent___redArg___lam__0), 8, 7);
lean_closure_set(v___f_455_, 0, v_env_444_);
lean_closure_set(v___f_455_, 1, v_p_445_);
lean_closure_set(v___f_455_, 2, v_ictx_452_);
lean_closure_set(v___f_455_, 3, v_s_454_);
lean_closure_set(v___f_455_, 4, v_inst_446_);
lean_closure_set(v___f_455_, 5, v_inst_447_);
lean_closure_set(v___f_455_, 6, v_toPure_448_);
v___x_456_ = lean_apply_4(v_toBind_449_, lean_box(0), lean_box(0), v_getOptions_451_, v___f_455_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__1___boxed(lean_object* v_inst_457_, lean_object* v_source_458_, lean_object* v___x_459_, lean_object* v___y_460_, lean_object* v_start_461_, lean_object* v_env_462_, lean_object* v_p_463_, lean_object* v_inst_464_, lean_object* v_inst_465_, lean_object* v_toPure_466_, lean_object* v_toBind_467_, lean_object* v_____do__lift_468_){
_start:
{
uint8_t v___x_369__boxed_469_; lean_object* v_res_470_; 
v___x_369__boxed_469_ = lean_unbox(v___x_459_);
v_res_470_ = l_Lean_Doc_parseContent___redArg___lam__1(v_inst_457_, v_source_458_, v___x_369__boxed_469_, v___y_460_, v_start_461_, v_env_462_, v_p_463_, v_inst_464_, v_inst_465_, v_toPure_466_, v_toBind_467_, v_____do__lift_468_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__2(lean_object* v_text_471_, lean_object* v_inst_472_, lean_object* v_inst_473_, uint8_t v___x_474_, lean_object* v_env_475_, lean_object* v_p_476_, lean_object* v_inst_477_, lean_object* v_inst_478_, lean_object* v_toPure_479_, lean_object* v_toBind_480_, lean_object* v_____x_481_){
_start:
{
lean_object* v_start_482_; lean_object* v_stop_483_; lean_object* v_source_484_; lean_object* v___y_486_; lean_object* v___x_491_; uint8_t v___x_492_; 
v_start_482_ = lean_ctor_get(v_____x_481_, 0);
lean_inc(v_start_482_);
v_stop_483_ = lean_ctor_get(v_____x_481_, 1);
lean_inc(v_stop_483_);
lean_dec_ref(v_____x_481_);
v_source_484_ = lean_ctor_get(v_text_471_, 0);
lean_inc_ref(v_source_484_);
lean_dec_ref(v_text_471_);
v___x_491_ = lean_string_utf8_byte_size(v_source_484_);
v___x_492_ = lean_nat_dec_le(v_stop_483_, v___x_491_);
if (v___x_492_ == 0)
{
lean_dec(v_stop_483_);
v___y_486_ = v___x_491_;
goto v___jp_485_;
}
else
{
v___y_486_ = v_stop_483_;
goto v___jp_485_;
}
v___jp_485_:
{
lean_object* v_getFileName_487_; lean_object* v___x_488_; lean_object* v___f_489_; lean_object* v___x_490_; 
v_getFileName_487_ = lean_ctor_get(v_inst_472_, 2);
lean_inc(v_getFileName_487_);
lean_dec_ref(v_inst_472_);
v___x_488_ = lean_box(v___x_474_);
lean_inc(v_toBind_480_);
v___f_489_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent___redArg___lam__1___boxed), 12, 11);
lean_closure_set(v___f_489_, 0, v_inst_473_);
lean_closure_set(v___f_489_, 1, v_source_484_);
lean_closure_set(v___f_489_, 2, v___x_488_);
lean_closure_set(v___f_489_, 3, v___y_486_);
lean_closure_set(v___f_489_, 4, v_start_482_);
lean_closure_set(v___f_489_, 5, v_env_475_);
lean_closure_set(v___f_489_, 6, v_p_476_);
lean_closure_set(v___f_489_, 7, v_inst_477_);
lean_closure_set(v___f_489_, 8, v_inst_478_);
lean_closure_set(v___f_489_, 9, v_toPure_479_);
lean_closure_set(v___f_489_, 10, v_toBind_480_);
v___x_490_ = lean_apply_4(v_toBind_480_, lean_box(0), lean_box(0), v_getFileName_487_, v___f_489_);
return v___x_490_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__2___boxed(lean_object* v_text_493_, lean_object* v_inst_494_, lean_object* v_inst_495_, lean_object* v___x_496_, lean_object* v_env_497_, lean_object* v_p_498_, lean_object* v_inst_499_, lean_object* v_inst_500_, lean_object* v_toPure_501_, lean_object* v_toBind_502_, lean_object* v_____x_503_){
_start:
{
uint8_t v___x_397__boxed_504_; lean_object* v_res_505_; 
v___x_397__boxed_504_ = lean_unbox(v___x_496_);
v_res_505_ = l_Lean_Doc_parseContent___redArg___lam__2(v_text_493_, v_inst_494_, v_inst_495_, v___x_397__boxed_504_, v_env_497_, v_p_498_, v_inst_499_, v_inst_500_, v_toPure_501_, v_toBind_502_, v_____x_503_);
return v_res_505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__3(lean_object* v_text_506_, lean_object* v_inst_507_, lean_object* v_inst_508_, uint8_t v___x_509_, lean_object* v_p_510_, lean_object* v_inst_511_, lean_object* v_inst_512_, lean_object* v_toPure_513_, lean_object* v_toBind_514_, lean_object* v_tok_515_, lean_object* v_env_516_){
_start:
{
lean_object* v___x_517_; lean_object* v___f_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_517_ = lean_box(v___x_509_);
lean_inc(v_toBind_514_);
lean_inc_ref(v_inst_511_);
v___f_518_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent___redArg___lam__2___boxed), 11, 10);
lean_closure_set(v___f_518_, 0, v_text_506_);
lean_closure_set(v___f_518_, 1, v_inst_507_);
lean_closure_set(v___f_518_, 2, v_inst_508_);
lean_closure_set(v___f_518_, 3, v___x_517_);
lean_closure_set(v___f_518_, 4, v_env_516_);
lean_closure_set(v___f_518_, 5, v_p_510_);
lean_closure_set(v___f_518_, 6, v_inst_511_);
lean_closure_set(v___f_518_, 7, v_inst_512_);
lean_closure_set(v___f_518_, 8, v_toPure_513_);
lean_closure_set(v___f_518_, 9, v_toBind_514_);
v___x_519_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(v_inst_511_, v_tok_515_);
v___x_520_ = lean_apply_4(v_toBind_514_, lean_box(0), lean_box(0), v___x_519_, v___f_518_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__3___boxed(lean_object* v_text_521_, lean_object* v_inst_522_, lean_object* v_inst_523_, lean_object* v___x_524_, lean_object* v_p_525_, lean_object* v_inst_526_, lean_object* v_inst_527_, lean_object* v_toPure_528_, lean_object* v_toBind_529_, lean_object* v_tok_530_, lean_object* v_env_531_){
_start:
{
uint8_t v___x_433__boxed_532_; lean_object* v_res_533_; 
v___x_433__boxed_532_ = lean_unbox(v___x_524_);
v_res_533_ = l_Lean_Doc_parseContent___redArg___lam__3(v_text_521_, v_inst_522_, v_inst_523_, v___x_433__boxed_532_, v_p_525_, v_inst_526_, v_inst_527_, v_toPure_528_, v_toBind_529_, v_tok_530_, v_env_531_);
lean_dec(v_tok_530_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__4(lean_object* v_inst_534_, lean_object* v_inst_535_, lean_object* v_inst_536_, uint8_t v___x_537_, lean_object* v_p_538_, lean_object* v_inst_539_, lean_object* v_inst_540_, lean_object* v_toPure_541_, lean_object* v_toBind_542_, lean_object* v_tok_543_, lean_object* v_text_544_){
_start:
{
lean_object* v_getEnv_545_; lean_object* v___x_546_; lean_object* v___f_547_; lean_object* v___x_548_; 
v_getEnv_545_ = lean_ctor_get(v_inst_534_, 0);
lean_inc(v_getEnv_545_);
lean_dec_ref(v_inst_534_);
v___x_546_ = lean_box(v___x_537_);
lean_inc(v_toBind_542_);
v___f_547_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent___redArg___lam__3___boxed), 11, 10);
lean_closure_set(v___f_547_, 0, v_text_544_);
lean_closure_set(v___f_547_, 1, v_inst_535_);
lean_closure_set(v___f_547_, 2, v_inst_536_);
lean_closure_set(v___f_547_, 3, v___x_546_);
lean_closure_set(v___f_547_, 4, v_p_538_);
lean_closure_set(v___f_547_, 5, v_inst_539_);
lean_closure_set(v___f_547_, 6, v_inst_540_);
lean_closure_set(v___f_547_, 7, v_toPure_541_);
lean_closure_set(v___f_547_, 8, v_toBind_542_);
lean_closure_set(v___f_547_, 9, v_tok_543_);
v___x_548_ = lean_apply_4(v_toBind_542_, lean_box(0), lean_box(0), v_getEnv_545_, v___f_547_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg___lam__4___boxed(lean_object* v_inst_549_, lean_object* v_inst_550_, lean_object* v_inst_551_, lean_object* v___x_552_, lean_object* v_p_553_, lean_object* v_inst_554_, lean_object* v_inst_555_, lean_object* v_toPure_556_, lean_object* v_toBind_557_, lean_object* v_tok_558_, lean_object* v_text_559_){
_start:
{
uint8_t v___x_457__boxed_560_; lean_object* v_res_561_; 
v___x_457__boxed_560_ = lean_unbox(v___x_552_);
v_res_561_ = l_Lean_Doc_parseContent___redArg___lam__4(v_inst_549_, v_inst_550_, v_inst_551_, v___x_457__boxed_560_, v_p_553_, v_inst_554_, v_inst_555_, v_toPure_556_, v_toBind_557_, v_tok_558_, v_text_559_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent___redArg(lean_object* v_inst_562_, lean_object* v_inst_563_, lean_object* v_inst_564_, lean_object* v_inst_565_, lean_object* v_inst_566_, lean_object* v_inst_567_, lean_object* v_p_568_, lean_object* v_tok_569_, lean_object* v_contents_570_){
_start:
{
uint8_t v___x_571_; uint8_t v___y_573_; lean_object* v___x_581_; 
v___x_571_ = 1;
v___x_581_ = l_Lean_Syntax_getPos_x3f(v_tok_569_, v___x_571_);
if (!lean_is_scalar(v___x_581_))
{
uint8_t v___x_582_; 
lean_dec_ref_known(v___x_581_, 1);
v___x_582_ = 0;
v___y_573_ = v___x_582_;
goto v___jp_572_;
}
else
{
v___y_573_ = v___x_571_;
goto v___jp_572_;
}
v___jp_572_:
{
if (v___y_573_ == 0)
{
lean_object* v_toApplicative_574_; lean_object* v_toBind_575_; lean_object* v_toPure_576_; lean_object* v___x_577_; lean_object* v___f_578_; lean_object* v___x_579_; 
v_toApplicative_574_ = lean_ctor_get(v_inst_562_, 0);
lean_dec_ref(v_contents_570_);
v_toBind_575_ = lean_ctor_get(v_inst_562_, 1);
lean_inc_n(v_toBind_575_, 2);
v_toPure_576_ = lean_ctor_get(v_toApplicative_574_, 1);
lean_inc(v_toPure_576_);
v___x_577_ = lean_box(v___x_571_);
v___f_578_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent___redArg___lam__4___boxed), 11, 10);
lean_closure_set(v___f_578_, 0, v_inst_564_);
lean_closure_set(v___f_578_, 1, v_inst_566_);
lean_closure_set(v___f_578_, 2, v_inst_567_);
lean_closure_set(v___f_578_, 3, v___x_577_);
lean_closure_set(v___f_578_, 4, v_p_568_);
lean_closure_set(v___f_578_, 5, v_inst_562_);
lean_closure_set(v___f_578_, 6, v_inst_565_);
lean_closure_set(v___f_578_, 7, v_toPure_576_);
lean_closure_set(v___f_578_, 8, v_toBind_575_);
lean_closure_set(v___f_578_, 9, v_tok_569_);
v___x_579_ = lean_apply_4(v_toBind_575_, lean_box(0), lean_box(0), v_inst_563_, v___f_578_);
return v___x_579_;
}
else
{
lean_object* v___x_580_; 
lean_dec(v_tok_569_);
lean_dec(v_inst_563_);
v___x_580_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg(v_inst_562_, v_inst_564_, v_inst_565_, v_inst_566_, v_inst_567_, v_p_568_, v_contents_570_);
return v___x_580_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent(lean_object* v_m_583_, lean_object* v_inst_584_, lean_object* v_inst_585_, lean_object* v_inst_586_, lean_object* v_inst_587_, lean_object* v_inst_588_, lean_object* v_inst_589_, lean_object* v_p_590_, lean_object* v_tok_591_, lean_object* v_contents_592_){
_start:
{
lean_object* v___x_593_; 
v___x_593_ = l_Lean_Doc_parseContent___redArg(v_inst_584_, v_inst_585_, v_inst_586_, v_inst_587_, v_inst_588_, v_inst_589_, v_p_590_, v_tok_591_, v_contents_592_);
return v___x_593_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg(lean_object* v_str_594_, lean_object* v_a_595_){
_start:
{
lean_object* v_fst_596_; lean_object* v_snd_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_612_; 
v_fst_596_ = lean_ctor_get(v_a_595_, 0);
v_snd_597_ = lean_ctor_get(v_a_595_, 1);
v_isSharedCheck_612_ = !lean_is_exclusive(v_a_595_);
if (v_isSharedCheck_612_ == 0)
{
v___x_599_ = v_a_595_;
v_isShared_600_ = v_isSharedCheck_612_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_snd_597_);
lean_inc(v_fst_596_);
lean_dec(v_a_595_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_612_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_601_; uint8_t v___x_602_; 
v___x_601_ = lean_unsigned_to_nat(1u);
v___x_602_ = lean_nat_dec_le(v___x_601_, v_fst_596_);
if (v___x_602_ == 0)
{
lean_object* v___x_604_; 
if (v_isShared_600_ == 0)
{
v___x_604_ = v___x_599_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_605_; 
v_reuseFailAlloc_605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_605_, 0, v_fst_596_);
lean_ctor_set(v_reuseFailAlloc_605_, 1, v_snd_597_);
v___x_604_ = v_reuseFailAlloc_605_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
return v___x_604_;
}
}
else
{
lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_609_; 
v___x_606_ = lean_string_utf8_prev(v_str_594_, v_fst_596_);
lean_dec(v_fst_596_);
v___x_607_ = lean_nat_add(v_snd_597_, v___x_601_);
lean_dec(v_snd_597_);
if (v_isShared_600_ == 0)
{
lean_ctor_set(v___x_599_, 1, v___x_607_);
lean_ctor_set(v___x_599_, 0, v___x_606_);
v___x_609_ = v___x_599_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v___x_606_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v___x_607_);
v___x_609_ = v_reuseFailAlloc_611_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
v_a_595_ = v___x_609_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg___boxed(lean_object* v_str_613_, lean_object* v_a_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg(v_str_613_, v_a_614_);
lean_dec_ref(v_str_613_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex(lean_object* v_str_616_, lean_object* v_p_617_){
_start:
{
lean_object* v_n_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v_snd_621_; 
v_n_618_ = lean_unsigned_to_nat(0u);
v___x_619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_619_, 0, v_p_617_);
lean_ctor_set(v___x_619_, 1, v_n_618_);
v___x_620_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg(v_str_616_, v___x_619_);
v_snd_621_ = lean_ctor_get(v___x_620_, 1);
lean_inc(v_snd_621_);
lean_dec_ref(v___x_620_);
return v_snd_621_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex___boxed(lean_object* v_str_622_, lean_object* v_p_623_){
_start:
{
lean_object* v_res_624_; 
v_res_624_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex(v_str_622_, v_p_623_);
lean_dec_ref(v_str_622_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0(lean_object* v_str_625_, lean_object* v_inst_626_, lean_object* v_a_627_){
_start:
{
lean_object* v___x_628_; 
v___x_628_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___redArg(v_str_625_, v_a_627_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0___boxed(lean_object* v_str_629_, lean_object* v_inst_630_, lean_object* v_a_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex_spec__0(v_str_629_, v_inst_630_, v_a_631_);
lean_dec_ref(v_str_629_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg(lean_object* v_str_633_, lean_object* v_p_634_, lean_object* v_j_635_, lean_object* v_a_636_){
_start:
{
lean_object* v_zero_637_; uint8_t v_isZero_638_; 
v_zero_637_ = lean_unsigned_to_nat(0u);
v_isZero_638_ = lean_nat_dec_eq(v_j_635_, v_zero_637_);
if (v_isZero_638_ == 1)
{
lean_dec(v_j_635_);
return v_a_636_;
}
else
{
lean_object* v_one_639_; lean_object* v_n_640_; lean_object* v___x_641_; 
lean_dec(v_a_636_);
v_one_639_ = lean_unsigned_to_nat(1u);
v_n_640_ = lean_nat_sub(v_j_635_, v_one_639_);
lean_dec(v_j_635_);
v___x_641_ = lean_string_utf8_next(v_str_633_, v_p_634_);
v_j_635_ = v_n_640_;
v_a_636_ = v___x_641_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg___boxed(lean_object* v_str_643_, lean_object* v_p_644_, lean_object* v_j_645_, lean_object* v_a_646_){
_start:
{
lean_object* v_res_647_; 
v_res_647_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg(v_str_643_, v_p_644_, v_j_645_, v_a_646_);
lean_dec(v_p_644_);
lean_dec_ref(v_str_643_);
return v_res_647_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn(lean_object* v_str_648_, lean_object* v_n_649_, lean_object* v_p_650_){
_start:
{
lean_object* v___x_651_; 
lean_inc(v_p_650_);
v___x_651_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg(v_str_648_, v_p_650_, v_n_649_, v_p_650_);
lean_dec(v_p_650_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn___boxed(lean_object* v_str_652_, lean_object* v_n_653_, lean_object* v_p_654_){
_start:
{
lean_object* v_res_655_; 
v_res_655_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn(v_str_652_, v_n_653_, v_p_654_);
lean_dec_ref(v_str_652_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0(lean_object* v_str_656_, lean_object* v_p_657_, lean_object* v_n_658_, lean_object* v_j_659_, lean_object* v_a_660_, lean_object* v_a_661_){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg(v_str_656_, v_p_657_, v_j_659_, v_a_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___boxed(lean_object* v_str_663_, lean_object* v_p_664_, lean_object* v_n_665_, lean_object* v_j_666_, lean_object* v_a_667_, lean_object* v_a_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0(v_str_663_, v_p_664_, v_n_665_, v_j_666_, v_a_667_, v_a_668_);
lean_dec(v_n_665_);
lean_dec(v_p_664_);
lean_dec_ref(v_str_663_);
return v_res_669_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(lean_object* v_text_670_, lean_object* v_posOfStr_671_, lean_object* v_str_672_, lean_object* v_posInStr_673_){
_start:
{
lean_object* v_source_674_; lean_object* v___x_675_; lean_object* v___x_676_; 
v_source_674_ = lean_ctor_get(v_text_670_, 0);
v___x_675_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_posIndex(v_str_672_, v_posInStr_673_);
lean_inc(v_posOfStr_671_);
v___x_676_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_nextn_spec__0___redArg(v_source_674_, v_posOfStr_671_, v___x_675_, v_posOfStr_671_);
lean_dec(v_posOfStr_671_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition___boxed(lean_object* v_text_677_, lean_object* v_posOfStr_678_, lean_object* v_str_679_, lean_object* v_posInStr_680_){
_start:
{
lean_object* v_res_681_; 
v_res_681_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_677_, v_posOfStr_678_, v_str_679_, v_posInStr_680_);
lean_dec_ref(v_str_679_);
lean_dec_ref(v_text_677_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo(lean_object* v_text_682_, lean_object* v_posOfStr_683_, lean_object* v_str_684_, lean_object* v_a_685_){
_start:
{
switch(lean_obj_tag(v_a_685_))
{
case 0:
{
lean_object* v_pos_686_; lean_object* v_endPos_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; lean_object* v___x_691_; 
v_pos_686_ = lean_ctor_get(v_a_685_, 1);
lean_inc(v_pos_686_);
v_endPos_687_ = lean_ctor_get(v_a_685_, 3);
lean_inc(v_endPos_687_);
lean_dec_ref_known(v_a_685_, 4);
lean_inc(v_posOfStr_683_);
v___x_688_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_682_, v_posOfStr_683_, v_str_684_, v_pos_686_);
v___x_689_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_682_, v_posOfStr_683_, v_str_684_, v_endPos_687_);
v___x_690_ = 1;
v___x_691_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_691_, 0, v___x_688_);
lean_ctor_set(v___x_691_, 1, v___x_689_);
lean_ctor_set_uint8(v___x_691_, sizeof(void*)*2, v___x_690_);
return v___x_691_;
}
case 1:
{
lean_object* v_pos_692_; lean_object* v_endPos_693_; uint8_t v_canonical_694_; lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_703_; 
v_pos_692_ = lean_ctor_get(v_a_685_, 0);
v_endPos_693_ = lean_ctor_get(v_a_685_, 1);
v_canonical_694_ = lean_ctor_get_uint8(v_a_685_, sizeof(void*)*2);
v_isSharedCheck_703_ = !lean_is_exclusive(v_a_685_);
if (v_isSharedCheck_703_ == 0)
{
v___x_696_ = v_a_685_;
v_isShared_697_ = v_isSharedCheck_703_;
goto v_resetjp_695_;
}
else
{
lean_inc(v_endPos_693_);
lean_inc(v_pos_692_);
lean_dec(v_a_685_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_703_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_701_; 
lean_inc(v_posOfStr_683_);
v___x_698_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_682_, v_posOfStr_683_, v_str_684_, v_pos_692_);
v___x_699_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_682_, v_posOfStr_683_, v_str_684_, v_endPos_693_);
if (v_isShared_697_ == 0)
{
lean_ctor_set(v___x_696_, 1, v___x_699_);
lean_ctor_set(v___x_696_, 0, v___x_698_);
v___x_701_ = v___x_696_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v___x_698_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v___x_699_);
lean_ctor_set_uint8(v_reuseFailAlloc_702_, sizeof(void*)*2, v_canonical_694_);
v___x_701_ = v_reuseFailAlloc_702_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
return v___x_701_;
}
}
}
case 2:
{
lean_dec(v_posOfStr_683_);
return v_a_685_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo___boxed(lean_object* v_text_704_, lean_object* v_posOfStr_705_, lean_object* v_str_706_, lean_object* v_a_707_){
_start:
{
lean_object* v_res_708_; 
v_res_708_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo(v_text_704_, v_posOfStr_705_, v_str_706_, v_a_707_);
lean_dec_ref(v_str_706_);
lean_dec_ref(v_text_704_);
return v_res_708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(lean_object* v_text_709_, lean_object* v_posOfStr_710_, lean_object* v_str_711_, lean_object* v_a_712_){
_start:
{
switch(lean_obj_tag(v_a_712_))
{
case 0:
{
lean_dec(v_posOfStr_710_);
return v_a_712_;
}
case 1:
{
lean_object* v_info_713_; lean_object* v_kind_714_; lean_object* v_args_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_726_; 
v_info_713_ = lean_ctor_get(v_a_712_, 0);
v_kind_714_ = lean_ctor_get(v_a_712_, 1);
v_args_715_ = lean_ctor_get(v_a_712_, 2);
v_isSharedCheck_726_ = !lean_is_exclusive(v_a_712_);
if (v_isSharedCheck_726_ == 0)
{
v___x_717_ = v_a_712_;
v_isShared_718_ = v_isSharedCheck_726_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_args_715_);
lean_inc(v_kind_714_);
lean_inc(v_info_713_);
lean_dec(v_a_712_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_726_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___x_719_; size_t v_sz_720_; size_t v___x_721_; lean_object* v___x_722_; lean_object* v___x_724_; 
lean_inc(v_posOfStr_710_);
v___x_719_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo(v_text_709_, v_posOfStr_710_, v_str_711_, v_info_713_);
v_sz_720_ = lean_array_size(v_args_715_);
v___x_721_ = ((size_t)0ULL);
v___x_722_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_spec__0(v_text_709_, v_posOfStr_710_, v_str_711_, v_sz_720_, v___x_721_, v_args_715_);
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 2, v___x_722_);
lean_ctor_set(v___x_717_, 0, v___x_719_);
v___x_724_ = v___x_717_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v___x_719_);
lean_ctor_set(v_reuseFailAlloc_725_, 1, v_kind_714_);
lean_ctor_set(v_reuseFailAlloc_725_, 2, v___x_722_);
v___x_724_ = v_reuseFailAlloc_725_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
return v___x_724_;
}
}
}
case 2:
{
lean_object* v_info_727_; lean_object* v_val_728_; lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_736_; 
v_info_727_ = lean_ctor_get(v_a_712_, 0);
v_val_728_ = lean_ctor_get(v_a_712_, 1);
v_isSharedCheck_736_ = !lean_is_exclusive(v_a_712_);
if (v_isSharedCheck_736_ == 0)
{
v___x_730_ = v_a_712_;
v_isShared_731_ = v_isSharedCheck_736_;
goto v_resetjp_729_;
}
else
{
lean_inc(v_val_728_);
lean_inc(v_info_727_);
lean_dec(v_a_712_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_736_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
lean_object* v___x_732_; lean_object* v___x_734_; 
v___x_732_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo(v_text_709_, v_posOfStr_710_, v_str_711_, v_info_727_);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 0, v___x_732_);
v___x_734_ = v___x_730_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_val_728_);
v___x_734_ = v_reuseFailAlloc_735_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
return v___x_734_;
}
}
}
case 3:
{
lean_object* v_info_737_; lean_object* v_rawVal_738_; lean_object* v_val_739_; lean_object* v_preresolved_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_748_; 
v_info_737_ = lean_ctor_get(v_a_712_, 0);
v_rawVal_738_ = lean_ctor_get(v_a_712_, 1);
v_val_739_ = lean_ctor_get(v_a_712_, 2);
v_preresolved_740_ = lean_ctor_get(v_a_712_, 3);
v_isSharedCheck_748_ = !lean_is_exclusive(v_a_712_);
if (v_isSharedCheck_748_ == 0)
{
v___x_742_ = v_a_712_;
v_isShared_743_ = v_isSharedCheck_748_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_preresolved_740_);
lean_inc(v_val_739_);
lean_inc(v_rawVal_738_);
lean_inc(v_info_737_);
lean_dec(v_a_712_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_748_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v___x_744_; lean_object* v___x_746_; 
v___x_744_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionInfo(v_text_709_, v_posOfStr_710_, v_str_711_, v_info_737_);
if (v_isShared_743_ == 0)
{
lean_ctor_set(v___x_742_, 0, v___x_744_);
v___x_746_ = v___x_742_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_744_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_rawVal_738_);
lean_ctor_set(v_reuseFailAlloc_747_, 2, v_val_739_);
lean_ctor_set(v_reuseFailAlloc_747_, 3, v_preresolved_740_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_spec__0(lean_object* v_text_749_, lean_object* v_posOfStr_750_, lean_object* v_str_751_, size_t v_sz_752_, size_t v_i_753_, lean_object* v_bs_754_){
_start:
{
uint8_t v___x_755_; 
v___x_755_ = lean_usize_dec_lt(v_i_753_, v_sz_752_);
if (v___x_755_ == 0)
{
lean_dec(v_posOfStr_750_);
return v_bs_754_;
}
else
{
lean_object* v_v_756_; lean_object* v___x_757_; lean_object* v_bs_x27_758_; lean_object* v___x_759_; size_t v___x_760_; size_t v___x_761_; lean_object* v___x_762_; 
v_v_756_ = lean_array_uget(v_bs_754_, v_i_753_);
v___x_757_ = lean_unsigned_to_nat(0u);
v_bs_x27_758_ = lean_array_uset(v_bs_754_, v_i_753_, v___x_757_);
lean_inc(v_posOfStr_750_);
v___x_759_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(v_text_749_, v_posOfStr_750_, v_str_751_, v_v_756_);
v___x_760_ = ((size_t)1ULL);
v___x_761_ = lean_usize_add(v_i_753_, v___x_760_);
v___x_762_ = lean_array_uset(v_bs_x27_758_, v_i_753_, v___x_759_);
v_i_753_ = v___x_761_;
v_bs_754_ = v___x_762_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_spec__0___boxed(lean_object* v_text_764_, lean_object* v_posOfStr_765_, lean_object* v_str_766_, lean_object* v_sz_767_, lean_object* v_i_768_, lean_object* v_bs_769_){
_start:
{
size_t v_sz_boxed_770_; size_t v_i_boxed_771_; lean_object* v_res_772_; 
v_sz_boxed_770_ = lean_unbox_usize(v_sz_767_);
lean_dec(v_sz_767_);
v_i_boxed_771_ = lean_unbox_usize(v_i_768_);
lean_dec(v_i_768_);
v_res_772_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax_spec__0(v_text_764_, v_posOfStr_765_, v_str_766_, v_sz_boxed_770_, v_i_boxed_771_, v_bs_769_);
lean_dec_ref(v_str_766_);
lean_dec_ref(v_text_764_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax___boxed(lean_object* v_text_773_, lean_object* v_posOfStr_774_, lean_object* v_str_775_, lean_object* v_a_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(v_text_773_, v_posOfStr_774_, v_str_775_, v_a_776_);
lean_dec_ref(v_str_775_);
lean_dec_ref(v_text_773_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__0(lean_object* v_toPure_778_, lean_object* v_____do__lift_779_){
_start:
{
if (lean_ptr_tag(v_____do__lift_779_) == 0)
{
lean_object* v_a_780_; lean_object* v___x_782_; uint8_t v_isShared_783_; uint8_t v_isSharedCheck_788_; 
v_a_780_ = lean_ctor_get(v_____do__lift_779_, 0);
v_isSharedCheck_788_ = !lean_is_exclusive(v_____do__lift_779_);
if (v_isSharedCheck_788_ == 0)
{
v___x_782_ = v_____do__lift_779_;
v_isShared_783_ = v_isSharedCheck_788_;
goto v_resetjp_781_;
}
else
{
lean_inc(v_a_780_);
lean_dec(v_____do__lift_779_);
v___x_782_ = lean_box(0);
v_isShared_783_ = v_isSharedCheck_788_;
goto v_resetjp_781_;
}
v_resetjp_781_:
{
lean_object* v___x_785_; 
if (v_isShared_783_ == 0)
{
lean_ctor_set_tag(v___x_782_, 1);
v___x_785_ = v___x_782_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v_a_780_);
v___x_785_ = v_reuseFailAlloc_787_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
lean_object* v___x_786_; 
v___x_786_ = lean_apply_2(v_toPure_778_, lean_box(0), v___x_785_);
return v___x_786_;
}
}
}
else
{
lean_object* v_a_789_; lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_797_; 
v_a_789_ = lean_ctor_get(v_____do__lift_779_, 0);
v_isSharedCheck_797_ = !lean_is_exclusive(v_____do__lift_779_);
if (v_isSharedCheck_797_ == 0)
{
v___x_791_ = v_____do__lift_779_;
v_isShared_792_ = v_isSharedCheck_797_;
goto v_resetjp_790_;
}
else
{
lean_inc(v_a_789_);
lean_dec(v_____do__lift_779_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_797_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
lean_object* v___x_794_; 
if (v_isShared_792_ == 0)
{
lean_ctor_set_tag(v___x_791_, 0);
v___x_794_ = v___x_791_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_a_789_);
v___x_794_ = v_reuseFailAlloc_796_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
lean_object* v___x_795_; 
v___x_795_ = lean_apply_2(v_toPure_778_, lean_box(0), v___x_794_);
return v___x_795_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__1(lean_object* v_text_798_, lean_object* v_pos_799_, lean_object* v_str_800_, lean_object* v_x_801_){
_start:
{
lean_object* v_fst_802_; lean_object* v_snd_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_811_; 
v_fst_802_ = lean_ctor_get(v_x_801_, 0);
v_snd_803_ = lean_ctor_get(v_x_801_, 1);
v_isSharedCheck_811_ = !lean_is_exclusive(v_x_801_);
if (v_isSharedCheck_811_ == 0)
{
v___x_805_ = v_x_801_;
v_isShared_806_ = v_isSharedCheck_811_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_snd_803_);
lean_inc(v_fst_802_);
lean_dec(v_x_801_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_811_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v___x_807_; lean_object* v___x_809_; 
v___x_807_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_798_, v_pos_799_, v_str_800_, v_fst_802_);
if (v_isShared_806_ == 0)
{
lean_ctor_set(v___x_805_, 0, v___x_807_);
v___x_809_ = v___x_805_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_810_; 
v_reuseFailAlloc_810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_810_, 0, v___x_807_);
lean_ctor_set(v_reuseFailAlloc_810_, 1, v_snd_803_);
v___x_809_ = v_reuseFailAlloc_810_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
return v___x_809_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__1___boxed(lean_object* v_text_812_, lean_object* v_pos_813_, lean_object* v_str_814_, lean_object* v_x_815_){
_start:
{
lean_object* v_res_816_; 
v_res_816_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__1(v_text_812_, v_pos_813_, v_str_814_, v_x_815_);
lean_dec_ref(v_str_814_);
lean_dec_ref(v_text_812_);
return v_res_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__2(lean_object* v_env_817_, lean_object* v_p_818_, lean_object* v_ictx_819_, lean_object* v_s_820_, lean_object* v_text_821_, lean_object* v_pos_822_, lean_object* v_str_823_, lean_object* v___f_824_, lean_object* v_inst_825_, lean_object* v_inst_826_, lean_object* v_toPure_827_, lean_object* v_____do__lift_828_){
_start:
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v_s_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; uint8_t v___x_837_; 
v___x_829_ = lean_box(0);
v___x_830_ = lean_box(0);
lean_inc_ref(v_env_817_);
v___x_831_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_831_, 0, v_env_817_);
lean_ctor_set(v___x_831_, 1, v_____do__lift_828_);
lean_ctor_set(v___x_831_, 2, v___x_829_);
lean_ctor_set(v___x_831_, 3, v___x_830_);
v___x_832_ = l_Lean_Parser_getTokenTable(v_env_817_);
lean_dec_ref(v_env_817_);
lean_inc_ref(v_ictx_819_);
v_s_833_ = l_Lean_Parser_ParserFn_run(v_p_818_, v_ictx_819_, v___x_831_, v___x_832_, v_s_820_);
lean_inc_ref(v_s_833_);
v___x_834_ = l_Lean_Parser_ParserState_allErrors(v_s_833_);
v___x_835_ = lean_array_get_size(v___x_834_);
lean_dec_ref(v___x_834_);
v___x_836_ = lean_unsigned_to_nat(0u);
v___x_837_ = lean_nat_dec_eq(v___x_835_, v___x_836_);
if (v___x_837_ == 0)
{
lean_object* v_stxStack_838_; lean_object* v_lhsPrec_839_; lean_object* v_pos_840_; lean_object* v_cache_841_; lean_object* v_errorMsg_842_; lean_object* v_recoveredErrors_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_880_; 
lean_dec(v_toPure_827_);
v_stxStack_838_ = lean_ctor_get(v_s_833_, 0);
v_lhsPrec_839_ = lean_ctor_get(v_s_833_, 1);
v_pos_840_ = lean_ctor_get(v_s_833_, 2);
v_cache_841_ = lean_ctor_get(v_s_833_, 3);
v_errorMsg_842_ = lean_ctor_get(v_s_833_, 4);
v_recoveredErrors_843_ = lean_ctor_get(v_s_833_, 5);
v_isSharedCheck_880_ = !lean_is_exclusive(v_s_833_);
if (v_isSharedCheck_880_ == 0)
{
v___x_845_ = v_s_833_;
v_isShared_846_ = v_isSharedCheck_880_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_recoveredErrors_843_);
lean_inc(v_errorMsg_842_);
lean_inc(v_cache_841_);
lean_inc(v_pos_840_);
lean_inc(v_lhsPrec_839_);
lean_inc(v_stxStack_838_);
lean_dec(v_s_833_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_880_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_847_; lean_object* v___y_849_; 
lean_inc(v_pos_822_);
v___x_847_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_reposition(v_text_821_, v_pos_822_, v_str_823_, v_pos_840_);
if (!lean_is_scalar(v_errorMsg_842_))
{
lean_object* v_val_861_; lean_object* v___x_863_; uint8_t v_isShared_864_; uint8_t v_isSharedCheck_879_; 
v_val_861_ = lean_ctor_get(v_errorMsg_842_, 0);
v_isSharedCheck_879_ = !lean_is_exclusive(v_errorMsg_842_);
if (v_isSharedCheck_879_ == 0)
{
v___x_863_ = v_errorMsg_842_;
v_isShared_864_ = v_isSharedCheck_879_;
goto v_resetjp_862_;
}
else
{
lean_inc(v_val_861_);
lean_dec(v_errorMsg_842_);
v___x_863_ = lean_box(0);
v_isShared_864_ = v_isSharedCheck_879_;
goto v_resetjp_862_;
}
v_resetjp_862_:
{
lean_object* v_unexpectedTk_865_; lean_object* v_unexpected_866_; lean_object* v_expected_867_; lean_object* v___x_869_; uint8_t v_isShared_870_; uint8_t v_isSharedCheck_878_; 
v_unexpectedTk_865_ = lean_ctor_get(v_val_861_, 0);
v_unexpected_866_ = lean_ctor_get(v_val_861_, 1);
v_expected_867_ = lean_ctor_get(v_val_861_, 2);
v_isSharedCheck_878_ = !lean_is_exclusive(v_val_861_);
if (v_isSharedCheck_878_ == 0)
{
v___x_869_ = v_val_861_;
v_isShared_870_ = v_isSharedCheck_878_;
goto v_resetjp_868_;
}
else
{
lean_inc(v_expected_867_);
lean_inc(v_unexpected_866_);
lean_inc(v_unexpectedTk_865_);
lean_dec(v_val_861_);
v___x_869_ = lean_box(0);
v_isShared_870_ = v_isSharedCheck_878_;
goto v_resetjp_868_;
}
v_resetjp_868_:
{
lean_object* v___x_871_; lean_object* v___x_873_; 
v___x_871_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(v_text_821_, v_pos_822_, v_str_823_, v_unexpectedTk_865_);
if (v_isShared_870_ == 0)
{
lean_ctor_set(v___x_869_, 0, v___x_871_);
v___x_873_ = v___x_869_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v___x_871_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v_unexpected_866_);
lean_ctor_set(v_reuseFailAlloc_877_, 2, v_expected_867_);
v___x_873_ = v_reuseFailAlloc_877_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
lean_object* v___x_875_; 
if (v_isShared_864_ == 0)
{
lean_ctor_set(v___x_863_, 0, v___x_873_);
v___x_875_ = v___x_863_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v___x_873_);
v___x_875_ = v_reuseFailAlloc_876_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
v___y_849_ = v___x_875_;
goto v___jp_848_;
}
}
}
}
}
else
{
lean_dec(v_pos_822_);
v___y_849_ = v_errorMsg_842_;
goto v___jp_848_;
}
v___jp_848_:
{
lean_object* v___x_850_; size_t v_sz_851_; size_t v___x_852_; lean_object* v___x_853_; lean_object* v_s_855_; 
v___x_850_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_argumentRange___redArg___lam__3___closed__9));
v_sz_851_ = lean_array_size(v_recoveredErrors_843_);
v___x_852_ = ((size_t)0ULL);
v___x_853_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_850_, v___f_824_, v_sz_851_, v___x_852_, v_recoveredErrors_843_);
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 5, v___x_853_);
lean_ctor_set(v___x_845_, 4, v___y_849_);
lean_ctor_set(v___x_845_, 2, v___x_847_);
v_s_855_ = v___x_845_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v_stxStack_838_);
lean_ctor_set(v_reuseFailAlloc_860_, 1, v_lhsPrec_839_);
lean_ctor_set(v_reuseFailAlloc_860_, 2, v___x_847_);
lean_ctor_set(v_reuseFailAlloc_860_, 3, v_cache_841_);
lean_ctor_set(v_reuseFailAlloc_860_, 4, v___y_849_);
lean_ctor_set(v_reuseFailAlloc_860_, 5, v___x_853_);
v_s_855_ = v_reuseFailAlloc_860_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_856_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_819_, v_s_855_);
v___x_857_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_857_, 0, v___x_856_);
v___x_858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_858_, 0, v___x_857_);
v___x_859_ = l_Lean_throwError___redArg(v_inst_825_, v_inst_826_, v___x_858_);
return v___x_859_;
}
}
}
}
else
{
lean_object* v_stxStack_881_; lean_object* v_pos_882_; uint8_t v___x_883_; 
lean_dec_ref(v___f_824_);
v_stxStack_881_ = lean_ctor_get(v_s_833_, 0);
v_pos_882_ = lean_ctor_get(v_s_833_, 2);
v___x_883_ = l_Lean_Parser_InputContext_atEnd(v_ictx_819_, v_pos_882_);
if (v___x_883_ == 0)
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
lean_dec(v_toPure_827_);
lean_dec(v_pos_822_);
v___x_884_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_885_ = l_Lean_Parser_ParserState_mkError(v_s_833_, v___x_884_);
v___x_886_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_819_, v___x_885_);
v___x_887_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_887_, 0, v___x_886_);
v___x_888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
v___x_889_ = l_Lean_throwError___redArg(v_inst_825_, v_inst_826_, v___x_888_);
return v___x_889_;
}
else
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
lean_inc_ref(v_stxStack_881_);
lean_dec_ref(v_s_833_);
lean_dec_ref(v_inst_826_);
lean_dec_ref(v_inst_825_);
lean_dec_ref(v_ictx_819_);
v___x_890_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_881_);
lean_dec_ref(v_stxStack_881_);
v___x_891_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseQuotedStrLit_repositionSyntax(v_text_821_, v_pos_822_, v_str_823_, v___x_890_);
v___x_892_ = lean_apply_2(v_toPure_827_, lean_box(0), v___x_891_);
return v___x_892_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__2___boxed(lean_object* v_env_893_, lean_object* v_p_894_, lean_object* v_ictx_895_, lean_object* v_s_896_, lean_object* v_text_897_, lean_object* v_pos_898_, lean_object* v_str_899_, lean_object* v___f_900_, lean_object* v_inst_901_, lean_object* v_inst_902_, lean_object* v_toPure_903_, lean_object* v_____do__lift_904_){
_start:
{
lean_object* v_res_905_; 
v_res_905_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__2(v_env_893_, v_p_894_, v_ictx_895_, v_s_896_, v_text_897_, v_pos_898_, v_str_899_, v___f_900_, v_inst_901_, v_inst_902_, v_toPure_903_, v_____do__lift_904_);
lean_dec_ref(v_str_899_);
lean_dec_ref(v_text_897_);
return v_res_905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__3(lean_object* v_inst_906_, lean_object* v_str_907_, uint8_t v___x_908_, lean_object* v_env_909_, lean_object* v_p_910_, lean_object* v_text_911_, lean_object* v_pos_912_, lean_object* v___f_913_, lean_object* v_inst_914_, lean_object* v_inst_915_, lean_object* v_toPure_916_, lean_object* v_toBind_917_, lean_object* v_____do__lift_918_){
_start:
{
lean_object* v_getOptions_919_; lean_object* v___x_920_; lean_object* v_ictx_921_; lean_object* v_s_922_; lean_object* v___f_923_; lean_object* v___x_924_; 
v_getOptions_919_ = lean_ctor_get(v_inst_906_, 0);
lean_inc(v_getOptions_919_);
lean_dec_ref(v_inst_906_);
v___x_920_ = lean_string_utf8_byte_size(v_str_907_);
lean_inc_ref(v_str_907_);
v_ictx_921_ = l_Lean_Parser_mkInputContext___redArg(v_str_907_, v_____do__lift_918_, v___x_908_, v___x_920_);
v_s_922_ = l_Lean_Parser_mkParserState(v_str_907_);
v___f_923_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_923_, 0, v_env_909_);
lean_closure_set(v___f_923_, 1, v_p_910_);
lean_closure_set(v___f_923_, 2, v_ictx_921_);
lean_closure_set(v___f_923_, 3, v_s_922_);
lean_closure_set(v___f_923_, 4, v_text_911_);
lean_closure_set(v___f_923_, 5, v_pos_912_);
lean_closure_set(v___f_923_, 6, v_str_907_);
lean_closure_set(v___f_923_, 7, v___f_913_);
lean_closure_set(v___f_923_, 8, v_inst_914_);
lean_closure_set(v___f_923_, 9, v_inst_915_);
lean_closure_set(v___f_923_, 10, v_toPure_916_);
v___x_924_ = lean_apply_4(v_toBind_917_, lean_box(0), lean_box(0), v_getOptions_919_, v___f_923_);
return v___x_924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__3___boxed(lean_object* v_inst_925_, lean_object* v_str_926_, lean_object* v___x_927_, lean_object* v_env_928_, lean_object* v_p_929_, lean_object* v_text_930_, lean_object* v_pos_931_, lean_object* v___f_932_, lean_object* v_inst_933_, lean_object* v_inst_934_, lean_object* v_toPure_935_, lean_object* v_toBind_936_, lean_object* v_____do__lift_937_){
_start:
{
uint8_t v___x_1033__boxed_938_; lean_object* v_res_939_; 
v___x_1033__boxed_938_ = lean_unbox(v___x_927_);
v_res_939_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__3(v_inst_925_, v_str_926_, v___x_1033__boxed_938_, v_env_928_, v_p_929_, v_text_930_, v_pos_931_, v___f_932_, v_inst_933_, v_inst_934_, v_toPure_935_, v_toBind_936_, v_____do__lift_937_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__4(lean_object* v_inst_940_, lean_object* v_strLit_941_, lean_object* v_text_942_, lean_object* v_inst_943_, uint8_t v___x_944_, lean_object* v_env_945_, lean_object* v_p_946_, lean_object* v_inst_947_, lean_object* v_inst_948_, lean_object* v_toPure_949_, lean_object* v_toBind_950_, lean_object* v_pos_951_){
_start:
{
lean_object* v_getFileName_952_; lean_object* v_str_953_; lean_object* v___f_954_; lean_object* v___x_955_; lean_object* v___f_956_; lean_object* v___x_957_; 
v_getFileName_952_ = lean_ctor_get(v_inst_940_, 2);
lean_inc(v_getFileName_952_);
lean_dec_ref(v_inst_940_);
v_str_953_ = l_Lean_TSyntax_getString(v_strLit_941_);
lean_inc_ref(v_str_953_);
lean_inc(v_pos_951_);
lean_inc_ref(v_text_942_);
v___f_954_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_954_, 0, v_text_942_);
lean_closure_set(v___f_954_, 1, v_pos_951_);
lean_closure_set(v___f_954_, 2, v_str_953_);
v___x_955_ = lean_box(v___x_944_);
lean_inc(v_toBind_950_);
v___f_956_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__3___boxed), 13, 12);
lean_closure_set(v___f_956_, 0, v_inst_943_);
lean_closure_set(v___f_956_, 1, v_str_953_);
lean_closure_set(v___f_956_, 2, v___x_955_);
lean_closure_set(v___f_956_, 3, v_env_945_);
lean_closure_set(v___f_956_, 4, v_p_946_);
lean_closure_set(v___f_956_, 5, v_text_942_);
lean_closure_set(v___f_956_, 6, v_pos_951_);
lean_closure_set(v___f_956_, 7, v___f_954_);
lean_closure_set(v___f_956_, 8, v_inst_947_);
lean_closure_set(v___f_956_, 9, v_inst_948_);
lean_closure_set(v___f_956_, 10, v_toPure_949_);
lean_closure_set(v___f_956_, 11, v_toBind_950_);
v___x_957_ = lean_apply_4(v_toBind_950_, lean_box(0), lean_box(0), v_getFileName_952_, v___f_956_);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__4___boxed(lean_object* v_inst_958_, lean_object* v_strLit_959_, lean_object* v_text_960_, lean_object* v_inst_961_, lean_object* v___x_962_, lean_object* v_env_963_, lean_object* v_p_964_, lean_object* v_inst_965_, lean_object* v_inst_966_, lean_object* v_toPure_967_, lean_object* v_toBind_968_, lean_object* v_pos_969_){
_start:
{
uint8_t v___x_1058__boxed_970_; lean_object* v_res_971_; 
v___x_1058__boxed_970_ = lean_unbox(v___x_962_);
v_res_971_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__4(v_inst_958_, v_strLit_959_, v_text_960_, v_inst_961_, v___x_1058__boxed_970_, v_env_963_, v_p_964_, v_inst_965_, v_inst_966_, v_toPure_967_, v_toBind_968_, v_pos_969_);
lean_dec(v_strLit_959_);
return v_res_971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__5(lean_object* v___f_972_, lean_object* v_pos_973_){
_start:
{
lean_object* v___x_974_; 
v___x_974_ = lean_apply_1(v___f_972_, v_pos_973_);
return v___x_974_;
}
}
static lean_object* _init_l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1(void){
_start:
{
lean_object* v___x_976_; lean_object* v___x_977_; 
v___x_976_ = ((lean_object*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__0));
v___x_977_ = l_Lean_stringToMessageData(v___x_976_);
return v___x_977_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__7(lean_object* v_text_978_, lean_object* v_inst_979_, lean_object* v_inst_980_, lean_object* v_strLit_981_, lean_object* v_toBind_982_, lean_object* v___f_983_, lean_object* v_toPure_984_, lean_object* v___f_985_, lean_object* v_____r_986_, lean_object* v_pos_987_){
_start:
{
lean_object* v_source_988_; uint32_t v___x_989_; uint32_t v___x_990_; uint8_t v___x_991_; 
v_source_988_ = lean_ctor_get(v_text_978_, 0);
v___x_989_ = lean_string_utf8_get(v_source_988_, v_pos_987_);
v___x_990_ = 34;
v___x_991_ = lean_uint32_dec_eq(v___x_989_, v___x_990_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; 
lean_dec(v___f_985_);
lean_dec(v_toPure_984_);
v___x_992_ = lean_obj_once(&l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1, &l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1_once, _init_l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___closed__1);
v___x_993_ = l_Lean_throwErrorAt___redArg(v_inst_979_, v_inst_980_, v_strLit_981_, v___x_992_);
v___x_994_ = lean_apply_4(v_toBind_982_, lean_box(0), lean_box(0), v___x_993_, v___f_983_);
return v___x_994_;
}
else
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
lean_dec(v___f_983_);
lean_dec(v_strLit_981_);
lean_dec_ref(v_inst_980_);
lean_dec_ref(v_inst_979_);
v___x_995_ = lean_string_utf8_next(v_source_988_, v_pos_987_);
v___x_996_ = lean_apply_2(v_toPure_984_, lean_box(0), v___x_995_);
v___x_997_ = lean_apply_4(v_toBind_982_, lean_box(0), lean_box(0), v___x_996_, v___f_985_);
return v___x_997_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___boxed(lean_object* v_text_998_, lean_object* v_inst_999_, lean_object* v_inst_1000_, lean_object* v_strLit_1001_, lean_object* v_toBind_1002_, lean_object* v___f_1003_, lean_object* v_toPure_1004_, lean_object* v___f_1005_, lean_object* v_____r_1006_, lean_object* v_pos_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__7(v_text_998_, v_inst_999_, v_inst_1000_, v_strLit_1001_, v_toBind_1002_, v___f_1003_, v_toPure_1004_, v___f_1005_, v_____r_1006_, v_pos_1007_);
lean_dec(v_pos_1007_);
lean_dec_ref(v_text_998_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__6(lean_object* v___f_1009_, lean_object* v_____s_1010_){
_start:
{
lean_object* v___x_1011_; lean_object* v___x_1012_; 
v___x_1011_ = lean_box(0);
v___x_1012_ = lean_apply_2(v___f_1009_, v___x_1011_, v_____s_1010_);
return v___x_1012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__8(lean_object* v_source_1013_, lean_object* v_toPure_1014_, lean_object* v_toBind_1015_, lean_object* v___f_1016_, lean_object* v_b_1017_){
_start:
{
uint32_t v___x_1018_; uint32_t v___x_1019_; uint8_t v___x_1020_; 
v___x_1018_ = lean_string_utf8_get(v_source_1013_, v_b_1017_);
v___x_1019_ = 35;
v___x_1020_ = lean_uint32_dec_eq(v___x_1018_, v___x_1019_);
if (v___x_1020_ == 0)
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1021_, 0, v_b_1017_);
v___x_1022_ = lean_apply_2(v_toPure_1014_, lean_box(0), v___x_1021_);
v___x_1023_ = lean_apply_4(v_toBind_1015_, lean_box(0), lean_box(0), v___x_1022_, v___f_1016_);
return v___x_1023_;
}
else
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1024_ = lean_string_utf8_next(v_source_1013_, v_b_1017_);
lean_dec(v_b_1017_);
v___x_1025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1024_);
v___x_1026_ = lean_apply_2(v_toPure_1014_, lean_box(0), v___x_1025_);
v___x_1027_ = lean_apply_4(v_toBind_1015_, lean_box(0), lean_box(0), v___x_1026_, v___f_1016_);
return v___x_1027_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__8___boxed(lean_object* v_source_1028_, lean_object* v_toPure_1029_, lean_object* v_toBind_1030_, lean_object* v___f_1031_, lean_object* v_b_1032_){
_start:
{
lean_object* v_res_1033_; 
v_res_1033_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__8(v_source_1028_, v_toPure_1029_, v_toBind_1030_, v___f_1031_, v_b_1032_);
lean_dec_ref(v_source_1028_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__9(lean_object* v_text_1034_, lean_object* v___f_1035_, lean_object* v_toPure_1036_, lean_object* v_toBind_1037_, lean_object* v___f_1038_, lean_object* v_inst_1039_, lean_object* v___f_1040_, lean_object* v_____x_1041_){
_start:
{
lean_object* v_start_1042_; lean_object* v_source_1043_; uint32_t v___x_1044_; uint32_t v___x_1045_; uint8_t v___x_1046_; 
v_start_1042_ = lean_ctor_get(v_____x_1041_, 0);
lean_inc(v_start_1042_);
lean_dec_ref(v_____x_1041_);
v_source_1043_ = lean_ctor_get(v_text_1034_, 0);
lean_inc_ref(v_source_1043_);
lean_dec_ref(v_text_1034_);
v___x_1044_ = lean_string_utf8_get(v_source_1043_, v_start_1042_);
v___x_1045_ = 114;
v___x_1046_ = lean_uint32_dec_eq(v___x_1044_, v___x_1045_);
if (v___x_1046_ == 0)
{
lean_object* v___x_1047_; lean_object* v___x_1048_; 
lean_dec_ref(v_source_1043_);
lean_dec(v___f_1040_);
lean_dec_ref(v_inst_1039_);
lean_dec(v___f_1038_);
lean_dec(v_toBind_1037_);
lean_dec(v_toPure_1036_);
v___x_1047_ = lean_box(0);
v___x_1048_ = lean_apply_2(v___f_1035_, v___x_1047_, v_start_1042_);
return v___x_1048_;
}
else
{
lean_object* v___f_1049_; lean_object* v_pos_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; 
lean_dec(v___f_1035_);
lean_inc(v_toBind_1037_);
lean_inc_ref(v_source_1043_);
v___f_1049_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__8___boxed), 5, 4);
lean_closure_set(v___f_1049_, 0, v_source_1043_);
lean_closure_set(v___f_1049_, 1, v_toPure_1036_);
lean_closure_set(v___f_1049_, 2, v_toBind_1037_);
lean_closure_set(v___f_1049_, 3, v___f_1038_);
v_pos_1050_ = lean_string_utf8_next(v_source_1043_, v_start_1042_);
lean_dec(v_start_1042_);
lean_dec_ref(v_source_1043_);
v___x_1051_ = l___private_Init_While_0__repeatM_erased___redArg(v_inst_1039_, v___f_1049_, v_pos_1050_);
v___x_1052_ = lean_apply_4(v_toBind_1037_, lean_box(0), lean_box(0), v___x_1051_, v___f_1040_);
return v___x_1052_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__10(lean_object* v_inst_1053_, lean_object* v_strLit_1054_, lean_object* v_text_1055_, lean_object* v_inst_1056_, uint8_t v___x_1057_, lean_object* v_p_1058_, lean_object* v_inst_1059_, lean_object* v_inst_1060_, lean_object* v_toPure_1061_, lean_object* v_toBind_1062_, lean_object* v___f_1063_, lean_object* v_env_1064_){
_start:
{
lean_object* v___x_1065_; lean_object* v___f_1066_; lean_object* v___f_1067_; lean_object* v___f_1068_; lean_object* v___f_1069_; lean_object* v___f_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1065_ = lean_box(v___x_1057_);
lean_inc_n(v_toBind_1062_, 3);
lean_inc_n(v_toPure_1061_, 2);
lean_inc_ref(v_inst_1060_);
lean_inc_ref_n(v_inst_1059_, 3);
lean_inc_ref_n(v_text_1055_, 2);
lean_inc_n(v_strLit_1054_, 2);
v___f_1066_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__4___boxed), 12, 11);
lean_closure_set(v___f_1066_, 0, v_inst_1053_);
lean_closure_set(v___f_1066_, 1, v_strLit_1054_);
lean_closure_set(v___f_1066_, 2, v_text_1055_);
lean_closure_set(v___f_1066_, 3, v_inst_1056_);
lean_closure_set(v___f_1066_, 4, v___x_1065_);
lean_closure_set(v___f_1066_, 5, v_env_1064_);
lean_closure_set(v___f_1066_, 6, v_p_1058_);
lean_closure_set(v___f_1066_, 7, v_inst_1059_);
lean_closure_set(v___f_1066_, 8, v_inst_1060_);
lean_closure_set(v___f_1066_, 9, v_toPure_1061_);
lean_closure_set(v___f_1066_, 10, v_toBind_1062_);
v___f_1067_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1067_, 0, v___f_1066_);
lean_inc_ref(v___f_1067_);
v___f_1068_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__7___boxed), 10, 8);
lean_closure_set(v___f_1068_, 0, v_text_1055_);
lean_closure_set(v___f_1068_, 1, v_inst_1059_);
lean_closure_set(v___f_1068_, 2, v_inst_1060_);
lean_closure_set(v___f_1068_, 3, v_strLit_1054_);
lean_closure_set(v___f_1068_, 4, v_toBind_1062_);
lean_closure_set(v___f_1068_, 5, v___f_1067_);
lean_closure_set(v___f_1068_, 6, v_toPure_1061_);
lean_closure_set(v___f_1068_, 7, v___f_1067_);
lean_inc_ref(v___f_1068_);
v___f_1069_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__6), 2, 1);
lean_closure_set(v___f_1069_, 0, v___f_1068_);
v___f_1070_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__9), 8, 7);
lean_closure_set(v___f_1070_, 0, v_text_1055_);
lean_closure_set(v___f_1070_, 1, v___f_1068_);
lean_closure_set(v___f_1070_, 2, v_toPure_1061_);
lean_closure_set(v___f_1070_, 3, v_toBind_1062_);
lean_closure_set(v___f_1070_, 4, v___f_1063_);
lean_closure_set(v___f_1070_, 5, v_inst_1059_);
lean_closure_set(v___f_1070_, 6, v___f_1069_);
v___x_1071_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg(v_inst_1059_, v_strLit_1054_);
lean_dec(v_strLit_1054_);
v___x_1072_ = lean_apply_4(v_toBind_1062_, lean_box(0), lean_box(0), v___x_1071_, v___f_1070_);
return v___x_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__10___boxed(lean_object* v_inst_1073_, lean_object* v_strLit_1074_, lean_object* v_text_1075_, lean_object* v_inst_1076_, lean_object* v___x_1077_, lean_object* v_p_1078_, lean_object* v_inst_1079_, lean_object* v_inst_1080_, lean_object* v_toPure_1081_, lean_object* v_toBind_1082_, lean_object* v___f_1083_, lean_object* v_env_1084_){
_start:
{
uint8_t v___x_1186__boxed_1085_; lean_object* v_res_1086_; 
v___x_1186__boxed_1085_ = lean_unbox(v___x_1077_);
v_res_1086_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__10(v_inst_1073_, v_strLit_1074_, v_text_1075_, v_inst_1076_, v___x_1186__boxed_1085_, v_p_1078_, v_inst_1079_, v_inst_1080_, v_toPure_1081_, v_toBind_1082_, v___f_1083_, v_env_1084_);
return v_res_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__11(lean_object* v_inst_1087_, lean_object* v_inst_1088_, lean_object* v_strLit_1089_, lean_object* v_inst_1090_, uint8_t v___x_1091_, lean_object* v_p_1092_, lean_object* v_inst_1093_, lean_object* v_inst_1094_, lean_object* v_toPure_1095_, lean_object* v_toBind_1096_, lean_object* v___f_1097_, lean_object* v_text_1098_){
_start:
{
lean_object* v_getEnv_1099_; lean_object* v___x_1100_; lean_object* v___f_1101_; lean_object* v___x_1102_; 
v_getEnv_1099_ = lean_ctor_get(v_inst_1087_, 0);
lean_inc(v_getEnv_1099_);
lean_dec_ref(v_inst_1087_);
v___x_1100_ = lean_box(v___x_1091_);
lean_inc(v_toBind_1096_);
v___f_1101_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__10___boxed), 12, 11);
lean_closure_set(v___f_1101_, 0, v_inst_1088_);
lean_closure_set(v___f_1101_, 1, v_strLit_1089_);
lean_closure_set(v___f_1101_, 2, v_text_1098_);
lean_closure_set(v___f_1101_, 3, v_inst_1090_);
lean_closure_set(v___f_1101_, 4, v___x_1100_);
lean_closure_set(v___f_1101_, 5, v_p_1092_);
lean_closure_set(v___f_1101_, 6, v_inst_1093_);
lean_closure_set(v___f_1101_, 7, v_inst_1094_);
lean_closure_set(v___f_1101_, 8, v_toPure_1095_);
lean_closure_set(v___f_1101_, 9, v_toBind_1096_);
lean_closure_set(v___f_1101_, 10, v___f_1097_);
v___x_1102_ = lean_apply_4(v_toBind_1096_, lean_box(0), lean_box(0), v_getEnv_1099_, v___f_1101_);
return v___x_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg___lam__11___boxed(lean_object* v_inst_1103_, lean_object* v_inst_1104_, lean_object* v_strLit_1105_, lean_object* v_inst_1106_, lean_object* v___x_1107_, lean_object* v_p_1108_, lean_object* v_inst_1109_, lean_object* v_inst_1110_, lean_object* v_toPure_1111_, lean_object* v_toBind_1112_, lean_object* v___f_1113_, lean_object* v_text_1114_){
_start:
{
uint8_t v___x_1221__boxed_1115_; lean_object* v_res_1116_; 
v___x_1221__boxed_1115_ = lean_unbox(v___x_1107_);
v_res_1116_ = l_Lean_Doc_parseQuotedStrLit___redArg___lam__11(v_inst_1103_, v_inst_1104_, v_strLit_1105_, v_inst_1106_, v___x_1221__boxed_1115_, v_p_1108_, v_inst_1109_, v_inst_1110_, v_toPure_1111_, v_toBind_1112_, v___f_1113_, v_text_1114_);
return v_res_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit___redArg(lean_object* v_inst_1117_, lean_object* v_inst_1118_, lean_object* v_inst_1119_, lean_object* v_inst_1120_, lean_object* v_inst_1121_, lean_object* v_inst_1122_, lean_object* v_p_1123_, lean_object* v_strLit_1124_){
_start:
{
uint8_t v___x_1125_; uint8_t v___y_1127_; lean_object* v___x_1137_; 
v___x_1125_ = 1;
v___x_1137_ = l_Lean_Syntax_getPos_x3f(v_strLit_1124_, v___x_1125_);
if (!lean_is_scalar(v___x_1137_))
{
uint8_t v___x_1138_; 
lean_dec_ref_known(v___x_1137_, 1);
v___x_1138_ = 0;
v___y_1127_ = v___x_1138_;
goto v___jp_1126_;
}
else
{
v___y_1127_ = v___x_1125_;
goto v___jp_1126_;
}
v___jp_1126_:
{
if (v___y_1127_ == 0)
{
lean_object* v_toApplicative_1128_; lean_object* v_toBind_1129_; lean_object* v_toPure_1130_; lean_object* v___f_1131_; lean_object* v___x_1132_; lean_object* v___f_1133_; lean_object* v___x_1134_; 
v_toApplicative_1128_ = lean_ctor_get(v_inst_1117_, 0);
v_toBind_1129_ = lean_ctor_get(v_inst_1117_, 1);
lean_inc_n(v_toBind_1129_, 2);
v_toPure_1130_ = lean_ctor_get(v_toApplicative_1128_, 1);
lean_inc_n(v_toPure_1130_, 2);
v___f_1131_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1131_, 0, v_toPure_1130_);
v___x_1132_ = lean_box(v___x_1125_);
v___f_1133_ = lean_alloc_closure((void*)(l_Lean_Doc_parseQuotedStrLit___redArg___lam__11___boxed), 12, 11);
lean_closure_set(v___f_1133_, 0, v_inst_1119_);
lean_closure_set(v___f_1133_, 1, v_inst_1121_);
lean_closure_set(v___f_1133_, 2, v_strLit_1124_);
lean_closure_set(v___f_1133_, 3, v_inst_1122_);
lean_closure_set(v___f_1133_, 4, v___x_1132_);
lean_closure_set(v___f_1133_, 5, v_p_1123_);
lean_closure_set(v___f_1133_, 6, v_inst_1117_);
lean_closure_set(v___f_1133_, 7, v_inst_1120_);
lean_closure_set(v___f_1133_, 8, v_toPure_1130_);
lean_closure_set(v___f_1133_, 9, v_toBind_1129_);
lean_closure_set(v___f_1133_, 10, v___f_1131_);
v___x_1134_ = lean_apply_4(v_toBind_1129_, lean_box(0), lean_box(0), v_inst_1118_, v___f_1133_);
return v___x_1134_;
}
else
{
lean_object* v___x_1135_; lean_object* v___x_1136_; 
lean_dec(v_inst_1118_);
v___x_1135_ = l_Lean_TSyntax_getString(v_strLit_1124_);
lean_dec(v_strLit_1124_);
v___x_1136_ = l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg(v_inst_1117_, v_inst_1119_, v_inst_1120_, v_inst_1121_, v_inst_1122_, v_p_1123_, v___x_1135_);
return v___x_1136_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseQuotedStrLit(lean_object* v_m_1139_, lean_object* v_inst_1140_, lean_object* v_inst_1141_, lean_object* v_inst_1142_, lean_object* v_inst_1143_, lean_object* v_inst_1144_, lean_object* v_inst_1145_, lean_object* v_p_1146_, lean_object* v_strLit_1147_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l_Lean_Doc_parseQuotedStrLit___redArg(v_inst_1140_, v_inst_1141_, v_inst_1142_, v_inst_1143_, v_inst_1144_, v_inst_1145_, v_p_1146_, v_strLit_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__0(lean_object* v_s_1149_, lean_object* v_toPure_1150_, uint8_t v_err_1151_){
_start:
{
lean_object* v_stxStack_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; 
v_stxStack_1152_ = lean_ctor_get(v_s_1149_, 0);
v___x_1153_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1152_);
v___x_1154_ = lean_box(v_err_1151_);
v___x_1155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1153_);
lean_ctor_set(v___x_1155_, 1, v___x_1154_);
v___x_1156_ = lean_apply_2(v_toPure_1150_, lean_box(0), v___x_1155_);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__0___boxed(lean_object* v_s_1157_, lean_object* v_toPure_1158_, lean_object* v_err_1159_){
_start:
{
uint8_t v_err_boxed_1160_; lean_object* v_res_1161_; 
v_err_boxed_1160_ = lean_unbox(v_err_1159_);
v_res_1161_ = l_Lean_Doc_parseContent_x27___redArg___lam__0(v_s_1157_, v_toPure_1158_, v_err_boxed_1160_);
lean_dec_ref(v_s_1157_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__1(lean_object* v___f_1162_, uint8_t v_err_1163_){
_start:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; 
v___x_1164_ = lean_box(v_err_1163_);
v___x_1165_ = lean_apply_1(v___f_1162_, v___x_1164_);
return v___x_1165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed(lean_object* v___f_1166_, lean_object* v_err_1167_){
_start:
{
uint8_t v_err_boxed_1168_; lean_object* v_res_1169_; 
v_err_boxed_1168_ = lean_unbox(v_err_1167_);
v_res_1169_ = l_Lean_Doc_parseContent_x27___redArg___lam__1(v___f_1166_, v_err_boxed_1168_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__2(lean_object* v_toPure_1170_, uint8_t v___x_1171_, lean_object* v_toBind_1172_, lean_object* v___f_1173_, lean_object* v_____r_1174_){
_start:
{
lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1175_ = lean_box(v___x_1171_);
v___x_1176_ = lean_apply_2(v_toPure_1170_, lean_box(0), v___x_1175_);
v___x_1177_ = lean_apply_4(v_toBind_1172_, lean_box(0), lean_box(0), v___x_1176_, v___f_1173_);
return v___x_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed(lean_object* v_toPure_1178_, lean_object* v___x_1179_, lean_object* v_toBind_1180_, lean_object* v___f_1181_, lean_object* v_____r_1182_){
_start:
{
uint8_t v___x_810__boxed_1183_; lean_object* v_res_1184_; 
v___x_810__boxed_1183_ = lean_unbox(v___x_1179_);
v_res_1184_ = l_Lean_Doc_parseContent_x27___redArg___lam__2(v_toPure_1178_, v___x_810__boxed_1183_, v_toBind_1180_, v___f_1181_, v_____r_1182_);
return v_res_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__6(lean_object* v_env_1185_, lean_object* v_p_1186_, lean_object* v_ictx_1187_, lean_object* v_s_1188_, lean_object* v_toPure_1189_, uint8_t v___x_1190_, lean_object* v_toBind_1191_, lean_object* v_inst_1192_, lean_object* v_inst_1193_, lean_object* v_inst_1194_, lean_object* v_inst_1195_, uint8_t v___y_1196_, lean_object* v_____do__lift_1197_){
_start:
{
lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v_s_1202_; lean_object* v___f_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; uint8_t v___x_1207_; 
v___x_1198_ = lean_box(0);
v___x_1199_ = lean_box(0);
lean_inc_ref(v_env_1185_);
v___x_1200_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1200_, 0, v_env_1185_);
lean_ctor_set(v___x_1200_, 1, v_____do__lift_1197_);
lean_ctor_set(v___x_1200_, 2, v___x_1198_);
lean_ctor_set(v___x_1200_, 3, v___x_1199_);
v___x_1201_ = l_Lean_Parser_getTokenTable(v_env_1185_);
lean_dec_ref(v_env_1185_);
lean_inc_ref(v_ictx_1187_);
v_s_1202_ = l_Lean_Parser_ParserFn_run(v_p_1186_, v_ictx_1187_, v___x_1200_, v___x_1201_, v_s_1188_);
lean_inc(v_toPure_1189_);
lean_inc_ref_n(v_s_1202_, 2);
v___f_1203_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1203_, 0, v_s_1202_);
lean_closure_set(v___f_1203_, 1, v_toPure_1189_);
v___x_1204_ = l_Lean_Parser_ParserState_allErrors(v_s_1202_);
v___x_1205_ = lean_array_get_size(v___x_1204_);
lean_dec_ref(v___x_1204_);
v___x_1206_ = lean_unsigned_to_nat(0u);
v___x_1207_ = lean_nat_dec_eq(v___x_1205_, v___x_1206_);
if (v___x_1207_ == 0)
{
lean_object* v___f_1208_; lean_object* v___x_1209_; lean_object* v___f_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___f_1208_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1208_, 0, v___f_1203_);
v___x_1209_ = lean_box(v___x_1190_);
lean_inc(v_toBind_1191_);
v___f_1210_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1210_, 0, v_toPure_1189_);
lean_closure_set(v___f_1210_, 1, v___x_1209_);
lean_closure_set(v___f_1210_, 2, v_toBind_1191_);
lean_closure_set(v___f_1210_, 3, v___f_1208_);
v___x_1211_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1187_, v_s_1202_);
v___x_1212_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1212_, 0, v___x_1211_);
v___x_1213_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1213_, 0, v___x_1212_);
v___x_1214_ = l_Lean_logError___redArg(v_inst_1192_, v_inst_1193_, v_inst_1194_, v_inst_1195_, v___x_1213_);
v___x_1215_ = lean_apply_4(v_toBind_1191_, lean_box(0), lean_box(0), v___x_1214_, v___f_1210_);
return v___x_1215_;
}
else
{
lean_object* v_pos_1216_; uint8_t v___x_1217_; 
v_pos_1216_ = lean_ctor_get(v_s_1202_, 2);
v___x_1217_ = l_Lean_Parser_InputContext_atEnd(v_ictx_1187_, v_pos_1216_);
if (v___x_1217_ == 0)
{
lean_object* v___f_1218_; lean_object* v___x_1219_; lean_object* v___f_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___f_1218_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1218_, 0, v___f_1203_);
v___x_1219_ = lean_box(v___x_1190_);
lean_inc(v_toBind_1191_);
v___f_1220_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1220_, 0, v_toPure_1189_);
lean_closure_set(v___f_1220_, 1, v___x_1219_);
lean_closure_set(v___f_1220_, 2, v_toBind_1191_);
lean_closure_set(v___f_1220_, 3, v___f_1218_);
v___x_1221_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_1222_ = l_Lean_Parser_ParserState_mkError(v_s_1202_, v___x_1221_);
v___x_1223_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1187_, v___x_1222_);
v___x_1224_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1224_, 0, v___x_1223_);
v___x_1225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1225_, 0, v___x_1224_);
v___x_1226_ = l_Lean_logError___redArg(v_inst_1192_, v_inst_1193_, v_inst_1194_, v_inst_1195_, v___x_1225_);
v___x_1227_ = lean_apply_4(v_toBind_1191_, lean_box(0), lean_box(0), v___x_1226_, v___f_1220_);
return v___x_1227_;
}
else
{
lean_object* v___f_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
lean_dec_ref(v_s_1202_);
lean_dec_ref(v_inst_1195_);
lean_dec(v_inst_1194_);
lean_dec_ref(v_inst_1193_);
lean_dec_ref(v_inst_1192_);
lean_dec_ref(v_ictx_1187_);
v___f_1228_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1228_, 0, v___f_1203_);
v___x_1229_ = lean_box(v___y_1196_);
v___x_1230_ = lean_apply_2(v_toPure_1189_, lean_box(0), v___x_1229_);
v___x_1231_ = lean_apply_4(v_toBind_1191_, lean_box(0), lean_box(0), v___x_1230_, v___f_1228_);
return v___x_1231_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__6___boxed(lean_object* v_env_1232_, lean_object* v_p_1233_, lean_object* v_ictx_1234_, lean_object* v_s_1235_, lean_object* v_toPure_1236_, lean_object* v___x_1237_, lean_object* v_toBind_1238_, lean_object* v_inst_1239_, lean_object* v_inst_1240_, lean_object* v_inst_1241_, lean_object* v_inst_1242_, lean_object* v___y_1243_, lean_object* v_____do__lift_1244_){
_start:
{
uint8_t v___x_826__boxed_1245_; uint8_t v___y_831__boxed_1246_; lean_object* v_res_1247_; 
v___x_826__boxed_1245_ = lean_unbox(v___x_1237_);
v___y_831__boxed_1246_ = lean_unbox(v___y_1243_);
v_res_1247_ = l_Lean_Doc_parseContent_x27___redArg___lam__6(v_env_1232_, v_p_1233_, v_ictx_1234_, v_s_1235_, v_toPure_1236_, v___x_826__boxed_1245_, v_toBind_1238_, v_inst_1239_, v_inst_1240_, v_inst_1241_, v_inst_1242_, v___y_831__boxed_1246_, v_____do__lift_1244_);
return v_res_1247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__3(lean_object* v_source_1248_, uint8_t v___x_1249_, lean_object* v___y_1250_, lean_object* v_inst_1251_, lean_object* v_env_1252_, lean_object* v_p_1253_, lean_object* v_toPure_1254_, lean_object* v_toBind_1255_, lean_object* v_inst_1256_, lean_object* v_inst_1257_, lean_object* v_inst_1258_, uint8_t v___y_1259_, lean_object* v_tok_1260_, lean_object* v___x_1261_, lean_object* v_____do__lift_1262_){
_start:
{
lean_object* v_ictx_1263_; lean_object* v___x_1264_; lean_object* v___y_1266_; lean_object* v___x_1273_; 
lean_inc_ref(v_source_1248_);
v_ictx_1263_ = l_Lean_Parser_mkInputContext___redArg(v_source_1248_, v_____do__lift_1262_, v___x_1249_, v___y_1250_);
v___x_1264_ = l_Lean_Parser_mkParserState(v_source_1248_);
lean_dec_ref(v_source_1248_);
v___x_1273_ = l_Lean_Syntax_getPos_x3f(v_tok_1260_, v___x_1249_);
if (!lean_is_scalar(v___x_1273_))
{
lean_object* v_val_1276_; 
v_val_1276_ = lean_ctor_get(v___x_1273_, 0);
lean_inc(v_val_1276_);
lean_dec_ref_known(v___x_1273_, 1);
v___y_1266_ = v_val_1276_;
goto v___jp_1265_;
}
else
{
lean_object* v___x_1274_; lean_object* v___x_1275_; 
v___x_1274_ = lean_obj_once(&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3, &l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3_once, _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3);
v___x_1275_ = l_panic___redArg(v___x_1261_, v___x_1274_);
v___y_1266_ = v___x_1275_;
goto v___jp_1265_;
}
v___jp_1265_:
{
lean_object* v_getOptions_1267_; lean_object* v_s_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___f_1271_; lean_object* v___x_1272_; 
v_getOptions_1267_ = lean_ctor_get(v_inst_1251_, 0);
lean_inc(v_getOptions_1267_);
v_s_1268_ = l_Lean_Parser_ParserState_setPos(v___x_1264_, v___y_1266_);
v___x_1269_ = lean_box(v___x_1249_);
v___x_1270_ = lean_box(v___y_1259_);
lean_inc(v_toBind_1255_);
v___f_1271_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__6___boxed), 13, 12);
lean_closure_set(v___f_1271_, 0, v_env_1252_);
lean_closure_set(v___f_1271_, 1, v_p_1253_);
lean_closure_set(v___f_1271_, 2, v_ictx_1263_);
lean_closure_set(v___f_1271_, 3, v_s_1268_);
lean_closure_set(v___f_1271_, 4, v_toPure_1254_);
lean_closure_set(v___f_1271_, 5, v___x_1269_);
lean_closure_set(v___f_1271_, 6, v_toBind_1255_);
lean_closure_set(v___f_1271_, 7, v_inst_1256_);
lean_closure_set(v___f_1271_, 8, v_inst_1257_);
lean_closure_set(v___f_1271_, 9, v_inst_1258_);
lean_closure_set(v___f_1271_, 10, v_inst_1251_);
lean_closure_set(v___f_1271_, 11, v___x_1270_);
v___x_1272_ = lean_apply_4(v_toBind_1255_, lean_box(0), lean_box(0), v_getOptions_1267_, v___f_1271_);
return v___x_1272_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__3___boxed(lean_object* v_source_1277_, lean_object* v___x_1278_, lean_object* v___y_1279_, lean_object* v_inst_1280_, lean_object* v_env_1281_, lean_object* v_p_1282_, lean_object* v_toPure_1283_, lean_object* v_toBind_1284_, lean_object* v_inst_1285_, lean_object* v_inst_1286_, lean_object* v_inst_1287_, lean_object* v___y_1288_, lean_object* v_tok_1289_, lean_object* v___x_1290_, lean_object* v_____do__lift_1291_){
_start:
{
uint8_t v___x_920__boxed_1292_; uint8_t v___y_926__boxed_1293_; lean_object* v_res_1294_; 
v___x_920__boxed_1292_ = lean_unbox(v___x_1278_);
v___y_926__boxed_1293_ = lean_unbox(v___y_1288_);
v_res_1294_ = l_Lean_Doc_parseContent_x27___redArg___lam__3(v_source_1277_, v___x_920__boxed_1292_, v___y_1279_, v_inst_1280_, v_env_1281_, v_p_1282_, v_toPure_1283_, v_toBind_1284_, v_inst_1285_, v_inst_1286_, v_inst_1287_, v___y_926__boxed_1293_, v_tok_1289_, v___x_1290_, v_____do__lift_1291_);
lean_dec(v___x_1290_);
lean_dec(v_tok_1289_);
return v_res_1294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__4(lean_object* v_text_1295_, lean_object* v_inst_1296_, uint8_t v___x_1297_, lean_object* v_inst_1298_, lean_object* v_p_1299_, lean_object* v_toPure_1300_, lean_object* v_toBind_1301_, lean_object* v_inst_1302_, lean_object* v_inst_1303_, uint8_t v___y_1304_, lean_object* v_tok_1305_, lean_object* v___x_1306_, lean_object* v_env_1307_){
_start:
{
lean_object* v___y_1309_; lean_object* v___y_1310_; lean_object* v___y_1317_; lean_object* v___x_1321_; 
v___x_1321_ = l_Lean_Syntax_getTailPos_x3f(v_tok_1305_, v___x_1297_);
if (!lean_is_scalar(v___x_1321_))
{
lean_object* v_val_1324_; 
v_val_1324_ = lean_ctor_get(v___x_1321_, 0);
lean_inc(v_val_1324_);
lean_dec_ref_known(v___x_1321_, 1);
v___y_1317_ = v_val_1324_;
goto v___jp_1316_;
}
else
{
lean_object* v___x_1322_; lean_object* v___x_1323_; 
v___x_1322_ = lean_obj_once(&l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3, &l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3_once, _init_l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_strLitRange___redArg___closed__3);
v___x_1323_ = l_panic___redArg(v___x_1306_, v___x_1322_);
v___y_1317_ = v___x_1323_;
goto v___jp_1316_;
}
v___jp_1308_:
{
lean_object* v_getFileName_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___f_1314_; lean_object* v___x_1315_; 
v_getFileName_1311_ = lean_ctor_get(v_inst_1296_, 2);
lean_inc(v_getFileName_1311_);
v___x_1312_ = lean_box(v___x_1297_);
v___x_1313_ = lean_box(v___y_1304_);
lean_inc(v_toBind_1301_);
v___f_1314_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__3___boxed), 15, 14);
lean_closure_set(v___f_1314_, 0, v___y_1309_);
lean_closure_set(v___f_1314_, 1, v___x_1312_);
lean_closure_set(v___f_1314_, 2, v___y_1310_);
lean_closure_set(v___f_1314_, 3, v_inst_1298_);
lean_closure_set(v___f_1314_, 4, v_env_1307_);
lean_closure_set(v___f_1314_, 5, v_p_1299_);
lean_closure_set(v___f_1314_, 6, v_toPure_1300_);
lean_closure_set(v___f_1314_, 7, v_toBind_1301_);
lean_closure_set(v___f_1314_, 8, v_inst_1302_);
lean_closure_set(v___f_1314_, 9, v_inst_1296_);
lean_closure_set(v___f_1314_, 10, v_inst_1303_);
lean_closure_set(v___f_1314_, 11, v___x_1313_);
lean_closure_set(v___f_1314_, 12, v_tok_1305_);
lean_closure_set(v___f_1314_, 13, v___x_1306_);
v___x_1315_ = lean_apply_4(v_toBind_1301_, lean_box(0), lean_box(0), v_getFileName_1311_, v___f_1314_);
return v___x_1315_;
}
v___jp_1316_:
{
lean_object* v_source_1318_; lean_object* v___x_1319_; uint8_t v___x_1320_; 
v_source_1318_ = lean_ctor_get(v_text_1295_, 0);
lean_inc_ref(v_source_1318_);
lean_dec_ref(v_text_1295_);
v___x_1319_ = lean_string_utf8_byte_size(v_source_1318_);
v___x_1320_ = lean_nat_dec_le(v___y_1317_, v___x_1319_);
if (v___x_1320_ == 0)
{
lean_dec(v___y_1317_);
v___y_1309_ = v_source_1318_;
v___y_1310_ = v___x_1319_;
goto v___jp_1308_;
}
else
{
v___y_1309_ = v_source_1318_;
v___y_1310_ = v___y_1317_;
goto v___jp_1308_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__4___boxed(lean_object* v_text_1325_, lean_object* v_inst_1326_, lean_object* v___x_1327_, lean_object* v_inst_1328_, lean_object* v_p_1329_, lean_object* v_toPure_1330_, lean_object* v_toBind_1331_, lean_object* v_inst_1332_, lean_object* v_inst_1333_, lean_object* v___y_1334_, lean_object* v_tok_1335_, lean_object* v___x_1336_, lean_object* v_env_1337_){
_start:
{
uint8_t v___x_985__boxed_1338_; uint8_t v___y_989__boxed_1339_; lean_object* v_res_1340_; 
v___x_985__boxed_1338_ = lean_unbox(v___x_1327_);
v___y_989__boxed_1339_ = lean_unbox(v___y_1334_);
v_res_1340_ = l_Lean_Doc_parseContent_x27___redArg___lam__4(v_text_1325_, v_inst_1326_, v___x_985__boxed_1338_, v_inst_1328_, v_p_1329_, v_toPure_1330_, v_toBind_1331_, v_inst_1332_, v_inst_1333_, v___y_989__boxed_1339_, v_tok_1335_, v___x_1336_, v_env_1337_);
return v_res_1340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__5(lean_object* v_inst_1341_, lean_object* v_inst_1342_, uint8_t v___x_1343_, lean_object* v_inst_1344_, lean_object* v_p_1345_, lean_object* v_toPure_1346_, lean_object* v_toBind_1347_, lean_object* v_inst_1348_, lean_object* v_inst_1349_, uint8_t v___y_1350_, lean_object* v_tok_1351_, lean_object* v___x_1352_, lean_object* v_text_1353_){
_start:
{
lean_object* v_getEnv_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___f_1357_; lean_object* v___x_1358_; 
v_getEnv_1354_ = lean_ctor_get(v_inst_1341_, 0);
lean_inc(v_getEnv_1354_);
lean_dec_ref(v_inst_1341_);
v___x_1355_ = lean_box(v___x_1343_);
v___x_1356_ = lean_box(v___y_1350_);
lean_inc(v_toBind_1347_);
v___f_1357_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__4___boxed), 13, 12);
lean_closure_set(v___f_1357_, 0, v_text_1353_);
lean_closure_set(v___f_1357_, 1, v_inst_1342_);
lean_closure_set(v___f_1357_, 2, v___x_1355_);
lean_closure_set(v___f_1357_, 3, v_inst_1344_);
lean_closure_set(v___f_1357_, 4, v_p_1345_);
lean_closure_set(v___f_1357_, 5, v_toPure_1346_);
lean_closure_set(v___f_1357_, 6, v_toBind_1347_);
lean_closure_set(v___f_1357_, 7, v_inst_1348_);
lean_closure_set(v___f_1357_, 8, v_inst_1349_);
lean_closure_set(v___f_1357_, 9, v___x_1356_);
lean_closure_set(v___f_1357_, 10, v_tok_1351_);
lean_closure_set(v___f_1357_, 11, v___x_1352_);
v___x_1358_ = lean_apply_4(v_toBind_1347_, lean_box(0), lean_box(0), v_getEnv_1354_, v___f_1357_);
return v___x_1358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__5___boxed(lean_object* v_inst_1359_, lean_object* v_inst_1360_, lean_object* v___x_1361_, lean_object* v_inst_1362_, lean_object* v_p_1363_, lean_object* v_toPure_1364_, lean_object* v_toBind_1365_, lean_object* v_inst_1366_, lean_object* v_inst_1367_, lean_object* v___y_1368_, lean_object* v_tok_1369_, lean_object* v___x_1370_, lean_object* v_text_1371_){
_start:
{
uint8_t v___x_1042__boxed_1372_; uint8_t v___y_1046__boxed_1373_; lean_object* v_res_1374_; 
v___x_1042__boxed_1372_ = lean_unbox(v___x_1361_);
v___y_1046__boxed_1373_ = lean_unbox(v___y_1368_);
v_res_1374_ = l_Lean_Doc_parseContent_x27___redArg___lam__5(v_inst_1359_, v_inst_1360_, v___x_1042__boxed_1372_, v_inst_1362_, v_p_1363_, v_toPure_1364_, v_toBind_1365_, v_inst_1366_, v_inst_1367_, v___y_1046__boxed_1373_, v_tok_1369_, v___x_1370_, v_text_1371_);
return v_res_1374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__7(lean_object* v_st_1375_, lean_object* v_toPure_1376_, uint8_t v_err_1377_){
_start:
{
lean_object* v_stxStack_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v_stxStack_1378_ = lean_ctor_get(v_st_1375_, 0);
v___x_1379_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1378_);
v___x_1380_ = lean_box(v_err_1377_);
v___x_1381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1381_, 0, v___x_1379_);
lean_ctor_set(v___x_1381_, 1, v___x_1380_);
v___x_1382_ = lean_apply_2(v_toPure_1376_, lean_box(0), v___x_1381_);
return v___x_1382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__7___boxed(lean_object* v_st_1383_, lean_object* v_toPure_1384_, lean_object* v_err_1385_){
_start:
{
uint8_t v_err_boxed_1386_; lean_object* v_res_1387_; 
v_err_boxed_1386_ = lean_unbox(v_err_1385_);
v_res_1387_ = l_Lean_Doc_parseContent_x27___redArg___lam__7(v_st_1383_, v_toPure_1384_, v_err_boxed_1386_);
lean_dec_ref(v_st_1383_);
return v_res_1387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__13(lean_object* v_env_1388_, lean_object* v_contents_1389_, lean_object* v_p_1390_, lean_object* v_ictx_1391_, lean_object* v_toPure_1392_, uint8_t v___x_1393_, lean_object* v_toBind_1394_, lean_object* v_inst_1395_, lean_object* v_inst_1396_, lean_object* v_inst_1397_, lean_object* v_inst_1398_, lean_object* v_____do__lift_1399_){
_start:
{
lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v_st_1405_; lean_object* v___f_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; uint8_t v___x_1410_; 
v___x_1400_ = lean_box(0);
v___x_1401_ = lean_box(0);
lean_inc_ref(v_env_1388_);
v___x_1402_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1402_, 0, v_env_1388_);
lean_ctor_set(v___x_1402_, 1, v_____do__lift_1399_);
lean_ctor_set(v___x_1402_, 2, v___x_1400_);
lean_ctor_set(v___x_1402_, 3, v___x_1401_);
v___x_1403_ = l_Lean_Parser_getTokenTable(v_env_1388_);
lean_dec_ref(v_env_1388_);
v___x_1404_ = l_Lean_Parser_mkParserState(v_contents_1389_);
lean_inc_ref(v_ictx_1391_);
v_st_1405_ = l_Lean_Parser_ParserFn_run(v_p_1390_, v_ictx_1391_, v___x_1402_, v___x_1403_, v___x_1404_);
lean_inc(v_toPure_1392_);
lean_inc_ref_n(v_st_1405_, 2);
v___f_1406_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_1406_, 0, v_st_1405_);
lean_closure_set(v___f_1406_, 1, v_toPure_1392_);
v___x_1407_ = l_Lean_Parser_ParserState_allErrors(v_st_1405_);
v___x_1408_ = lean_array_get_size(v___x_1407_);
lean_dec_ref(v___x_1407_);
v___x_1409_ = lean_unsigned_to_nat(0u);
v___x_1410_ = lean_nat_dec_eq(v___x_1408_, v___x_1409_);
if (v___x_1410_ == 0)
{
lean_object* v___f_1411_; lean_object* v___x_1412_; lean_object* v___f_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; 
v___f_1411_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1411_, 0, v___f_1406_);
v___x_1412_ = lean_box(v___x_1393_);
lean_inc(v_toBind_1394_);
v___f_1413_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1413_, 0, v_toPure_1392_);
lean_closure_set(v___f_1413_, 1, v___x_1412_);
lean_closure_set(v___f_1413_, 2, v_toBind_1394_);
lean_closure_set(v___f_1413_, 3, v___f_1411_);
v___x_1414_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1391_, v_st_1405_);
v___x_1415_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1414_);
v___x_1416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
v___x_1417_ = l_Lean_logError___redArg(v_inst_1395_, v_inst_1396_, v_inst_1397_, v_inst_1398_, v___x_1416_);
v___x_1418_ = lean_apply_4(v_toBind_1394_, lean_box(0), lean_box(0), v___x_1417_, v___f_1413_);
return v___x_1418_;
}
else
{
lean_object* v_pos_1419_; uint8_t v___x_1420_; 
v_pos_1419_ = lean_ctor_get(v_st_1405_, 2);
v___x_1420_ = l_Lean_Parser_InputContext_atEnd(v_ictx_1391_, v_pos_1419_);
if (v___x_1420_ == 0)
{
lean_object* v___f_1421_; lean_object* v___x_1422_; lean_object* v___f_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___f_1421_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1421_, 0, v___f_1406_);
v___x_1422_ = lean_box(v___x_1393_);
lean_inc(v_toBind_1394_);
v___f_1423_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1423_, 0, v_toPure_1392_);
lean_closure_set(v___f_1423_, 1, v___x_1422_);
lean_closure_set(v___f_1423_, 2, v_toBind_1394_);
lean_closure_set(v___f_1423_, 3, v___f_1421_);
v___x_1424_ = ((lean_object*)(l___private_Lean_Elab_DocString_Builtin_Parsing_0__Lean_Doc_parseFromContents___redArg___lam__0___closed__0));
v___x_1425_ = l_Lean_Parser_ParserState_mkError(v_st_1405_, v___x_1424_);
v___x_1426_ = l_Lean_Parser_ParserState_toErrorMsg(v_ictx_1391_, v___x_1425_);
v___x_1427_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1427_, 0, v___x_1426_);
v___x_1428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1428_, 0, v___x_1427_);
v___x_1429_ = l_Lean_logError___redArg(v_inst_1395_, v_inst_1396_, v_inst_1397_, v_inst_1398_, v___x_1428_);
v___x_1430_ = lean_apply_4(v_toBind_1394_, lean_box(0), lean_box(0), v___x_1429_, v___f_1423_);
return v___x_1430_;
}
else
{
lean_object* v___f_1431_; uint8_t v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
lean_dec_ref(v_st_1405_);
lean_dec_ref(v_inst_1398_);
lean_dec(v_inst_1397_);
lean_dec_ref(v_inst_1396_);
lean_dec_ref(v_inst_1395_);
lean_dec_ref(v_ictx_1391_);
v___f_1431_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1431_, 0, v___f_1406_);
v___x_1432_ = 0;
v___x_1433_ = lean_box(v___x_1432_);
v___x_1434_ = lean_apply_2(v_toPure_1392_, lean_box(0), v___x_1433_);
v___x_1435_ = lean_apply_4(v_toBind_1394_, lean_box(0), lean_box(0), v___x_1434_, v___f_1431_);
return v___x_1435_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__13___boxed(lean_object* v_env_1436_, lean_object* v_contents_1437_, lean_object* v_p_1438_, lean_object* v_ictx_1439_, lean_object* v_toPure_1440_, lean_object* v___x_1441_, lean_object* v_toBind_1442_, lean_object* v_inst_1443_, lean_object* v_inst_1444_, lean_object* v_inst_1445_, lean_object* v_inst_1446_, lean_object* v_____do__lift_1447_){
_start:
{
uint8_t v___x_1081__boxed_1448_; lean_object* v_res_1449_; 
v___x_1081__boxed_1448_ = lean_unbox(v___x_1441_);
v_res_1449_ = l_Lean_Doc_parseContent_x27___redArg___lam__13(v_env_1436_, v_contents_1437_, v_p_1438_, v_ictx_1439_, v_toPure_1440_, v___x_1081__boxed_1448_, v_toBind_1442_, v_inst_1443_, v_inst_1444_, v_inst_1445_, v_inst_1446_, v_____do__lift_1447_);
lean_dec_ref(v_contents_1437_);
return v_res_1449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__8(lean_object* v_inst_1450_, lean_object* v_contents_1451_, uint8_t v___x_1452_, lean_object* v_env_1453_, lean_object* v_p_1454_, lean_object* v_toPure_1455_, lean_object* v_toBind_1456_, lean_object* v_inst_1457_, lean_object* v_inst_1458_, lean_object* v_inst_1459_, lean_object* v_____do__lift_1460_){
_start:
{
lean_object* v_getOptions_1461_; lean_object* v___x_1462_; lean_object* v_ictx_1463_; lean_object* v___x_1464_; lean_object* v___f_1465_; lean_object* v___x_1466_; 
v_getOptions_1461_ = lean_ctor_get(v_inst_1450_, 0);
lean_inc(v_getOptions_1461_);
v___x_1462_ = lean_string_utf8_byte_size(v_contents_1451_);
lean_inc_ref(v_contents_1451_);
v_ictx_1463_ = l_Lean_Parser_mkInputContext___redArg(v_contents_1451_, v_____do__lift_1460_, v___x_1452_, v___x_1462_);
v___x_1464_ = lean_box(v___x_1452_);
lean_inc(v_toBind_1456_);
v___f_1465_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__13___boxed), 12, 11);
lean_closure_set(v___f_1465_, 0, v_env_1453_);
lean_closure_set(v___f_1465_, 1, v_contents_1451_);
lean_closure_set(v___f_1465_, 2, v_p_1454_);
lean_closure_set(v___f_1465_, 3, v_ictx_1463_);
lean_closure_set(v___f_1465_, 4, v_toPure_1455_);
lean_closure_set(v___f_1465_, 5, v___x_1464_);
lean_closure_set(v___f_1465_, 6, v_toBind_1456_);
lean_closure_set(v___f_1465_, 7, v_inst_1457_);
lean_closure_set(v___f_1465_, 8, v_inst_1458_);
lean_closure_set(v___f_1465_, 9, v_inst_1459_);
lean_closure_set(v___f_1465_, 10, v_inst_1450_);
v___x_1466_ = lean_apply_4(v_toBind_1456_, lean_box(0), lean_box(0), v_getOptions_1461_, v___f_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__8___boxed(lean_object* v_inst_1467_, lean_object* v_contents_1468_, lean_object* v___x_1469_, lean_object* v_env_1470_, lean_object* v_p_1471_, lean_object* v_toPure_1472_, lean_object* v_toBind_1473_, lean_object* v_inst_1474_, lean_object* v_inst_1475_, lean_object* v_inst_1476_, lean_object* v_____do__lift_1477_){
_start:
{
uint8_t v___x_1168__boxed_1478_; lean_object* v_res_1479_; 
v___x_1168__boxed_1478_ = lean_unbox(v___x_1469_);
v_res_1479_ = l_Lean_Doc_parseContent_x27___redArg___lam__8(v_inst_1467_, v_contents_1468_, v___x_1168__boxed_1478_, v_env_1470_, v_p_1471_, v_toPure_1472_, v_toBind_1473_, v_inst_1474_, v_inst_1475_, v_inst_1476_, v_____do__lift_1477_);
return v_res_1479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__9(lean_object* v_inst_1480_, lean_object* v_inst_1481_, lean_object* v_contents_1482_, uint8_t v___x_1483_, lean_object* v_p_1484_, lean_object* v_toPure_1485_, lean_object* v_toBind_1486_, lean_object* v_inst_1487_, lean_object* v_inst_1488_, lean_object* v_env_1489_){
_start:
{
lean_object* v_getFileName_1490_; lean_object* v___x_1491_; lean_object* v___f_1492_; lean_object* v___x_1493_; 
v_getFileName_1490_ = lean_ctor_get(v_inst_1480_, 2);
lean_inc(v_getFileName_1490_);
v___x_1491_ = lean_box(v___x_1483_);
lean_inc(v_toBind_1486_);
v___f_1492_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__8___boxed), 11, 10);
lean_closure_set(v___f_1492_, 0, v_inst_1481_);
lean_closure_set(v___f_1492_, 1, v_contents_1482_);
lean_closure_set(v___f_1492_, 2, v___x_1491_);
lean_closure_set(v___f_1492_, 3, v_env_1489_);
lean_closure_set(v___f_1492_, 4, v_p_1484_);
lean_closure_set(v___f_1492_, 5, v_toPure_1485_);
lean_closure_set(v___f_1492_, 6, v_toBind_1486_);
lean_closure_set(v___f_1492_, 7, v_inst_1487_);
lean_closure_set(v___f_1492_, 8, v_inst_1480_);
lean_closure_set(v___f_1492_, 9, v_inst_1488_);
v___x_1493_ = lean_apply_4(v_toBind_1486_, lean_box(0), lean_box(0), v_getFileName_1490_, v___f_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg___lam__9___boxed(lean_object* v_inst_1494_, lean_object* v_inst_1495_, lean_object* v_contents_1496_, lean_object* v___x_1497_, lean_object* v_p_1498_, lean_object* v_toPure_1499_, lean_object* v_toBind_1500_, lean_object* v_inst_1501_, lean_object* v_inst_1502_, lean_object* v_env_1503_){
_start:
{
uint8_t v___x_1195__boxed_1504_; lean_object* v_res_1505_; 
v___x_1195__boxed_1504_ = lean_unbox(v___x_1497_);
v_res_1505_ = l_Lean_Doc_parseContent_x27___redArg___lam__9(v_inst_1494_, v_inst_1495_, v_contents_1496_, v___x_1195__boxed_1504_, v_p_1498_, v_toPure_1499_, v_toBind_1500_, v_inst_1501_, v_inst_1502_, v_env_1503_);
return v_res_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27___redArg(lean_object* v_inst_1506_, lean_object* v_inst_1507_, lean_object* v_inst_1508_, lean_object* v_inst_1509_, lean_object* v_inst_1510_, lean_object* v_inst_1511_, lean_object* v_p_1512_, lean_object* v_tok_1513_, lean_object* v_contents_1514_){
_start:
{
lean_object* v___x_1515_; uint8_t v___x_1516_; uint8_t v___y_1518_; lean_object* v___x_1533_; 
v___x_1515_ = lean_unsigned_to_nat(0u);
v___x_1516_ = 1;
v___x_1533_ = l_Lean_Syntax_getPos_x3f(v_tok_1513_, v___x_1516_);
if (!lean_is_scalar(v___x_1533_))
{
uint8_t v___x_1534_; 
lean_dec_ref_known(v___x_1533_, 1);
v___x_1534_ = 0;
v___y_1518_ = v___x_1534_;
goto v___jp_1517_;
}
else
{
v___y_1518_ = v___x_1516_;
goto v___jp_1517_;
}
v___jp_1517_:
{
if (v___y_1518_ == 0)
{
lean_object* v_toApplicative_1519_; lean_object* v_toBind_1520_; lean_object* v_toPure_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___f_1524_; lean_object* v___x_1525_; 
v_toApplicative_1519_ = lean_ctor_get(v_inst_1506_, 0);
lean_dec_ref(v_contents_1514_);
v_toBind_1520_ = lean_ctor_get(v_inst_1506_, 1);
lean_inc_n(v_toBind_1520_, 2);
v_toPure_1521_ = lean_ctor_get(v_toApplicative_1519_, 1);
lean_inc(v_toPure_1521_);
v___x_1522_ = lean_box(v___x_1516_);
v___x_1523_ = lean_box(v___y_1518_);
v___f_1524_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__5___boxed), 13, 12);
lean_closure_set(v___f_1524_, 0, v_inst_1508_);
lean_closure_set(v___f_1524_, 1, v_inst_1510_);
lean_closure_set(v___f_1524_, 2, v___x_1522_);
lean_closure_set(v___f_1524_, 3, v_inst_1511_);
lean_closure_set(v___f_1524_, 4, v_p_1512_);
lean_closure_set(v___f_1524_, 5, v_toPure_1521_);
lean_closure_set(v___f_1524_, 6, v_toBind_1520_);
lean_closure_set(v___f_1524_, 7, v_inst_1506_);
lean_closure_set(v___f_1524_, 8, v_inst_1509_);
lean_closure_set(v___f_1524_, 9, v___x_1523_);
lean_closure_set(v___f_1524_, 10, v_tok_1513_);
lean_closure_set(v___f_1524_, 11, v___x_1515_);
v___x_1525_ = lean_apply_4(v_toBind_1520_, lean_box(0), lean_box(0), v_inst_1507_, v___f_1524_);
return v___x_1525_;
}
else
{
lean_object* v_toApplicative_1526_; lean_object* v_toBind_1527_; lean_object* v_toPure_1528_; lean_object* v_getEnv_1529_; lean_object* v___x_1530_; lean_object* v___f_1531_; lean_object* v___x_1532_; 
v_toApplicative_1526_ = lean_ctor_get(v_inst_1506_, 0);
lean_dec(v_tok_1513_);
lean_dec(v_inst_1507_);
v_toBind_1527_ = lean_ctor_get(v_inst_1506_, 1);
lean_inc_n(v_toBind_1527_, 2);
v_toPure_1528_ = lean_ctor_get(v_toApplicative_1526_, 1);
lean_inc(v_toPure_1528_);
v_getEnv_1529_ = lean_ctor_get(v_inst_1508_, 0);
lean_inc(v_getEnv_1529_);
lean_dec_ref(v_inst_1508_);
v___x_1530_ = lean_box(v___x_1516_);
v___f_1531_ = lean_alloc_closure((void*)(l_Lean_Doc_parseContent_x27___redArg___lam__9___boxed), 10, 9);
lean_closure_set(v___f_1531_, 0, v_inst_1510_);
lean_closure_set(v___f_1531_, 1, v_inst_1511_);
lean_closure_set(v___f_1531_, 2, v_contents_1514_);
lean_closure_set(v___f_1531_, 3, v___x_1530_);
lean_closure_set(v___f_1531_, 4, v_p_1512_);
lean_closure_set(v___f_1531_, 5, v_toPure_1528_);
lean_closure_set(v___f_1531_, 6, v_toBind_1527_);
lean_closure_set(v___f_1531_, 7, v_inst_1506_);
lean_closure_set(v___f_1531_, 8, v_inst_1509_);
v___x_1532_ = lean_apply_4(v_toBind_1527_, lean_box(0), lean_box(0), v_getEnv_1529_, v___f_1531_);
return v___x_1532_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseContent_x27(lean_object* v_m_1535_, lean_object* v_inst_1536_, lean_object* v_inst_1537_, lean_object* v_inst_1538_, lean_object* v_inst_1539_, lean_object* v_inst_1540_, lean_object* v_inst_1541_, lean_object* v_p_1542_, lean_object* v_tok_1543_, lean_object* v_contents_1544_){
_start:
{
lean_object* v___x_1545_; 
v___x_1545_ = l_Lean_Doc_parseContent_x27___redArg(v_inst_1536_, v_inst_1537_, v_inst_1538_, v_inst_1539_, v_inst_1540_, v_inst_1541_, v_p_1542_, v_tok_1543_, v_contents_1544_);
return v___x_1545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode___redArg(lean_object* v_inst_1546_, lean_object* v_inst_1547_, lean_object* v_inst_1548_, lean_object* v_inst_1549_, lean_object* v_inst_1550_, lean_object* v_inst_1551_, lean_object* v_p_1552_, lean_object* v_c_1553_){
_start:
{
lean_object* v___x_1554_; lean_object* v___x_1555_; 
v___x_1554_ = l_Lean_TSyntax_getVersoCode(v_c_1553_);
v___x_1555_ = l_Lean_Doc_parseContent___redArg(v_inst_1546_, v_inst_1547_, v_inst_1548_, v_inst_1549_, v_inst_1550_, v_inst_1551_, v_p_1552_, v_c_1553_, v___x_1554_);
return v___x_1555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode(lean_object* v_m_1556_, lean_object* v_inst_1557_, lean_object* v_inst_1558_, lean_object* v_inst_1559_, lean_object* v_inst_1560_, lean_object* v_inst_1561_, lean_object* v_inst_1562_, lean_object* v_p_1563_, lean_object* v_c_1564_){
_start:
{
lean_object* v___x_1565_; 
v___x_1565_ = l_Lean_Doc_parseVersoCode___redArg(v_inst_1557_, v_inst_1558_, v_inst_1559_, v_inst_1560_, v_inst_1561_, v_inst_1562_, v_p_1563_, v_c_1564_);
return v___x_1565_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCodeBlock___redArg(lean_object* v_inst_1566_, lean_object* v_inst_1567_, lean_object* v_inst_1568_, lean_object* v_inst_1569_, lean_object* v_inst_1570_, lean_object* v_inst_1571_, lean_object* v_p_1572_, lean_object* v_c_1573_){
_start:
{
lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1574_ = l_Lean_TSyntax_getVersoCodeBlock(v_c_1573_);
v___x_1575_ = l_Lean_Doc_parseContent___redArg(v_inst_1566_, v_inst_1567_, v_inst_1568_, v_inst_1569_, v_inst_1570_, v_inst_1571_, v_p_1572_, v_c_1573_, v___x_1574_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCodeBlock(lean_object* v_m_1576_, lean_object* v_inst_1577_, lean_object* v_inst_1578_, lean_object* v_inst_1579_, lean_object* v_inst_1580_, lean_object* v_inst_1581_, lean_object* v_inst_1582_, lean_object* v_p_1583_, lean_object* v_c_1584_){
_start:
{
lean_object* v___x_1585_; 
v___x_1585_ = l_Lean_Doc_parseVersoCodeBlock___redArg(v_inst_1577_, v_inst_1578_, v_inst_1579_, v_inst_1580_, v_inst_1581_, v_inst_1582_, v_p_1583_, v_c_1584_);
return v___x_1585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode_x27___redArg(lean_object* v_inst_1586_, lean_object* v_inst_1587_, lean_object* v_inst_1588_, lean_object* v_inst_1589_, lean_object* v_inst_1590_, lean_object* v_inst_1591_, lean_object* v_p_1592_, lean_object* v_c_1593_){
_start:
{
lean_object* v___x_1594_; lean_object* v___x_1595_; 
v___x_1594_ = l_Lean_TSyntax_getVersoCode(v_c_1593_);
v___x_1595_ = l_Lean_Doc_parseContent_x27___redArg(v_inst_1586_, v_inst_1587_, v_inst_1588_, v_inst_1589_, v_inst_1590_, v_inst_1591_, v_p_1592_, v_c_1593_, v___x_1594_);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseVersoCode_x27(lean_object* v_m_1596_, lean_object* v_inst_1597_, lean_object* v_inst_1598_, lean_object* v_inst_1599_, lean_object* v_inst_1600_, lean_object* v_inst_1601_, lean_object* v_inst_1602_, lean_object* v_p_1603_, lean_object* v_c_1604_){
_start:
{
lean_object* v___x_1605_; 
v___x_1605_ = l_Lean_Doc_parseVersoCode_x27___redArg(v_inst_1597_, v_inst_1598_, v_inst_1599_, v_inst_1600_, v_inst_1601_, v_inst_1602_, v_p_1603_, v_c_1604_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit___redArg(lean_object* v_inst_1606_, lean_object* v_inst_1607_, lean_object* v_inst_1608_, lean_object* v_inst_1609_, lean_object* v_inst_1610_, lean_object* v_inst_1611_, lean_object* v_p_1612_, lean_object* v_s_1613_){
_start:
{
lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1614_ = l_Lean_TSyntax_getString(v_s_1613_);
v___x_1615_ = l_Lean_Doc_parseContent___redArg(v_inst_1606_, v_inst_1607_, v_inst_1608_, v_inst_1609_, v_inst_1610_, v_inst_1611_, v_p_1612_, v_s_1613_, v___x_1614_);
return v___x_1615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit(lean_object* v_m_1616_, lean_object* v_inst_1617_, lean_object* v_inst_1618_, lean_object* v_inst_1619_, lean_object* v_inst_1620_, lean_object* v_inst_1621_, lean_object* v_inst_1622_, lean_object* v_p_1623_, lean_object* v_s_1624_){
_start:
{
lean_object* v___x_1625_; 
v___x_1625_ = l_Lean_Doc_parseStrLit___redArg(v_inst_1617_, v_inst_1618_, v_inst_1619_, v_inst_1620_, v_inst_1621_, v_inst_1622_, v_p_1623_, v_s_1624_);
return v___x_1625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit_x27___redArg(lean_object* v_inst_1626_, lean_object* v_inst_1627_, lean_object* v_inst_1628_, lean_object* v_inst_1629_, lean_object* v_inst_1630_, lean_object* v_inst_1631_, lean_object* v_p_1632_, lean_object* v_s_1633_){
_start:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1634_ = l_Lean_TSyntax_getString(v_s_1633_);
v___x_1635_ = l_Lean_Doc_parseContent_x27___redArg(v_inst_1626_, v_inst_1627_, v_inst_1628_, v_inst_1629_, v_inst_1630_, v_inst_1631_, v_p_1632_, v_s_1633_, v___x_1634_);
return v___x_1635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Doc_parseStrLit_x27(lean_object* v_m_1636_, lean_object* v_inst_1637_, lean_object* v_inst_1638_, lean_object* v_inst_1639_, lean_object* v_inst_1640_, lean_object* v_inst_1641_, lean_object* v_inst_1642_, lean_object* v_p_1643_, lean_object* v_s_1644_){
_start:
{
lean_object* v___x_1645_; 
v___x_1645_ = l_Lean_Doc_parseStrLit_x27___redArg(v_inst_1637_, v_inst_1638_, v_inst_1639_, v_inst_1640_, v_inst_1641_, v_inst_1642_, v_p_1643_, v_s_1644_);
return v___x_1645_;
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
