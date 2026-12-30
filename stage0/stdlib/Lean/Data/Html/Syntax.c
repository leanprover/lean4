// Lean compiler output
// Module: Lean.Data.Html.Syntax
// Imports: import Init.Prelude public meta import Init.Data.Sum.Basic public meta import Lean.Meta.Hint public meta import Lean.Data.Html.Spec public meta import Lean.Data.Html.CharRef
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
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Elab_throwUnsupportedSyntax___redArg(lean_object*);
lean_object* l_Lean_Syntax_getNumArgs(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Parser_InputContext_atEnd(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_mkUnexpectedError(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Parser_ParserState_mkEOIError(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_setPos(lean_object*, lean_object*);
lean_object* l_Lean_Parser_rawFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Html_isAsciiWhitespace(uint32_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_instDecidableEqChar___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_List_elem___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* l_Lean_Parser_ParserState_next_x27___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_takeWhileFn___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_andthenFn(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_mkNodeToken(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Parser_nodeInfo(lean_object*, lean_object*);
lean_object* l_Lean_Parser_termParser(lean_object*);
lean_object* l_Lean_Parser_andthen(lean_object*, lean_object*);
lean_object* l_Lean_Parser_node(lean_object*, lean_object*);
lean_object* l_Lean_Parser_orelse(lean_object*, lean_object*);
extern lean_object* l_Lean_Parser_strLit;
lean_object* l_Lean_Parser_optional(lean_object*);
uint8_t l_Lean_Html_isControl(uint32_t);
uint8_t l_Lean_Html_isNonCharacter(uint32_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
extern lean_object* l_Lean_Parser_skip;
lean_object* l_Lean_Parser_many(lean_object*);
uint8_t l_Lean_Syntax_structEq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_pushLine___redArg(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Parenthesizer_checkKind___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Parenthesizer_visitArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_Parenthesizer_mkAntiquot_parenthesizer_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Parenthesizer_withAntiquot_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Parenthesizer_symbolNoAntiquot_parenthesizer___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_termParser_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Parenthesizer_node_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_Parenthesizer_orelse_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_strLit_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_optional_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_ppSpace_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_many_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_resetLeadWord___redArg(lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_symbolNoAntiquot_formatter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_termParser_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_node_formatter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_strLit_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_Formatter_orelse_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_visitAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Syntax_instReprTSyntax_repr___redArg(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* l_Lean_TSyntax_getString(lean_object*);
uint8_t lean_string_utf8_at_end(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
lean_object* l_Lean_Html_characterReference_x3f(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MessageData_hint(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Parser_symbol_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_checkKind___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_optional_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_many_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_visitArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_Formatter_mkAntiquot_formatter_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_Formatter_orelse_formatter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_leadingNode_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Parser_takeWhile1Fn(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_mkAntiquot(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Parser_ParserState_mkError(lean_object*, lean_object*);
lean_object* l_Lean_Parser_nodeFn(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_manyAux(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Parser_withAntiquotFn(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Parser_andthenInfo(lean_object*, lean_object*);
lean_object* l_Lean_Parser_noFirstTokenInfo(lean_object*);
lean_object* l_Lean_Parser_orelseInfo(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Parser_symbol_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_symbol(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* l_Lean_Syntax_instRepr_repr(lean_object*, lean_object*);
lean_object* l_Lean_Parser_leadingNode(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_withAntiquot(lean_object*, lean_object*);
lean_object* l_Lean_Parser_withCache(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Parser_mkAntiquot_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_Parenthesizer_leadingNode_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Sum_elim___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Parser_mkAntiquot_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "unexpected character '"};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__0 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__0_value;
static const lean_string_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__1 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__1_value;
static const lean_string_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__2 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__2___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__0 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__0_value;
static const lean_closure_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__1 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__1_value;
static const lean_ctor_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__0_value),((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__2 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_parenthesizer___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_parenthesizer___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_formatter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_formatter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_formatter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_subsyntaxNodeAtom(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_subsyntaxNodeAtom___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferenceAt_skipAlphanum(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferenceAt_skipAlphanum___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Invalid HTML "};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__0_value;
static lean_once_cell_t l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__1;
static const lean_string_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = " character reference `"};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__2_value;
static lean_once_cell_t l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__3;
static const lean_string_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__4_value;
static lean_once_cell_t l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__5;
static const lean_string_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "named"};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__6 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__6_value;
static const lean_string_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "numeric"};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__7_value;
static const lean_string_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Escape the ampersand"};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__8 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__8_value;
static lean_once_cell_t l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__9;
static const lean_string_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "&amp;"};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__10 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__10_value;
static const lean_ctor_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__10_value)}};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__11 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__11_value;
static const lean_ctor_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__12 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__12_value;
static const lean_ctor_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__12_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__13 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__13_value;
static const lean_array_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__13_value)}};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__14 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__14_value;
static const lean_string_object l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Unterminated HTML character reference '"};
static const lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__15 = (const lean_object*)&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__15_value;
static lean_once_cell_t l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__16;
static lean_once_cell_t l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__17;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_decodeCharacterReferenceAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_decodeCharacterReferences(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_decodeCharacterReferences___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_rawSymbol_parenthesizer___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol_parenthesizer___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_rawSymbol_parenthesizer(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_rawSymbol_formatter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol_formatter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_rawSymbol_formatter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_interpWith_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_termParser_formatter___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Html_Syntax_interpWith_formatter___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_interpWith_formatter___closed__0_value;
static const lean_string_object l_Lean_Html_Syntax_interpWith_formatter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_Lean_Html_Syntax_interpWith_formatter___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_interpWith_formatter___closed__1_value;
static const lean_string_object l_Lean_Html_Syntax_interpWith_formatter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "'}'"};
static const lean_object* l_Lean_Html_Syntax_interpWith_formatter___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_interpWith_formatter___closed__2_value;
static const lean_ctor_object l_Lean_Html_Syntax_interpWith_formatter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interpWith_formatter___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_interpWith_formatter___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_interpWith_formatter___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpWith_formatter(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_termParser_parenthesizer___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__0_value;
static const lean_closure_object l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interpWith_formatter___closed__1_value)} };
static const lean_object* l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__1_value;
static const lean_closure_object l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__0_value),((lean_object*)&l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__1_value)} };
static const lean_object* l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpWith_parenthesizer___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpWith_parenthesizer(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Html_Syntax_interpWith___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_interpWith___closed__0;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_interp_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Html_Syntax_interp_formatter___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value;
static const lean_string_object l_Lean_Html_Syntax_interp_formatter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Html"};
static const lean_object* l_Lean_Html_Syntax_interp_formatter___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value;
static const lean_string_object l_Lean_Html_Syntax_interp_formatter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Syntax"};
static const lean_object* l_Lean_Html_Syntax_interp_formatter___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value;
static const lean_string_object l_Lean_Html_Syntax_interp_formatter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "interp"};
static const lean_object* l_Lean_Html_Syntax_interp_formatter___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__3_value;
static const lean_ctor_object l_Lean_Html_Syntax_interp_formatter___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Html_Syntax_interp_formatter___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__4_value_aux_0),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 204, 11, 254, 52, 252, 208, 28)}};
static const lean_ctor_object l_Lean_Html_Syntax_interp_formatter___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__4_value_aux_1),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(64, 220, 71, 125, 15, 201, 233, 195)}};
static const lean_ctor_object l_Lean_Html_Syntax_interp_formatter___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__4_value_aux_2),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__3_value),LEAN_SCALAR_PTR_LITERAL(84, 205, 174, 42, 121, 171, 225, 181)}};
static const lean_object* l_Lean_Html_Syntax_interp_formatter___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__4_value;
static const lean_string_object l_Lean_Html_Syntax_interp_formatter___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l_Lean_Html_Syntax_interp_formatter___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interp_formatter(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interp_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interp_parenthesizer___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interp_parenthesizer___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interp_parenthesizer(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interp_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interp(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interp___boxed(lean_object*);
static const lean_string_object l_Lean_Html_Syntax_interpMany_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "interpMany"};
static const lean_object* l_Lean_Html_Syntax_interpMany_formatter___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_interpMany_formatter___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_interpMany_formatter___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Html_Syntax_interpMany_formatter___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interpMany_formatter___closed__1_value_aux_0),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 204, 11, 254, 52, 252, 208, 28)}};
static const lean_ctor_object l_Lean_Html_Syntax_interpMany_formatter___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interpMany_formatter___closed__1_value_aux_1),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(64, 220, 71, 125, 15, 201, 233, 195)}};
static const lean_ctor_object l_Lean_Html_Syntax_interpMany_formatter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interpMany_formatter___closed__1_value_aux_2),((lean_object*)&l_Lean_Html_Syntax_interpMany_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 8, 45, 111, 253, 122, 157, 183)}};
static const lean_object* l_Lean_Html_Syntax_interpMany_formatter___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_interpMany_formatter___closed__1_value;
static const lean_string_object l_Lean_Html_Syntax_interpMany_formatter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "{..."};
static const lean_object* l_Lean_Html_Syntax_interpMany_formatter___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_interpMany_formatter___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpMany_formatter(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpMany_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpMany_parenthesizer___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpMany_parenthesizer___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpMany_parenthesizer(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpMany_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpMany(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpMany___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpKind(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpKind___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Html_Syntax_instReprInterpView_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "openBrace"};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__7;
static const lean_string_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__10 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__11_value;
static lean_once_cell_t l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12;
static const lean_string_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "closeBrace"};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__13 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__13_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__13_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__14 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__14_value;
static lean_once_cell_t l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__15;
static const lean_string_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__16 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__16_value;
static lean_once_cell_t l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__17;
static lean_once_cell_t l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18;
static const lean_ctor_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__19 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__19_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__16_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__20 = (const lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__20_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprInterpView_repr(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprInterpView(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprInterpView___boxed(lean_object*);
static const lean_ctor_object l_Lean_Html_Syntax_instInhabitedInterpView_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instInhabitedInterpView_default___redArg___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedInterpView_default___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView_default(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView___redArg();
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqInterpView_beq___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqInterpView_beq___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqInterpView_beq(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqInterpView_beq___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqInterpView(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqInterpView___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Interp_view___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Interp_view___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Interp_view(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Interp_view___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_InterpView_of___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_InterpView_of___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_InterpView_of(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_InterpView_of___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3;
LEAN_EXPORT uint8_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___boxed(lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_text___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_text___lam__2___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_text___lam__2___closed__0_value;
static const lean_string_object l_Lean_Html_Syntax_text___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "expected HTML text"};
static const lean_object* l_Lean_Html_Syntax_text___lam__2___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_text___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_text___lam__2(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_text___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "text"};
static const lean_object* l_Lean_Html_Syntax_text___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_text___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_text___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Html_Syntax_text___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_text___closed__1_value_aux_0),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 204, 11, 254, 52, 252, 208, 28)}};
static const lean_ctor_object l_Lean_Html_Syntax_text___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_text___closed__1_value_aux_1),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(64, 220, 71, 125, 15, 201, 233, 195)}};
static const lean_ctor_object l_Lean_Html_Syntax_text___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_text___closed__1_value_aux_2),((lean_object*)&l_Lean_Html_Syntax_text___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 216, 1, 122, 187, 158, 244, 211)}};
static const lean_object* l_Lean_Html_Syntax_text___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_text___closed__1_value;
static const lean_closure_object l_Lean_Html_Syntax_text___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_text___lam__2, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_text___closed__1_value)} };
static const lean_object* l_Lean_Html_Syntax_text___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_text___closed__2_value;
static lean_once_cell_t l_Lean_Html_Syntax_text___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_text___closed__3;
static lean_once_cell_t l_Lean_Html_Syntax_text___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_text___closed__4;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_text;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_textKind = (const lean_object*)&l_Lean_Html_Syntax_text___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_text_parenthesizer___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_text_parenthesizer___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_text_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_text_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_text_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_text_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_flushWs(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_finish(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "HTML comment may not contain '<!--'"};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__0 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__0_value;
static const lean_string_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "HTML comment may not contain '--!>'"};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__1 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__1_value;
static const lean_string_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "'-->' (end of HTML comment)"};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__2 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__2_value;
static const lean_ctor_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__3 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "<!--"};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentFn___closed__0 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentFn___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentFn___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_comment___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "comment"};
static const lean_object* l_Lean_Html_Syntax_comment___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_comment___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_comment___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Html_Syntax_comment___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_comment___closed__1_value_aux_0),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 204, 11, 254, 52, 252, 208, 28)}};
static const lean_ctor_object l_Lean_Html_Syntax_comment___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_comment___closed__1_value_aux_1),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(64, 220, 71, 125, 15, 201, 233, 195)}};
static const lean_ctor_object l_Lean_Html_Syntax_comment___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_comment___closed__1_value_aux_2),((lean_object*)&l_Lean_Html_Syntax_comment___closed__0_value),LEAN_SCALAR_PTR_LITERAL(242, 54, 202, 118, 199, 75, 185, 39)}};
static const lean_object* l_Lean_Html_Syntax_comment___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_comment___closed__1_value;
static lean_once_cell_t l_Lean_Html_Syntax_comment___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_comment___closed__2;
static lean_once_cell_t l_Lean_Html_Syntax_comment___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_comment___closed__3;
static lean_once_cell_t l_Lean_Html_Syntax_comment___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_comment___closed__4;
static lean_once_cell_t l_Lean_Html_Syntax_comment___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_comment___closed__5;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_comment;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_commentKind = (const lean_object*)&l_Lean_Html_Syntax_comment___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_comment_parenthesizer___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_comment_parenthesizer___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_comment_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_comment_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_comment_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_comment_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Comment_view___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Comment_view(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1;
LEAN_EXPORT uint8_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___boxed(lean_object*);
static const lean_string_object l_Lean_Html_Syntax_tagName_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "tagName"};
static const lean_object* l_Lean_Html_Syntax_tagName_formatter___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_tagName_formatter___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_tagName_formatter___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Html_Syntax_tagName_formatter___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_tagName_formatter___closed__1_value_aux_0),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 204, 11, 254, 52, 252, 208, 28)}};
static const lean_ctor_object l_Lean_Html_Syntax_tagName_formatter___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_tagName_formatter___closed__1_value_aux_1),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(64, 220, 71, 125, 15, 201, 233, 195)}};
static const lean_ctor_object l_Lean_Html_Syntax_tagName_formatter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_tagName_formatter___closed__1_value_aux_2),((lean_object*)&l_Lean_Html_Syntax_tagName_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(151, 67, 220, 247, 194, 57, 77, 138)}};
static const lean_object* l_Lean_Html_Syntax_tagName_formatter___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_tagName_formatter___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_tagName_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_tagName_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_tagName_parenthesizer___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_tagName_parenthesizer___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_tagName_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_tagName_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_tagName___lam__0(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_tagName___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_tagName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_tagName___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_tagName___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_tagName___closed__0_value;
static const lean_string_object l_Lean_Html_Syntax_tagName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "tag name"};
static const lean_object* l_Lean_Html_Syntax_tagName___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_tagName___closed__1_value;
static const lean_closure_object l_Lean_Html_Syntax_tagName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_tagName___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_tagName___closed__2_value;
static lean_once_cell_t l_Lean_Html_Syntax_tagName___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_tagName___closed__3;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_tagName;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_tagNameKind = (const lean_object*)&l_Lean_Html_Syntax_tagName_formatter___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TagName_view___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TagName_view___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TagName_view(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TagName_view___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0;
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__1;
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5___boxed__const__1;
static lean_once_cell_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5;
LEAN_EXPORT uint8_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameFirstChar(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameFirstChar___boxed(lean_object*);
static const lean_string_object l_Lean_Html_Syntax_attrName_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrName"};
static const lean_object* l_Lean_Html_Syntax_attrName_formatter___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_attrName_formatter___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_attrName_formatter___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Html_Syntax_attrName_formatter___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attrName_formatter___closed__1_value_aux_0),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 204, 11, 254, 52, 252, 208, 28)}};
static const lean_ctor_object l_Lean_Html_Syntax_attrName_formatter___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attrName_formatter___closed__1_value_aux_1),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(64, 220, 71, 125, 15, 201, 233, 195)}};
static const lean_ctor_object l_Lean_Html_Syntax_attrName_formatter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attrName_formatter___closed__1_value_aux_2),((lean_object*)&l_Lean_Html_Syntax_attrName_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(45, 74, 103, 252, 182, 26, 187, 163)}};
static const lean_object* l_Lean_Html_Syntax_attrName_formatter___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_attrName_formatter___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attrName_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrName_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attrName_parenthesizer___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrName_parenthesizer___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attrName_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrName_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_attrName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "attribute name"};
static const lean_object* l_Lean_Html_Syntax_attrName___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_attrName___closed__0_value;
static const lean_closure_object l_Lean_Html_Syntax_attrName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameFirstChar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_attrName___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_attrName___closed__1_value;
static const lean_closure_object l_Lean_Html_Syntax_attrName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_attrName___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_attrName___closed__2_value;
static lean_once_cell_t l_Lean_Html_Syntax_attrName___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attrName___closed__3;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrName;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_attrNameKind = (const lean_object*)&l_Lean_Html_Syntax_attrName_formatter___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrName_view___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrName_view___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrName_view(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrName_view___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_attrVal_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "attrVal"};
static const lean_object* l_Lean_Html_Syntax_attrVal_formatter___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_attrVal_formatter___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Html_Syntax_attrVal_formatter___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__1_value_aux_0),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 204, 11, 254, 52, 252, 208, 28)}};
static const lean_ctor_object l_Lean_Html_Syntax_attrVal_formatter___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__1_value_aux_1),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(64, 220, 71, 125, 15, 201, 233, 195)}};
static const lean_ctor_object l_Lean_Html_Syntax_attrVal_formatter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__1_value_aux_2),((lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(98, 11, 113, 204, 240, 246, 95, 23)}};
static const lean_object* l_Lean_Html_Syntax_attrVal_formatter___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__1_value;
static const lean_closure_object l_Lean_Html_Syntax_attrVal_formatter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_strLit_formatter___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_attrVal_formatter___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__2_value;
static const lean_closure_object l_Lean_Html_Syntax_attrVal_formatter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_interp_formatter___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Html_Syntax_attrVal_formatter___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__3_value;
static const lean_closure_object l_Lean_Html_Syntax_attrVal_formatter___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Formatter_orelse_formatter___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__2_value),((lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__3_value)} };
static const lean_object* l_Lean_Html_Syntax_attrVal_formatter___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attrVal_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrVal_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_attrVal_parenthesizer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_strLit_parenthesizer___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_attrVal_parenthesizer___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_attrVal_parenthesizer___closed__0_value;
static const lean_closure_object l_Lean_Html_Syntax_attrVal_parenthesizer___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_interp_parenthesizer___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Html_Syntax_attrVal_parenthesizer___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_attrVal_parenthesizer___closed__1_value;
static const lean_closure_object l_Lean_Html_Syntax_attrVal_parenthesizer___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Parenthesizer_orelse_parenthesizer___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attrVal_parenthesizer___closed__0_value),((lean_object*)&l_Lean_Html_Syntax_attrVal_parenthesizer___closed__1_value)} };
static const lean_object* l_Lean_Html_Syntax_attrVal_parenthesizer___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_attrVal_parenthesizer___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attrVal_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrVal_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Html_Syntax_attrVal___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attrVal___closed__0;
static lean_once_cell_t l_Lean_Html_Syntax_attrVal___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attrVal___closed__1;
static lean_once_cell_t l_Lean_Html_Syntax_attrVal___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attrVal___closed__2;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrVal;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_attrValKind = (const lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_str_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_str_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_interp_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_interp_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_instReprAttrValView_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Html.Syntax.AttrValView.str"};
static const lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprAttrValView_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__0_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__1_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprAttrValView_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__2_value;
static lean_once_cell_t l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3;
static lean_once_cell_t l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4;
static const lean_string_object l_Lean_Html_Syntax_instReprAttrValView_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Html.Syntax.AttrValView.interp"};
static const lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__5_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprAttrValView_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__5_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr___closed__6 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__6_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprAttrValView_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instReprAttrValView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instReprAttrValView_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instReprAttrValView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrValView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instReprAttrValView = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrValView___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instInhabitedAttrValView_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instInhabitedAttrValView_default___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedAttrValView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedAttrValView_default = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedAttrValView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedAttrValView = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedAttrValView_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqAttrValView_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqAttrValView_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instBEqAttrValView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instBEqAttrValView_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instBEqAttrValView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instBEqAttrValView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instBEqAttrValView = (const lean_object*)&l_Lean_Html_Syntax_instBEqAttrValView___closed__0_value;
static const lean_string_object l_Lean_Html_Syntax_AttrVal_view___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Html_Syntax_AttrVal_view___redArg___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_AttrVal_view___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_AttrVal_view___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_AttrVal_view___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Html_Syntax_AttrVal_view___redArg___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_AttrVal_view___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrVal_view___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrVal_view___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrVal_view(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrVal_view___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_of___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_of___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_of(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_of___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_attr_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "attr"};
static const lean_object* l_Lean_Html_Syntax_attr_formatter___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_attr_formatter___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Html_Syntax_attr_formatter___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__1_value_aux_0),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 204, 11, 254, 52, 252, 208, 28)}};
static const lean_ctor_object l_Lean_Html_Syntax_attr_formatter___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__1_value_aux_1),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(64, 220, 71, 125, 15, 201, 233, 195)}};
static const lean_ctor_object l_Lean_Html_Syntax_attr_formatter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__1_value_aux_2),((lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(210, 85, 121, 220, 59, 241, 0, 150)}};
static const lean_object* l_Lean_Html_Syntax_attr_formatter___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__1_value;
static const lean_string_object l_Lean_Html_Syntax_attr_formatter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "="};
static const lean_object* l_Lean_Html_Syntax_attr_formatter___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__2_value;
static const lean_string_object l_Lean_Html_Syntax_attr_formatter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "'='"};
static const lean_object* l_Lean_Html_Syntax_attr_formatter___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__3_value;
static const lean_ctor_object l_Lean_Html_Syntax_attr_formatter___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_attr_formatter___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__4_value;
static const lean_closure_object l_Lean_Html_Syntax_attr_formatter___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_rawSymbol_formatter___boxed, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__2_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__4_value)} };
static const lean_object* l_Lean_Html_Syntax_attr_formatter___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__5_value;
static lean_once_cell_t l_Lean_Html_Syntax_attr_formatter___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr_formatter___closed__6;
static lean_once_cell_t l_Lean_Html_Syntax_attr_formatter___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr_formatter___closed__7;
static lean_once_cell_t l_Lean_Html_Syntax_attr_formatter___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr_formatter___closed__8;
static const lean_closure_object l_Lean_Html_Syntax_attr_formatter___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_interpMany_formatter___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Html_Syntax_attr_formatter___closed__9 = (const lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__9_value;
static const lean_closure_object l_Lean_Html_Syntax_attr_formatter___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Formatter_orelse_formatter___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__9_value),((lean_object*)&l_Lean_Html_Syntax_attrVal_formatter___closed__3_value)} };
static const lean_object* l_Lean_Html_Syntax_attr_formatter___closed__10 = (const lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__10_value;
static lean_once_cell_t l_Lean_Html_Syntax_attr_formatter___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr_formatter___closed__11;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attr_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attr_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attr_parenthesizer___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attr_parenthesizer___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_attr_parenthesizer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_attr_parenthesizer___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_attr_parenthesizer___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_attr_parenthesizer___closed__0_value;
static const lean_closure_object l_Lean_Html_Syntax_attr_parenthesizer___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__2_value)} };
static const lean_object* l_Lean_Html_Syntax_attr_parenthesizer___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_attr_parenthesizer___closed__1_value;
static lean_once_cell_t l_Lean_Html_Syntax_attr_parenthesizer___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr_parenthesizer___closed__2;
static lean_once_cell_t l_Lean_Html_Syntax_attr_parenthesizer___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr_parenthesizer___closed__3;
static lean_once_cell_t l_Lean_Html_Syntax_attr_parenthesizer___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr_parenthesizer___closed__4;
static const lean_closure_object l_Lean_Html_Syntax_attr_parenthesizer___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_interpMany_parenthesizer___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Html_Syntax_attr_parenthesizer___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_attr_parenthesizer___closed__5_value;
static const lean_closure_object l_Lean_Html_Syntax_attr_parenthesizer___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Parenthesizer_orelse_parenthesizer___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attr_parenthesizer___closed__5_value),((lean_object*)&l_Lean_Html_Syntax_attrVal_parenthesizer___closed__1_value)} };
static const lean_object* l_Lean_Html_Syntax_attr_parenthesizer___closed__6 = (const lean_object*)&l_Lean_Html_Syntax_attr_parenthesizer___closed__6_value;
static lean_once_cell_t l_Lean_Html_Syntax_attr_parenthesizer___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr_parenthesizer___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attr_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attr_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Html_Syntax_attr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr___closed__0;
static lean_once_cell_t l_Lean_Html_Syntax_attr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr___closed__1;
static lean_once_cell_t l_Lean_Html_Syntax_attr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr___closed__2;
static lean_once_cell_t l_Lean_Html_Syntax_attr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr___closed__3;
static lean_once_cell_t l_Lean_Html_Syntax_attr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr___closed__4;
static lean_once_cell_t l_Lean_Html_Syntax_attr___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr___closed__5;
static lean_once_cell_t l_Lean_Html_Syntax_attr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr___closed__6;
static lean_once_cell_t l_Lean_Html_Syntax_attr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_attr___closed__7;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attr;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_attrKind = (const lean_object*)&l_Lean_Html_Syntax_attr_formatter___closed__1_value;
static const lean_string_object l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__2_value),((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "eq"};
static const lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__6;
static const lean_string_object l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "val"};
static const lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__7_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__9;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instReprValAttrView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instReprValAttrView_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instReprValAttrView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprValAttrView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instReprValAttrView = (const lean_object*)&l_Lean_Html_Syntax_instReprValAttrView___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instInhabitedValAttrView_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instInhabitedValAttrView_default___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedValAttrView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedValAttrView_default = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedValAttrView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedValAttrView = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedValAttrView_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqValAttrView_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqValAttrView_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instBEqValAttrView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instBEqValAttrView_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instBEqValAttrView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instBEqValAttrView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instBEqValAttrView = (const lean_object*)&l_Lean_Html_Syntax_instBEqValAttrView___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_val_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_val_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_bool_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_bool_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_interp_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_interp_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_instReprAttrView_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Html.Syntax.AttrView.val"};
static const lean_object* l_Lean_Html_Syntax_instReprAttrView_repr___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprAttrView_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__0_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprAttrView_repr___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__1_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprAttrView_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instReprAttrView_repr___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__2_value;
static const lean_string_object l_Lean_Html_Syntax_instReprAttrView_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Html.Syntax.AttrView.bool"};
static const lean_object* l_Lean_Html_Syntax_instReprAttrView_repr___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__3_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprAttrView_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__3_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprAttrView_repr___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__4_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprAttrView_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instReprAttrView_repr___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__5_value;
static const lean_string_object l_Lean_Html_Syntax_instReprAttrView_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Html.Syntax.AttrView.interp"};
static const lean_object* l_Lean_Html_Syntax_instReprAttrView_repr___closed__6 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__6_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprAttrView_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__6_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprAttrView_repr___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__7_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprAttrView_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__7_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instReprAttrView_repr___closed__8 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrView_repr___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprAttrView_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprAttrView_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instReprAttrView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instReprAttrView_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instReprAttrView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instReprAttrView = (const lean_object*)&l_Lean_Html_Syntax_instReprAttrView___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instInhabitedAttrView_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instInhabitedValAttrView_default___closed__0_value)}};
static const lean_object* l_Lean_Html_Syntax_instInhabitedAttrView_default___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedAttrView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedAttrView_default = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedAttrView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedAttrView = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedAttrView_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqAttrView_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqAttrView_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instBEqAttrView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instBEqAttrView_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instBEqAttrView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instBEqAttrView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instBEqAttrView = (const lean_object*)&l_Lean_Html_Syntax_instBEqAttrView___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Attr_view___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Attr_view___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Attr_view(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Attr_view___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_of___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_of___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_of(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_of___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_elementKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "element"};
static const lean_object* l_Lean_Html_Syntax_elementKind___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_elementKind___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_elementKind___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Html_Syntax_elementKind___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementKind___closed__1_value_aux_0),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 204, 11, 254, 52, 252, 208, 28)}};
static const lean_ctor_object l_Lean_Html_Syntax_elementKind___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementKind___closed__1_value_aux_1),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(64, 220, 71, 125, 15, 201, 233, 195)}};
static const lean_ctor_object l_Lean_Html_Syntax_elementKind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementKind___closed__1_value_aux_2),((lean_object*)&l_Lean_Html_Syntax_elementKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(124, 57, 84, 135, 110, 77, 53, 20)}};
static const lean_object* l_Lean_Html_Syntax_elementKind___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_elementKind___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_elementKind = (const lean_object*)&l_Lean_Html_Syntax_elementKind___closed__1_value;
static const lean_string_object l_Lean_Html_Syntax_contentKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "content"};
static const lean_object* l_Lean_Html_Syntax_contentKind___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_contentKind___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_contentKind___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Html_Syntax_contentKind___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_contentKind___closed__1_value_aux_0),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 204, 11, 254, 52, 252, 208, 28)}};
static const lean_ctor_object l_Lean_Html_Syntax_contentKind___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_contentKind___closed__1_value_aux_1),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(64, 220, 71, 125, 15, 201, 233, 195)}};
static const lean_ctor_object l_Lean_Html_Syntax_contentKind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_contentKind___closed__1_value_aux_2),((lean_object*)&l_Lean_Html_Syntax_contentKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 105, 154, 121, 168, 129, 109, 37)}};
static const lean_object* l_Lean_Html_Syntax_contentKind___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_contentKind___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_contentKind = (const lean_object*)&l_Lean_Html_Syntax_contentKind___closed__1_value;
static const lean_string_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "attribute"};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__0 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__0_value;
static const lean_string_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "'/>'"};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__1 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__1_value;
static const lean_string_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "'>'"};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__2 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__2_value;
static const lean_ctor_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__3 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__3_value;
static const lean_ctor_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__1_value),((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__3_value)}};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__4 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__4_value;
static const lean_ctor_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__0_value),((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__4_value)}};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__5 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__5_value;
LEAN_EXPORT const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_elementWith_formatter___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_elementWith_formatter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_elementWith_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_elementWith_formatter___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__0_value;
static const lean_string_object l_Lean_Html_Syntax_elementWith_formatter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "<"};
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__1_value;
static const lean_string_object l_Lean_Html_Syntax_elementWith_formatter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "'<'"};
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__2_value;
static const lean_ctor_object l_Lean_Html_Syntax_elementWith_formatter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__3_value;
static const lean_closure_object l_Lean_Html_Syntax_elementWith_formatter___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_rawSymbol_formatter___boxed, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__3_value)} };
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__4_value;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith_formatter___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__5;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith_formatter___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__6;
static const lean_string_object l_Lean_Html_Syntax_elementWith_formatter___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "/>"};
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__7_value;
static const lean_closure_object l_Lean_Html_Syntax_elementWith_formatter___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_rawSymbol_formatter___boxed, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__5_value)} };
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__8 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__8_value;
static const lean_string_object l_Lean_Html_Syntax_elementWith_formatter___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ">"};
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__9 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__9_value;
static const lean_closure_object l_Lean_Html_Syntax_elementWith_formatter___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_rawSymbol_formatter___boxed, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__5_value)} };
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__10 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__10_value;
static const lean_string_object l_Lean_Html_Syntax_elementWith_formatter___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "</"};
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__11 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__11_value;
static const lean_string_object l_Lean_Html_Syntax_elementWith_formatter___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "'</'"};
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__12 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__12_value;
static const lean_ctor_object l_Lean_Html_Syntax_elementWith_formatter___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__12_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__13 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__13_value;
static const lean_closure_object l_Lean_Html_Syntax_elementWith_formatter___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_rawSymbol_formatter___boxed, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__13_value)} };
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__14 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__14_value;
static const lean_closure_object l_Lean_Html_Syntax_elementWith_formatter___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_rawSymbol_formatter___boxed, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__3_value)} };
static const lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__15 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__15_value;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith_formatter___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__16;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith_formatter___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith_formatter___closed__17;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_elementWith_formatter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_elementWith_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_elementWith_parenthesizer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__1_value)} };
static const lean_object* l_Lean_Html_Syntax_elementWith_parenthesizer___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__0_value;
static const lean_closure_object l_Lean_Html_Syntax_elementWith_parenthesizer___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_ppSpace_parenthesizer___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_elementWith_parenthesizer___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__1_value;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith_parenthesizer___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith_parenthesizer___closed__2;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith_parenthesizer___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith_parenthesizer___closed__3;
static const lean_closure_object l_Lean_Html_Syntax_elementWith_parenthesizer___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__7_value)} };
static const lean_object* l_Lean_Html_Syntax_elementWith_parenthesizer___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__4_value;
static const lean_closure_object l_Lean_Html_Syntax_elementWith_parenthesizer___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__9_value)} };
static const lean_object* l_Lean_Html_Syntax_elementWith_parenthesizer___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__5_value;
static const lean_closure_object l_Lean_Html_Syntax_elementWith_parenthesizer___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_formatter___closed__11_value)} };
static const lean_object* l_Lean_Html_Syntax_elementWith_parenthesizer___closed__6 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__6_value;
static const lean_closure_object l_Lean_Html_Syntax_elementWith_parenthesizer___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_attr_parenthesizer___closed__0_value),((lean_object*)&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__5_value)} };
static const lean_object* l_Lean_Html_Syntax_elementWith_parenthesizer___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__7_value;
static const lean_closure_object l_Lean_Html_Syntax_elementWith_parenthesizer___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__6_value),((lean_object*)&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__7_value)} };
static const lean_object* l_Lean_Html_Syntax_elementWith_parenthesizer___closed__8 = (const lean_object*)&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_elementWith_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_elementWith_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Html_Syntax_elementWith___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith___closed__0;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith___closed__1;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith___closed__2;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith___closed__3;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith___closed__4;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith___closed__5;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith___closed__6;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith___closed__7;
static lean_once_cell_t l_Lean_Html_Syntax_elementWith___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_elementWith___closed__8;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_elementWith(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__0 = (const lean_object*)&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__1 = (const lean_object*)&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__1_value;
static const lean_string_object l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__2 = (const lean_object*)&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__2_value;
static lean_once_cell_t l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__3;
static lean_once_cell_t l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__4;
static const lean_ctor_object l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__0_value)}};
static const lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__5 = (const lean_object*)&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__5_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__2_value)}};
static const lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__6 = (const lean_object*)&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__6_value;
static const lean_string_object l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__7 = (const lean_object*)&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__7_value;
static const lean_ctor_object l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__7_value)}};
static const lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__8 = (const lean_object*)&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__8_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__2_value),((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "attrs"};
static const lean_object* l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__6;
static const lean_string_object l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "gt"};
static const lean_object* l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__7_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTagView_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTagView_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTagView_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instReprTagView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instReprTagView_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instReprTagView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprTagView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instReprTagView = (const lean_object*)&l_Lean_Html_Syntax_instReprTagView___closed__0_value;
static const lean_array_object l_Lean_Html_Syntax_instInhabitedTagView_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Html_Syntax_instInhabitedTagView_default___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedTagView_default___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instInhabitedTagView_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_instInhabitedTagView_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instInhabitedTagView_default___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedTagView_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedTagView_default = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedTagView_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedTagView = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedTagView_default___closed__1_value;
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqTagView_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqTagView_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instBEqTagView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instBEqTagView_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instBEqTagView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instBEqTagView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instBEqTagView = (const lean_object*)&l_Lean_Html_Syntax_instBEqTagView___closed__0_value;
static const lean_string_object l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__0 = (const lean_object*)&l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__1 = (const lean_object*)&l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__1_value;
static const lean_string_object l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__2 = (const lean_object*)&l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__2_value)}};
static const lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__3 = (const lean_object*)&l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "startTag"};
static const lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__2_value),((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__4;
static const lean_string_object l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "children\?"};
static const lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__6_value;
static const lean_string_object l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "endTag\?"};
static const lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__7_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__9;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprElementView_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprElementView_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instReprElementView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instReprElementView_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instReprElementView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprElementView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instReprElementView = (const lean_object*)&l_Lean_Html_Syntax_instReprElementView___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instInhabitedElementView_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instInhabitedTagView_default___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instInhabitedElementView_default___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedElementView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedElementView_default = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedElementView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedElementView = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedElementView_default___closed__0_value;
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqElementView_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqElementView_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instBEqElementView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instBEqElementView_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instBEqElementView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instBEqElementView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instBEqElementView = (const lean_object*)&l_Lean_Html_Syntax_instBEqElementView___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Element_view___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Element_view___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_Element_view___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_Element_view___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__0_value;
static const lean_closure_object l_Lean_Html_Syntax_Element_view___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__1_value;
static const lean_closure_object l_Lean_Html_Syntax_Element_view___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__2_value;
static const lean_closure_object l_Lean_Html_Syntax_Element_view___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__3_value;
static const lean_closure_object l_Lean_Html_Syntax_Element_view___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__4_value;
static const lean_closure_object l_Lean_Html_Syntax_Element_view___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__5_value;
static const lean_closure_object l_Lean_Html_Syntax_Element_view___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__6 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__6_value;
static const lean_closure_object l_Lean_Html_Syntax_Element_view___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Html_Syntax_Element_view___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__1_value),((lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__2_value)}};
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__8 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Html_Syntax_Element_view___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__8_value),((lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__3_value),((lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__4_value),((lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__5_value),((lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__6_value)}};
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__9 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Html_Syntax_Element_view___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__9_value),((lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__7_value)}};
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__10 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__10_value;
static const lean_array_object l_Lean_Html_Syntax_Element_view___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Html_Syntax_Element_view___redArg___closed__11 = (const lean_object*)&l_Lean_Html_Syntax_Element_view___redArg___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Element_view___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Element_view(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ElementView_of___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ElementView_of(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_contentWith___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Html_Syntax_contentWith___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_contentWith___closed__0;
static lean_once_cell_t l_Lean_Html_Syntax_contentWith___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_contentWith___closed__1;
static lean_once_cell_t l_Lean_Html_Syntax_contentWith___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_contentWith___closed__2;
static lean_once_cell_t l_Lean_Html_Syntax_contentWith___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_contentWith___closed__3;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_contentWith(lean_object*);
static const lean_string_object l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_contentItemFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "HTML content"};
static const lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_contentItemFn___closed__0 = (const lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_contentItemFn___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_contentItemFn(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_content___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_contentItemFn, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_content___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_content___closed__0_value;
static lean_once_cell_t l_Lean_Html_Syntax_content___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_content___closed__1;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_content;
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_contentItem_parenthesizer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Unexpected syntax node kind `"};
static const lean_object* l_Lean_Html_Syntax_contentItem_parenthesizer___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_contentItem_parenthesizer___closed__0_value;
static lean_once_cell_t l_Lean_Html_Syntax_contentItem_parenthesizer___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_contentItem_parenthesizer___closed__1;
static const lean_string_object l_Lean_Html_Syntax_contentItem_parenthesizer___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "` in HTML content"};
static const lean_object* l_Lean_Html_Syntax_contentItem_parenthesizer___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_contentItem_parenthesizer___closed__2_value;
static lean_once_cell_t l_Lean_Html_Syntax_contentItem_parenthesizer___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_contentItem_parenthesizer___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_content_parenthesizer___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_content_parenthesizer___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_content_parenthesizer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Parenthesizer_mkAntiquot_parenthesizer_x27___boxed, .m_arity = 9, .m_num_fixed = 4, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_contentKind___closed__0_value),((lean_object*)&l_Lean_Html_Syntax_contentKind___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Html_Syntax_content_parenthesizer___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_content_parenthesizer___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_content_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_content_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_contentItem_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_contentItem_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_content_formatter___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_content_formatter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_content_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Formatter_mkAntiquot_formatter_x27___boxed, .m_arity = 9, .m_num_fixed = 4, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_contentKind___closed__0_value),((lean_object*)&l_Lean_Html_Syntax_contentKind___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Html_Syntax_content_formatter___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_content_formatter___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_content_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_content_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_contentItem_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_contentItem_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_element_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_content_formatter___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_element_formatter___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_element_formatter___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_element_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_element_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_element_parenthesizer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_content_parenthesizer___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_element_parenthesizer___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_element_parenthesizer___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_element_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_element_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Html_Syntax_element___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_element___closed__0;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_element;
static const lean_string_object l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Sum.inl "};
static const lean_object* l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__0 = (const lean_object*)&l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__0_value;
static const lean_ctor_object l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__0_value)}};
static const lean_object* l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__1 = (const lean_object*)&l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__1_value;
static const lean_string_object l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Sum.inr "};
static const lean_object* l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__2 = (const lean_object*)&l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__2_value;
static const lean_ctor_object l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__2_value)}};
static const lean_object* l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__3 = (const lean_object*)&l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0(lean_object*);
static const lean_string_object l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "stxs"};
static const lean_object* l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__2_value),((lean_object*)&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTextCommentsView_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTextCommentsView_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instReprTextCommentsView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instReprTextCommentsView_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instReprTextCommentsView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprTextCommentsView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instReprTextCommentsView = (const lean_object*)&l_Lean_Html_Syntax_instReprTextCommentsView___closed__0_value;
static const lean_array_object l_Lean_Html_Syntax_instInhabitedTextCommentsView_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Html_Syntax_instInhabitedTextCommentsView_default___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedTextCommentsView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedTextCommentsView_default = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedTextCommentsView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedTextCommentsView = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedTextCommentsView_default___closed__0_value;
LEAN_EXPORT uint8_t l_Sum_instBEq_beq___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Sum_instBEq_beq___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqTextCommentsView_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqTextCommentsView_beq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instBEqTextCommentsView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instBEqTextCommentsView_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instBEqTextCommentsView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instBEqTextCommentsView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instBEqTextCommentsView = (const lean_object*)&l_Lean_Html_Syntax_instBEqTextCommentsView___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Html_Syntax_TextCommentsView_getText_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Html_Syntax_TextCommentsView_getText_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Html_Syntax_TextCommentsView_getText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Html_Syntax_TextCommentsView_getText___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_TextCommentsView_getText___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_TextCommentsView_getText(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TextCommentsView_getText___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_TextCommentsView_getSyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Html_Syntax_TextCommentsView_getSyntax___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_TextCommentsView_getSyntax___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_TextCommentsView_getSyntax___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_TextCommentsView_getSyntax___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Html_Syntax_TextCommentsView_getSyntax___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_TextCommentsView_getSyntax___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TextCommentsView_getSyntax(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_element_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_element_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_textComments_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_textComments_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_interp_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_interp_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_instReprContentItemView_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Html.Syntax.ContentItemView.element"};
static const lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprContentItemView_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__0_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__1_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprContentItemView_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__2_value;
static const lean_string_object l_Lean_Html_Syntax_instReprContentItemView_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "Lean.Html.Syntax.ContentItemView.textComments"};
static const lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__3_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprContentItemView_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__3_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__4_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprContentItemView_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__4_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__5_value;
static const lean_string_object l_Lean_Html_Syntax_instReprContentItemView_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Html.Syntax.ContentItemView.interp"};
static const lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr___closed__6 = (const lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__6_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprContentItemView_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__6_value)}};
static const lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__7_value;
static const lean_ctor_object l_Lean_Html_Syntax_instReprContentItemView_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__7_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr___closed__8 = (const lean_object*)&l_Lean_Html_Syntax_instReprContentItemView_repr___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instReprContentItemView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instReprContentItemView_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instReprContentItemView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instReprContentItemView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instReprContentItemView = (const lean_object*)&l_Lean_Html_Syntax_instReprContentItemView___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_instInhabitedContentItemView_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_instInhabitedContentItemView_default___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedContentItemView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedContentItemView_default = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedContentItemView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instInhabitedContentItemView = (const lean_object*)&l_Lean_Html_Syntax_instInhabitedContentItemView_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqContentItemView_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqContentItemView_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_instBEqContentItemView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_instBEqContentItemView_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Html_Syntax_instBEqContentItemView___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_instBEqContentItemView___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Html_Syntax_instBEqContentItemView = (const lean_object*)&l_Lean_Html_Syntax_instBEqContentItemView___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Html_Syntax_Content_view___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Html_Syntax_Content_view___redArg___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_Content_view___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_Content_view___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_Content_view___redArg___closed__0_value),((lean_object*)&l_Lean_Html_Syntax_Content_view___redArg___closed__0_value)}};
static const lean_object* l_Lean_Html_Syntax_Content_view___redArg___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_Content_view___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Html_Syntax_html_x25___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "html%"};
static const lean_object* l_Lean_Html_Syntax_html_x25___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_html_x25___closed__0_value;
static const lean_ctor_object l_Lean_Html_Syntax_html_x25___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Html_Syntax_html_x25___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__1_value_aux_0),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 204, 11, 254, 52, 252, 208, 28)}};
static const lean_ctor_object l_Lean_Html_Syntax_html_x25___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__1_value_aux_1),((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(64, 220, 71, 125, 15, 201, 233, 195)}};
static const lean_ctor_object l_Lean_Html_Syntax_html_x25___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__1_value_aux_2),((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 150, 207, 200, 122, 44, 247, 128)}};
static const lean_object* l_Lean_Html_Syntax_html_x25___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_html_x25___closed__1_value;
static lean_once_cell_t l_Lean_Html_Syntax_html_x25___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_html_x25___closed__2;
static lean_once_cell_t l_Lean_Html_Syntax_html_x25___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_html_x25___closed__3;
static const lean_string_object l_Lean_Html_Syntax_html_x25___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "'{'"};
static const lean_object* l_Lean_Html_Syntax_html_x25___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_html_x25___closed__4_value;
static const lean_ctor_object l_Lean_Html_Syntax_html_x25___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Html_Syntax_html_x25___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_html_x25___closed__5_value;
static lean_once_cell_t l_Lean_Html_Syntax_html_x25___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_html_x25___closed__6;
static lean_once_cell_t l_Lean_Html_Syntax_html_x25___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_html_x25___closed__7;
static lean_once_cell_t l_Lean_Html_Syntax_html_x25___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_html_x25___closed__8;
static lean_once_cell_t l_Lean_Html_Syntax_html_x25___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_html_x25___closed__9;
static lean_once_cell_t l_Lean_Html_Syntax_html_x25___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_html_x25___closed__10;
static lean_once_cell_t l_Lean_Html_Syntax_html_x25___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_html_x25___closed__11;
static lean_once_cell_t l_Lean_Html_Syntax_html_x25___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_html_x25___closed__12;
static lean_once_cell_t l_Lean_Html_Syntax_html_x25___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Html_Syntax_html_x25___closed__13;
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_html_x25;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_formatter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_mkAntiquot_formatter___boxed, .m_arity = 9, .m_num_fixed = 4, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__0_value),((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Html_Syntax_html_x25_formatter___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__0_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_formatter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_symbol_formatter___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__0_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_formatter___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__1_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_formatter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_rawSymbol_formatter___boxed, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__5_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_formatter___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__2_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_formatter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_symbol_formatter___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interpWith_formatter___closed__1_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_formatter___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__3_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_formatter___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_element_formatter___closed__0_value),((lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__3_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_formatter___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__4_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_formatter___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__2_value),((lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__4_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_formatter___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__5_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_formatter___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__1_value),((lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__5_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_formatter___closed__6 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__6_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_formatter___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_leadingNode_formatter___boxed, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__1_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__6_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_formatter___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_formatter___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_html_x25_formatter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_html_x25_formatter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Html_Syntax_html_x25_parenthesizer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_mkAntiquot_parenthesizer___boxed, .m_arity = 9, .m_num_fixed = 4, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__0_value),((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Html_Syntax_html_x25_parenthesizer___closed__0 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__0_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_parenthesizer___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_symbol_parenthesizer___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__0_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_parenthesizer___closed__1 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__1_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_parenthesizer___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interp_formatter___closed__5_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_parenthesizer___closed__2 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__2_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_parenthesizer___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_symbol_parenthesizer___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_interpWith_formatter___closed__1_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_parenthesizer___closed__3 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__3_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_parenthesizer___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_element_parenthesizer___closed__0_value),((lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__3_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_parenthesizer___closed__4 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__4_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_parenthesizer___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__2_value),((lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__4_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_parenthesizer___closed__5 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__5_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_parenthesizer___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed, .m_arity = 7, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__1_value),((lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__5_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_parenthesizer___closed__6 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__6_value;
static const lean_closure_object l_Lean_Html_Syntax_html_x25_parenthesizer___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Parenthesizer_leadingNode_parenthesizer___boxed, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Html_Syntax_html_x25___closed__1_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__6_value)} };
static const lean_object* l_Lean_Html_Syntax_html_x25_parenthesizer___closed__7 = (const lean_object*)&l_Lean_Html_Syntax_html_x25_parenthesizer___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_html_x25_parenthesizer(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_html_x25_parenthesizer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn(lean_object* v_p_4_, lean_object* v_expected_5_, lean_object* v_c_6_, lean_object* v_s_7_){
_start:
{
lean_object* v_pos_8_; lean_object* v_toInputContext_9_; uint8_t v___x_10_; 
v_pos_8_ = lean_ctor_get(v_s_7_, 2);
v_toInputContext_9_ = lean_ctor_get(v_c_6_, 0);
v___x_10_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_9_, v_pos_8_);
if (v___x_10_ == 0)
{
lean_object* v_inputString_11_; uint32_t v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; uint8_t v___x_15_; 
v_inputString_11_ = lean_ctor_get(v_toInputContext_9_, 0);
v___x_12_ = lean_string_utf8_get_fast(v_inputString_11_, v_pos_8_);
v___x_13_ = lean_box_uint32(v___x_12_);
v___x_14_ = lean_apply_1(v_p_4_, v___x_13_);
v___x_15_ = lean_unbox(v___x_14_);
if (v___x_15_ == 0)
{
uint8_t v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_16_ = 1;
v___x_17_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__0));
v___x_18_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__1));
v___x_19_ = lean_string_push(v___x_18_, v___x_12_);
v___x_20_ = lean_string_append(v___x_17_, v___x_19_);
lean_dec_ref(v___x_19_);
v___x_21_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__2));
v___x_22_ = lean_string_append(v___x_20_, v___x_21_);
v___x_23_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_7_, v___x_22_, v_expected_5_, v___x_16_);
return v___x_23_;
}
else
{
lean_object* v___x_24_; 
lean_inc(v_pos_8_);
lean_dec(v_expected_5_);
v___x_24_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_7_, v_c_6_, v_pos_8_);
lean_dec(v_pos_8_);
return v___x_24_;
}
}
else
{
lean_object* v___x_25_; 
lean_dec_ref(v_p_4_);
v___x_25_ = l_Lean_Parser_ParserState_mkEOIError(v_s_7_, v_expected_5_);
return v___x_25_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___boxed(lean_object* v_p_26_, lean_object* v_expected_27_, lean_object* v_c_28_, lean_object* v_s_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn(v_p_26_, v_expected_27_, v_c_28_, v_s_29_);
lean_dec_ref(v_c_28_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__0(lean_object* v_expected_31_, lean_object* v_firstP_32_, lean_object* v_manyP_33_, lean_object* v_kind_34_, lean_object* v_c_35_, lean_object* v_s_36_){
_start:
{
lean_object* v_pos_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v_s_42_; uint8_t v___x_43_; lean_object* v___x_44_; 
v_pos_37_ = lean_ctor_get(v_s_36_, 2);
lean_inc(v_pos_37_);
v___x_38_ = lean_box(0);
v___x_39_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_39_, 0, v_expected_31_);
lean_ctor_set(v___x_39_, 1, v___x_38_);
v___x_40_ = lean_alloc_closure((void*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___boxed), 4, 2);
lean_closure_set(v___x_40_, 0, v_firstP_32_);
lean_closure_set(v___x_40_, 1, v___x_39_);
v___x_41_ = lean_alloc_closure((void*)(l_Lean_Parser_takeWhileFn___boxed), 3, 1);
lean_closure_set(v___x_41_, 0, v_manyP_33_);
lean_inc_ref(v_c_35_);
v_s_42_ = l_Lean_Parser_andthenFn(v___x_40_, v___x_41_, v_c_35_, v_s_36_);
v___x_43_ = 1;
v___x_44_ = l_Lean_Parser_mkNodeToken(v_kind_34_, v_pos_37_, v___x_43_, v_c_35_, v_s_42_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__1(lean_object* v___y_45_){
_start:
{
lean_inc(v___y_45_);
return v___y_45_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__1___boxed(lean_object* v___y_46_){
_start:
{
lean_object* v_res_47_; 
v_res_47_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__1(v___y_46_);
lean_dec(v___y_46_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__2(lean_object* v___y_48_){
_start:
{
lean_inc_ref(v___y_48_);
return v___y_48_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__2___boxed(lean_object* v___y_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__2(v___y_49_);
lean_dec_ref(v___y_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany(lean_object* v_kind_57_, lean_object* v_expected_58_, lean_object* v_firstP_59_, lean_object* v_manyP_60_){
_start:
{
lean_object* v___f_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
lean_inc(v_kind_57_);
v___f_61_ = lean_alloc_closure((void*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___lam__0), 6, 4);
lean_closure_set(v___f_61_, 0, v_expected_58_);
lean_closure_set(v___f_61_, 1, v_firstP_59_);
lean_closure_set(v___f_61_, 2, v_manyP_60_);
lean_closure_set(v___f_61_, 3, v_kind_57_);
v___x_62_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__2));
v___x_63_ = l_Lean_Parser_nodeInfo(v_kind_57_, v___x_62_);
v___x_64_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
lean_ctor_set(v___x_64_, 1, v___f_61_);
return v___x_64_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_parenthesizer___redArg(lean_object* v_a_65_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_65_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_parenthesizer___redArg___boxed(lean_object* v_a_69_, lean_object* v_a_70_){
_start:
{
lean_object* v_res_71_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_parenthesizer___redArg(v_a_69_);
v_res_71_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_71_, 0, _res.v0);
}
lean_dec(v_a_69_);
return v_res_71_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_parenthesizer(lean_object* v_x_72_, lean_object* v_x_73_, lean_object* v_x_74_, lean_object* v_x_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_77_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_parenthesizer___boxed(lean_object* v_x_83_, lean_object* v_x_84_, lean_object* v_x_85_, lean_object* v_x_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_parenthesizer(v_x_83_, v_x_84_, v_x_85_, v_x_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
lean_dec(v_a_90_);
lean_dec_ref(v_a_89_);
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec_ref(v_x_86_);
lean_dec_ref(v_x_85_);
lean_dec_ref(v_x_84_);
lean_dec(v_x_83_);
return v_res_92_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_formatter___redArg(lean_object* v_kind_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
return l_Lean_PrettyPrinter_Formatter_visitAtom(v_kind_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_formatter___redArg___boxed(lean_object* v_kind_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v_res_107_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_formatter___redArg(v_kind_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v_a_105_);
lean_dec_ref(v_a_104_);
lean_dec(v_a_103_);
lean_dec_ref(v_a_102_);
return v_res_107_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_formatter(lean_object* v_kind_108_, lean_object* v_x_109_, lean_object* v_x_110_, lean_object* v_x_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_){
_start:
{
return l_Lean_PrettyPrinter_Formatter_visitAtom(v_kind_108_, v_a_112_, v_a_113_, v_a_114_, v_a_115_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_formatter___boxed(lean_object* v_kind_119_, lean_object* v_x_120_, lean_object* v_x_121_, lean_object* v_x_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_){
_start:
{
lean_object* v_res_128_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany_formatter(v_kind_119_, v_x_120_, v_x_121_, v_x_122_, v_a_123_, v_a_124_, v_a_125_, v_a_126_);
v_res_128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_128_, 0, _res.v0);
}
lean_dec(v_a_126_);
lean_dec_ref(v_a_125_);
lean_dec(v_a_124_);
lean_dec_ref(v_a_123_);
lean_dec_ref(v_x_122_);
lean_dec_ref(v_x_121_);
lean_dec_ref(v_x_120_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___redArg(lean_object* v_inst_129_, lean_object* v_inst_130_, lean_object* v_x_131_){
_start:
{
lean_object* v_toApplicative_132_; 
v_toApplicative_132_ = lean_ctor_get(v_inst_129_, 0);
lean_inc_ref(v_toApplicative_132_);
lean_dec_ref(v_inst_129_);
if (lean_obj_tag(v_x_131_) == 1)
{
lean_object* v_toPure_133_; lean_object* v_toMonadExceptOf_134_; lean_object* v_args_135_; lean_object* v___x_136_; lean_object* v___x_137_; uint8_t v___x_138_; 
v_toPure_133_ = lean_ctor_get(v_toApplicative_132_, 1);
lean_inc(v_toPure_133_);
lean_dec_ref(v_toApplicative_132_);
v_toMonadExceptOf_134_ = lean_ctor_get(v_inst_130_, 0);
lean_inc_ref(v_toMonadExceptOf_134_);
lean_dec_ref(v_inst_130_);
v_args_135_ = lean_ctor_get(v_x_131_, 2);
v___x_136_ = lean_array_get_size(v_args_135_);
v___x_137_ = lean_unsigned_to_nat(1u);
v___x_138_ = lean_nat_dec_eq(v___x_136_, v___x_137_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; 
lean_dec(v_toPure_133_);
v___x_139_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v_toMonadExceptOf_134_);
return v___x_139_;
}
else
{
lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_140_ = lean_unsigned_to_nat(0u);
v___x_141_ = lean_array_fget_borrowed(v_args_135_, v___x_140_);
if (lean_obj_tag(v___x_141_) == 2)
{
lean_object* v_val_142_; lean_object* v___x_143_; 
lean_dec_ref(v_toMonadExceptOf_134_);
v_val_142_ = lean_ctor_get(v___x_141_, 1);
lean_inc_ref(v_val_142_);
v___x_143_ = lean_apply_2(v_toPure_133_, lean_box(0), v_val_142_);
return v___x_143_;
}
else
{
lean_object* v___x_144_; 
lean_dec(v_toPure_133_);
v___x_144_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v_toMonadExceptOf_134_);
return v___x_144_;
}
}
}
else
{
lean_object* v_toMonadExceptOf_145_; lean_object* v___x_146_; 
lean_dec_ref(v_toApplicative_132_);
v_toMonadExceptOf_145_ = lean_ctor_get(v_inst_130_, 0);
lean_inc_ref(v_toMonadExceptOf_145_);
lean_dec_ref(v_inst_130_);
v___x_146_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v_toMonadExceptOf_145_);
return v___x_146_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___redArg___boxed(lean_object* v_inst_147_, lean_object* v_inst_148_, lean_object* v_x_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___redArg(v_inst_147_, v_inst_148_, v_x_149_);
lean_dec(v_x_149_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom(lean_object* v_m_151_, lean_object* v_k_152_, lean_object* v_inst_153_, lean_object* v_inst_154_, lean_object* v_x_155_){
_start:
{
lean_object* v___x_156_; 
v___x_156_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___redArg(v_inst_153_, v_inst_154_, v_x_155_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___boxed(lean_object* v_m_157_, lean_object* v_k_158_, lean_object* v_inst_159_, lean_object* v_inst_160_, lean_object* v_x_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom(v_m_157_, v_k_158_, v_inst_159_, v_inst_160_, v_x_161_);
lean_dec(v_x_161_);
lean_dec(v_k_158_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_subsyntaxNodeAtom(lean_object* v_s_163_, lean_object* v_b_164_, lean_object* v_e_165_){
_start:
{
if (lean_obj_tag(v_s_163_) == 1)
{
lean_object* v_args_166_; lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v_args_166_ = lean_ctor_get(v_s_163_, 2);
v___x_167_ = lean_array_get_size(v_args_166_);
v___x_168_ = lean_unsigned_to_nat(1u);
v___x_169_ = lean_nat_dec_eq(v___x_167_, v___x_168_);
if (v___x_169_ == 0)
{
lean_inc_ref(v_s_163_);
return v_s_163_;
}
else
{
lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_170_ = lean_unsigned_to_nat(0u);
v___x_171_ = lean_array_fget(v_args_166_, v___x_170_);
if (lean_obj_tag(v___x_171_) == 2)
{
lean_object* v_info_172_; 
v_info_172_ = lean_ctor_get(v___x_171_, 0);
lean_inc(v_info_172_);
if (lean_obj_tag(v_info_172_) == 0)
{
lean_object* v_val_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_185_; 
v_val_173_ = lean_ctor_get(v___x_171_, 1);
v_isSharedCheck_185_ = !lean_is_exclusive(v___x_171_);
if (v_isSharedCheck_185_ == 0)
{
lean_object* v_unused_186_; 
v_unused_186_ = lean_ctor_get(v___x_171_, 0);
lean_dec(v_unused_186_);
v___x_175_ = v___x_171_;
v_isShared_176_ = v_isSharedCheck_185_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_val_173_);
lean_dec(v___x_171_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_185_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v_pos_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_183_; 
v_pos_177_ = lean_ctor_get(v_info_172_, 1);
lean_inc(v_pos_177_);
lean_dec_ref_known(v_info_172_, 4);
v___x_178_ = lean_nat_add(v_pos_177_, v_b_164_);
v___x_179_ = lean_nat_add(v_pos_177_, v_e_165_);
lean_dec(v_pos_177_);
v___x_180_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_180_, 0, v___x_178_);
lean_ctor_set(v___x_180_, 1, v___x_179_);
lean_ctor_set_uint8(v___x_180_, sizeof(void*)*2, v___x_169_);
v___x_181_ = lean_string_utf8_extract(v_val_173_, v_b_164_, v_e_165_);
lean_dec_ref(v_val_173_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 1, v___x_181_);
lean_ctor_set(v___x_175_, 0, v___x_180_);
v___x_183_ = v___x_175_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_184_, 1, v___x_181_);
v___x_183_ = v_reuseFailAlloc_184_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
return v___x_183_;
}
}
}
else
{
lean_dec(v_info_172_);
lean_dec_ref_known(v___x_171_, 2);
lean_inc_ref(v_s_163_);
return v_s_163_;
}
}
else
{
lean_dec(v___x_171_);
lean_inc_ref(v_s_163_);
return v_s_163_;
}
}
}
else
{
lean_inc(v_s_163_);
return v_s_163_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_subsyntaxNodeAtom___boxed(lean_object* v_s_187_, lean_object* v_b_188_, lean_object* v_e_189_){
_start:
{
lean_object* v_res_190_; 
v_res_190_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_subsyntaxNodeAtom(v_s_187_, v_b_188_, v_e_189_);
lean_dec(v_e_189_);
lean_dec(v_b_188_);
lean_dec(v_s_187_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferenceAt_skipAlphanum(lean_object* v_s_191_, lean_object* v_i_192_){
_start:
{
uint8_t v___x_196_; 
v___x_196_ = lean_string_utf8_at_end(v_s_191_, v_i_192_);
if (v___x_196_ == 0)
{
uint32_t v___x_197_; uint32_t v___x_208_; uint8_t v___x_209_; 
v___x_197_ = lean_string_utf8_get_fast(v_s_191_, v_i_192_);
v___x_208_ = 65;
v___x_209_ = lean_uint32_dec_le(v___x_208_, v___x_197_);
if (v___x_209_ == 0)
{
goto v___jp_203_;
}
else
{
uint32_t v___x_210_; uint8_t v___x_211_; 
v___x_210_ = 90;
v___x_211_ = lean_uint32_dec_le(v___x_197_, v___x_210_);
if (v___x_211_ == 0)
{
goto v___jp_203_;
}
else
{
goto v___jp_193_;
}
}
v___jp_198_:
{
uint32_t v___x_199_; uint8_t v___x_200_; 
v___x_199_ = 48;
v___x_200_ = lean_uint32_dec_le(v___x_199_, v___x_197_);
if (v___x_200_ == 0)
{
return v_i_192_;
}
else
{
uint32_t v___x_201_; uint8_t v___x_202_; 
v___x_201_ = 57;
v___x_202_ = lean_uint32_dec_le(v___x_197_, v___x_201_);
if (v___x_202_ == 0)
{
return v_i_192_;
}
else
{
goto v___jp_193_;
}
}
}
v___jp_203_:
{
uint32_t v___x_204_; uint8_t v___x_205_; 
v___x_204_ = 97;
v___x_205_ = lean_uint32_dec_le(v___x_204_, v___x_197_);
if (v___x_205_ == 0)
{
goto v___jp_198_;
}
else
{
uint32_t v___x_206_; uint8_t v___x_207_; 
v___x_206_ = 122;
v___x_207_ = lean_uint32_dec_le(v___x_197_, v___x_206_);
if (v___x_207_ == 0)
{
goto v___jp_198_;
}
else
{
goto v___jp_193_;
}
}
}
}
else
{
return v_i_192_;
}
v___jp_193_:
{
lean_object* v___x_194_; 
v___x_194_ = lean_string_utf8_next_fast(v_s_191_, v_i_192_);
lean_dec(v_i_192_);
v_i_192_ = v___x_194_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferenceAt_skipAlphanum___boxed(lean_object* v_s_212_, lean_object* v_i_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferenceAt_skipAlphanum(v_s_212_, v_i_213_);
lean_dec_ref(v_s_212_);
return v_res_214_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_215_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_216_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__0);
v___x_217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_217_, 0, v___x_216_);
return v___x_217_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__2(void){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_218_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__1);
v___x_219_ = lean_unsigned_to_nat(0u);
v___x_220_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_220_, 0, v___x_219_);
lean_ctor_set(v___x_220_, 1, v___x_219_);
lean_ctor_set(v___x_220_, 2, v___x_219_);
lean_ctor_set(v___x_220_, 3, v___x_219_);
lean_ctor_set(v___x_220_, 4, v___x_218_);
lean_ctor_set(v___x_220_, 5, v___x_218_);
lean_ctor_set(v___x_220_, 6, v___x_218_);
lean_ctor_set(v___x_220_, 7, v___x_218_);
lean_ctor_set(v___x_220_, 8, v___x_218_);
lean_ctor_set(v___x_220_, 9, v___x_218_);
lean_ctor_set(v___x_220_, 10, v___x_218_);
return v___x_220_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__3(void){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_221_ = lean_unsigned_to_nat(32u);
v___x_222_ = lean_mk_empty_array_with_capacity(v___x_221_);
v___x_223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
return v___x_223_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__4(void){
_start:
{
size_t v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_224_ = ((size_t)5ULL);
v___x_225_ = lean_unsigned_to_nat(0u);
v___x_226_ = lean_unsigned_to_nat(32u);
v___x_227_ = lean_mk_empty_array_with_capacity(v___x_226_);
v___x_228_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__3);
v___x_229_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_229_, 0, v___x_228_);
lean_ctor_set(v___x_229_, 1, v___x_227_);
lean_ctor_set(v___x_229_, 2, v___x_225_);
lean_ctor_set(v___x_229_, 3, v___x_225_);
lean_ctor_set_usize(v___x_229_, 4, v___x_224_);
return v___x_229_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__5(void){
_start:
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_230_ = lean_box(1);
v___x_231_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__4);
v___x_232_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__1);
v___x_233_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
lean_ctor_set(v___x_233_, 1, v___x_231_);
lean_ctor_set(v___x_233_, 2, v___x_230_);
return v___x_233_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1(lean_object* v_msgData_234_, lean_object* v___y_235_, lean_object* v___y_236_){
_start:
{
lean_object* v___x_238_; lean_object* v_toCold_239_; lean_object* v_env_240_; lean_object* v_options_241_; uint8_t v___x_242_; lean_object* v_env_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v_tag_248_; 
v___x_238_ = lean_st_ref_get(v___y_236_);
v_toCold_239_ = lean_ctor_get(v___y_235_, 0);
v_env_240_ = lean_ctor_get(v___x_238_, 0);
lean_inc_ref(v_env_240_);
lean_dec(v___x_238_);
v_options_241_ = lean_ctor_get(v_toCold_239_, 2);
v___x_242_ = 0;
v_env_243_ = l_Lean_Environment_setRecordingDeps(v_env_240_, v___x_242_);
v___x_244_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__2);
v___x_245_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___closed__5);
lean_inc_ref(v_options_241_);
v___x_246_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_246_, 0, v_env_243_);
lean_ctor_set(v___x_246_, 1, v___x_244_);
lean_ctor_set(v___x_246_, 2, v___x_245_);
lean_ctor_set(v___x_246_, 3, v_options_241_);
v___x_247_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_247_, 0, v___x_246_);
lean_ctor_set(v___x_247_, 1, v_msgData_234_);
v_tag_248_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_248_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_){
_start:
{
lean_object* v_res_253_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1(v_msgData_249_, v___y_250_, v___y_251_);
v_res_253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_253_, 0, _res.v0);
}
lean_dec(v___y_251_);
lean_dec_ref(v___y_250_);
return v_res_253_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0___redArg(lean_object* v_msg_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
lean_object* v_ref_258_; lean_object* v___y_259_; uint8_t v___y_260_; lean_object* v___x_261_; uint8_t v_tag_262_; 
v_ref_258_ = lean_ctor_get(v___y_255_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1(v_msg_254_, v___y_255_, v___y_256_);
v___y_259_ = _res.v0;
v___y_260_ = _res.v1;
}
lean_inc(v_ref_258_);
v___x_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_261_, 0, v_ref_258_);
lean_ctor_set(v___x_261_, 1, v___y_259_);
v_tag_262_ = 1;
struct lean_results_1 _res = {v___x_261_, v_tag_262_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0___redArg___boxed(lean_object* v_msg_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0___redArg(v_msg_263_, v___y_264_, v___y_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0___redArg(lean_object* v_ref_268_, lean_object* v_msg_269_, lean_object* v___y_270_, lean_object* v___y_271_){
_start:
{
lean_object* v_toCold_273_; lean_object* v_currRecDepth_274_; lean_object* v_ref_275_; uint16_t v_optionFlags_276_; uint8_t v_suppressElabErrors_277_; uint8_t v_checkDeprecated_278_; uint8_t v_isRecordingDeps_279_; lean_object* v_ref_280_; lean_object* v___x_281_; lean_object* v___y_282_; uint8_t v___y_283_; 
v_toCold_273_ = lean_ctor_get(v___y_270_, 0);
v_currRecDepth_274_ = lean_ctor_get(v___y_270_, 1);
v_ref_275_ = lean_ctor_get(v___y_270_, 2);
v_optionFlags_276_ = lean_ctor_get_uint16(v___y_270_, sizeof(void*)*3);
v_suppressElabErrors_277_ = lean_ctor_get_uint8(v___y_270_, sizeof(void*)*3 + 2);
v_checkDeprecated_278_ = lean_ctor_get_uint8(v___y_270_, sizeof(void*)*3 + 3);
v_isRecordingDeps_279_ = lean_ctor_get_uint8(v___y_270_, sizeof(void*)*3 + 4);
v_ref_280_ = l_Lean_replaceRef(v_ref_268_, v_ref_275_);
lean_inc(v_currRecDepth_274_);
lean_inc_ref(v_toCold_273_);
v___x_281_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_281_, 0, v_toCold_273_);
lean_ctor_set(v___x_281_, 1, v_currRecDepth_274_);
lean_ctor_set(v___x_281_, 2, v_ref_280_);
lean_ctor_set_uint16(v___x_281_, sizeof(void*)*3, v_optionFlags_276_);
lean_ctor_set_uint8(v___x_281_, sizeof(void*)*3 + 2, v_suppressElabErrors_277_);
lean_ctor_set_uint8(v___x_281_, sizeof(void*)*3 + 3, v_checkDeprecated_278_);
lean_ctor_set_uint8(v___x_281_, sizeof(void*)*3 + 4, v_isRecordingDeps_279_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0___redArg(v_msg_269_, v___x_281_, v___y_271_);
v___y_282_ = _res.v0;
v___y_283_ = _res.v1;
}
lean_dec_ref_known(v___x_281_, 3);
struct lean_results_1 _res = {v___y_282_, v___y_283_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0___redArg___boxed(lean_object* v_ref_284_, lean_object* v_msg_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0___redArg(v_ref_284_, v_msg_285_, v___y_286_, v___y_287_);
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
lean_dec(v___y_287_);
lean_dec_ref(v___y_286_);
lean_dec(v_ref_284_);
return v_res_289_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__1(void){
_start:
{
lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_291_ = ((lean_object*)(l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__0));
v___x_292_ = l_Lean_stringToMessageData(v___x_291_);
return v___x_292_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__3(void){
_start:
{
lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_294_ = ((lean_object*)(l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__2));
v___x_295_ = l_Lean_stringToMessageData(v___x_294_);
return v___x_295_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__5(void){
_start:
{
lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_297_ = ((lean_object*)(l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__4));
v___x_298_ = l_Lean_stringToMessageData(v___x_297_);
return v___x_298_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__9(void){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_302_ = ((lean_object*)(l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__8));
v___x_303_ = l_Lean_stringToMessageData(v___x_302_);
return v___x_303_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__16(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_319_ = ((lean_object*)(l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__15));
v___x_320_ = l_Lean_stringToMessageData(v___x_319_);
return v___x_320_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__17(void){
_start:
{
lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_321_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__2));
v___x_322_ = l_Lean_stringToMessageData(v___x_321_);
return v___x_322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_decodeCharacterReferenceAt(lean_object* v_s_323_, lean_object* v_i_324_, lean_object* v_refAt_325_, lean_object* v_a_326_, lean_object* v_a_327_){
_start:
{
lean_object* v___y_330_; lean_object* v___y_331_; lean_object* v___y_332_; lean_object* v___y_333_; lean_object* v_j_347_; uint32_t v___x_348_; uint32_t v___x_349_; uint8_t v___x_350_; lean_object* v___y_352_; lean_object* v___y_353_; lean_object* v___y_354_; lean_object* v___y_364_; 
v_j_347_ = lean_string_utf8_next(v_s_323_, v_i_324_);
v___x_348_ = lean_string_utf8_get(v_s_323_, v_j_347_);
v___x_349_ = 35;
v___x_350_ = lean_uint32_dec_eq(v___x_348_, v___x_349_);
if (v___x_350_ == 0)
{
lean_inc(v_j_347_);
v___y_364_ = v_j_347_;
goto v___jp_363_;
}
else
{
lean_object* v___x_388_; 
v___x_388_ = lean_string_utf8_next(v_s_323_, v_j_347_);
v___y_364_ = v___x_388_;
goto v___jp_363_;
}
v___jp_329_:
{
lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___y_345_; uint8_t v___y_346_; 
lean_inc(v___y_330_);
lean_inc(v_i_324_);
v___x_334_ = lean_apply_2(v_refAt_325_, v_i_324_, v___y_330_);
v___x_335_ = lean_obj_once(&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__1, &l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__1_once, _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__1);
lean_inc_ref(v___y_333_);
v___x_336_ = l_Lean_stringToMessageData(v___y_333_);
v___x_337_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_337_, 0, v___x_335_);
lean_ctor_set(v___x_337_, 1, v___x_336_);
v___x_338_ = lean_obj_once(&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__3, &l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__3_once, _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__3);
v___x_339_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_339_, 0, v___x_337_);
lean_ctor_set(v___x_339_, 1, v___x_338_);
v___x_340_ = lean_string_utf8_extract(v_s_323_, v_i_324_, v___y_330_);
lean_dec(v___y_330_);
lean_dec(v_i_324_);
v___x_341_ = l_Lean_stringToMessageData(v___x_340_);
v___x_342_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_342_, 0, v___x_339_);
lean_ctor_set(v___x_342_, 1, v___x_341_);
v___x_343_ = lean_obj_once(&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__5, &l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__5_once, _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__5);
v___x_344_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_344_, 0, v___x_342_);
lean_ctor_set(v___x_344_, 1, v___x_343_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0___redArg(v___x_334_, v___x_344_, v___y_332_, v___y_331_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
lean_dec(v___x_334_);
struct lean_results_1 _res = {v___y_345_, v___y_346_};
return _res;
}
v___jp_351_:
{
lean_object* v_refEnd_355_; lean_object* v___x_356_; lean_object* v___x_357_; 
v_refEnd_355_ = lean_string_utf8_next(v_s_323_, v___y_352_);
v___x_356_ = lean_string_utf8_extract(v_s_323_, v_j_347_, v___y_352_);
lean_dec(v___y_352_);
lean_dec(v_j_347_);
v___x_357_ = l_Lean_Html_characterReference_x3f(v___x_356_);
if (!lean_is_scalar(v___x_357_))
{
lean_object* v_val_360_; lean_object* v___x_361_; uint8_t v_tag_362_; 
lean_dec_ref(v_refAt_325_);
lean_dec(v_i_324_);
v_val_360_ = lean_ctor_get(v___x_357_, 0);
lean_inc(v_val_360_);
lean_dec_ref_known(v___x_357_, 1);
v___x_361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_361_, 0, v_val_360_);
lean_ctor_set(v___x_361_, 1, v_refEnd_355_);
v_tag_362_ = 0;
struct lean_results_1 _res = {v___x_361_, v_tag_362_};
return _res;
}
else
{
if (v___x_350_ == 0)
{
lean_object* v___x_358_; 
v___x_358_ = ((lean_object*)(l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__6));
v___y_330_ = v_refEnd_355_;
v___y_331_ = v___y_354_;
v___y_332_ = v___y_353_;
v___y_333_ = v___x_358_;
goto v___jp_329_;
}
else
{
lean_object* v___x_359_; 
v___x_359_ = ((lean_object*)(l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__7));
v___y_330_ = v_refEnd_355_;
v___y_331_ = v___y_354_;
v___y_332_ = v___y_353_;
v___y_333_ = v___x_359_;
goto v___jp_329_;
}
}
}
v___jp_363_:
{
lean_object* v_bodyEnd_365_; uint32_t v___x_366_; uint32_t v___x_367_; uint8_t v___x_368_; 
v_bodyEnd_365_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferenceAt_skipAlphanum(v_s_323_, v___y_364_);
v___x_366_ = lean_string_utf8_get(v_s_323_, v_bodyEnd_365_);
v___x_367_ = 59;
v___x_368_ = lean_uint32_dec_eq(v___x_366_, v___x_367_);
if (v___x_368_ == 0)
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___y_374_; uint8_t v___y_375_; 
v___x_369_ = lean_obj_once(&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__9, &l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__9_once, _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__9);
v___x_370_ = lean_box(0);
v___x_371_ = ((lean_object*)(l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__14));
lean_inc_ref(v_refAt_325_);
lean_inc(v_i_324_);
v___x_372_ = lean_apply_2(v_refAt_325_, v_i_324_, v_j_347_);
v___x_373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
{
struct lean_results_1 _res = l_Lean_MessageData_hint(v___x_369_, v___x_371_, v___x_373_, v___x_370_, v___x_368_, v_a_326_, v_a_327_);
v___y_374_ = _res.v0;
v___y_375_ = _res.v1;
}
if (v___y_375_ == 0)
{
lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___y_384_; uint8_t v___y_385_; uint8_t v_tag_386_; 
lean_inc(v_bodyEnd_365_);
lean_inc(v_i_324_);
v___x_376_ = lean_apply_2(v_refAt_325_, v_i_324_, v_bodyEnd_365_);
v___x_377_ = lean_obj_once(&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__16, &l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__16_once, _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__16);
v___x_378_ = lean_string_utf8_extract(v_s_323_, v_i_324_, v_bodyEnd_365_);
lean_dec(v_bodyEnd_365_);
lean_dec(v_i_324_);
v___x_379_ = l_Lean_stringToMessageData(v___x_378_);
v___x_380_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_380_, 0, v___x_377_);
lean_ctor_set(v___x_380_, 1, v___x_379_);
v___x_381_ = lean_obj_once(&l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__17, &l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__17_once, _init_l_Lean_Html_Syntax_decodeCharacterReferenceAt___closed__17);
v___x_382_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_382_, 0, v___x_380_);
lean_ctor_set(v___x_382_, 1, v___x_381_);
v___x_383_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_382_);
lean_ctor_set(v___x_383_, 1, v___y_374_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0___redArg(v___x_376_, v___x_383_, v_a_326_, v_a_327_);
v___y_384_ = _res.v0;
v___y_385_ = _res.v1;
}
lean_dec(v___x_376_);
v_tag_386_ = 1;
struct lean_results_1 _res = {v___y_384_, v_tag_386_};
return _res;
}
else
{
uint8_t v_tag_387_; 
lean_dec(v_bodyEnd_365_);
lean_dec_ref(v_refAt_325_);
lean_dec(v_i_324_);
v_tag_387_ = 1;
struct lean_results_1 _res = {v___y_374_, v_tag_387_};
return _res;
}
}
else
{
v___y_352_ = v_bodyEnd_365_;
v___y_353_ = v_a_326_;
v___y_354_ = v_a_327_;
goto v___jp_351_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_decodeCharacterReferenceAt___boxed(lean_object* v_s_389_, lean_object* v_i_390_, lean_object* v_refAt_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_){
_start:
{
lean_object* v_res_395_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_decodeCharacterReferenceAt(v_s_389_, v_i_390_, v_refAt_391_, v_a_392_, v_a_393_);
v_res_395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_395_, 0, _res.v0);
}
lean_dec(v_a_393_);
lean_dec_ref(v_a_392_);
lean_dec_ref(v_s_389_);
return v_res_395_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0(lean_object* v_00_u03b1_396_, lean_object* v_ref_397_, lean_object* v_msg_398_, lean_object* v___y_399_, lean_object* v___y_400_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0___redArg(v_ref_397_, v_msg_398_, v___y_399_, v___y_400_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0___boxed(lean_object* v_00_u03b1_404_, lean_object* v_ref_405_, lean_object* v_msg_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_){
_start:
{
lean_object* v_res_410_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0(v_00_u03b1_404_, v_ref_405_, v_msg_406_, v___y_407_, v___y_408_);
v_res_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_410_, 0, _res.v0);
}
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v_ref_405_);
return v_res_410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0(lean_object* v_00_u03b1_411_, lean_object* v_msg_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0___redArg(v_msg_412_, v___y_413_, v___y_414_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0___boxed(lean_object* v_00_u03b1_418_, lean_object* v_msg_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_){
_start:
{
lean_object* v_res_423_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0(v_00_u03b1_418_, v_msg_419_, v___y_420_, v___y_421_);
v_res_423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_423_, 0, _res.v0);
}
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go___lam__0(lean_object* v_ref_424_, lean_object* v_s_425_, lean_object* v_e_426_){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_427_ = lean_unsigned_to_nat(1u);
v___x_428_ = lean_nat_add(v_s_425_, v___x_427_);
v___x_429_ = lean_nat_add(v_e_426_, v___x_427_);
v___x_430_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_subsyntaxNodeAtom(v_ref_424_, v___x_428_, v___x_429_);
lean_dec(v___x_429_);
lean_dec(v___x_428_);
return v___x_430_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go___lam__0___boxed(lean_object* v_ref_431_, lean_object* v_s_432_, lean_object* v_e_433_){
_start:
{
lean_object* v_res_434_; 
v_res_434_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go___lam__0(v_ref_431_, v_s_432_, v_e_433_);
lean_dec(v_e_433_);
lean_dec(v_s_432_);
lean_dec(v_ref_431_);
return v_res_434_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go(lean_object* v_ref_435_, lean_object* v_s_436_, lean_object* v_i_437_, lean_object* v_out_438_, lean_object* v_a_439_, lean_object* v_a_440_){
_start:
{
uint8_t v___x_442_; 
v___x_442_ = lean_string_utf8_at_end(v_s_436_, v_i_437_);
if (v___x_442_ == 0)
{
uint32_t v_c_443_; uint32_t v___x_444_; uint8_t v___x_445_; 
v_c_443_ = lean_string_utf8_get_fast(v_s_436_, v_i_437_);
v___x_444_ = 38;
v___x_445_ = lean_uint32_dec_eq(v_c_443_, v___x_444_);
if (v___x_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_446_ = lean_string_utf8_next_fast(v_s_436_, v_i_437_);
lean_dec(v_i_437_);
v___x_447_ = lean_string_push(v_out_438_, v_c_443_);
v_i_437_ = v___x_446_;
v_out_438_ = v___x_447_;
goto _start;
}
else
{
lean_object* v___f_450_; lean_object* v___y_451_; uint8_t v___y_452_; 
lean_inc(v_ref_435_);
v___f_450_ = lean_alloc_closure((void*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go___lam__0___boxed), 3, 1);
lean_closure_set(v___f_450_, 0, v_ref_435_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_decodeCharacterReferenceAt(v_s_436_, v_i_437_, v___f_450_, v_a_439_, v_a_440_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
lean_object* v_fst_453_; lean_object* v_snd_454_; lean_object* v___x_455_; 
v_fst_453_ = lean_ctor_get(v___y_451_, 0);
lean_inc(v_fst_453_);
v_snd_454_ = lean_ctor_get(v___y_451_, 1);
lean_inc(v_snd_454_);
lean_dec(v___y_451_);
v___x_455_ = lean_string_append(v_out_438_, v_fst_453_);
lean_dec(v_fst_453_);
v_i_437_ = v_snd_454_;
v_out_438_ = v___x_455_;
goto _start;
}
else
{
uint8_t v_tag_458_; 
lean_dec_ref(v_out_438_);
lean_dec(v_ref_435_);
v_tag_458_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_458_};
return _res;
}
}
}
else
{
uint8_t v_tag_459_; 
lean_dec(v_i_437_);
lean_dec(v_ref_435_);
v_tag_459_ = 0;
struct lean_results_1 _res = {v_out_438_, v_tag_459_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go___boxed(lean_object* v_ref_460_, lean_object* v_s_461_, lean_object* v_i_462_, lean_object* v_out_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_){
_start:
{
lean_object* v_res_467_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go(v_ref_460_, v_s_461_, v_i_462_, v_out_463_, v_a_464_, v_a_465_);
v_res_467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_467_, 0, _res.v0);
}
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
lean_dec_ref(v_s_461_);
return v_res_467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_decodeCharacterReferences(lean_object* v_ref_468_, lean_object* v_a_469_, lean_object* v_a_470_){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___y_475_; uint8_t v___y_476_; 
v___x_472_ = l_Lean_TSyntax_getString(v_ref_468_);
v___x_473_ = lean_unsigned_to_nat(0u);
v___x_474_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__1));
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_decodeCharacterReferences_go(v_ref_468_, v___x_472_, v___x_473_, v___x_474_, v_a_469_, v_a_470_);
v___y_475_ = _res.v0;
v___y_476_ = _res.v1;
}
lean_dec_ref(v___x_472_);
struct lean_results_1 _res = {v___y_475_, v___y_476_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_decodeCharacterReferences___boxed(lean_object* v_ref_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_){
_start:
{
lean_object* v_res_481_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_decodeCharacterReferences(v_ref_477_, v_a_478_, v_a_479_);
v_res_481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_481_, 0, _res.v0);
}
lean_dec(v_a_479_);
lean_dec_ref(v_a_478_);
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol___lam__0(lean_object* v_sym_482_, lean_object* v_expected_483_, lean_object* v_c_484_, lean_object* v_s_485_){
_start:
{
lean_object* v_toInputContext_486_; lean_object* v_pos_487_; lean_object* v_inputString_488_; lean_object* v_endPos_489_; lean_object* v___x_502_; lean_object* v_j_503_; uint8_t v___x_504_; 
v_toInputContext_486_ = lean_ctor_get(v_c_484_, 0);
v_pos_487_ = lean_ctor_get(v_s_485_, 2);
v_inputString_488_ = lean_ctor_get(v_toInputContext_486_, 0);
v_endPos_489_ = lean_ctor_get(v_toInputContext_486_, 3);
v___x_502_ = lean_string_utf8_byte_size(v_sym_482_);
v_j_503_ = lean_nat_add(v_pos_487_, v___x_502_);
v___x_504_ = lean_nat_dec_le(v_j_503_, v_endPos_489_);
if (v___x_504_ == 0)
{
lean_dec(v_j_503_);
goto v___jp_490_;
}
else
{
lean_object* v___x_505_; uint8_t v___x_506_; 
v___x_505_ = lean_string_utf8_extract(v_inputString_488_, v_pos_487_, v_j_503_);
v___x_506_ = lean_string_dec_eq(v___x_505_, v_sym_482_);
lean_dec_ref(v___x_505_);
if (v___x_506_ == 0)
{
lean_dec(v_j_503_);
goto v___jp_490_;
}
else
{
lean_object* v___x_507_; 
lean_dec(v_expected_483_);
v___x_507_ = l_Lean_Parser_ParserState_setPos(v_s_485_, v_j_503_);
return v___x_507_;
}
}
v___jp_490_:
{
uint8_t v___x_491_; 
v___x_491_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_486_, v_pos_487_);
if (v___x_491_ == 0)
{
uint8_t v___x_492_; lean_object* v___x_493_; uint32_t v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_492_ = 1;
v___x_493_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__0));
v___x_494_ = lean_string_utf8_get_fast(v_inputString_488_, v_pos_487_);
v___x_495_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__1));
v___x_496_ = lean_string_push(v___x_495_, v___x_494_);
v___x_497_ = lean_string_append(v___x_493_, v___x_496_);
lean_dec_ref(v___x_496_);
v___x_498_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__2));
v___x_499_ = lean_string_append(v___x_497_, v___x_498_);
v___x_500_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_485_, v___x_499_, v_expected_483_, v___x_492_);
return v___x_500_;
}
else
{
lean_object* v___x_501_; 
v___x_501_ = l_Lean_Parser_ParserState_mkEOIError(v_s_485_, v_expected_483_);
return v___x_501_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol___lam__0___boxed(lean_object* v_sym_508_, lean_object* v_expected_509_, lean_object* v_c_510_, lean_object* v_s_511_){
_start:
{
lean_object* v_res_512_; 
v_res_512_ = l_Lean_Html_Syntax_rawSymbol___lam__0(v_sym_508_, v_expected_509_, v_c_510_, v_s_511_);
lean_dec_ref(v_c_510_);
lean_dec_ref(v_sym_508_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol(lean_object* v_sym_513_, uint8_t v_trailingWs_514_, lean_object* v_expected_515_){
_start:
{
lean_object* v___f_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
v___f_516_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_rawSymbol___lam__0___boxed), 4, 2);
lean_closure_set(v___f_516_, 0, v_sym_513_);
lean_closure_set(v___f_516_, 1, v_expected_515_);
v___x_517_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__2));
v___x_518_ = lean_box(v_trailingWs_514_);
v___x_519_ = lean_alloc_closure((void*)(l_Lean_Parser_rawFn___boxed), 4, 2);
lean_closure_set(v___x_519_, 0, v___f_516_);
lean_closure_set(v___x_519_, 1, v___x_518_);
v___x_520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_517_);
lean_ctor_set(v___x_520_, 1, v___x_519_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol___boxed(lean_object* v_sym_521_, lean_object* v_trailingWs_522_, lean_object* v_expected_523_){
_start:
{
uint8_t v_trailingWs_boxed_524_; lean_object* v_res_525_; 
v_trailingWs_boxed_524_ = lean_unbox(v_trailingWs_522_);
v_res_525_ = l_Lean_Html_Syntax_rawSymbol(v_sym_521_, v_trailingWs_boxed_524_, v_expected_523_);
return v_res_525_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_rawSymbol_parenthesizer___redArg(lean_object* v_sym_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_symbolNoAntiquot_parenthesizer___redArg(v_sym_526_, v_a_527_, v_a_528_, v_a_529_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol_parenthesizer___redArg___boxed(lean_object* v_sym_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_){
_start:
{
lean_object* v_res_538_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_rawSymbol_parenthesizer___redArg(v_sym_533_, v_a_534_, v_a_535_, v_a_536_);
v_res_538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_538_, 0, _res.v0);
}
lean_dec(v_a_536_);
lean_dec_ref(v_a_535_);
lean_dec(v_a_534_);
return v_res_538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_rawSymbol_parenthesizer(lean_object* v_sym_539_, uint8_t v_x_540_, lean_object* v_x_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_symbolNoAntiquot_parenthesizer___redArg(v_sym_539_, v_a_543_, v_a_544_, v_a_545_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol_parenthesizer___boxed(lean_object* v_sym_549_, lean_object* v_x_550_, lean_object* v_x_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_){
_start:
{
uint8_t v_x_23__boxed_557_; lean_object* v_res_558_; 
v_x_23__boxed_557_ = lean_unbox(v_x_550_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_rawSymbol_parenthesizer(v_sym_549_, v_x_23__boxed_557_, v_x_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_);
v_res_558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_558_, 0, _res.v0);
}
lean_dec(v_a_555_);
lean_dec_ref(v_a_554_);
lean_dec(v_a_553_);
lean_dec_ref(v_a_552_);
lean_dec(v_x_551_);
return v_res_558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_rawSymbol_formatter___redArg(lean_object* v_sym_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_){
_start:
{
lean_object* v___y_565_; uint8_t v___y_566_; 
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_Formatter_resetLeadWord___redArg(v_a_561_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
lean_dec(v___y_565_);
return l_Lean_PrettyPrinter_Formatter_symbolNoAntiquot_formatter(v_sym_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
}
else
{
lean_dec_ref(v_sym_559_);
struct lean_results_1 _res = {v___y_565_, v___y_566_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol_formatter___redArg___boxed(lean_object* v_sym_569_, lean_object* v_a_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_){
_start:
{
lean_object* v_res_575_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_rawSymbol_formatter___redArg(v_sym_569_, v_a_570_, v_a_571_, v_a_572_, v_a_573_);
v_res_575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_575_, 0, _res.v0);
}
lean_dec(v_a_573_);
lean_dec_ref(v_a_572_);
lean_dec(v_a_571_);
lean_dec_ref(v_a_570_);
return v_res_575_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_rawSymbol_formatter(lean_object* v_sym_576_, uint8_t v_x_577_, lean_object* v_x_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_){
_start:
{
return l_Lean_Html_Syntax_rawSymbol_formatter___redArg(v_sym_576_, v_a_579_, v_a_580_, v_a_581_, v_a_582_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_rawSymbol_formatter___boxed(lean_object* v_sym_586_, lean_object* v_x_587_, lean_object* v_x_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_){
_start:
{
uint8_t v_x_120__boxed_594_; lean_object* v_res_595_; 
v_x_120__boxed_594_ = lean_unbox(v_x_587_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_rawSymbol_formatter(v_sym_586_, v_x_120__boxed_594_, v_x_588_, v_a_589_, v_a_590_, v_a_591_, v_a_592_);
v_res_595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_595_, 0, _res.v0);
}
lean_dec(v_a_592_);
lean_dec_ref(v_a_591_);
lean_dec(v_a_590_);
lean_dec_ref(v_a_589_);
lean_dec(v_x_588_);
return v_res_595_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpWith_formatter(lean_object* v_kind_603_, lean_object* v_openSym_604_, uint8_t v_trailingWs_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_){
_start:
{
uint8_t v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_611_ = 1;
v___x_612_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__2));
v___x_613_ = lean_string_append(v___x_612_, v_openSym_604_);
v___x_614_ = lean_string_append(v___x_613_, v___x_612_);
v___x_615_ = lean_box(0);
v___x_616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_616_, 0, v___x_614_);
lean_ctor_set(v___x_616_, 1, v___x_615_);
v___x_617_ = lean_box(v___x_611_);
v___x_618_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_rawSymbol_formatter___boxed), 8, 3);
lean_closure_set(v___x_618_, 0, v_openSym_604_);
lean_closure_set(v___x_618_, 1, v___x_617_);
lean_closure_set(v___x_618_, 2, v___x_616_);
v___x_619_ = ((lean_object*)(l_Lean_Html_Syntax_interpWith_formatter___closed__0));
v___x_620_ = ((lean_object*)(l_Lean_Html_Syntax_interpWith_formatter___closed__1));
v___x_621_ = ((lean_object*)(l_Lean_Html_Syntax_interpWith_formatter___closed__3));
v___x_622_ = lean_box(v_trailingWs_605_);
v___x_623_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_rawSymbol_formatter___boxed), 8, 3);
lean_closure_set(v___x_623_, 0, v___x_620_);
lean_closure_set(v___x_623_, 1, v___x_622_);
lean_closure_set(v___x_623_, 2, v___x_621_);
v___x_624_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_624_, 0, v___x_619_);
lean_closure_set(v___x_624_, 1, v___x_623_);
v___x_625_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_625_, 0, v___x_618_);
lean_closure_set(v___x_625_, 1, v___x_624_);
return l_Lean_PrettyPrinter_Formatter_node_formatter(v_kind_603_, v___x_625_, v_a_606_, v_a_607_, v_a_608_, v_a_609_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith_formatter___boxed(lean_object* v_kind_628_, lean_object* v_openSym_629_, lean_object* v_trailingWs_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_){
_start:
{
uint8_t v_trailingWs_boxed_636_; lean_object* v_res_637_; 
v_trailingWs_boxed_636_ = lean_unbox(v_trailingWs_630_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_interpWith_formatter(v_kind_628_, v_openSym_629_, v_trailingWs_boxed_636_, v_a_631_, v_a_632_, v_a_633_, v_a_634_);
v_res_637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_637_, 0, _res.v0);
}
lean_dec(v_a_634_);
lean_dec_ref(v_a_633_);
lean_dec(v_a_632_);
lean_dec_ref(v_a_631_);
return v_res_637_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__0(lean_object* v_openSym_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_symbolNoAntiquot_parenthesizer___redArg(v_openSym_638_, v___y_640_, v___y_641_, v___y_642_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__0___boxed(lean_object* v_openSym_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_res_652_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__0(v_openSym_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
v_res_652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_652_, 0, _res.v0);
}
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
return v_res_652_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1(lean_object* v___x_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_symbolNoAntiquot_parenthesizer___redArg(v___x_653_, v___y_655_, v___y_656_, v___y_657_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1___boxed(lean_object* v___x_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_){
_start:
{
lean_object* v_res_667_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__1(v___x_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_);
v_res_667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_667_, 0, _res.v0);
}
lean_dec(v___y_665_);
lean_dec_ref(v___y_664_);
lean_dec(v___y_663_);
lean_dec_ref(v___y_662_);
return v_res_667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpWith_parenthesizer___redArg(lean_object* v_kind_675_, lean_object* v_openSym_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_){
_start:
{
lean_object* v___f_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___f_682_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_682_, 0, v_openSym_676_);
v___x_683_ = ((lean_object*)(l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___closed__2));
v___x_684_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed), 7, 2);
lean_closure_set(v___x_684_, 0, v___f_682_);
lean_closure_set(v___x_684_, 1, v___x_683_);
return l_Lean_PrettyPrinter_Parenthesizer_node_parenthesizer(v_kind_675_, v___x_684_, v_a_677_, v_a_678_, v_a_679_, v_a_680_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith_parenthesizer___redArg___boxed(lean_object* v_kind_687_, lean_object* v_openSym_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_){
_start:
{
lean_object* v_res_694_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_interpWith_parenthesizer___redArg(v_kind_687_, v_openSym_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_);
v_res_694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_694_, 0, _res.v0);
}
lean_dec(v_a_692_);
lean_dec_ref(v_a_691_);
lean_dec(v_a_690_);
lean_dec_ref(v_a_689_);
return v_res_694_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpWith_parenthesizer(lean_object* v_kind_695_, lean_object* v_openSym_696_, uint8_t v_trailingWs_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_){
_start:
{
return l_Lean_Html_Syntax_interpWith_parenthesizer___redArg(v_kind_695_, v_openSym_696_, v_a_698_, v_a_699_, v_a_700_, v_a_701_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith_parenthesizer___boxed(lean_object* v_kind_705_, lean_object* v_openSym_706_, lean_object* v_trailingWs_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_){
_start:
{
uint8_t v_trailingWs_boxed_713_; lean_object* v_res_714_; 
v_trailingWs_boxed_713_ = lean_unbox(v_trailingWs_707_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_interpWith_parenthesizer(v_kind_705_, v_openSym_706_, v_trailingWs_boxed_713_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v_res_714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_714_, 0, _res.v0);
}
lean_dec(v_a_711_);
lean_dec_ref(v_a_710_);
lean_dec(v_a_709_);
lean_dec_ref(v_a_708_);
return v_res_714_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_interpWith___closed__0(void){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_715_ = lean_unsigned_to_nat(0u);
v___x_716_ = l_Lean_Parser_termParser(v___x_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith(lean_object* v_kind_717_, lean_object* v_openSym_718_, uint8_t v_trailingWs_719_){
_start:
{
uint8_t v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_720_ = 1;
v___x_721_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_satisfyCharFn___closed__2));
v___x_722_ = lean_string_append(v___x_721_, v_openSym_718_);
v___x_723_ = lean_string_append(v___x_722_, v___x_721_);
v___x_724_ = lean_box(0);
v___x_725_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_725_, 0, v___x_723_);
lean_ctor_set(v___x_725_, 1, v___x_724_);
v___x_726_ = l_Lean_Html_Syntax_rawSymbol(v_openSym_718_, v___x_720_, v___x_725_);
v___x_727_ = lean_obj_once(&l_Lean_Html_Syntax_interpWith___closed__0, &l_Lean_Html_Syntax_interpWith___closed__0_once, _init_l_Lean_Html_Syntax_interpWith___closed__0);
v___x_728_ = ((lean_object*)(l_Lean_Html_Syntax_interpWith_formatter___closed__1));
v___x_729_ = ((lean_object*)(l_Lean_Html_Syntax_interpWith_formatter___closed__3));
v___x_730_ = l_Lean_Html_Syntax_rawSymbol(v___x_728_, v_trailingWs_719_, v___x_729_);
v___x_731_ = l_Lean_Parser_andthen(v___x_727_, v___x_730_);
v___x_732_ = l_Lean_Parser_andthen(v___x_726_, v___x_731_);
v___x_733_ = l_Lean_Parser_node(v_kind_717_, v___x_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpWith___boxed(lean_object* v_kind_734_, lean_object* v_openSym_735_, lean_object* v_trailingWs_736_){
_start:
{
uint8_t v_trailingWs_boxed_737_; lean_object* v_res_738_; 
v_trailingWs_boxed_737_ = lean_unbox(v_trailingWs_736_);
v_res_738_ = l_Lean_Html_Syntax_interpWith(v_kind_734_, v_openSym_735_, v_trailingWs_boxed_737_);
return v_res_738_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interp_formatter(uint8_t v_trailingWs_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_){
_start:
{
lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_755_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__4));
v___x_756_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__5));
return l_Lean_Html_Syntax_interpWith_formatter(v___x_755_, v___x_756_, v_trailingWs_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interp_formatter___boxed(lean_object* v_trailingWs_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_){
_start:
{
uint8_t v_trailingWs_boxed_765_; lean_object* v_res_766_; 
v_trailingWs_boxed_765_ = lean_unbox(v_trailingWs_759_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_interp_formatter(v_trailingWs_boxed_765_, v_a_760_, v_a_761_, v_a_762_, v_a_763_);
v_res_766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_766_, 0, _res.v0);
}
lean_dec(v_a_763_);
lean_dec_ref(v_a_762_);
lean_dec(v_a_761_);
lean_dec_ref(v_a_760_);
return v_res_766_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interp_parenthesizer___redArg(lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_){
_start:
{
lean_object* v___x_772_; lean_object* v___x_773_; 
v___x_772_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__4));
v___x_773_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__5));
return l_Lean_Html_Syntax_interpWith_parenthesizer___redArg(v___x_772_, v___x_773_, v_a_767_, v_a_768_, v_a_769_, v_a_770_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interp_parenthesizer___redArg___boxed(lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_){
_start:
{
lean_object* v_res_781_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_interp_parenthesizer___redArg(v_a_776_, v_a_777_, v_a_778_, v_a_779_);
v_res_781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_781_, 0, _res.v0);
}
lean_dec(v_a_779_);
lean_dec_ref(v_a_778_);
lean_dec(v_a_777_);
lean_dec_ref(v_a_776_);
return v_res_781_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interp_parenthesizer(uint8_t v_trailingWs_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_){
_start:
{
return l_Lean_Html_Syntax_interp_parenthesizer___redArg(v_a_783_, v_a_784_, v_a_785_, v_a_786_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interp_parenthesizer___boxed(lean_object* v_trailingWs_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_){
_start:
{
uint8_t v_trailingWs_boxed_796_; lean_object* v_res_797_; 
v_trailingWs_boxed_796_ = lean_unbox(v_trailingWs_790_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_interp_parenthesizer(v_trailingWs_boxed_796_, v_a_791_, v_a_792_, v_a_793_, v_a_794_);
v_res_797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_797_, 0, _res.v0);
}
lean_dec(v_a_794_);
lean_dec_ref(v_a_793_);
lean_dec(v_a_792_);
lean_dec_ref(v_a_791_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interp(uint8_t v_trailingWs_798_){
_start:
{
lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; 
v___x_799_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__4));
v___x_800_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__5));
v___x_801_ = l_Lean_Html_Syntax_interpWith(v___x_799_, v___x_800_, v_trailingWs_798_);
return v___x_801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interp___boxed(lean_object* v_trailingWs_802_){
_start:
{
uint8_t v_trailingWs_boxed_803_; lean_object* v_res_804_; 
v_trailingWs_boxed_803_ = lean_unbox(v_trailingWs_802_);
v_res_804_ = l_Lean_Html_Syntax_interp(v_trailingWs_boxed_803_);
return v_res_804_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpMany_formatter(uint8_t v_trailingWs_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_){
_start:
{
lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_818_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__1));
v___x_819_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__2));
return l_Lean_Html_Syntax_interpWith_formatter(v___x_818_, v___x_819_, v_trailingWs_812_, v_a_813_, v_a_814_, v_a_815_, v_a_816_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpMany_formatter___boxed(lean_object* v_trailingWs_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_){
_start:
{
uint8_t v_trailingWs_boxed_828_; lean_object* v_res_829_; 
v_trailingWs_boxed_828_ = lean_unbox(v_trailingWs_822_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_interpMany_formatter(v_trailingWs_boxed_828_, v_a_823_, v_a_824_, v_a_825_, v_a_826_);
v_res_829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_829_, 0, _res.v0);
}
lean_dec(v_a_826_);
lean_dec_ref(v_a_825_);
lean_dec(v_a_824_);
lean_dec_ref(v_a_823_);
return v_res_829_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpMany_parenthesizer___redArg(lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_){
_start:
{
lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_835_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__1));
v___x_836_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__2));
return l_Lean_Html_Syntax_interpWith_parenthesizer___redArg(v___x_835_, v___x_836_, v_a_830_, v_a_831_, v_a_832_, v_a_833_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpMany_parenthesizer___redArg___boxed(lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_){
_start:
{
lean_object* v_res_844_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_interpMany_parenthesizer___redArg(v_a_839_, v_a_840_, v_a_841_, v_a_842_);
v_res_844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_844_, 0, _res.v0);
}
lean_dec(v_a_842_);
lean_dec_ref(v_a_841_);
lean_dec(v_a_840_);
lean_dec_ref(v_a_839_);
return v_res_844_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_interpMany_parenthesizer(uint8_t v_trailingWs_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_){
_start:
{
return l_Lean_Html_Syntax_interpMany_parenthesizer___redArg(v_a_846_, v_a_847_, v_a_848_, v_a_849_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpMany_parenthesizer___boxed(lean_object* v_trailingWs_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_){
_start:
{
uint8_t v_trailingWs_boxed_859_; lean_object* v_res_860_; 
v_trailingWs_boxed_859_ = lean_unbox(v_trailingWs_853_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_interpMany_parenthesizer(v_trailingWs_boxed_859_, v_a_854_, v_a_855_, v_a_856_, v_a_857_);
v_res_860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_860_, 0, _res.v0);
}
lean_dec(v_a_857_);
lean_dec_ref(v_a_856_);
lean_dec(v_a_855_);
lean_dec_ref(v_a_854_);
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpMany(uint8_t v_trailingWs_861_){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_862_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__1));
v___x_863_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__2));
v___x_864_ = l_Lean_Html_Syntax_interpWith(v___x_862_, v___x_863_, v_trailingWs_861_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpMany___boxed(lean_object* v_trailingWs_865_){
_start:
{
uint8_t v_trailingWs_boxed_866_; lean_object* v_res_867_; 
v_trailingWs_boxed_866_ = lean_unbox(v_trailingWs_865_);
v_res_867_ = l_Lean_Html_Syntax_interpMany(v_trailingWs_boxed_866_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpKind(uint8_t v_isMany_868_){
_start:
{
if (v_isMany_868_ == 0)
{
lean_object* v___x_869_; 
v___x_869_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__4));
return v___x_869_;
}
else
{
lean_object* v___x_870_; 
v___x_870_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__1));
return v___x_870_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_interpKind___boxed(lean_object* v_isMany_871_){
_start:
{
uint8_t v_isMany_boxed_872_; lean_object* v_res_873_; 
v_isMany_boxed_872_ = lean_unbox(v_isMany_871_);
v_res_873_ = l_Lean_Html_Syntax_interpKind(v_isMany_boxed_872_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Html_Syntax_instReprInterpView_repr_spec__0(lean_object* v_a_874_){
_start:
{
lean_object* v___x_875_; 
v___x_875_ = lean_nat_to_int(v_a_874_);
return v___x_875_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; 
v___x_889_ = lean_unsigned_to_nat(13u);
v___x_890_ = lean_nat_to_int(v___x_889_);
return v___x_890_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_897_; lean_object* v___x_898_; 
v___x_897_ = lean_unsigned_to_nat(8u);
v___x_898_ = lean_nat_to_int(v___x_897_);
return v___x_898_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_902_ = lean_unsigned_to_nat(14u);
v___x_903_ = lean_nat_to_int(v___x_902_);
return v___x_903_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_905_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__0));
v___x_906_ = lean_string_length(v___x_905_);
return v___x_906_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_907_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__17, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__17_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__17);
v___x_908_ = lean_nat_to_int(v___x_907_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___redArg(lean_object* v_x_913_){
_start:
{
lean_object* v_openBrace_914_; lean_object* v_term_915_; lean_object* v_closeBrace_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; uint8_t v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; 
v_openBrace_914_ = lean_ctor_get(v_x_913_, 0);
lean_inc(v_openBrace_914_);
v_term_915_ = lean_ctor_get(v_x_913_, 1);
lean_inc(v_term_915_);
v_closeBrace_916_ = lean_ctor_get(v_x_913_, 2);
lean_inc(v_closeBrace_916_);
lean_dec_ref(v_x_913_);
v___x_917_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5));
v___x_918_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__6));
v___x_919_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__7, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__7_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__7);
v___x_920_ = lean_unsigned_to_nat(0u);
v___x_921_ = l_Lean_Syntax_instRepr_repr(v_openBrace_914_, v___x_920_);
v___x_922_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_922_, 0, v___x_919_);
lean_ctor_set(v___x_922_, 1, v___x_921_);
v___x_923_ = 0;
v___x_924_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_924_, 0, v___x_922_);
lean_ctor_set_uint8(v___x_924_, sizeof(void*)*1, v___x_923_);
v___x_925_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_925_, 0, v___x_918_);
lean_ctor_set(v___x_925_, 1, v___x_924_);
v___x_926_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__9));
v___x_927_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_927_, 0, v___x_925_);
lean_ctor_set(v___x_927_, 1, v___x_926_);
v___x_928_ = lean_box(1);
v___x_929_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_929_, 0, v___x_927_);
lean_ctor_set(v___x_929_, 1, v___x_928_);
v___x_930_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__11));
v___x_931_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_929_);
lean_ctor_set(v___x_931_, 1, v___x_930_);
v___x_932_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
lean_ctor_set(v___x_932_, 1, v___x_917_);
v___x_933_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12);
v___x_934_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_term_915_);
v___x_935_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_935_, 0, v___x_933_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v___x_936_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_936_, 0, v___x_935_);
lean_ctor_set_uint8(v___x_936_, sizeof(void*)*1, v___x_923_);
v___x_937_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_937_, 0, v___x_932_);
lean_ctor_set(v___x_937_, 1, v___x_936_);
v___x_938_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_938_, 0, v___x_937_);
lean_ctor_set(v___x_938_, 1, v___x_926_);
v___x_939_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_939_, 0, v___x_938_);
lean_ctor_set(v___x_939_, 1, v___x_928_);
v___x_940_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__14));
v___x_941_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_941_, 0, v___x_939_);
lean_ctor_set(v___x_941_, 1, v___x_940_);
v___x_942_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_942_, 0, v___x_941_);
lean_ctor_set(v___x_942_, 1, v___x_917_);
v___x_943_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__15, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__15_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__15);
v___x_944_ = l_Lean_Syntax_instRepr_repr(v_closeBrace_916_, v___x_920_);
v___x_945_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_945_, 0, v___x_943_);
lean_ctor_set(v___x_945_, 1, v___x_944_);
v___x_946_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_946_, 0, v___x_945_);
lean_ctor_set_uint8(v___x_946_, sizeof(void*)*1, v___x_923_);
v___x_947_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_947_, 0, v___x_942_);
lean_ctor_set(v___x_947_, 1, v___x_946_);
v___x_948_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18);
v___x_949_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__19));
v___x_950_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_950_, 0, v___x_949_);
lean_ctor_set(v___x_950_, 1, v___x_947_);
v___x_951_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__20));
v___x_952_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_952_, 0, v___x_950_);
lean_ctor_set(v___x_952_, 1, v___x_951_);
v___x_953_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_953_, 0, v___x_948_);
lean_ctor_set(v___x_953_, 1, v___x_952_);
v___x_954_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_954_, 0, v___x_953_);
lean_ctor_set_uint8(v___x_954_, sizeof(void*)*1, v___x_923_);
return v___x_954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprInterpView_repr(uint8_t v_isMany_955_, lean_object* v_x_956_, lean_object* v_prec_957_){
_start:
{
lean_object* v___x_958_; 
v___x_958_ = l_Lean_Html_Syntax_instReprInterpView_repr___redArg(v_x_956_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprInterpView_repr___boxed(lean_object* v_isMany_959_, lean_object* v_x_960_, lean_object* v_prec_961_){
_start:
{
uint8_t v_isMany_413__boxed_962_; lean_object* v_res_963_; 
v_isMany_413__boxed_962_ = lean_unbox(v_isMany_959_);
v_res_963_ = l_Lean_Html_Syntax_instReprInterpView_repr(v_isMany_413__boxed_962_, v_x_960_, v_prec_961_);
lean_dec(v_prec_961_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprInterpView(uint8_t v_isMany_964_){
_start:
{
lean_object* v___x_965_; lean_object* v___x_966_; 
v___x_965_ = lean_box(v_isMany_964_);
v___x_966_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_instReprInterpView_repr___boxed), 3, 1);
lean_closure_set(v___x_966_, 0, v___x_965_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprInterpView___boxed(lean_object* v_isMany_967_){
_start:
{
uint8_t v_isMany_5__boxed_968_; lean_object* v_res_969_; 
v_isMany_5__boxed_968_ = lean_unbox(v_isMany_967_);
v_res_969_ = l_Lean_Html_Syntax_instReprInterpView(v_isMany_5__boxed_968_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView_default___redArg(){
_start:
{
lean_object* v___x_973_; 
v___x_973_ = ((lean_object*)(l_Lean_Html_Syntax_instInhabitedInterpView_default___redArg___closed__0));
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView_default___redArg___boxed(lean_object* v___dummy_974_){
_start:
{
lean_object* v_res_975_; 
v_res_975_ = l_Lean_Html_Syntax_instInhabitedInterpView_default___redArg();
return v_res_975_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0(void){
_start:
{
lean_object* v___x_976_; 
v___x_976_ = l_Lean_Html_Syntax_instInhabitedInterpView_default___redArg();
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView_default(uint8_t v_isMany_977_){
_start:
{
lean_object* v___x_978_; 
v___x_978_ = lean_obj_once(&l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0, &l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0_once, _init_l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView_default___boxed(lean_object* v_isMany_979_){
_start:
{
uint8_t v_isMany_boxed_980_; lean_object* v_res_981_; 
v_isMany_boxed_980_ = lean_unbox(v_isMany_979_);
v_res_981_ = l_Lean_Html_Syntax_instInhabitedInterpView_default(v_isMany_boxed_980_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView___redArg(){
_start:
{
lean_object* v___x_983_; 
v___x_983_ = lean_obj_once(&l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0, &l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0_once, _init_l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0);
return v___x_983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView___redArg___boxed(lean_object* v___dummy_984_){
_start:
{
lean_object* v_res_985_; 
v_res_985_ = l_Lean_Html_Syntax_instInhabitedInterpView___redArg();
return v_res_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView(uint8_t v_a_986_){
_start:
{
lean_object* v___x_987_; 
v___x_987_ = lean_obj_once(&l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0, &l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0_once, _init_l_Lean_Html_Syntax_instInhabitedInterpView_default___closed__0);
return v___x_987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instInhabitedInterpView___boxed(lean_object* v_a_988_){
_start:
{
uint8_t v_a_13__boxed_989_; lean_object* v_res_990_; 
v_a_13__boxed_989_ = lean_unbox(v_a_988_);
v_res_990_ = l_Lean_Html_Syntax_instInhabitedInterpView(v_a_13__boxed_989_);
return v_res_990_;
}
}
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqInterpView_beq___redArg(lean_object* v_x_991_, lean_object* v_x_992_){
_start:
{
lean_object* v_openBrace_993_; lean_object* v_term_994_; lean_object* v_closeBrace_995_; lean_object* v_openBrace_996_; lean_object* v_term_997_; lean_object* v_closeBrace_998_; uint8_t v___x_999_; 
v_openBrace_993_ = lean_ctor_get(v_x_991_, 0);
v_term_994_ = lean_ctor_get(v_x_991_, 1);
v_closeBrace_995_ = lean_ctor_get(v_x_991_, 2);
v_openBrace_996_ = lean_ctor_get(v_x_992_, 0);
v_term_997_ = lean_ctor_get(v_x_992_, 1);
v_closeBrace_998_ = lean_ctor_get(v_x_992_, 2);
v___x_999_ = l_Lean_Syntax_structEq(v_openBrace_993_, v_openBrace_996_);
if (v___x_999_ == 0)
{
return v___x_999_;
}
else
{
uint8_t v___x_1000_; 
v___x_1000_ = l_Lean_Syntax_structEq(v_term_994_, v_term_997_);
if (v___x_1000_ == 0)
{
return v___x_1000_;
}
else
{
uint8_t v___x_1001_; 
v___x_1001_ = l_Lean_Syntax_structEq(v_closeBrace_995_, v_closeBrace_998_);
return v___x_1001_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqInterpView_beq___redArg___boxed(lean_object* v_x_1002_, lean_object* v_x_1003_){
_start:
{
uint8_t v_res_1004_; lean_object* v_r_1005_; 
v_res_1004_ = l_Lean_Html_Syntax_instBEqInterpView_beq___redArg(v_x_1002_, v_x_1003_);
lean_dec_ref(v_x_1003_);
lean_dec_ref(v_x_1002_);
v_r_1005_ = lean_box(v_res_1004_);
return v_r_1005_;
}
}
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqInterpView_beq(uint8_t v_isMany_1006_, lean_object* v_x_1007_, lean_object* v_x_1008_){
_start:
{
uint8_t v___x_1009_; 
v___x_1009_ = l_Lean_Html_Syntax_instBEqInterpView_beq___redArg(v_x_1007_, v_x_1008_);
return v___x_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqInterpView_beq___boxed(lean_object* v_isMany_1010_, lean_object* v_x_1011_, lean_object* v_x_1012_){
_start:
{
uint8_t v_isMany_119__boxed_1013_; uint8_t v_res_1014_; lean_object* v_r_1015_; 
v_isMany_119__boxed_1013_ = lean_unbox(v_isMany_1010_);
v_res_1014_ = l_Lean_Html_Syntax_instBEqInterpView_beq(v_isMany_119__boxed_1013_, v_x_1011_, v_x_1012_);
lean_dec_ref(v_x_1012_);
lean_dec_ref(v_x_1011_);
v_r_1015_ = lean_box(v_res_1014_);
return v_r_1015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqInterpView(uint8_t v_isMany_1016_){
_start:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1017_ = lean_box(v_isMany_1016_);
v___x_1018_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_instBEqInterpView_beq___boxed), 3, 1);
lean_closure_set(v___x_1018_, 0, v___x_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqInterpView___boxed(lean_object* v_isMany_1019_){
_start:
{
uint8_t v_isMany_5__boxed_1020_; lean_object* v_res_1021_; 
v_isMany_5__boxed_1020_ = lean_unbox(v_isMany_1019_);
v_res_1021_ = l_Lean_Html_Syntax_instBEqInterpView(v_isMany_5__boxed_1020_);
return v_res_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Interp_view___redArg(uint8_t v_isMany_1022_, lean_object* v_inst_1023_, lean_object* v_inst_1024_, lean_object* v_stx_1025_){
_start:
{
lean_object* v___x_1026_; lean_object* v___y_1028_; 
lean_inc(v_stx_1025_);
v___x_1026_ = l_Lean_Syntax_getKind(v_stx_1025_);
if (v_isMany_1022_ == 0)
{
lean_object* v___x_1050_; 
v___x_1050_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__4));
v___y_1028_ = v___x_1050_;
goto v___jp_1027_;
}
else
{
lean_object* v___x_1051_; 
v___x_1051_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__1));
v___y_1028_ = v___x_1051_;
goto v___jp_1027_;
}
v___jp_1027_:
{
lean_object* v_toApplicative_1029_; lean_object* v_toMonadExceptOf_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1047_; 
v_toApplicative_1029_ = lean_ctor_get(v_inst_1023_, 0);
lean_inc_ref(v_toApplicative_1029_);
lean_dec_ref(v_inst_1023_);
v_toMonadExceptOf_1030_ = lean_ctor_get(v_inst_1024_, 0);
v_isSharedCheck_1047_ = !lean_is_exclusive(v_inst_1024_);
if (v_isSharedCheck_1047_ == 0)
{
lean_object* v_unused_1048_; lean_object* v_unused_1049_; 
v_unused_1048_ = lean_ctor_get(v_inst_1024_, 2);
lean_dec(v_unused_1048_);
v_unused_1049_ = lean_ctor_get(v_inst_1024_, 1);
lean_dec(v_unused_1049_);
v___x_1032_ = v_inst_1024_;
v_isShared_1033_ = v_isSharedCheck_1047_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_toMonadExceptOf_1030_);
lean_dec(v_inst_1024_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1047_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v_toPure_1034_; uint8_t v___x_1035_; 
v_toPure_1034_ = lean_ctor_get(v_toApplicative_1029_, 1);
lean_inc(v_toPure_1034_);
lean_dec_ref(v_toApplicative_1029_);
v___x_1035_ = lean_name_eq(v___x_1026_, v___y_1028_);
lean_dec(v___x_1026_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; 
lean_dec(v_toPure_1034_);
lean_del_object(v___x_1032_);
lean_dec(v_stx_1025_);
v___x_1036_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v_toMonadExceptOf_1030_);
return v___x_1036_;
}
else
{
lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1044_; 
lean_dec_ref(v_toMonadExceptOf_1030_);
v___x_1037_ = lean_unsigned_to_nat(0u);
v___x_1038_ = l_Lean_Syntax_getArg(v_stx_1025_, v___x_1037_);
v___x_1039_ = lean_unsigned_to_nat(1u);
v___x_1040_ = l_Lean_Syntax_getArg(v_stx_1025_, v___x_1039_);
v___x_1041_ = lean_unsigned_to_nat(2u);
v___x_1042_ = l_Lean_Syntax_getArg(v_stx_1025_, v___x_1041_);
lean_dec(v_stx_1025_);
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 2, v___x_1042_);
lean_ctor_set(v___x_1032_, 1, v___x_1040_);
lean_ctor_set(v___x_1032_, 0, v___x_1038_);
v___x_1044_ = v___x_1032_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v___x_1038_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v___x_1040_);
lean_ctor_set(v_reuseFailAlloc_1046_, 2, v___x_1042_);
v___x_1044_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
lean_object* v___x_1045_; 
v___x_1045_ = lean_apply_2(v_toPure_1034_, lean_box(0), v___x_1044_);
return v___x_1045_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Interp_view___redArg___boxed(lean_object* v_isMany_1052_, lean_object* v_inst_1053_, lean_object* v_inst_1054_, lean_object* v_stx_1055_){
_start:
{
uint8_t v_isMany_boxed_1056_; lean_object* v_res_1057_; 
v_isMany_boxed_1056_ = lean_unbox(v_isMany_1052_);
v_res_1057_ = l_Lean_Html_Syntax_Interp_view___redArg(v_isMany_boxed_1056_, v_inst_1053_, v_inst_1054_, v_stx_1055_);
return v_res_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Interp_view(lean_object* v_m_1058_, uint8_t v_isMany_1059_, lean_object* v_inst_1060_, lean_object* v_inst_1061_, lean_object* v_stx_1062_){
_start:
{
lean_object* v___x_1063_; 
v___x_1063_ = l_Lean_Html_Syntax_Interp_view___redArg(v_isMany_1059_, v_inst_1060_, v_inst_1061_, v_stx_1062_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Interp_view___boxed(lean_object* v_m_1064_, lean_object* v_isMany_1065_, lean_object* v_inst_1066_, lean_object* v_inst_1067_, lean_object* v_stx_1068_){
_start:
{
uint8_t v_isMany_boxed_1069_; lean_object* v_res_1070_; 
v_isMany_boxed_1069_ = lean_unbox(v_isMany_1065_);
v_res_1070_ = l_Lean_Html_Syntax_Interp_view(v_m_1064_, v_isMany_boxed_1069_, v_inst_1066_, v_inst_1067_, v_stx_1068_);
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_InterpView_of___redArg(uint8_t v_isMany_1071_, lean_object* v_inst_1072_, lean_object* v_inst_1073_, lean_object* v_stx_1074_){
_start:
{
lean_object* v___x_1075_; 
v___x_1075_ = l_Lean_Html_Syntax_Interp_view___redArg(v_isMany_1071_, v_inst_1072_, v_inst_1073_, v_stx_1074_);
return v___x_1075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_InterpView_of___redArg___boxed(lean_object* v_isMany_1076_, lean_object* v_inst_1077_, lean_object* v_inst_1078_, lean_object* v_stx_1079_){
_start:
{
uint8_t v_isMany_boxed_1080_; lean_object* v_res_1081_; 
v_isMany_boxed_1080_ = lean_unbox(v_isMany_1076_);
v_res_1081_ = l_Lean_Html_Syntax_InterpView_of___redArg(v_isMany_boxed_1080_, v_inst_1077_, v_inst_1078_, v_stx_1079_);
return v_res_1081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_InterpView_of(lean_object* v_m_1082_, uint8_t v_isMany_1083_, lean_object* v_inst_1084_, lean_object* v_inst_1085_, lean_object* v_stx_1086_){
_start:
{
lean_object* v___x_1087_; 
v___x_1087_ = l_Lean_Html_Syntax_Interp_view___redArg(v_isMany_1083_, v_inst_1084_, v_inst_1085_, v_stx_1086_);
return v___x_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_InterpView_of___boxed(lean_object* v_m_1088_, lean_object* v_isMany_1089_, lean_object* v_inst_1090_, lean_object* v_inst_1091_, lean_object* v_stx_1092_){
_start:
{
uint8_t v_isMany_boxed_1093_; lean_object* v_res_1094_; 
v_isMany_boxed_1093_ = lean_unbox(v_isMany_1089_);
v_res_1094_ = l_Lean_Html_Syntax_InterpView_of(v_m_1088_, v_isMany_boxed_1093_, v_inst_1090_, v_inst_1091_, v_stx_1092_);
return v_res_1094_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0(void){
_start:
{
lean_object* v___x_1095_; lean_object* v___f_1096_; 
v___x_1095_ = lean_alloc_closure((void*)(l_instDecidableEqChar___boxed), 2, 0);
v___f_1096_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1096_, 0, v___x_1095_);
return v___f_1096_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_1097_; lean_object* v___x_1098_; 
v___x_1097_ = 60;
v___x_1098_ = lean_box_uint32(v___x_1097_);
return v___x_1098_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1(void){
_start:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1099_ = lean_box(0);
v___x_1100_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1___boxed__const__1;
v___x_1101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1101_, 0, v___x_1100_);
lean_ctor_set(v___x_1101_, 1, v___x_1099_);
return v___x_1101_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2___boxed__const__1(void){
_start:
{
uint32_t v___x_1102_; lean_object* v___x_1103_; 
v___x_1102_ = 125;
v___x_1103_ = lean_box_uint32(v___x_1102_);
return v___x_1103_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2(void){
_start:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
v___x_1104_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1);
v___x_1105_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2___boxed__const__1;
v___x_1106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1106_, 0, v___x_1105_);
lean_ctor_set(v___x_1106_, 1, v___x_1104_);
return v___x_1106_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3___boxed__const__1(void){
_start:
{
uint32_t v___x_1107_; lean_object* v___x_1108_; 
v___x_1107_ = 123;
v___x_1108_ = lean_box_uint32(v___x_1107_);
return v___x_1108_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3(void){
_start:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1109_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2);
v___x_1110_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3___boxed__const__1;
v___x_1111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1110_);
lean_ctor_set(v___x_1111_, 1, v___x_1109_);
return v___x_1111_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar(uint32_t v_c_1112_){
_start:
{
uint8_t v___x_1121_; 
v___x_1121_ = l_Lean_Html_isControl(v_c_1112_);
if (v___x_1121_ == 0)
{
goto v___jp_1113_;
}
else
{
uint8_t v___x_1122_; 
v___x_1122_ = l_Lean_Html_isAsciiWhitespace(v_c_1112_);
if (v___x_1122_ == 0)
{
return v___x_1122_;
}
else
{
goto v___jp_1113_;
}
}
v___jp_1113_:
{
uint8_t v___x_1114_; 
v___x_1114_ = l_Lean_Html_isNonCharacter(v_c_1112_);
if (v___x_1114_ == 0)
{
lean_object* v___f_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; uint8_t v___x_1118_; 
v___f_1115_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0);
v___x_1116_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3);
v___x_1117_ = lean_box_uint32(v_c_1112_);
v___x_1118_ = l_List_elem___redArg(v___f_1115_, v___x_1117_, v___x_1116_);
if (v___x_1118_ == 0)
{
uint8_t v___x_1119_; 
v___x_1119_ = 1;
return v___x_1119_;
}
else
{
return v___x_1114_;
}
}
else
{
uint8_t v___x_1120_; 
v___x_1120_ = 0;
return v___x_1120_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___boxed(lean_object* v_c_1123_){
_start:
{
uint32_t v_c_boxed_1124_; uint8_t v_res_1125_; lean_object* v_r_1126_; 
v_c_boxed_1124_ = lean_unbox_uint32(v_c_1123_);
lean_dec(v_c_1123_);
v_res_1125_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar(v_c_boxed_1124_);
v_r_1126_ = lean_box(v_res_1125_);
return v_r_1126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_text___lam__2(lean_object* v___x_1129_, lean_object* v_c_1130_, lean_object* v_s_1131_){
_start:
{
lean_object* v_pos_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v_s_1135_; uint8_t v___x_1136_; lean_object* v___x_1137_; 
v_pos_1132_ = lean_ctor_get(v_s_1131_, 2);
lean_inc(v_pos_1132_);
v___x_1133_ = ((lean_object*)(l_Lean_Html_Syntax_text___lam__2___closed__0));
v___x_1134_ = ((lean_object*)(l_Lean_Html_Syntax_text___lam__2___closed__1));
lean_inc_ref(v_c_1130_);
v_s_1135_ = l_Lean_Parser_takeWhile1Fn(v___x_1133_, v___x_1134_, v_c_1130_, v_s_1131_);
v___x_1136_ = 0;
v___x_1137_ = l_Lean_Parser_mkNodeToken(v___x_1129_, v_pos_1132_, v___x_1136_, v_c_1130_, v_s_1135_);
return v___x_1137_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_text___closed__3(void){
_start:
{
lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1146_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__2));
v___x_1147_ = ((lean_object*)(l_Lean_Html_Syntax_text___closed__1));
v___x_1148_ = l_Lean_Parser_nodeInfo(v___x_1147_, v___x_1146_);
return v___x_1148_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_text___closed__4(void){
_start:
{
lean_object* v___f_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___f_1149_ = ((lean_object*)(l_Lean_Html_Syntax_text___closed__2));
v___x_1150_ = lean_obj_once(&l_Lean_Html_Syntax_text___closed__3, &l_Lean_Html_Syntax_text___closed__3_once, _init_l_Lean_Html_Syntax_text___closed__3);
v___x_1151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1150_);
lean_ctor_set(v___x_1151_, 1, v___f_1149_);
return v___x_1151_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_text(void){
_start:
{
lean_object* v___x_1152_; 
v___x_1152_ = lean_obj_once(&l_Lean_Html_Syntax_text___closed__4, &l_Lean_Html_Syntax_text___closed__4_once, _init_l_Lean_Html_Syntax_text___closed__4);
return v___x_1152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_text_parenthesizer___redArg(lean_object* v_a_1154_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_1154_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_text_parenthesizer___redArg___boxed(lean_object* v_a_1158_, lean_object* v_a_1159_){
_start:
{
lean_object* v_res_1160_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_text_parenthesizer___redArg(v_a_1158_);
v_res_1160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1160_, 0, _res.v0);
}
lean_dec(v_a_1158_);
return v_res_1160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_text_parenthesizer(lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_1162_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_text_parenthesizer___boxed(lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_){
_start:
{
lean_object* v_res_1173_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_text_parenthesizer(v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_);
v_res_1173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1173_, 0, _res.v0);
}
lean_dec(v_a_1171_);
lean_dec_ref(v_a_1170_);
lean_dec(v_a_1169_);
lean_dec_ref(v_a_1168_);
return v_res_1173_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_text_formatter(lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_){
_start:
{
lean_object* v___x_1179_; 
v___x_1179_ = ((lean_object*)(l_Lean_Html_Syntax_text___closed__1));
return l_Lean_PrettyPrinter_Formatter_visitAtom(v___x_1179_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_text_formatter___boxed(lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_){
_start:
{
lean_object* v_res_1187_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_text_formatter(v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_);
v_res_1187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1187_, 0, _res.v0);
}
lean_dec(v_a_1185_);
lean_dec_ref(v_a_1184_);
lean_dec(v_a_1183_);
lean_dec_ref(v_a_1182_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_flushWs(lean_object* v_acc_1188_){
_start:
{
lean_object* v___y_1190_; lean_object* v_out_1193_; uint8_t v_pendingWs_1194_; uint8_t v_pendingNewline_1195_; 
v_out_1193_ = lean_ctor_get(v_acc_1188_, 0);
lean_inc_ref(v_out_1193_);
v_pendingWs_1194_ = lean_ctor_get_uint8(v_acc_1188_, sizeof(void*)*1);
v_pendingNewline_1195_ = lean_ctor_get_uint8(v_acc_1188_, sizeof(void*)*1 + 1);
lean_dec_ref(v_acc_1188_);
if (v_pendingWs_1194_ == 0)
{
v___y_1190_ = v_out_1193_;
goto v___jp_1189_;
}
else
{
lean_object* v___x_1199_; lean_object* v___x_1200_; uint8_t v___x_1201_; 
v___x_1199_ = lean_string_utf8_byte_size(v_out_1193_);
v___x_1200_ = lean_unsigned_to_nat(0u);
v___x_1201_ = lean_nat_dec_eq(v___x_1199_, v___x_1200_);
if (v___x_1201_ == 0)
{
goto v___jp_1196_;
}
else
{
if (v_pendingNewline_1195_ == 0)
{
goto v___jp_1196_;
}
else
{
v___y_1190_ = v_out_1193_;
goto v___jp_1189_;
}
}
}
v___jp_1189_:
{
uint8_t v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = 0;
v___x_1192_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1192_, 0, v___y_1190_);
lean_ctor_set_uint8(v___x_1192_, sizeof(void*)*1, v___x_1191_);
lean_ctor_set_uint8(v___x_1192_, sizeof(void*)*1 + 1, v___x_1191_);
return v___x_1192_;
}
v___jp_1196_:
{
uint32_t v___x_1197_; lean_object* v___x_1198_; 
v___x_1197_ = 32;
v___x_1198_ = lean_string_push(v_out_1193_, v___x_1197_);
v___y_1190_ = v___x_1198_;
goto v___jp_1189_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_finish(lean_object* v_acc_1202_){
_start:
{
uint8_t v_pendingNewline_1203_; 
v_pendingNewline_1203_ = lean_ctor_get_uint8(v_acc_1202_, sizeof(void*)*1 + 1);
if (v_pendingNewline_1203_ == 0)
{
lean_object* v___x_1204_; lean_object* v_out_1205_; 
v___x_1204_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_flushWs(v_acc_1202_);
v_out_1205_ = lean_ctor_get(v___x_1204_, 0);
lean_inc_ref(v_out_1205_);
lean_dec_ref(v___x_1204_);
return v_out_1205_;
}
else
{
lean_object* v_out_1206_; 
v_out_1206_ = lean_ctor_get(v_acc_1202_, 0);
lean_inc_ref(v_out_1206_);
lean_dec_ref(v_acc_1202_);
return v_out_1206_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go___lam__0(lean_object* v_t_1207_, lean_object* v_s_1208_, lean_object* v_e_1209_){
_start:
{
lean_object* v___x_1210_; 
v___x_1210_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_subsyntaxNodeAtom(v_t_1207_, v_s_1208_, v_e_1209_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go___lam__0___boxed(lean_object* v_t_1211_, lean_object* v_s_1212_, lean_object* v_e_1213_){
_start:
{
lean_object* v_res_1214_; 
v_res_1214_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go___lam__0(v_t_1211_, v_s_1212_, v_e_1213_);
lean_dec(v_e_1213_);
lean_dec(v_s_1212_);
lean_dec(v_t_1211_);
return v_res_1214_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go(lean_object* v_t_1215_, lean_object* v_s_1216_, lean_object* v_i_1217_, lean_object* v_acc_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_){
_start:
{
uint8_t v___x_1222_; 
v___x_1222_ = lean_string_utf8_at_end(v_s_1216_, v_i_1217_);
if (v___x_1222_ == 0)
{
uint8_t v___x_1223_; uint32_t v_c_1224_; lean_object* v_j_1225_; uint32_t v___x_1237_; uint8_t v___x_1238_; 
v___x_1223_ = 1;
v_c_1224_ = lean_string_utf8_get(v_s_1216_, v_i_1217_);
v_j_1225_ = lean_string_utf8_next(v_s_1216_, v_i_1217_);
v___x_1237_ = 10;
v___x_1238_ = lean_uint32_dec_eq(v_c_1224_, v___x_1237_);
if (v___x_1238_ == 0)
{
uint32_t v___x_1239_; uint8_t v___x_1240_; 
v___x_1239_ = 13;
v___x_1240_ = lean_uint32_dec_eq(v_c_1224_, v___x_1239_);
if (v___x_1240_ == 0)
{
uint8_t v___x_1241_; 
v___x_1241_ = l_Lean_Html_isAsciiWhitespace(v_c_1224_);
if (v___x_1241_ == 0)
{
lean_object* v_acc_1242_; uint32_t v___x_1243_; uint8_t v___x_1244_; 
v_acc_1242_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_flushWs(v_acc_1218_);
v___x_1243_ = 38;
v___x_1244_ = lean_uint32_dec_eq(v_c_1224_, v___x_1243_);
if (v___x_1244_ == 0)
{
lean_object* v_out_1245_; uint8_t v_pendingWs_1246_; uint8_t v_pendingNewline_1247_; lean_object* v___x_1249_; uint8_t v_isShared_1250_; uint8_t v_isSharedCheck_1257_; 
lean_dec(v_i_1217_);
v_out_1245_ = lean_ctor_get(v_acc_1242_, 0);
v_pendingWs_1246_ = lean_ctor_get_uint8(v_acc_1242_, sizeof(void*)*1);
v_pendingNewline_1247_ = lean_ctor_get_uint8(v_acc_1242_, sizeof(void*)*1 + 1);
v_isSharedCheck_1257_ = !lean_is_exclusive(v_acc_1242_);
if (v_isSharedCheck_1257_ == 0)
{
v___x_1249_ = v_acc_1242_;
v_isShared_1250_ = v_isSharedCheck_1257_;
goto v_resetjp_1248_;
}
else
{
lean_inc(v_out_1245_);
lean_dec(v_acc_1242_);
v___x_1249_ = lean_box(0);
v_isShared_1250_ = v_isSharedCheck_1257_;
goto v_resetjp_1248_;
}
v_resetjp_1248_:
{
lean_object* v___x_1251_; lean_object* v___x_1253_; 
v___x_1251_ = lean_string_push(v_out_1245_, v_c_1224_);
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 0, v___x_1251_);
v___x_1253_ = v___x_1249_;
goto v_reusejp_1252_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v___x_1251_);
lean_ctor_set_uint8(v_reuseFailAlloc_1256_, sizeof(void*)*1, v_pendingWs_1246_);
lean_ctor_set_uint8(v_reuseFailAlloc_1256_, sizeof(void*)*1 + 1, v_pendingNewline_1247_);
v___x_1253_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1252_;
}
v_reusejp_1252_:
{
v_i_1217_ = v_j_1225_;
v_acc_1218_ = v___x_1253_;
goto _start;
}
}
}
else
{
lean_object* v___f_1258_; lean_object* v___y_1259_; uint8_t v___y_1260_; 
lean_dec(v_j_1225_);
lean_inc(v_t_1215_);
v___f_1258_ = lean_alloc_closure((void*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1258_, 0, v_t_1215_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_decodeCharacterReferenceAt(v_s_1216_, v_i_1217_, v___f_1258_, v_a_1219_, v_a_1220_);
v___y_1259_ = _res.v0;
v___y_1260_ = _res.v1;
}
if (v___y_1260_ == 0)
{
lean_object* v_fst_1261_; lean_object* v_snd_1262_; lean_object* v_out_1263_; uint8_t v_pendingWs_1264_; uint8_t v_pendingNewline_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1275_; 
v_fst_1261_ = lean_ctor_get(v___y_1259_, 0);
lean_inc(v_fst_1261_);
v_snd_1262_ = lean_ctor_get(v___y_1259_, 1);
lean_inc(v_snd_1262_);
lean_dec(v___y_1259_);
v_out_1263_ = lean_ctor_get(v_acc_1242_, 0);
v_pendingWs_1264_ = lean_ctor_get_uint8(v_acc_1242_, sizeof(void*)*1);
v_pendingNewline_1265_ = lean_ctor_get_uint8(v_acc_1242_, sizeof(void*)*1 + 1);
v_isSharedCheck_1275_ = !lean_is_exclusive(v_acc_1242_);
if (v_isSharedCheck_1275_ == 0)
{
v___x_1267_ = v_acc_1242_;
v_isShared_1268_ = v_isSharedCheck_1275_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_out_1263_);
lean_dec(v_acc_1242_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1275_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v___x_1269_; lean_object* v___x_1271_; 
v___x_1269_ = lean_string_append(v_out_1263_, v_fst_1261_);
lean_dec(v_fst_1261_);
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 0, v___x_1269_);
v___x_1271_ = v___x_1267_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v___x_1269_);
lean_ctor_set_uint8(v_reuseFailAlloc_1274_, sizeof(void*)*1, v_pendingWs_1264_);
lean_ctor_set_uint8(v_reuseFailAlloc_1274_, sizeof(void*)*1 + 1, v_pendingNewline_1265_);
v___x_1271_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
v_i_1217_ = v_snd_1262_;
v_acc_1218_ = v___x_1271_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1276_; 
lean_dec_ref(v_acc_1242_);
lean_dec(v_t_1215_);
v_tag_1276_ = 1;
struct lean_results_1 _res = {v___y_1259_, v_tag_1276_};
return _res;
}
}
}
else
{
lean_object* v_out_1277_; uint8_t v_pendingNewline_1278_; lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1287_; 
lean_dec(v_i_1217_);
v_out_1277_ = lean_ctor_get(v_acc_1218_, 0);
v_pendingNewline_1278_ = lean_ctor_get_uint8(v_acc_1218_, sizeof(void*)*1 + 1);
v_isSharedCheck_1287_ = !lean_is_exclusive(v_acc_1218_);
if (v_isSharedCheck_1287_ == 0)
{
v___x_1280_ = v_acc_1218_;
v_isShared_1281_ = v_isSharedCheck_1287_;
goto v_resetjp_1279_;
}
else
{
lean_inc(v_out_1277_);
lean_dec(v_acc_1218_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1287_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
lean_object* v___x_1283_; 
if (v_isShared_1281_ == 0)
{
v___x_1283_ = v___x_1280_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v_out_1277_);
lean_ctor_set_uint8(v_reuseFailAlloc_1286_, sizeof(void*)*1 + 1, v_pendingNewline_1278_);
v___x_1283_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
lean_ctor_set_uint8(v___x_1283_, sizeof(void*)*1, v___x_1223_);
v_i_1217_ = v_j_1225_;
v_acc_1218_ = v___x_1283_;
goto _start;
}
}
}
}
else
{
lean_dec(v_i_1217_);
goto v___jp_1226_;
}
}
else
{
lean_dec(v_i_1217_);
goto v___jp_1226_;
}
v___jp_1226_:
{
lean_object* v_out_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1236_; 
v_out_1227_ = lean_ctor_get(v_acc_1218_, 0);
v_isSharedCheck_1236_ = !lean_is_exclusive(v_acc_1218_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1229_ = v_acc_1218_;
v_isShared_1230_ = v_isSharedCheck_1236_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_out_1227_);
lean_dec(v_acc_1218_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1236_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v___x_1232_; 
if (v_isShared_1230_ == 0)
{
v___x_1232_ = v___x_1229_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_out_1227_);
v___x_1232_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
lean_ctor_set_uint8(v___x_1232_, sizeof(void*)*1, v___x_1223_);
lean_ctor_set_uint8(v___x_1232_, sizeof(void*)*1 + 1, v___x_1223_);
v_i_1217_ = v_j_1225_;
v_acc_1218_ = v___x_1232_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_1288_; 
lean_dec(v_i_1217_);
lean_dec(v_t_1215_);
v_tag_1288_ = 0;
struct lean_results_1 _res = {v_acc_1218_, v_tag_1288_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go___boxed(lean_object* v_t_1289_, lean_object* v_s_1290_, lean_object* v_i_1291_, lean_object* v_acc_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_){
_start:
{
lean_object* v_res_1296_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go(v_t_1289_, v_s_1290_, v_i_1291_, v_acc_1292_, v_a_1293_, v_a_1294_);
v_res_1296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1296_, 0, _res.v0);
}
lean_dec(v_a_1294_);
lean_dec_ref(v_a_1293_);
lean_dec_ref(v_s_1290_);
return v_res_1296_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1297_ = lean_box(0);
v___x_1298_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_1299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___x_1298_);
lean_ctor_set(v___x_1299_, 1, v___x_1297_);
return v___x_1299_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_1301_; uint8_t v_tag_1302_; 
v___x_1301_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg___closed__0);
v_tag_1302_ = 1;
struct lean_results_1 _res = {v___x_1301_, v_tag_1302_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg___boxed(lean_object* v___y_1303_){
_start:
{
lean_object* v_res_1304_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg();
v_res_1304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1304_, 0, _res.v0);
}
return v_res_1304_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0___redArg(lean_object* v_x_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
if (lean_obj_tag(v_x_1305_) == 1)
{
lean_object* v_args_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; uint8_t v___x_1312_; 
v_args_1309_ = lean_ctor_get(v_x_1305_, 2);
v___x_1310_ = lean_array_get_size(v_args_1309_);
v___x_1311_ = lean_unsigned_to_nat(1u);
v___x_1312_ = lean_nat_dec_eq(v___x_1310_, v___x_1311_);
if (v___x_1312_ == 0)
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg();
}
else
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1315_ = lean_unsigned_to_nat(0u);
v___x_1316_ = lean_array_fget_borrowed(v_args_1309_, v___x_1315_);
if (lean_obj_tag(v___x_1316_) == 2)
{
lean_object* v_val_1317_; uint8_t v_tag_1318_; 
v_val_1317_ = lean_ctor_get(v___x_1316_, 1);
v_tag_1318_ = 0;
lean_inc_ref(v_val_1317_);
struct lean_results_1 _res = {v_val_1317_, v_tag_1318_};
return _res;
}
else
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg();
}
}
}
else
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0___redArg___boxed(lean_object* v_x_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0___redArg(v_x_1323_, v___y_1324_, v___y_1325_);
v_res_1327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1327_, 0, _res.v0);
}
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v_x_1323_);
return v_res_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push(lean_object* v_acc_1328_, lean_object* v_t_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_){
_start:
{
lean_object* v___y_1333_; uint8_t v___y_1334_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0___redArg(v_t_1329_, v_a_1330_, v_a_1331_);
v___y_1333_ = _res.v0;
v___y_1334_ = _res.v1;
}
if (v___y_1334_ == 0)
{
lean_object* v___x_1335_; lean_object* v___y_1336_; uint8_t v___y_1337_; 
v___x_1335_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_go(v_t_1329_, v___y_1333_, v___x_1335_, v_acc_1328_, v_a_1330_, v_a_1331_);
v___y_1336_ = _res.v0;
v___y_1337_ = _res.v1;
}
lean_dec(v___y_1333_);
struct lean_results_1 _res = {v___y_1336_, v___y_1337_};
return _res;
}
else
{
uint8_t v_tag_1338_; 
lean_dec(v_t_1329_);
lean_dec_ref(v_acc_1328_);
v_tag_1338_ = 1;
struct lean_results_1 _res = {v___y_1333_, v_tag_1338_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push___boxed(lean_object* v_acc_1339_, lean_object* v_t_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_){
_start:
{
lean_object* v_res_1344_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push(v_acc_1339_, v_t_1340_, v_a_1341_, v_a_1342_);
v_res_1344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1344_, 0, _res.v0);
}
lean_dec(v_a_1342_);
lean_dec_ref(v_a_1341_);
return v_res_1344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0(lean_object* v_00_u03b1_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_){
_start:
{
lean_object* v_res_1355_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0_spec__0(v_00_u03b1_1351_, v___y_1352_, v___y_1353_);
v_res_1355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1355_, 0, _res.v0);
}
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
return v_res_1355_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0(lean_object* v_k_1356_, lean_object* v_x_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_){
_start:
{
return l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0___redArg(v_x_1357_, v___y_1358_, v___y_1359_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0___boxed(lean_object* v_k_1363_, lean_object* v_x_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_){
_start:
{
lean_object* v_res_1368_; 
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___at___00__private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push_spec__0(v_k_1363_, v_x_1364_, v___y_1365_, v___y_1366_);
v_res_1368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1368_, 0, _res.v0);
}
lean_dec(v___y_1366_);
lean_dec_ref(v___y_1365_);
lean_dec(v_x_1364_);
lean_dec(v_k_1363_);
return v_res_1368_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn(lean_object* v_c_1375_, lean_object* v_s_1376_){
_start:
{
lean_object* v_pos_1377_; lean_object* v_toInputContext_1378_; uint8_t v___x_1379_; 
v_pos_1377_ = lean_ctor_get(v_s_1376_, 2);
v_toInputContext_1378_ = lean_ctor_get(v_c_1375_, 0);
v___x_1379_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1378_, v_pos_1377_);
if (v___x_1379_ == 0)
{
lean_object* v_inputString_1380_; uint8_t v___x_1389_; uint32_t v___x_1390_; uint32_t v___x_1391_; uint8_t v___x_1411_; 
v_inputString_1380_ = lean_ctor_get(v_toInputContext_1378_, 0);
v___x_1389_ = 1;
v___x_1390_ = lean_string_utf8_get_fast(v_inputString_1380_, v_pos_1377_);
v___x_1391_ = 45;
v___x_1411_ = lean_uint32_dec_eq(v___x_1390_, v___x_1391_);
if (v___x_1411_ == 0)
{
goto v___jp_1392_;
}
else
{
lean_object* v___x_1412_; lean_object* v___x_1413_; uint32_t v___x_1414_; uint8_t v___x_1415_; 
v___x_1412_ = lean_unsigned_to_nat(1u);
v___x_1413_ = lean_nat_add(v_pos_1377_, v___x_1412_);
v___x_1414_ = lean_string_utf8_get(v_inputString_1380_, v___x_1413_);
lean_dec(v___x_1413_);
v___x_1415_ = lean_uint32_dec_eq(v___x_1414_, v___x_1391_);
if (v___x_1415_ == 0)
{
goto v___jp_1392_;
}
else
{
lean_object* v___x_1416_; lean_object* v___x_1417_; uint32_t v___x_1418_; uint32_t v___x_1419_; uint8_t v___x_1420_; 
v___x_1416_ = lean_unsigned_to_nat(2u);
v___x_1417_ = lean_nat_add(v_pos_1377_, v___x_1416_);
v___x_1418_ = lean_string_utf8_get(v_inputString_1380_, v___x_1417_);
lean_dec(v___x_1417_);
v___x_1419_ = 62;
v___x_1420_ = lean_uint32_dec_eq(v___x_1418_, v___x_1419_);
if (v___x_1420_ == 0)
{
uint32_t v___x_1421_; uint8_t v___x_1422_; 
v___x_1421_ = 33;
v___x_1422_ = lean_uint32_dec_eq(v___x_1418_, v___x_1421_);
if (v___x_1422_ == 0)
{
goto v___jp_1385_;
}
else
{
lean_object* v___x_1423_; lean_object* v___x_1424_; uint32_t v___x_1425_; uint8_t v___x_1426_; 
v___x_1423_ = lean_unsigned_to_nat(3u);
v___x_1424_ = lean_nat_add(v_pos_1377_, v___x_1423_);
v___x_1425_ = lean_string_utf8_get(v_inputString_1380_, v___x_1424_);
lean_dec(v___x_1424_);
v___x_1426_ = lean_uint32_dec_eq(v___x_1425_, v___x_1419_);
if (v___x_1426_ == 0)
{
goto v___jp_1385_;
}
else
{
lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1427_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__1));
v___x_1428_ = lean_box(0);
v___x_1429_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1376_, v___x_1427_, v___x_1428_, v___x_1389_);
return v___x_1429_;
}
}
}
else
{
lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; 
v___x_1430_ = lean_unsigned_to_nat(3u);
v___x_1431_ = lean_nat_add(v_pos_1377_, v___x_1430_);
v___x_1432_ = l_Lean_Parser_ParserState_setPos(v_s_1376_, v___x_1431_);
return v___x_1432_;
}
}
}
v___jp_1381_:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1382_ = lean_string_utf8_next_fast(v_inputString_1380_, v_pos_1377_);
v___x_1383_ = l_Lean_Parser_ParserState_setPos(v_s_1376_, v___x_1382_);
v_s_1376_ = v___x_1383_;
goto _start;
}
v___jp_1385_:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1386_ = lean_string_utf8_next_fast(v_inputString_1380_, v_pos_1377_);
v___x_1387_ = l_Lean_Parser_ParserState_setPos(v_s_1376_, v___x_1386_);
v_s_1376_ = v___x_1387_;
goto _start;
}
v___jp_1392_:
{
uint32_t v___x_1393_; uint8_t v___x_1394_; 
v___x_1393_ = 60;
v___x_1394_ = lean_uint32_dec_eq(v___x_1390_, v___x_1393_);
if (v___x_1394_ == 0)
{
goto v___jp_1381_;
}
else
{
lean_object* v___x_1395_; lean_object* v___x_1396_; uint32_t v___x_1397_; uint32_t v___x_1398_; uint8_t v___x_1399_; 
v___x_1395_ = lean_unsigned_to_nat(1u);
v___x_1396_ = lean_nat_add(v_pos_1377_, v___x_1395_);
v___x_1397_ = lean_string_utf8_get(v_inputString_1380_, v___x_1396_);
lean_dec(v___x_1396_);
v___x_1398_ = 33;
v___x_1399_ = lean_uint32_dec_eq(v___x_1397_, v___x_1398_);
if (v___x_1399_ == 0)
{
goto v___jp_1381_;
}
else
{
lean_object* v___x_1400_; lean_object* v___x_1401_; uint32_t v___x_1402_; uint8_t v___x_1403_; 
v___x_1400_ = lean_unsigned_to_nat(2u);
v___x_1401_ = lean_nat_add(v_pos_1377_, v___x_1400_);
v___x_1402_ = lean_string_utf8_get(v_inputString_1380_, v___x_1401_);
lean_dec(v___x_1401_);
v___x_1403_ = lean_uint32_dec_eq(v___x_1402_, v___x_1391_);
if (v___x_1403_ == 0)
{
goto v___jp_1381_;
}
else
{
lean_object* v___x_1404_; lean_object* v___x_1405_; uint32_t v___x_1406_; uint8_t v___x_1407_; 
v___x_1404_ = lean_unsigned_to_nat(3u);
v___x_1405_ = lean_nat_add(v_pos_1377_, v___x_1404_);
v___x_1406_ = lean_string_utf8_get(v_inputString_1380_, v___x_1405_);
lean_dec(v___x_1405_);
v___x_1407_ = lean_uint32_dec_eq(v___x_1406_, v___x_1391_);
if (v___x_1407_ == 0)
{
goto v___jp_1381_;
}
else
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1408_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__0));
v___x_1409_ = lean_box(0);
v___x_1410_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1376_, v___x_1408_, v___x_1409_, v___x_1389_);
return v___x_1410_;
}
}
}
}
}
}
else
{
lean_object* v___x_1433_; lean_object* v___x_1434_; 
v___x_1433_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___closed__3));
v___x_1434_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1376_, v___x_1433_);
return v___x_1434_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn___boxed(lean_object* v_c_1435_, lean_object* v_s_1436_){
_start:
{
lean_object* v_res_1437_; 
v_res_1437_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn(v_c_1435_, v_s_1436_);
lean_dec_ref(v_c_1435_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentFn(lean_object* v_c_1439_, lean_object* v_s_1440_){
_start:
{
lean_object* v_toInputContext_1444_; lean_object* v_pos_1445_; lean_object* v_inputString_1446_; uint32_t v___x_1447_; uint32_t v___x_1448_; uint8_t v___x_1449_; 
v_toInputContext_1444_ = lean_ctor_get(v_c_1439_, 0);
v_pos_1445_ = lean_ctor_get(v_s_1440_, 2);
v_inputString_1446_ = lean_ctor_get(v_toInputContext_1444_, 0);
v___x_1447_ = lean_string_utf8_get(v_inputString_1446_, v_pos_1445_);
v___x_1448_ = 60;
v___x_1449_ = lean_uint32_dec_eq(v___x_1447_, v___x_1448_);
if (v___x_1449_ == 0)
{
goto v___jp_1441_;
}
else
{
lean_object* v___x_1450_; lean_object* v___x_1451_; uint32_t v___x_1452_; uint32_t v___x_1453_; uint8_t v___x_1454_; 
v___x_1450_ = lean_unsigned_to_nat(1u);
v___x_1451_ = lean_nat_add(v_pos_1445_, v___x_1450_);
v___x_1452_ = lean_string_utf8_get(v_inputString_1446_, v___x_1451_);
lean_dec(v___x_1451_);
v___x_1453_ = 33;
v___x_1454_ = lean_uint32_dec_eq(v___x_1452_, v___x_1453_);
if (v___x_1454_ == 0)
{
goto v___jp_1441_;
}
else
{
lean_object* v___x_1455_; lean_object* v___x_1456_; uint32_t v___x_1457_; uint32_t v___x_1458_; uint8_t v___x_1459_; 
v___x_1455_ = lean_unsigned_to_nat(2u);
v___x_1456_ = lean_nat_add(v_pos_1445_, v___x_1455_);
v___x_1457_ = lean_string_utf8_get(v_inputString_1446_, v___x_1456_);
lean_dec(v___x_1456_);
v___x_1458_ = 45;
v___x_1459_ = lean_uint32_dec_eq(v___x_1457_, v___x_1458_);
if (v___x_1459_ == 0)
{
goto v___jp_1441_;
}
else
{
lean_object* v___x_1460_; lean_object* v___x_1461_; uint32_t v___x_1462_; uint8_t v___x_1463_; 
v___x_1460_ = lean_unsigned_to_nat(3u);
v___x_1461_ = lean_nat_add(v_pos_1445_, v___x_1460_);
v___x_1462_ = lean_string_utf8_get(v_inputString_1446_, v___x_1461_);
lean_dec(v___x_1461_);
v___x_1463_ = lean_uint32_dec_eq(v___x_1462_, v___x_1458_);
if (v___x_1463_ == 0)
{
goto v___jp_1441_;
}
else
{
lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1464_ = lean_unsigned_to_nat(4u);
v___x_1465_ = lean_nat_add(v_pos_1445_, v___x_1464_);
v___x_1466_ = l_Lean_Parser_ParserState_setPos(v_s_1440_, v___x_1465_);
v___x_1467_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentContentsFn(v_c_1439_, v___x_1466_);
return v___x_1467_;
}
}
}
}
v___jp_1441_:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___x_1442_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentFn___closed__0));
v___x_1443_ = l_Lean_Parser_ParserState_mkError(v_s_1440_, v___x_1442_);
return v___x_1443_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentFn___boxed(lean_object* v_c_1468_, lean_object* v_s_1469_){
_start:
{
lean_object* v_res_1470_; 
v_res_1470_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentFn(v_c_1468_, v_s_1469_);
lean_dec_ref(v_c_1468_);
return v_res_1470_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_comment___closed__2(void){
_start:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1477_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany___closed__2));
v___x_1478_ = ((lean_object*)(l_Lean_Html_Syntax_comment___closed__1));
v___x_1479_ = l_Lean_Parser_nodeInfo(v___x_1478_, v___x_1477_);
return v___x_1479_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_comment___closed__3(void){
_start:
{
uint8_t v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1480_ = 0;
v___x_1481_ = lean_alloc_closure((void*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_commentFn___boxed), 2, 0);
v___x_1482_ = lean_box(v___x_1480_);
v___x_1483_ = lean_alloc_closure((void*)(l_Lean_Parser_rawFn___boxed), 4, 2);
lean_closure_set(v___x_1483_, 0, v___x_1481_);
lean_closure_set(v___x_1483_, 1, v___x_1482_);
return v___x_1483_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_comment___closed__4(void){
_start:
{
lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; 
v___x_1484_ = lean_obj_once(&l_Lean_Html_Syntax_comment___closed__3, &l_Lean_Html_Syntax_comment___closed__3_once, _init_l_Lean_Html_Syntax_comment___closed__3);
v___x_1485_ = ((lean_object*)(l_Lean_Html_Syntax_comment___closed__1));
v___x_1486_ = lean_alloc_closure((void*)(l_Lean_Parser_nodeFn), 4, 2);
lean_closure_set(v___x_1486_, 0, v___x_1485_);
lean_closure_set(v___x_1486_, 1, v___x_1484_);
return v___x_1486_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_comment___closed__5(void){
_start:
{
lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1487_ = lean_obj_once(&l_Lean_Html_Syntax_comment___closed__4, &l_Lean_Html_Syntax_comment___closed__4_once, _init_l_Lean_Html_Syntax_comment___closed__4);
v___x_1488_ = lean_obj_once(&l_Lean_Html_Syntax_comment___closed__2, &l_Lean_Html_Syntax_comment___closed__2_once, _init_l_Lean_Html_Syntax_comment___closed__2);
v___x_1489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1488_);
lean_ctor_set(v___x_1489_, 1, v___x_1487_);
return v___x_1489_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_comment(void){
_start:
{
lean_object* v___x_1490_; 
v___x_1490_ = lean_obj_once(&l_Lean_Html_Syntax_comment___closed__5, &l_Lean_Html_Syntax_comment___closed__5_once, _init_l_Lean_Html_Syntax_comment___closed__5);
return v___x_1490_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_comment_parenthesizer___redArg(lean_object* v_a_1492_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_1492_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_comment_parenthesizer___redArg___boxed(lean_object* v_a_1496_, lean_object* v_a_1497_){
_start:
{
lean_object* v_res_1498_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_comment_parenthesizer___redArg(v_a_1496_);
v_res_1498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1498_, 0, _res.v0);
}
lean_dec(v_a_1496_);
return v_res_1498_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_comment_parenthesizer(lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_1500_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_comment_parenthesizer___boxed(lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_){
_start:
{
lean_object* v_res_1511_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_comment_parenthesizer(v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_);
v_res_1511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1511_, 0, _res.v0);
}
lean_dec(v_a_1509_);
lean_dec_ref(v_a_1508_);
lean_dec(v_a_1507_);
lean_dec_ref(v_a_1506_);
return v_res_1511_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_comment_formatter(lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_){
_start:
{
lean_object* v___x_1517_; 
v___x_1517_ = ((lean_object*)(l_Lean_Html_Syntax_comment___closed__1));
return l_Lean_PrettyPrinter_Formatter_visitAtom(v___x_1517_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_comment_formatter___boxed(lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_){
_start:
{
lean_object* v_res_1525_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_comment_formatter(v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_);
v_res_1525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1525_, 0, _res.v0);
}
lean_dec(v_a_1523_);
lean_dec_ref(v_a_1522_);
lean_dec(v_a_1521_);
lean_dec_ref(v_a_1520_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Comment_view___redArg(lean_object* v_inst_1526_, lean_object* v_inst_1527_, lean_object* v_x_1528_){
_start:
{
lean_object* v_toApplicative_1529_; 
v_toApplicative_1529_ = lean_ctor_get(v_inst_1526_, 0);
lean_inc_ref(v_toApplicative_1529_);
lean_dec_ref(v_inst_1526_);
if (lean_obj_tag(v_x_1528_) == 1)
{
lean_object* v_toPure_1530_; lean_object* v_toMonadExceptOf_1531_; lean_object* v___x_1533_; uint8_t v_isShared_1534_; uint8_t v_isSharedCheck_1566_; 
v_toPure_1530_ = lean_ctor_get(v_toApplicative_1529_, 1);
lean_inc(v_toPure_1530_);
lean_dec_ref(v_toApplicative_1529_);
v_toMonadExceptOf_1531_ = lean_ctor_get(v_inst_1527_, 0);
v_isSharedCheck_1566_ = !lean_is_exclusive(v_inst_1527_);
if (v_isSharedCheck_1566_ == 0)
{
lean_object* v_unused_1567_; lean_object* v_unused_1568_; 
v_unused_1567_ = lean_ctor_get(v_inst_1527_, 2);
lean_dec(v_unused_1567_);
v_unused_1568_ = lean_ctor_get(v_inst_1527_, 1);
lean_dec(v_unused_1568_);
v___x_1533_ = v_inst_1527_;
v_isShared_1534_ = v_isSharedCheck_1566_;
goto v_resetjp_1532_;
}
else
{
lean_inc(v_toMonadExceptOf_1531_);
lean_dec(v_inst_1527_);
v___x_1533_ = lean_box(0);
v_isShared_1534_ = v_isSharedCheck_1566_;
goto v_resetjp_1532_;
}
v_resetjp_1532_:
{
lean_object* v_args_1535_; lean_object* v___x_1537_; uint8_t v_isShared_1538_; uint8_t v_isSharedCheck_1563_; 
v_args_1535_ = lean_ctor_get(v_x_1528_, 2);
v_isSharedCheck_1563_ = !lean_is_exclusive(v_x_1528_);
if (v_isSharedCheck_1563_ == 0)
{
lean_object* v_unused_1564_; lean_object* v_unused_1565_; 
v_unused_1564_ = lean_ctor_get(v_x_1528_, 1);
lean_dec(v_unused_1564_);
v_unused_1565_ = lean_ctor_get(v_x_1528_, 0);
lean_dec(v_unused_1565_);
v___x_1537_ = v_x_1528_;
v_isShared_1538_ = v_isSharedCheck_1563_;
goto v_resetjp_1536_;
}
else
{
lean_inc(v_args_1535_);
lean_dec(v_x_1528_);
v___x_1537_ = lean_box(0);
v_isShared_1538_ = v_isSharedCheck_1563_;
goto v_resetjp_1536_;
}
v_resetjp_1536_:
{
lean_object* v___x_1539_; lean_object* v___x_1540_; uint8_t v___x_1541_; 
v___x_1539_ = lean_array_get_size(v_args_1535_);
v___x_1540_ = lean_unsigned_to_nat(1u);
v___x_1541_ = lean_nat_dec_eq(v___x_1539_, v___x_1540_);
if (v___x_1541_ == 0)
{
lean_object* v___x_1542_; 
lean_del_object(v___x_1537_);
lean_dec_ref(v_args_1535_);
lean_del_object(v___x_1533_);
lean_dec(v_toPure_1530_);
v___x_1542_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v_toMonadExceptOf_1531_);
return v___x_1542_;
}
else
{
lean_object* v___x_1543_; lean_object* v___x_1544_; 
v___x_1543_ = lean_unsigned_to_nat(0u);
v___x_1544_ = lean_array_fget(v_args_1535_, v___x_1543_);
lean_dec_ref(v_args_1535_);
if (lean_obj_tag(v___x_1544_) == 2)
{
lean_object* v_val_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1549_; 
lean_dec_ref(v_toMonadExceptOf_1531_);
v_val_1545_ = lean_ctor_get(v___x_1544_, 1);
lean_inc_ref_n(v_val_1545_, 2);
lean_dec_ref_known(v___x_1544_, 2);
v___x_1546_ = lean_unsigned_to_nat(4u);
v___x_1547_ = lean_string_utf8_byte_size(v_val_1545_);
if (v_isShared_1538_ == 0)
{
lean_ctor_set_tag(v___x_1537_, 0);
lean_ctor_set(v___x_1537_, 2, v___x_1547_);
lean_ctor_set(v___x_1537_, 1, v___x_1543_);
lean_ctor_set(v___x_1537_, 0, v_val_1545_);
v___x_1549_ = v___x_1537_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v_val_1545_);
lean_ctor_set(v_reuseFailAlloc_1561_, 1, v___x_1543_);
lean_ctor_set(v_reuseFailAlloc_1561_, 2, v___x_1547_);
v___x_1549_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
lean_object* v___x_1550_; lean_object* v___x_1552_; 
v___x_1550_ = l_String_Slice_Pos_nextn(v___x_1549_, v___x_1543_, v___x_1546_);
lean_dec_ref(v___x_1549_);
lean_inc(v___x_1550_);
lean_inc_ref(v_val_1545_);
if (v_isShared_1534_ == 0)
{
lean_ctor_set(v___x_1533_, 2, v___x_1547_);
lean_ctor_set(v___x_1533_, 1, v___x_1550_);
lean_ctor_set(v___x_1533_, 0, v_val_1545_);
v___x_1552_ = v___x_1533_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v_val_1545_);
lean_ctor_set(v_reuseFailAlloc_1560_, 1, v___x_1550_);
lean_ctor_set(v_reuseFailAlloc_1560_, 2, v___x_1547_);
v___x_1552_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1553_ = lean_unsigned_to_nat(3u);
v___x_1554_ = lean_nat_sub(v___x_1547_, v___x_1550_);
v___x_1555_ = l_String_Slice_Pos_prevn(v___x_1552_, v___x_1554_, v___x_1553_);
lean_dec_ref(v___x_1552_);
v___x_1556_ = lean_nat_add(v___x_1550_, v___x_1555_);
lean_dec(v___x_1555_);
v___x_1557_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1557_, 0, v_val_1545_);
lean_ctor_set(v___x_1557_, 1, v___x_1550_);
lean_ctor_set(v___x_1557_, 2, v___x_1556_);
v___x_1558_ = l_String_Slice_toString(v___x_1557_);
lean_dec_ref_known(v___x_1557_, 3);
v___x_1559_ = lean_apply_2(v_toPure_1530_, lean_box(0), v___x_1558_);
return v___x_1559_;
}
}
}
else
{
lean_object* v___x_1562_; 
lean_dec(v___x_1544_);
lean_del_object(v___x_1537_);
lean_del_object(v___x_1533_);
lean_dec(v_toPure_1530_);
v___x_1562_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v_toMonadExceptOf_1531_);
return v___x_1562_;
}
}
}
}
}
else
{
lean_object* v_toMonadExceptOf_1569_; lean_object* v___x_1570_; 
lean_dec_ref(v_toApplicative_1529_);
lean_dec(v_x_1528_);
v_toMonadExceptOf_1569_ = lean_ctor_get(v_inst_1527_, 0);
lean_inc_ref(v_toMonadExceptOf_1569_);
lean_dec_ref(v_inst_1527_);
v___x_1570_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v_toMonadExceptOf_1569_);
return v___x_1570_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Comment_view(lean_object* v_m_1571_, lean_object* v_inst_1572_, lean_object* v_inst_1573_, lean_object* v_x_1574_){
_start:
{
lean_object* v___x_1575_; 
v___x_1575_ = l_Lean_Html_Syntax_Comment_view___redArg(v_inst_1572_, v_inst_1573_, v_x_1574_);
return v___x_1575_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1576_; lean_object* v___x_1577_; 
v___x_1576_ = 62;
v___x_1577_ = lean_box_uint32(v___x_1576_);
return v___x_1577_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0(void){
_start:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___x_1578_ = lean_box(0);
v___x_1579_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0___boxed__const__1;
v___x_1580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1580_, 0, v___x_1579_);
lean_ctor_set(v___x_1580_, 1, v___x_1578_);
return v___x_1580_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_1581_; lean_object* v___x_1582_; 
v___x_1581_ = 47;
v___x_1582_ = lean_box_uint32(v___x_1581_);
return v___x_1582_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1(void){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; 
v___x_1583_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0);
v___x_1584_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1___boxed__const__1;
v___x_1585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1584_);
lean_ctor_set(v___x_1585_, 1, v___x_1583_);
return v___x_1585_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar(uint32_t v_c_1586_){
_start:
{
uint8_t v___x_1587_; 
v___x_1587_ = l_Lean_Html_isAsciiWhitespace(v_c_1586_);
if (v___x_1587_ == 0)
{
lean_object* v___x_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; 
v___x_1588_ = lean_uint32_to_nat(v_c_1586_);
v___x_1589_ = lean_unsigned_to_nat(0u);
v___x_1590_ = lean_nat_dec_eq(v___x_1588_, v___x_1589_);
lean_dec(v___x_1588_);
if (v___x_1590_ == 0)
{
lean_object* v___f_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; 
v___f_1591_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0);
v___x_1592_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1);
v___x_1593_ = lean_box_uint32(v_c_1586_);
v___x_1594_ = l_List_elem___redArg(v___f_1591_, v___x_1593_, v___x_1592_);
if (v___x_1594_ == 0)
{
uint8_t v___x_1595_; 
v___x_1595_ = 1;
return v___x_1595_;
}
else
{
return v___x_1590_;
}
}
else
{
return v___x_1587_;
}
}
else
{
uint8_t v___x_1596_; 
v___x_1596_ = 0;
return v___x_1596_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___boxed(lean_object* v_c_1597_){
_start:
{
uint32_t v_c_boxed_1598_; uint8_t v_res_1599_; lean_object* v_r_1600_; 
v_c_boxed_1598_ = lean_unbox_uint32(v_c_1597_);
lean_dec(v_c_1597_);
v_res_1599_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar(v_c_boxed_1598_);
v_r_1600_ = lean_box(v_res_1599_);
return v_r_1600_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_tagName_formatter(lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_){
_start:
{
lean_object* v___x_1612_; 
v___x_1612_ = ((lean_object*)(l_Lean_Html_Syntax_tagName_formatter___closed__1));
return l_Lean_PrettyPrinter_Formatter_visitAtom(v___x_1612_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_tagName_formatter___boxed(lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_){
_start:
{
lean_object* v_res_1620_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_tagName_formatter(v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_);
v_res_1620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1620_, 0, _res.v0);
}
lean_dec(v_a_1618_);
lean_dec_ref(v_a_1617_);
lean_dec(v_a_1616_);
lean_dec_ref(v_a_1615_);
return v_res_1620_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_tagName_parenthesizer___redArg(lean_object* v_a_1621_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_1621_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_tagName_parenthesizer___redArg___boxed(lean_object* v_a_1625_, lean_object* v_a_1626_){
_start:
{
lean_object* v_res_1627_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_tagName_parenthesizer___redArg(v_a_1625_);
v_res_1627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1627_, 0, _res.v0);
}
lean_dec(v_a_1625_);
return v_res_1627_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_tagName_parenthesizer(lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_1629_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_tagName_parenthesizer___boxed(lean_object* v_a_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_){
_start:
{
lean_object* v_res_1640_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_tagName_parenthesizer(v_a_1635_, v_a_1636_, v_a_1637_, v_a_1638_);
v_res_1640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1640_, 0, _res.v0);
}
lean_dec(v_a_1638_);
lean_dec_ref(v_a_1637_);
lean_dec(v_a_1636_);
lean_dec_ref(v_a_1635_);
return v_res_1640_;
}
}
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_tagName___lam__0(uint32_t v___y_1641_){
_start:
{
uint32_t v___x_1647_; uint8_t v___x_1648_; 
v___x_1647_ = 65;
v___x_1648_ = lean_uint32_dec_le(v___x_1647_, v___y_1641_);
if (v___x_1648_ == 0)
{
goto v___jp_1642_;
}
else
{
uint32_t v___x_1649_; uint8_t v___x_1650_; 
v___x_1649_ = 90;
v___x_1650_ = lean_uint32_dec_le(v___y_1641_, v___x_1649_);
if (v___x_1650_ == 0)
{
goto v___jp_1642_;
}
else
{
return v___x_1650_;
}
}
v___jp_1642_:
{
uint32_t v___x_1643_; uint8_t v___x_1644_; 
v___x_1643_ = 97;
v___x_1644_ = lean_uint32_dec_le(v___x_1643_, v___y_1641_);
if (v___x_1644_ == 0)
{
return v___x_1644_;
}
else
{
uint32_t v___x_1645_; uint8_t v___x_1646_; 
v___x_1645_ = 122;
v___x_1646_ = lean_uint32_dec_le(v___y_1641_, v___x_1645_);
return v___x_1646_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_tagName___lam__0___boxed(lean_object* v___y_1651_){
_start:
{
uint32_t v___y_45__boxed_1652_; uint8_t v_res_1653_; lean_object* v_r_1654_; 
v___y_45__boxed_1652_ = lean_unbox_uint32(v___y_1651_);
lean_dec(v___y_1651_);
v_res_1653_ = l_Lean_Html_Syntax_tagName___lam__0(v___y_45__boxed_1652_);
v_r_1654_ = lean_box(v_res_1653_);
return v_r_1654_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_tagName___closed__3(void){
_start:
{
lean_object* v___x_1658_; lean_object* v___f_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1658_ = ((lean_object*)(l_Lean_Html_Syntax_tagName___closed__2));
v___f_1659_ = ((lean_object*)(l_Lean_Html_Syntax_tagName___closed__0));
v___x_1660_ = ((lean_object*)(l_Lean_Html_Syntax_tagName___closed__1));
v___x_1661_ = ((lean_object*)(l_Lean_Html_Syntax_tagName_formatter___closed__1));
v___x_1662_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany(v___x_1661_, v___x_1660_, v___f_1659_, v___x_1658_);
return v___x_1662_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_tagName(void){
_start:
{
lean_object* v___x_1663_; 
v___x_1663_ = lean_obj_once(&l_Lean_Html_Syntax_tagName___closed__3, &l_Lean_Html_Syntax_tagName___closed__3_once, _init_l_Lean_Html_Syntax_tagName___closed__3);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TagName_view___redArg(lean_object* v_inst_1665_, lean_object* v_inst_1666_, lean_object* v_a_1667_){
_start:
{
lean_object* v___x_1668_; 
v___x_1668_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___redArg(v_inst_1665_, v_inst_1666_, v_a_1667_);
return v___x_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TagName_view___redArg___boxed(lean_object* v_inst_1669_, lean_object* v_inst_1670_, lean_object* v_a_1671_){
_start:
{
lean_object* v_res_1672_; 
v_res_1672_ = l_Lean_Html_Syntax_TagName_view___redArg(v_inst_1669_, v_inst_1670_, v_a_1671_);
lean_dec(v_a_1671_);
return v_res_1672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TagName_view(lean_object* v_m_1673_, lean_object* v_inst_1674_, lean_object* v_inst_1675_, lean_object* v_a_1676_){
_start:
{
lean_object* v___x_1677_; 
v___x_1677_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___redArg(v_inst_1674_, v_inst_1675_, v_a_1676_);
return v___x_1677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TagName_view___boxed(lean_object* v_m_1678_, lean_object* v_inst_1679_, lean_object* v_inst_1680_, lean_object* v_a_1681_){
_start:
{
lean_object* v_res_1682_; 
v_res_1682_ = l_Lean_Html_Syntax_TagName_view(v_m_1678_, v_inst_1679_, v_inst_1680_, v_a_1681_);
lean_dec(v_a_1681_);
return v_res_1682_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1683_; lean_object* v___x_1684_; 
v___x_1683_ = 61;
v___x_1684_ = lean_box_uint32(v___x_1683_);
return v___x_1684_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0(void){
_start:
{
lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1685_ = lean_box(0);
v___x_1686_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0___boxed__const__1;
v___x_1687_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1687_, 0, v___x_1686_);
lean_ctor_set(v___x_1687_, 1, v___x_1685_);
return v___x_1687_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__1(void){
_start:
{
lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; 
v___x_1688_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0);
v___x_1689_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1___boxed__const__1;
v___x_1690_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1690_, 0, v___x_1689_);
lean_ctor_set(v___x_1690_, 1, v___x_1688_);
return v___x_1690_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__2(void){
_start:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; 
v___x_1691_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__1, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__1_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__1);
v___x_1692_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0___boxed__const__1;
v___x_1693_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1692_);
lean_ctor_set(v___x_1693_, 1, v___x_1691_);
return v___x_1693_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3___boxed__const__1(void){
_start:
{
uint32_t v___x_1694_; lean_object* v___x_1695_; 
v___x_1694_ = 39;
v___x_1695_ = lean_box_uint32(v___x_1694_);
return v___x_1695_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3(void){
_start:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1696_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__2, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__2_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__2);
v___x_1697_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3___boxed__const__1;
v___x_1698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1698_, 0, v___x_1697_);
lean_ctor_set(v___x_1698_, 1, v___x_1696_);
return v___x_1698_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4___boxed__const__1(void){
_start:
{
uint32_t v___x_1699_; lean_object* v___x_1700_; 
v___x_1699_ = 34;
v___x_1700_ = lean_box_uint32(v___x_1699_);
return v___x_1700_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4(void){
_start:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; 
v___x_1701_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3);
v___x_1702_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4___boxed__const__1;
v___x_1703_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1702_);
lean_ctor_set(v___x_1703_, 1, v___x_1701_);
return v___x_1703_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5___boxed__const__1(void){
_start:
{
uint32_t v___x_1704_; lean_object* v___x_1705_; 
v___x_1704_ = 32;
v___x_1705_ = lean_box_uint32(v___x_1704_);
return v___x_1705_;
}
}
static lean_object* _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5(void){
_start:
{
lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
v___x_1706_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4);
v___x_1707_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5___boxed__const__1;
v___x_1708_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1708_, 0, v___x_1707_);
lean_ctor_set(v___x_1708_, 1, v___x_1706_);
return v___x_1708_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar(uint32_t v_c_1709_){
_start:
{
uint8_t v___x_1710_; 
v___x_1710_ = l_Lean_Html_isControl(v_c_1709_);
if (v___x_1710_ == 0)
{
lean_object* v___f_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; uint8_t v___x_1714_; 
v___f_1711_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__0);
v___x_1712_ = lean_obj_once(&l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5, &l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5_once, _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5);
v___x_1713_ = lean_box_uint32(v_c_1709_);
v___x_1714_ = l_List_elem___redArg(v___f_1711_, v___x_1713_, v___x_1712_);
if (v___x_1714_ == 0)
{
uint8_t v___x_1715_; 
v___x_1715_ = l_Lean_Html_isNonCharacter(v_c_1709_);
if (v___x_1715_ == 0)
{
uint8_t v___x_1716_; 
v___x_1716_ = 1;
return v___x_1716_;
}
else
{
return v___x_1710_;
}
}
else
{
return v___x_1710_;
}
}
else
{
uint8_t v___x_1717_; 
v___x_1717_ = 0;
return v___x_1717_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___boxed(lean_object* v_c_1718_){
_start:
{
uint32_t v_c_boxed_1719_; uint8_t v_res_1720_; lean_object* v_r_1721_; 
v_c_boxed_1719_ = lean_unbox_uint32(v_c_1718_);
lean_dec(v_c_1718_);
v_res_1720_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar(v_c_boxed_1719_);
v_r_1721_ = lean_box(v_res_1720_);
return v_r_1721_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameFirstChar(uint32_t v_c_1722_){
_start:
{
uint8_t v___x_1723_; 
v___x_1723_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar(v_c_1722_);
if (v___x_1723_ == 0)
{
return v___x_1723_;
}
else
{
uint32_t v___x_1724_; uint8_t v___x_1725_; 
v___x_1724_ = 123;
v___x_1725_ = lean_uint32_dec_eq(v_c_1722_, v___x_1724_);
if (v___x_1725_ == 0)
{
return v___x_1723_;
}
else
{
uint8_t v___x_1726_; 
v___x_1726_ = 0;
return v___x_1726_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameFirstChar___boxed(lean_object* v_c_1727_){
_start:
{
uint32_t v_c_boxed_1728_; uint8_t v_res_1729_; lean_object* v_r_1730_; 
v_c_boxed_1728_ = lean_unbox_uint32(v_c_1727_);
lean_dec(v_c_1727_);
v_res_1729_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameFirstChar(v_c_boxed_1728_);
v_r_1730_ = lean_box(v_res_1729_);
return v_r_1730_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attrName_formatter(lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_){
_start:
{
lean_object* v___x_1742_; 
v___x_1742_ = ((lean_object*)(l_Lean_Html_Syntax_attrName_formatter___closed__1));
return l_Lean_PrettyPrinter_Formatter_visitAtom(v___x_1742_, v_a_1737_, v_a_1738_, v_a_1739_, v_a_1740_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrName_formatter___boxed(lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_){
_start:
{
lean_object* v_res_1750_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_attrName_formatter(v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_);
v_res_1750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1750_, 0, _res.v0);
}
lean_dec(v_a_1748_);
lean_dec_ref(v_a_1747_);
lean_dec(v_a_1746_);
lean_dec_ref(v_a_1745_);
return v_res_1750_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attrName_parenthesizer___redArg(lean_object* v_a_1751_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_1751_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrName_parenthesizer___redArg___boxed(lean_object* v_a_1755_, lean_object* v_a_1756_){
_start:
{
lean_object* v_res_1757_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_attrName_parenthesizer___redArg(v_a_1755_);
v_res_1757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1757_, 0, _res.v0);
}
lean_dec(v_a_1755_);
return v_res_1757_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attrName_parenthesizer(lean_object* v_a_1758_, lean_object* v_a_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_1759_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrName_parenthesizer___boxed(lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_){
_start:
{
lean_object* v_res_1770_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_attrName_parenthesizer(v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_);
v_res_1770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1770_, 0, _res.v0);
}
lean_dec(v_a_1768_);
lean_dec_ref(v_a_1767_);
lean_dec(v_a_1766_);
lean_dec_ref(v_a_1765_);
return v_res_1770_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attrName___closed__3(void){
_start:
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; 
v___x_1774_ = ((lean_object*)(l_Lean_Html_Syntax_attrName___closed__2));
v___x_1775_ = ((lean_object*)(l_Lean_Html_Syntax_attrName___closed__1));
v___x_1776_ = ((lean_object*)(l_Lean_Html_Syntax_attrName___closed__0));
v___x_1777_ = ((lean_object*)(l_Lean_Html_Syntax_attrName_formatter___closed__1));
v___x_1778_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_parseFirstMany(v___x_1777_, v___x_1776_, v___x_1775_, v___x_1774_);
return v___x_1778_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attrName(void){
_start:
{
lean_object* v___x_1779_; 
v___x_1779_ = lean_obj_once(&l_Lean_Html_Syntax_attrName___closed__3, &l_Lean_Html_Syntax_attrName___closed__3_once, _init_l_Lean_Html_Syntax_attrName___closed__3);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrName_view___redArg(lean_object* v_inst_1781_, lean_object* v_inst_1782_, lean_object* v_a_1783_){
_start:
{
lean_object* v___x_1784_; 
v___x_1784_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___redArg(v_inst_1781_, v_inst_1782_, v_a_1783_);
return v___x_1784_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrName_view___redArg___boxed(lean_object* v_inst_1785_, lean_object* v_inst_1786_, lean_object* v_a_1787_){
_start:
{
lean_object* v_res_1788_; 
v_res_1788_ = l_Lean_Html_Syntax_AttrName_view___redArg(v_inst_1785_, v_inst_1786_, v_a_1787_);
lean_dec(v_a_1787_);
return v_res_1788_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrName_view(lean_object* v_m_1789_, lean_object* v_inst_1790_, lean_object* v_inst_1791_, lean_object* v_a_1792_){
_start:
{
lean_object* v___x_1793_; 
v___x_1793_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_viewNodeAtom___redArg(v_inst_1790_, v_inst_1791_, v_a_1792_);
return v___x_1793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrName_view___boxed(lean_object* v_m_1794_, lean_object* v_inst_1795_, lean_object* v_inst_1796_, lean_object* v_a_1797_){
_start:
{
lean_object* v_res_1798_; 
v_res_1798_ = l_Lean_Html_Syntax_AttrName_view(v_m_1794_, v_inst_1795_, v_inst_1796_, v_a_1797_);
lean_dec(v_a_1797_);
return v_res_1798_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attrVal_formatter(lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_){
_start:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; 
v___x_1817_ = ((lean_object*)(l_Lean_Html_Syntax_attrVal_formatter___closed__1));
v___x_1818_ = ((lean_object*)(l_Lean_Html_Syntax_attrVal_formatter___closed__4));
return l_Lean_PrettyPrinter_Formatter_node_formatter(v___x_1817_, v___x_1818_, v_a_1812_, v_a_1813_, v_a_1814_, v_a_1815_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrVal_formatter___boxed(lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_){
_start:
{
lean_object* v_res_1826_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_attrVal_formatter(v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v_res_1826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1826_, 0, _res.v0);
}
lean_dec(v_a_1824_);
lean_dec_ref(v_a_1823_);
lean_dec(v_a_1822_);
lean_dec_ref(v_a_1821_);
return v_res_1826_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attrVal_parenthesizer(lean_object* v_a_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_){
_start:
{
lean_object* v___x_1839_; lean_object* v___x_1840_; 
v___x_1839_ = ((lean_object*)(l_Lean_Html_Syntax_attrVal_formatter___closed__1));
v___x_1840_ = ((lean_object*)(l_Lean_Html_Syntax_attrVal_parenthesizer___closed__2));
return l_Lean_PrettyPrinter_Parenthesizer_node_parenthesizer(v___x_1839_, v___x_1840_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attrVal_parenthesizer___boxed(lean_object* v_a_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_){
_start:
{
lean_object* v_res_1848_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_attrVal_parenthesizer(v_a_1843_, v_a_1844_, v_a_1845_, v_a_1846_);
v_res_1848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1848_, 0, _res.v0);
}
lean_dec(v_a_1846_);
lean_dec_ref(v_a_1845_);
lean_dec(v_a_1844_);
lean_dec_ref(v_a_1843_);
return v_res_1848_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attrVal___closed__0(void){
_start:
{
uint8_t v___x_1849_; lean_object* v___x_1850_; 
v___x_1849_ = 1;
v___x_1850_ = l_Lean_Html_Syntax_interp(v___x_1849_);
return v___x_1850_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attrVal___closed__1(void){
_start:
{
lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; 
v___x_1851_ = lean_obj_once(&l_Lean_Html_Syntax_attrVal___closed__0, &l_Lean_Html_Syntax_attrVal___closed__0_once, _init_l_Lean_Html_Syntax_attrVal___closed__0);
v___x_1852_ = l_Lean_Parser_strLit;
v___x_1853_ = l_Lean_Parser_orelse(v___x_1852_, v___x_1851_);
return v___x_1853_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attrVal___closed__2(void){
_start:
{
lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; 
v___x_1854_ = lean_obj_once(&l_Lean_Html_Syntax_attrVal___closed__1, &l_Lean_Html_Syntax_attrVal___closed__1_once, _init_l_Lean_Html_Syntax_attrVal___closed__1);
v___x_1855_ = ((lean_object*)(l_Lean_Html_Syntax_attrVal_formatter___closed__1));
v___x_1856_ = l_Lean_Parser_node(v___x_1855_, v___x_1854_);
return v___x_1856_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attrVal(void){
_start:
{
lean_object* v___x_1857_; 
v___x_1857_ = lean_obj_once(&l_Lean_Html_Syntax_attrVal___closed__2, &l_Lean_Html_Syntax_attrVal___closed__2_once, _init_l_Lean_Html_Syntax_attrVal___closed__2);
return v___x_1857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_ctorIdx___impl(lean_object* v_x_1859_){
_start:
{
lean_object* v___x_1860_; 
v___x_1860_ = lean_obj_tag_nat(v_x_1859_);
return v___x_1860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_ctorIdx___impl___boxed(lean_object* v_x_1861_){
_start:
{
lean_object* v_res_1862_; 
v_res_1862_ = l_Lean_Html_Syntax_AttrValView_ctorIdx___impl(v_x_1861_);
lean_dec_ref(v_x_1861_);
return v_res_1862_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_ctorElim___redArg(lean_object* v_t_1863_, lean_object* v_k_1864_){
_start:
{
lean_object* v_stx_1865_; lean_object* v___x_1866_; 
v_stx_1865_ = lean_ctor_get(v_t_1863_, 0);
lean_inc(v_stx_1865_);
lean_dec_ref(v_t_1863_);
v___x_1866_ = lean_apply_1(v_k_1864_, v_stx_1865_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_ctorElim(lean_object* v_motive_1867_, lean_object* v_ctorIdx_1868_, lean_object* v_t_1869_, lean_object* v_h_1870_, lean_object* v_k_1871_){
_start:
{
lean_object* v___x_1872_; 
v___x_1872_ = l_Lean_Html_Syntax_AttrValView_ctorElim___redArg(v_t_1869_, v_k_1871_);
return v___x_1872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_ctorElim___boxed(lean_object* v_motive_1873_, lean_object* v_ctorIdx_1874_, lean_object* v_t_1875_, lean_object* v_h_1876_, lean_object* v_k_1877_){
_start:
{
lean_object* v_res_1878_; 
v_res_1878_ = l_Lean_Html_Syntax_AttrValView_ctorElim(v_motive_1873_, v_ctorIdx_1874_, v_t_1875_, v_h_1876_, v_k_1877_);
lean_dec(v_ctorIdx_1874_);
return v_res_1878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_str_elim___redArg(lean_object* v_t_1879_, lean_object* v_str_1880_){
_start:
{
lean_object* v___x_1881_; 
v___x_1881_ = l_Lean_Html_Syntax_AttrValView_ctorElim___redArg(v_t_1879_, v_str_1880_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_str_elim(lean_object* v_motive_1882_, lean_object* v_t_1883_, lean_object* v_h_1884_, lean_object* v_str_1885_){
_start:
{
lean_object* v___x_1886_; 
v___x_1886_ = l_Lean_Html_Syntax_AttrValView_ctorElim___redArg(v_t_1883_, v_str_1885_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_interp_elim___redArg(lean_object* v_t_1887_, lean_object* v_interp_1888_){
_start:
{
lean_object* v___x_1889_; 
v___x_1889_ = l_Lean_Html_Syntax_AttrValView_ctorElim___redArg(v_t_1887_, v_interp_1888_);
return v___x_1889_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_interp_elim(lean_object* v_motive_1890_, lean_object* v_t_1891_, lean_object* v_h_1892_, lean_object* v_interp_1893_){
_start:
{
lean_object* v___x_1894_; 
v___x_1894_ = l_Lean_Html_Syntax_AttrValView_ctorElim___redArg(v_t_1891_, v_interp_1893_);
return v___x_1894_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3(void){
_start:
{
lean_object* v___x_1901_; lean_object* v___x_1902_; 
v___x_1901_ = lean_unsigned_to_nat(2u);
v___x_1902_ = lean_nat_to_int(v___x_1901_);
return v___x_1902_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4(void){
_start:
{
lean_object* v___x_1903_; lean_object* v___x_1904_; 
v___x_1903_ = lean_unsigned_to_nat(1u);
v___x_1904_ = lean_nat_to_int(v___x_1903_);
return v___x_1904_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr(lean_object* v_x_1911_, lean_object* v_prec_1912_){
_start:
{
if (lean_ptr_tag(v_x_1911_) == 0)
{
lean_object* v_stx_1913_; lean_object* v___y_1915_; lean_object* v___x_1923_; uint8_t v___x_1924_; 
v_stx_1913_ = lean_ctor_get(v_x_1911_, 0);
lean_inc(v_stx_1913_);
lean_dec_ref_known(v_x_1911_, 1);
v___x_1923_ = lean_unsigned_to_nat(1024u);
v___x_1924_ = lean_nat_dec_le(v___x_1923_, v_prec_1912_);
if (v___x_1924_ == 0)
{
lean_object* v___x_1925_; 
v___x_1925_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3);
v___y_1915_ = v___x_1925_;
goto v___jp_1914_;
}
else
{
lean_object* v___x_1926_; 
v___x_1926_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4);
v___y_1915_ = v___x_1926_;
goto v___jp_1914_;
}
v___jp_1914_:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; uint8_t v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; 
v___x_1916_ = ((lean_object*)(l_Lean_Html_Syntax_instReprAttrValView_repr___closed__2));
v___x_1917_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_stx_1913_);
v___x_1918_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1916_);
lean_ctor_set(v___x_1918_, 1, v___x_1917_);
lean_inc(v___y_1915_);
v___x_1919_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1919_, 0, v___y_1915_);
lean_ctor_set(v___x_1919_, 1, v___x_1918_);
v___x_1920_ = 0;
v___x_1921_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1921_, 0, v___x_1919_);
lean_ctor_set_uint8(v___x_1921_, sizeof(void*)*1, v___x_1920_);
v___x_1922_ = l_Repr_addAppParen(v___x_1921_, v_prec_1912_);
return v___x_1922_;
}
}
else
{
lean_object* v_stx_1927_; lean_object* v___y_1929_; lean_object* v___x_1937_; uint8_t v___x_1938_; 
v_stx_1927_ = lean_ctor_get(v_x_1911_, 0);
lean_inc(v_stx_1927_);
lean_dec_ref_known(v_x_1911_, 1);
v___x_1937_ = lean_unsigned_to_nat(1024u);
v___x_1938_ = lean_nat_dec_le(v___x_1937_, v_prec_1912_);
if (v___x_1938_ == 0)
{
lean_object* v___x_1939_; 
v___x_1939_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3);
v___y_1929_ = v___x_1939_;
goto v___jp_1928_;
}
else
{
lean_object* v___x_1940_; 
v___x_1940_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4);
v___y_1929_ = v___x_1940_;
goto v___jp_1928_;
}
v___jp_1928_:
{
lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; uint8_t v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v___x_1930_ = ((lean_object*)(l_Lean_Html_Syntax_instReprAttrValView_repr___closed__7));
v___x_1931_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_stx_1927_);
v___x_1932_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1930_);
lean_ctor_set(v___x_1932_, 1, v___x_1931_);
lean_inc(v___y_1929_);
v___x_1933_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1933_, 0, v___y_1929_);
lean_ctor_set(v___x_1933_, 1, v___x_1932_);
v___x_1934_ = 0;
v___x_1935_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1935_, 0, v___x_1933_);
lean_ctor_set_uint8(v___x_1935_, sizeof(void*)*1, v___x_1934_);
v___x_1936_ = l_Repr_addAppParen(v___x_1935_, v_prec_1912_);
return v___x_1936_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprAttrValView_repr___boxed(lean_object* v_x_1941_, lean_object* v_prec_1942_){
_start:
{
lean_object* v_res_1943_; 
v_res_1943_ = l_Lean_Html_Syntax_instReprAttrValView_repr(v_x_1941_, v_prec_1942_);
lean_dec(v_prec_1942_);
return v_res_1943_;
}
}
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqAttrValView_beq(lean_object* v_x_1950_, lean_object* v_x_1951_){
_start:
{
if (lean_ptr_tag(v_x_1950_) == 0)
{
if (lean_ptr_tag(v_x_1951_) == 0)
{
lean_object* v_stx_1952_; lean_object* v_stx_1953_; uint8_t v___x_1954_; 
v_stx_1952_ = lean_ctor_get(v_x_1950_, 0);
v_stx_1953_ = lean_ctor_get(v_x_1951_, 0);
v___x_1954_ = l_Lean_Syntax_structEq(v_stx_1952_, v_stx_1953_);
return v___x_1954_;
}
else
{
uint8_t v___x_1955_; 
v___x_1955_ = 0;
return v___x_1955_;
}
}
else
{
if (lean_ptr_tag(v_x_1951_) == 1)
{
lean_object* v_stx_1956_; lean_object* v_stx_1957_; uint8_t v___x_1958_; 
v_stx_1956_ = lean_ctor_get(v_x_1950_, 0);
v_stx_1957_ = lean_ctor_get(v_x_1951_, 0);
v___x_1958_ = l_Lean_Syntax_structEq(v_stx_1956_, v_stx_1957_);
return v___x_1958_;
}
else
{
uint8_t v___x_1959_; 
v___x_1959_ = 0;
return v___x_1959_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqAttrValView_beq___boxed(lean_object* v_x_1960_, lean_object* v_x_1961_){
_start:
{
uint8_t v_res_1962_; lean_object* v_r_1963_; 
v_res_1962_ = l_Lean_Html_Syntax_instBEqAttrValView_beq(v_x_1960_, v_x_1961_);
lean_dec_ref(v_x_1961_);
lean_dec_ref(v_x_1960_);
v_r_1963_ = lean_box(v_res_1962_);
return v_r_1963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrVal_view___redArg(lean_object* v_inst_1969_, lean_object* v_inst_1970_, lean_object* v_stx_1971_){
_start:
{
lean_object* v_toApplicative_1972_; lean_object* v_toMonadExceptOf_1973_; lean_object* v_toPure_1974_; lean_object* v___x_1975_; lean_object* v_c_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; uint8_t v___x_1979_; 
v_toApplicative_1972_ = lean_ctor_get(v_inst_1969_, 0);
lean_inc_ref(v_toApplicative_1972_);
lean_dec_ref(v_inst_1969_);
v_toMonadExceptOf_1973_ = lean_ctor_get(v_inst_1970_, 0);
lean_inc_ref(v_toMonadExceptOf_1973_);
lean_dec_ref(v_inst_1970_);
v_toPure_1974_ = lean_ctor_get(v_toApplicative_1972_, 1);
lean_inc(v_toPure_1974_);
lean_dec_ref(v_toApplicative_1972_);
v___x_1975_ = lean_unsigned_to_nat(0u);
v_c_1976_ = l_Lean_Syntax_getArg(v_stx_1971_, v___x_1975_);
lean_inc(v_c_1976_);
v___x_1977_ = l_Lean_Syntax_getKind(v_c_1976_);
v___x_1978_ = ((lean_object*)(l_Lean_Html_Syntax_AttrVal_view___redArg___closed__1));
v___x_1979_ = lean_name_eq(v___x_1977_, v___x_1978_);
if (v___x_1979_ == 0)
{
lean_object* v___x_1980_; uint8_t v___x_1981_; 
v___x_1980_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__4));
v___x_1981_ = lean_name_eq(v___x_1977_, v___x_1980_);
lean_dec(v___x_1977_);
if (v___x_1981_ == 0)
{
lean_object* v___x_1982_; 
lean_dec(v_c_1976_);
lean_dec(v_toPure_1974_);
v___x_1982_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v_toMonadExceptOf_1973_);
return v___x_1982_;
}
else
{
lean_object* v___x_1983_; lean_object* v___x_1984_; 
lean_dec_ref(v_toMonadExceptOf_1973_);
v___x_1983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1983_, 0, v_c_1976_);
v___x_1984_ = lean_apply_2(v_toPure_1974_, lean_box(0), v___x_1983_);
return v___x_1984_;
}
}
else
{
lean_object* v___x_1985_; lean_object* v___x_1986_; 
lean_dec(v___x_1977_);
lean_dec_ref(v_toMonadExceptOf_1973_);
v___x_1985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1985_, 0, v_c_1976_);
v___x_1986_ = lean_apply_2(v_toPure_1974_, lean_box(0), v___x_1985_);
return v___x_1986_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrVal_view___redArg___boxed(lean_object* v_inst_1987_, lean_object* v_inst_1988_, lean_object* v_stx_1989_){
_start:
{
lean_object* v_res_1990_; 
v_res_1990_ = l_Lean_Html_Syntax_AttrVal_view___redArg(v_inst_1987_, v_inst_1988_, v_stx_1989_);
lean_dec(v_stx_1989_);
return v_res_1990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrVal_view(lean_object* v_m_1991_, lean_object* v_inst_1992_, lean_object* v_inst_1993_, lean_object* v_stx_1994_){
_start:
{
lean_object* v___x_1995_; 
v___x_1995_ = l_Lean_Html_Syntax_AttrVal_view___redArg(v_inst_1992_, v_inst_1993_, v_stx_1994_);
return v___x_1995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrVal_view___boxed(lean_object* v_m_1996_, lean_object* v_inst_1997_, lean_object* v_inst_1998_, lean_object* v_stx_1999_){
_start:
{
lean_object* v_res_2000_; 
v_res_2000_ = l_Lean_Html_Syntax_AttrVal_view(v_m_1996_, v_inst_1997_, v_inst_1998_, v_stx_1999_);
lean_dec(v_stx_1999_);
return v_res_2000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_of___redArg(lean_object* v_inst_2001_, lean_object* v_inst_2002_, lean_object* v_stx_2003_){
_start:
{
lean_object* v___x_2004_; 
v___x_2004_ = l_Lean_Html_Syntax_AttrVal_view___redArg(v_inst_2001_, v_inst_2002_, v_stx_2003_);
return v___x_2004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_of___redArg___boxed(lean_object* v_inst_2005_, lean_object* v_inst_2006_, lean_object* v_stx_2007_){
_start:
{
lean_object* v_res_2008_; 
v_res_2008_ = l_Lean_Html_Syntax_AttrValView_of___redArg(v_inst_2005_, v_inst_2006_, v_stx_2007_);
lean_dec(v_stx_2007_);
return v_res_2008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_of(lean_object* v_m_2009_, lean_object* v_inst_2010_, lean_object* v_inst_2011_, lean_object* v_stx_2012_){
_start:
{
lean_object* v___x_2013_; 
v___x_2013_ = l_Lean_Html_Syntax_AttrVal_view___redArg(v_inst_2010_, v_inst_2011_, v_stx_2012_);
return v___x_2013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrValView_of___boxed(lean_object* v_m_2014_, lean_object* v_inst_2015_, lean_object* v_inst_2016_, lean_object* v_stx_2017_){
_start:
{
lean_object* v_res_2018_; 
v_res_2018_ = l_Lean_Html_Syntax_AttrValView_of(v_m_2014_, v_inst_2015_, v_inst_2016_, v_stx_2017_);
lean_dec(v_stx_2017_);
return v_res_2018_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr_formatter___closed__6(void){
_start:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2035_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_attrVal_formatter___boxed), 5, 0);
v___x_2036_ = ((lean_object*)(l_Lean_Html_Syntax_attr_formatter___closed__5));
v___x_2037_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_2037_, 0, v___x_2036_);
lean_closure_set(v___x_2037_, 1, v___x_2035_);
return v___x_2037_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr_formatter___closed__7(void){
_start:
{
lean_object* v___x_2038_; lean_object* v___x_2039_; 
v___x_2038_ = lean_obj_once(&l_Lean_Html_Syntax_attr_formatter___closed__6, &l_Lean_Html_Syntax_attr_formatter___closed__6_once, _init_l_Lean_Html_Syntax_attr_formatter___closed__6);
v___x_2039_ = lean_alloc_closure((void*)(l_Lean_Parser_optional_formatter___boxed), 6, 1);
lean_closure_set(v___x_2039_, 0, v___x_2038_);
return v___x_2039_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr_formatter___closed__8(void){
_start:
{
lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; 
v___x_2040_ = lean_obj_once(&l_Lean_Html_Syntax_attr_formatter___closed__7, &l_Lean_Html_Syntax_attr_formatter___closed__7_once, _init_l_Lean_Html_Syntax_attr_formatter___closed__7);
v___x_2041_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_attrName_formatter___boxed), 5, 0);
v___x_2042_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_2042_, 0, v___x_2041_);
lean_closure_set(v___x_2042_, 1, v___x_2040_);
return v___x_2042_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr_formatter___closed__11(void){
_start:
{
lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; 
v___x_2049_ = ((lean_object*)(l_Lean_Html_Syntax_attr_formatter___closed__10));
v___x_2050_ = lean_obj_once(&l_Lean_Html_Syntax_attr_formatter___closed__8, &l_Lean_Html_Syntax_attr_formatter___closed__8_once, _init_l_Lean_Html_Syntax_attr_formatter___closed__8);
v___x_2051_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_orelse_formatter___boxed), 7, 2);
lean_closure_set(v___x_2051_, 0, v___x_2050_);
lean_closure_set(v___x_2051_, 1, v___x_2049_);
return v___x_2051_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attr_formatter(lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_){
_start:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; 
v___x_2057_ = ((lean_object*)(l_Lean_Html_Syntax_attr_formatter___closed__1));
v___x_2058_ = lean_obj_once(&l_Lean_Html_Syntax_attr_formatter___closed__11, &l_Lean_Html_Syntax_attr_formatter___closed__11_once, _init_l_Lean_Html_Syntax_attr_formatter___closed__11);
return l_Lean_PrettyPrinter_Formatter_node_formatter(v___x_2057_, v___x_2058_, v_a_2052_, v_a_2053_, v_a_2054_, v_a_2055_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attr_formatter___boxed(lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_){
_start:
{
lean_object* v_res_2066_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_attr_formatter(v_a_2061_, v_a_2062_, v_a_2063_, v_a_2064_);
v_res_2066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2066_, 0, _res.v0);
}
lean_dec(v_a_2064_);
lean_dec_ref(v_a_2063_);
lean_dec(v_a_2062_);
lean_dec_ref(v_a_2061_);
return v_res_2066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attr_parenthesizer___lam__0(lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_){
_start:
{
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v___y_2068_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attr_parenthesizer___lam__0___boxed(lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_){
_start:
{
lean_object* v_res_2079_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_attr_parenthesizer___lam__0(v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_);
v_res_2079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2079_, 0, _res.v0);
}
lean_dec(v___y_2077_);
lean_dec_ref(v___y_2076_);
lean_dec(v___y_2075_);
lean_dec_ref(v___y_2074_);
return v_res_2079_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr_parenthesizer___closed__2(void){
_start:
{
lean_object* v___x_2083_; lean_object* v___f_2084_; lean_object* v___x_2085_; 
v___x_2083_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_attrVal_parenthesizer___boxed), 5, 0);
v___f_2084_ = ((lean_object*)(l_Lean_Html_Syntax_attr_parenthesizer___closed__1));
v___x_2085_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed), 7, 2);
lean_closure_set(v___x_2085_, 0, v___f_2084_);
lean_closure_set(v___x_2085_, 1, v___x_2083_);
return v___x_2085_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr_parenthesizer___closed__3(void){
_start:
{
lean_object* v___x_2086_; lean_object* v___x_2087_; 
v___x_2086_ = lean_obj_once(&l_Lean_Html_Syntax_attr_parenthesizer___closed__2, &l_Lean_Html_Syntax_attr_parenthesizer___closed__2_once, _init_l_Lean_Html_Syntax_attr_parenthesizer___closed__2);
v___x_2087_ = lean_alloc_closure((void*)(l_Lean_Parser_optional_parenthesizer___boxed), 6, 1);
lean_closure_set(v___x_2087_, 0, v___x_2086_);
return v___x_2087_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr_parenthesizer___closed__4(void){
_start:
{
lean_object* v___x_2088_; lean_object* v___f_2089_; lean_object* v___x_2090_; 
v___x_2088_ = lean_obj_once(&l_Lean_Html_Syntax_attr_parenthesizer___closed__3, &l_Lean_Html_Syntax_attr_parenthesizer___closed__3_once, _init_l_Lean_Html_Syntax_attr_parenthesizer___closed__3);
v___f_2089_ = ((lean_object*)(l_Lean_Html_Syntax_attr_parenthesizer___closed__0));
v___x_2090_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed), 7, 2);
lean_closure_set(v___x_2090_, 0, v___f_2089_);
lean_closure_set(v___x_2090_, 1, v___x_2088_);
return v___x_2090_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr_parenthesizer___closed__7(void){
_start:
{
lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; 
v___x_2097_ = ((lean_object*)(l_Lean_Html_Syntax_attr_parenthesizer___closed__6));
v___x_2098_ = lean_obj_once(&l_Lean_Html_Syntax_attr_parenthesizer___closed__4, &l_Lean_Html_Syntax_attr_parenthesizer___closed__4_once, _init_l_Lean_Html_Syntax_attr_parenthesizer___closed__4);
v___x_2099_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Parenthesizer_orelse_parenthesizer___boxed), 7, 2);
lean_closure_set(v___x_2099_, 0, v___x_2098_);
lean_closure_set(v___x_2099_, 1, v___x_2097_);
return v___x_2099_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_attr_parenthesizer(lean_object* v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_){
_start:
{
lean_object* v___x_2105_; lean_object* v___x_2106_; 
v___x_2105_ = ((lean_object*)(l_Lean_Html_Syntax_attr_formatter___closed__1));
v___x_2106_ = lean_obj_once(&l_Lean_Html_Syntax_attr_parenthesizer___closed__7, &l_Lean_Html_Syntax_attr_parenthesizer___closed__7_once, _init_l_Lean_Html_Syntax_attr_parenthesizer___closed__7);
return l_Lean_PrettyPrinter_Parenthesizer_node_parenthesizer(v___x_2105_, v___x_2106_, v_a_2100_, v_a_2101_, v_a_2102_, v_a_2103_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_attr_parenthesizer___boxed(lean_object* v_a_2109_, lean_object* v_a_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_){
_start:
{
lean_object* v_res_2114_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_attr_parenthesizer(v_a_2109_, v_a_2110_, v_a_2111_, v_a_2112_);
v_res_2114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2114_, 0, _res.v0);
}
lean_dec(v_a_2112_);
lean_dec_ref(v_a_2111_);
lean_dec(v_a_2110_);
lean_dec_ref(v_a_2109_);
return v_res_2114_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr___closed__0(void){
_start:
{
lean_object* v___x_2115_; uint8_t v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; 
v___x_2115_ = ((lean_object*)(l_Lean_Html_Syntax_attr_formatter___closed__4));
v___x_2116_ = 1;
v___x_2117_ = ((lean_object*)(l_Lean_Html_Syntax_attr_formatter___closed__2));
v___x_2118_ = l_Lean_Html_Syntax_rawSymbol(v___x_2117_, v___x_2116_, v___x_2115_);
return v___x_2118_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr___closed__1(void){
_start:
{
lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; 
v___x_2119_ = l_Lean_Html_Syntax_attrVal;
v___x_2120_ = lean_obj_once(&l_Lean_Html_Syntax_attr___closed__0, &l_Lean_Html_Syntax_attr___closed__0_once, _init_l_Lean_Html_Syntax_attr___closed__0);
v___x_2121_ = l_Lean_Parser_andthen(v___x_2120_, v___x_2119_);
return v___x_2121_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr___closed__2(void){
_start:
{
lean_object* v___x_2122_; lean_object* v___x_2123_; 
v___x_2122_ = lean_obj_once(&l_Lean_Html_Syntax_attr___closed__1, &l_Lean_Html_Syntax_attr___closed__1_once, _init_l_Lean_Html_Syntax_attr___closed__1);
v___x_2123_ = l_Lean_Parser_optional(v___x_2122_);
return v___x_2123_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr___closed__3(void){
_start:
{
lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; 
v___x_2124_ = lean_obj_once(&l_Lean_Html_Syntax_attr___closed__2, &l_Lean_Html_Syntax_attr___closed__2_once, _init_l_Lean_Html_Syntax_attr___closed__2);
v___x_2125_ = l_Lean_Html_Syntax_attrName;
v___x_2126_ = l_Lean_Parser_andthen(v___x_2125_, v___x_2124_);
return v___x_2126_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr___closed__4(void){
_start:
{
uint8_t v___x_2127_; lean_object* v___x_2128_; 
v___x_2127_ = 1;
v___x_2128_ = l_Lean_Html_Syntax_interpMany(v___x_2127_);
return v___x_2128_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr___closed__5(void){
_start:
{
lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; 
v___x_2129_ = lean_obj_once(&l_Lean_Html_Syntax_attrVal___closed__0, &l_Lean_Html_Syntax_attrVal___closed__0_once, _init_l_Lean_Html_Syntax_attrVal___closed__0);
v___x_2130_ = lean_obj_once(&l_Lean_Html_Syntax_attr___closed__4, &l_Lean_Html_Syntax_attr___closed__4_once, _init_l_Lean_Html_Syntax_attr___closed__4);
v___x_2131_ = l_Lean_Parser_orelse(v___x_2130_, v___x_2129_);
return v___x_2131_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr___closed__6(void){
_start:
{
lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; 
v___x_2132_ = lean_obj_once(&l_Lean_Html_Syntax_attr___closed__5, &l_Lean_Html_Syntax_attr___closed__5_once, _init_l_Lean_Html_Syntax_attr___closed__5);
v___x_2133_ = lean_obj_once(&l_Lean_Html_Syntax_attr___closed__3, &l_Lean_Html_Syntax_attr___closed__3_once, _init_l_Lean_Html_Syntax_attr___closed__3);
v___x_2134_ = l_Lean_Parser_orelse(v___x_2133_, v___x_2132_);
return v___x_2134_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr___closed__7(void){
_start:
{
lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; 
v___x_2135_ = lean_obj_once(&l_Lean_Html_Syntax_attr___closed__6, &l_Lean_Html_Syntax_attr___closed__6_once, _init_l_Lean_Html_Syntax_attr___closed__6);
v___x_2136_ = ((lean_object*)(l_Lean_Html_Syntax_attr_formatter___closed__1));
v___x_2137_ = l_Lean_Parser_node(v___x_2136_, v___x_2135_);
return v___x_2137_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_attr(void){
_start:
{
lean_object* v___x_2138_; 
v___x_2138_ = lean_obj_once(&l_Lean_Html_Syntax_attr___closed__7, &l_Lean_Html_Syntax_attr___closed__7_once, _init_l_Lean_Html_Syntax_attr___closed__7);
return v___x_2138_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__6(void){
_start:
{
lean_object* v___x_2152_; lean_object* v___x_2153_; 
v___x_2152_ = lean_unsigned_to_nat(6u);
v___x_2153_ = lean_nat_to_int(v___x_2152_);
return v___x_2153_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; 
v___x_2157_ = lean_unsigned_to_nat(7u);
v___x_2158_ = lean_nat_to_int(v___x_2157_);
return v___x_2158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___redArg(lean_object* v_x_2159_){
_start:
{
lean_object* v_name_2160_; lean_object* v_eq_2161_; lean_object* v_val_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; uint8_t v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
v_name_2160_ = lean_ctor_get(v_x_2159_, 0);
lean_inc(v_name_2160_);
v_eq_2161_ = lean_ctor_get(v_x_2159_, 1);
lean_inc(v_eq_2161_);
v_val_2162_ = lean_ctor_get(v_x_2159_, 2);
lean_inc(v_val_2162_);
lean_dec_ref(v_x_2159_);
v___x_2163_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5));
v___x_2164_ = ((lean_object*)(l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__3));
v___x_2165_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12);
v___x_2166_ = lean_unsigned_to_nat(0u);
v___x_2167_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_name_2160_);
v___x_2168_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2168_, 0, v___x_2165_);
lean_ctor_set(v___x_2168_, 1, v___x_2167_);
v___x_2169_ = 0;
v___x_2170_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2170_, 0, v___x_2168_);
lean_ctor_set_uint8(v___x_2170_, sizeof(void*)*1, v___x_2169_);
v___x_2171_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2171_, 0, v___x_2164_);
lean_ctor_set(v___x_2171_, 1, v___x_2170_);
v___x_2172_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__9));
v___x_2173_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2173_, 0, v___x_2171_);
lean_ctor_set(v___x_2173_, 1, v___x_2172_);
v___x_2174_ = lean_box(1);
v___x_2175_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2175_, 0, v___x_2173_);
lean_ctor_set(v___x_2175_, 1, v___x_2174_);
v___x_2176_ = ((lean_object*)(l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__5));
v___x_2177_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2177_, 0, v___x_2175_);
lean_ctor_set(v___x_2177_, 1, v___x_2176_);
v___x_2178_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2178_, 0, v___x_2177_);
lean_ctor_set(v___x_2178_, 1, v___x_2163_);
v___x_2179_ = lean_obj_once(&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__6, &l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__6_once, _init_l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__6);
v___x_2180_ = l_Lean_Syntax_instRepr_repr(v_eq_2161_, v___x_2166_);
v___x_2181_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2181_, 0, v___x_2179_);
lean_ctor_set(v___x_2181_, 1, v___x_2180_);
v___x_2182_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2182_, 0, v___x_2181_);
lean_ctor_set_uint8(v___x_2182_, sizeof(void*)*1, v___x_2169_);
v___x_2183_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2183_, 0, v___x_2178_);
lean_ctor_set(v___x_2183_, 1, v___x_2182_);
v___x_2184_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2184_, 0, v___x_2183_);
lean_ctor_set(v___x_2184_, 1, v___x_2172_);
v___x_2185_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2185_, 0, v___x_2184_);
lean_ctor_set(v___x_2185_, 1, v___x_2174_);
v___x_2186_ = ((lean_object*)(l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__8));
v___x_2187_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2187_, 0, v___x_2185_);
lean_ctor_set(v___x_2187_, 1, v___x_2186_);
v___x_2188_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2187_);
lean_ctor_set(v___x_2188_, 1, v___x_2163_);
v___x_2189_ = lean_obj_once(&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__9, &l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__9_once, _init_l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__9);
v___x_2190_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_val_2162_);
v___x_2191_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2191_, 0, v___x_2189_);
lean_ctor_set(v___x_2191_, 1, v___x_2190_);
v___x_2192_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2192_, 0, v___x_2191_);
lean_ctor_set_uint8(v___x_2192_, sizeof(void*)*1, v___x_2169_);
v___x_2193_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2193_, 0, v___x_2188_);
lean_ctor_set(v___x_2193_, 1, v___x_2192_);
v___x_2194_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18);
v___x_2195_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__19));
v___x_2196_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2195_);
lean_ctor_set(v___x_2196_, 1, v___x_2193_);
v___x_2197_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__20));
v___x_2198_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2196_);
lean_ctor_set(v___x_2198_, 1, v___x_2197_);
v___x_2199_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2199_, 0, v___x_2194_);
lean_ctor_set(v___x_2199_, 1, v___x_2198_);
v___x_2200_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2200_, 0, v___x_2199_);
lean_ctor_set_uint8(v___x_2200_, sizeof(void*)*1, v___x_2169_);
return v___x_2200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr(lean_object* v_x_2201_, lean_object* v_prec_2202_){
_start:
{
lean_object* v___x_2203_; 
v___x_2203_ = l_Lean_Html_Syntax_instReprValAttrView_repr___redArg(v_x_2201_);
return v___x_2203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprValAttrView_repr___boxed(lean_object* v_x_2204_, lean_object* v_prec_2205_){
_start:
{
lean_object* v_res_2206_; 
v_res_2206_ = l_Lean_Html_Syntax_instReprValAttrView_repr(v_x_2204_, v_prec_2205_);
lean_dec(v_prec_2205_);
return v_res_2206_;
}
}
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqValAttrView_beq(lean_object* v_x_2213_, lean_object* v_x_2214_){
_start:
{
lean_object* v_name_2215_; lean_object* v_eq_2216_; lean_object* v_val_2217_; lean_object* v_name_2218_; lean_object* v_eq_2219_; lean_object* v_val_2220_; uint8_t v___x_2221_; 
v_name_2215_ = lean_ctor_get(v_x_2213_, 0);
v_eq_2216_ = lean_ctor_get(v_x_2213_, 1);
v_val_2217_ = lean_ctor_get(v_x_2213_, 2);
v_name_2218_ = lean_ctor_get(v_x_2214_, 0);
v_eq_2219_ = lean_ctor_get(v_x_2214_, 1);
v_val_2220_ = lean_ctor_get(v_x_2214_, 2);
v___x_2221_ = l_Lean_Syntax_structEq(v_name_2215_, v_name_2218_);
if (v___x_2221_ == 0)
{
return v___x_2221_;
}
else
{
uint8_t v___x_2222_; 
v___x_2222_ = l_Lean_Syntax_structEq(v_eq_2216_, v_eq_2219_);
if (v___x_2222_ == 0)
{
return v___x_2222_;
}
else
{
uint8_t v___x_2223_; 
v___x_2223_ = l_Lean_Syntax_structEq(v_val_2217_, v_val_2220_);
return v___x_2223_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqValAttrView_beq___boxed(lean_object* v_x_2224_, lean_object* v_x_2225_){
_start:
{
uint8_t v_res_2226_; lean_object* v_r_2227_; 
v_res_2226_ = l_Lean_Html_Syntax_instBEqValAttrView_beq(v_x_2224_, v_x_2225_);
lean_dec_ref(v_x_2225_);
lean_dec_ref(v_x_2224_);
v_r_2227_ = lean_box(v_res_2226_);
return v_r_2227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_ctorIdx___impl(lean_object* v_x_2230_){
_start:
{
lean_object* v___x_2231_; 
v___x_2231_ = lean_obj_tag_nat(v_x_2230_);
return v___x_2231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_ctorIdx___impl___boxed(lean_object* v_x_2232_){
_start:
{
lean_object* v_res_2233_; 
v_res_2233_ = l_Lean_Html_Syntax_AttrView_ctorIdx___impl(v_x_2232_);
lean_dec_ref(v_x_2232_);
return v_res_2233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_ctorElim___redArg(lean_object* v_t_2234_, lean_object* v_k_2235_){
_start:
{
switch(lean_ptr_tag(v_t_2234_))
{
case 0:
{
lean_object* v_stx_2236_; lean_object* v___x_2237_; 
v_stx_2236_ = lean_ctor_get(v_t_2234_, 0);
lean_inc_ref(v_stx_2236_);
lean_dec_ref_known(v_t_2234_, 1);
v___x_2237_ = lean_apply_1(v_k_2235_, v_stx_2236_);
return v___x_2237_;
}
case 1:
{
lean_object* v_stx_2238_; lean_object* v___x_2239_; 
v_stx_2238_ = lean_ctor_get(v_t_2234_, 0);
lean_inc(v_stx_2238_);
lean_dec_ref_known(v_t_2234_, 1);
v___x_2239_ = lean_apply_1(v_k_2235_, v_stx_2238_);
return v___x_2239_;
}
case 2:
{
uint8_t v_isMany_2240_; lean_object* v_stx_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
v_isMany_2240_ = lean_ctor_get_uint8(v_t_2234_, sizeof(void*)*1);
v_stx_2241_ = lean_ctor_get(v_t_2234_, 0);
lean_inc(v_stx_2241_);
lean_dec_ref_known(v_t_2234_, 1);
v___x_2242_ = lean_box(v_isMany_2240_);
v___x_2243_ = lean_apply_2(v_k_2235_, v___x_2242_, v_stx_2241_);
return v___x_2243_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_ctorElim(lean_object* v_motive_2244_, lean_object* v_ctorIdx_2245_, lean_object* v_t_2246_, lean_object* v_h_2247_, lean_object* v_k_2248_){
_start:
{
lean_object* v___x_2249_; 
v___x_2249_ = l_Lean_Html_Syntax_AttrView_ctorElim___redArg(v_t_2246_, v_k_2248_);
return v___x_2249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_ctorElim___boxed(lean_object* v_motive_2250_, lean_object* v_ctorIdx_2251_, lean_object* v_t_2252_, lean_object* v_h_2253_, lean_object* v_k_2254_){
_start:
{
lean_object* v_res_2255_; 
v_res_2255_ = l_Lean_Html_Syntax_AttrView_ctorElim(v_motive_2250_, v_ctorIdx_2251_, v_t_2252_, v_h_2253_, v_k_2254_);
lean_dec(v_ctorIdx_2251_);
return v_res_2255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_val_elim___redArg(lean_object* v_t_2256_, lean_object* v_val_2257_){
_start:
{
lean_object* v___x_2258_; 
v___x_2258_ = l_Lean_Html_Syntax_AttrView_ctorElim___redArg(v_t_2256_, v_val_2257_);
return v___x_2258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_val_elim(lean_object* v_motive_2259_, lean_object* v_t_2260_, lean_object* v_h_2261_, lean_object* v_val_2262_){
_start:
{
lean_object* v___x_2263_; 
v___x_2263_ = l_Lean_Html_Syntax_AttrView_ctorElim___redArg(v_t_2260_, v_val_2262_);
return v___x_2263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_bool_elim___redArg(lean_object* v_t_2264_, lean_object* v_bool_2265_){
_start:
{
lean_object* v___x_2266_; 
v___x_2266_ = l_Lean_Html_Syntax_AttrView_ctorElim___redArg(v_t_2264_, v_bool_2265_);
return v___x_2266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_bool_elim(lean_object* v_motive_2267_, lean_object* v_t_2268_, lean_object* v_h_2269_, lean_object* v_bool_2270_){
_start:
{
lean_object* v___x_2271_; 
v___x_2271_ = l_Lean_Html_Syntax_AttrView_ctorElim___redArg(v_t_2268_, v_bool_2270_);
return v___x_2271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_interp_elim___redArg(lean_object* v_t_2272_, lean_object* v_interp_2273_){
_start:
{
lean_object* v___x_2274_; 
v___x_2274_ = l_Lean_Html_Syntax_AttrView_ctorElim___redArg(v_t_2272_, v_interp_2273_);
return v___x_2274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_interp_elim(lean_object* v_motive_2275_, lean_object* v_t_2276_, lean_object* v_h_2277_, lean_object* v_interp_2278_){
_start:
{
lean_object* v___x_2279_; 
v___x_2279_ = l_Lean_Html_Syntax_AttrView_ctorElim___redArg(v_t_2276_, v_interp_2278_);
return v___x_2279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprAttrView_repr(lean_object* v_x_2298_, lean_object* v_prec_2299_){
_start:
{
switch(lean_ptr_tag(v_x_2298_))
{
case 0:
{
lean_object* v_stx_2300_; lean_object* v___y_2302_; lean_object* v___x_2310_; uint8_t v___x_2311_; 
v_stx_2300_ = lean_ctor_get(v_x_2298_, 0);
lean_inc_ref(v_stx_2300_);
lean_dec_ref_known(v_x_2298_, 1);
v___x_2310_ = lean_unsigned_to_nat(1024u);
v___x_2311_ = lean_nat_dec_le(v___x_2310_, v_prec_2299_);
if (v___x_2311_ == 0)
{
lean_object* v___x_2312_; 
v___x_2312_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3);
v___y_2302_ = v___x_2312_;
goto v___jp_2301_;
}
else
{
lean_object* v___x_2313_; 
v___x_2313_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4);
v___y_2302_ = v___x_2313_;
goto v___jp_2301_;
}
v___jp_2301_:
{
lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; uint8_t v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; 
v___x_2303_ = ((lean_object*)(l_Lean_Html_Syntax_instReprAttrView_repr___closed__2));
v___x_2304_ = l_Lean_Html_Syntax_instReprValAttrView_repr___redArg(v_stx_2300_);
v___x_2305_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2305_, 0, v___x_2303_);
lean_ctor_set(v___x_2305_, 1, v___x_2304_);
lean_inc(v___y_2302_);
v___x_2306_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2306_, 0, v___y_2302_);
lean_ctor_set(v___x_2306_, 1, v___x_2305_);
v___x_2307_ = 0;
v___x_2308_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2308_, 0, v___x_2306_);
lean_ctor_set_uint8(v___x_2308_, sizeof(void*)*1, v___x_2307_);
v___x_2309_ = l_Repr_addAppParen(v___x_2308_, v_prec_2299_);
return v___x_2309_;
}
}
case 1:
{
lean_object* v_stx_2314_; lean_object* v___y_2316_; lean_object* v___x_2324_; uint8_t v___x_2325_; 
v_stx_2314_ = lean_ctor_get(v_x_2298_, 0);
lean_inc(v_stx_2314_);
lean_dec_ref_known(v_x_2298_, 1);
v___x_2324_ = lean_unsigned_to_nat(1024u);
v___x_2325_ = lean_nat_dec_le(v___x_2324_, v_prec_2299_);
if (v___x_2325_ == 0)
{
lean_object* v___x_2326_; 
v___x_2326_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3);
v___y_2316_ = v___x_2326_;
goto v___jp_2315_;
}
else
{
lean_object* v___x_2327_; 
v___x_2327_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4);
v___y_2316_ = v___x_2327_;
goto v___jp_2315_;
}
v___jp_2315_:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; uint8_t v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; 
v___x_2317_ = ((lean_object*)(l_Lean_Html_Syntax_instReprAttrView_repr___closed__5));
v___x_2318_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_stx_2314_);
v___x_2319_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2319_, 0, v___x_2317_);
lean_ctor_set(v___x_2319_, 1, v___x_2318_);
lean_inc(v___y_2316_);
v___x_2320_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2320_, 0, v___y_2316_);
lean_ctor_set(v___x_2320_, 1, v___x_2319_);
v___x_2321_ = 0;
v___x_2322_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2322_, 0, v___x_2320_);
lean_ctor_set_uint8(v___x_2322_, sizeof(void*)*1, v___x_2321_);
v___x_2323_ = l_Repr_addAppParen(v___x_2322_, v_prec_2299_);
return v___x_2323_;
}
}
case 2:
{
uint8_t v_isMany_2328_; lean_object* v_stx_2329_; lean_object* v___x_2331_; uint8_t v_isShared_2332_; uint8_t v_isSharedCheck_2352_; 
v_isMany_2328_ = lean_ctor_get_uint8(v_x_2298_, sizeof(void*)*1);
v_stx_2329_ = lean_ctor_get(v_x_2298_, 0);
v_isSharedCheck_2352_ = !lean_is_exclusive(v_x_2298_);
if (v_isSharedCheck_2352_ == 0)
{
v___x_2331_ = v_x_2298_;
v_isShared_2332_ = v_isSharedCheck_2352_;
goto v_resetjp_2330_;
}
else
{
lean_inc(v_stx_2329_);
lean_dec(v_x_2298_);
v___x_2331_ = lean_box(0);
v_isShared_2332_ = v_isSharedCheck_2352_;
goto v_resetjp_2330_;
}
v_resetjp_2330_:
{
lean_object* v___y_2334_; lean_object* v___x_2348_; uint8_t v___x_2349_; 
v___x_2348_ = lean_unsigned_to_nat(1024u);
v___x_2349_ = lean_nat_dec_le(v___x_2348_, v_prec_2299_);
if (v___x_2349_ == 0)
{
lean_object* v___x_2350_; 
v___x_2350_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3);
v___y_2334_ = v___x_2350_;
goto v___jp_2333_;
}
else
{
lean_object* v___x_2351_; 
v___x_2351_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4);
v___y_2334_ = v___x_2351_;
goto v___jp_2333_;
}
v___jp_2333_:
{
lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; uint8_t v___x_2343_; lean_object* v___x_2345_; 
v___x_2335_ = lean_box(1);
v___x_2336_ = ((lean_object*)(l_Lean_Html_Syntax_instReprAttrView_repr___closed__8));
v___x_2337_ = l_Bool_repr___redArg(v_isMany_2328_);
v___x_2338_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2338_, 0, v___x_2336_);
lean_ctor_set(v___x_2338_, 1, v___x_2337_);
v___x_2339_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2339_, 0, v___x_2338_);
lean_ctor_set(v___x_2339_, 1, v___x_2335_);
v___x_2340_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_stx_2329_);
v___x_2341_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2341_, 0, v___x_2339_);
lean_ctor_set(v___x_2341_, 1, v___x_2340_);
lean_inc(v___y_2334_);
v___x_2342_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2342_, 0, v___y_2334_);
lean_ctor_set(v___x_2342_, 1, v___x_2341_);
v___x_2343_ = 0;
if (v_isShared_2332_ == 0)
{
lean_ctor_set_tag(v___x_2331_, 6);
lean_ctor_set(v___x_2331_, 0, v___x_2342_);
v___x_2345_ = v___x_2331_;
goto v_reusejp_2344_;
}
else
{
lean_object* v_reuseFailAlloc_2347_; 
v_reuseFailAlloc_2347_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2347_, 0, v___x_2342_);
v___x_2345_ = v_reuseFailAlloc_2347_;
goto v_reusejp_2344_;
}
v_reusejp_2344_:
{
lean_object* v___x_2346_; 
lean_ctor_set_uint8(v___x_2345_, sizeof(void*)*1, v___x_2343_);
v___x_2346_ = l_Repr_addAppParen(v___x_2345_, v_prec_2299_);
return v___x_2346_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprAttrView_repr___boxed(lean_object* v_x_2353_, lean_object* v_prec_2354_){
_start:
{
lean_object* v_res_2355_; 
v_res_2355_ = l_Lean_Html_Syntax_instReprAttrView_repr(v_x_2353_, v_prec_2354_);
lean_dec(v_prec_2354_);
return v_res_2355_;
}
}
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqAttrView_beq(lean_object* v_x_2362_, lean_object* v_x_2363_){
_start:
{
switch(lean_ptr_tag(v_x_2362_))
{
case 0:
{
if (lean_ptr_tag(v_x_2363_) == 0)
{
lean_object* v_stx_2364_; lean_object* v_stx_2365_; uint8_t v___x_2366_; 
v_stx_2364_ = lean_ctor_get(v_x_2362_, 0);
v_stx_2365_ = lean_ctor_get(v_x_2363_, 0);
v___x_2366_ = l_Lean_Html_Syntax_instBEqValAttrView_beq(v_stx_2364_, v_stx_2365_);
return v___x_2366_;
}
else
{
uint8_t v___x_2367_; 
v___x_2367_ = 0;
return v___x_2367_;
}
}
case 1:
{
if (lean_ptr_tag(v_x_2363_) == 1)
{
lean_object* v_stx_2368_; lean_object* v_stx_2369_; uint8_t v___x_2370_; 
v_stx_2368_ = lean_ctor_get(v_x_2362_, 0);
v_stx_2369_ = lean_ctor_get(v_x_2363_, 0);
v___x_2370_ = l_Lean_Syntax_structEq(v_stx_2368_, v_stx_2369_);
return v___x_2370_;
}
else
{
uint8_t v___x_2371_; 
v___x_2371_ = 0;
return v___x_2371_;
}
}
case 2:
{
if (lean_ptr_tag(v_x_2363_) == 2)
{
uint8_t v_isMany_2372_; 
v_isMany_2372_ = lean_ctor_get_uint8(v_x_2363_, sizeof(void*)*1);
if (v_isMany_2372_ == 0)
{
uint8_t v_isMany_2373_; 
v_isMany_2373_ = lean_ctor_get_uint8(v_x_2362_, sizeof(void*)*1);
if (v_isMany_2373_ == 0)
{
lean_object* v_stx_2374_; lean_object* v_stx_2375_; uint8_t v___x_2376_; 
v_stx_2374_ = lean_ctor_get(v_x_2362_, 0);
v_stx_2375_ = lean_ctor_get(v_x_2363_, 0);
v___x_2376_ = l_Lean_Syntax_structEq(v_stx_2374_, v_stx_2375_);
return v___x_2376_;
}
else
{
return v_isMany_2372_;
}
}
else
{
uint8_t v_isMany_2377_; 
v_isMany_2377_ = lean_ctor_get_uint8(v_x_2362_, sizeof(void*)*1);
if (v_isMany_2377_ == 0)
{
return v_isMany_2377_;
}
else
{
lean_object* v_stx_2378_; lean_object* v_stx_2379_; uint8_t v___x_2380_; 
v_stx_2378_ = lean_ctor_get(v_x_2362_, 0);
v_stx_2379_ = lean_ctor_get(v_x_2363_, 0);
v___x_2380_ = l_Lean_Syntax_structEq(v_stx_2378_, v_stx_2379_);
return v___x_2380_;
}
}
}
else
{
uint8_t v___x_2381_; 
v___x_2381_ = 0;
return v___x_2381_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqAttrView_beq___boxed(lean_object* v_x_2382_, lean_object* v_x_2383_){
_start:
{
uint8_t v_res_2384_; lean_object* v_r_2385_; 
v_res_2384_ = l_Lean_Html_Syntax_instBEqAttrView_beq(v_x_2382_, v_x_2383_);
lean_dec_ref(v_x_2383_);
lean_dec_ref(v_x_2382_);
v_r_2385_ = lean_box(v_res_2384_);
return v_r_2385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Attr_view___redArg(lean_object* v_inst_2388_, lean_object* v_inst_2389_, lean_object* v_stx_2390_){
_start:
{
lean_object* v_toApplicative_2391_; lean_object* v_toMonadExceptOf_2392_; lean_object* v___x_2394_; uint8_t v_isShared_2395_; uint8_t v_isSharedCheck_2424_; 
v_toApplicative_2391_ = lean_ctor_get(v_inst_2388_, 0);
lean_inc_ref(v_toApplicative_2391_);
lean_dec_ref(v_inst_2388_);
v_toMonadExceptOf_2392_ = lean_ctor_get(v_inst_2389_, 0);
v_isSharedCheck_2424_ = !lean_is_exclusive(v_inst_2389_);
if (v_isSharedCheck_2424_ == 0)
{
lean_object* v_unused_2425_; lean_object* v_unused_2426_; 
v_unused_2425_ = lean_ctor_get(v_inst_2389_, 2);
lean_dec(v_unused_2425_);
v_unused_2426_ = lean_ctor_get(v_inst_2389_, 1);
lean_dec(v_unused_2426_);
v___x_2394_ = v_inst_2389_;
v_isShared_2395_ = v_isSharedCheck_2424_;
goto v_resetjp_2393_;
}
else
{
lean_inc(v_toMonadExceptOf_2392_);
lean_dec(v_inst_2389_);
v___x_2394_ = lean_box(0);
v_isShared_2395_ = v_isSharedCheck_2424_;
goto v_resetjp_2393_;
}
v_resetjp_2393_:
{
lean_object* v_toPure_2396_; lean_object* v___x_2397_; lean_object* v_c_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; uint8_t v___x_2401_; 
v_toPure_2396_ = lean_ctor_get(v_toApplicative_2391_, 1);
lean_inc(v_toPure_2396_);
lean_dec_ref(v_toApplicative_2391_);
v___x_2397_ = lean_unsigned_to_nat(0u);
v_c_2398_ = l_Lean_Syntax_getArg(v_stx_2390_, v___x_2397_);
lean_inc(v_c_2398_);
v___x_2399_ = l_Lean_Syntax_getKind(v_c_2398_);
v___x_2400_ = ((lean_object*)(l_Lean_Html_Syntax_attrName_formatter___closed__1));
v___x_2401_ = lean_name_eq(v___x_2399_, v___x_2400_);
if (v___x_2401_ == 0)
{
lean_object* v___x_2402_; uint8_t v___x_2403_; 
lean_del_object(v___x_2394_);
v___x_2402_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__1));
v___x_2403_ = lean_name_eq(v___x_2399_, v___x_2402_);
if (v___x_2403_ == 0)
{
lean_object* v___x_2404_; uint8_t v___x_2405_; 
v___x_2404_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__4));
v___x_2405_ = lean_name_eq(v___x_2399_, v___x_2404_);
lean_dec(v___x_2399_);
if (v___x_2405_ == 0)
{
lean_object* v___x_2406_; 
lean_dec(v_c_2398_);
lean_dec(v_toPure_2396_);
v___x_2406_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v_toMonadExceptOf_2392_);
return v___x_2406_;
}
else
{
lean_object* v___x_2407_; lean_object* v___x_2408_; 
lean_dec_ref(v_toMonadExceptOf_2392_);
v___x_2407_ = lean_alloc_ctor(2, 1, 1);
lean_ctor_set(v___x_2407_, 0, v_c_2398_);
lean_ctor_set_uint8(v___x_2407_, sizeof(void*)*1, v___x_2403_);
v___x_2408_ = lean_apply_2(v_toPure_2396_, lean_box(0), v___x_2407_);
return v___x_2408_;
}
}
else
{
lean_object* v___x_2409_; lean_object* v___x_2410_; 
lean_dec(v___x_2399_);
lean_dec_ref(v_toMonadExceptOf_2392_);
v___x_2409_ = lean_alloc_ctor(2, 1, 1);
lean_ctor_set(v___x_2409_, 0, v_c_2398_);
lean_ctor_set_uint8(v___x_2409_, sizeof(void*)*1, v___x_2403_);
v___x_2410_ = lean_apply_2(v_toPure_2396_, lean_box(0), v___x_2409_);
return v___x_2410_;
}
}
else
{
lean_object* v___x_2411_; lean_object* v_val_x3f_2412_; lean_object* v___x_2413_; uint8_t v___x_2414_; 
lean_dec(v___x_2399_);
lean_dec_ref(v_toMonadExceptOf_2392_);
v___x_2411_ = lean_unsigned_to_nat(1u);
v_val_x3f_2412_ = l_Lean_Syntax_getArg(v_stx_2390_, v___x_2411_);
v___x_2413_ = l_Lean_Syntax_getNumArgs(v_val_x3f_2412_);
v___x_2414_ = lean_nat_dec_eq(v___x_2413_, v___x_2397_);
lean_dec(v___x_2413_);
if (v___x_2414_ == 0)
{
lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2418_; 
v___x_2415_ = l_Lean_Syntax_getArg(v_val_x3f_2412_, v___x_2397_);
v___x_2416_ = l_Lean_Syntax_getArg(v_val_x3f_2412_, v___x_2411_);
lean_dec(v_val_x3f_2412_);
if (v_isShared_2395_ == 0)
{
lean_ctor_set(v___x_2394_, 2, v___x_2416_);
lean_ctor_set(v___x_2394_, 1, v___x_2415_);
lean_ctor_set(v___x_2394_, 0, v_c_2398_);
v___x_2418_ = v___x_2394_;
goto v_reusejp_2417_;
}
else
{
lean_object* v_reuseFailAlloc_2421_; 
v_reuseFailAlloc_2421_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2421_, 0, v_c_2398_);
lean_ctor_set(v_reuseFailAlloc_2421_, 1, v___x_2415_);
lean_ctor_set(v_reuseFailAlloc_2421_, 2, v___x_2416_);
v___x_2418_ = v_reuseFailAlloc_2421_;
goto v_reusejp_2417_;
}
v_reusejp_2417_:
{
lean_object* v___x_2419_; lean_object* v___x_2420_; 
v___x_2419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2418_);
v___x_2420_ = lean_apply_2(v_toPure_2396_, lean_box(0), v___x_2419_);
return v___x_2420_;
}
}
else
{
lean_object* v___x_2422_; lean_object* v___x_2423_; 
lean_dec(v_val_x3f_2412_);
lean_del_object(v___x_2394_);
v___x_2422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2422_, 0, v_c_2398_);
v___x_2423_ = lean_apply_2(v_toPure_2396_, lean_box(0), v___x_2422_);
return v___x_2423_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Attr_view___redArg___boxed(lean_object* v_inst_2427_, lean_object* v_inst_2428_, lean_object* v_stx_2429_){
_start:
{
lean_object* v_res_2430_; 
v_res_2430_ = l_Lean_Html_Syntax_Attr_view___redArg(v_inst_2427_, v_inst_2428_, v_stx_2429_);
lean_dec(v_stx_2429_);
return v_res_2430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Attr_view(lean_object* v_m_2431_, lean_object* v_inst_2432_, lean_object* v_inst_2433_, lean_object* v_stx_2434_){
_start:
{
lean_object* v___x_2435_; 
v___x_2435_ = l_Lean_Html_Syntax_Attr_view___redArg(v_inst_2432_, v_inst_2433_, v_stx_2434_);
return v___x_2435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Attr_view___boxed(lean_object* v_m_2436_, lean_object* v_inst_2437_, lean_object* v_inst_2438_, lean_object* v_stx_2439_){
_start:
{
lean_object* v_res_2440_; 
v_res_2440_ = l_Lean_Html_Syntax_Attr_view(v_m_2436_, v_inst_2437_, v_inst_2438_, v_stx_2439_);
lean_dec(v_stx_2439_);
return v_res_2440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_of___redArg(lean_object* v_inst_2441_, lean_object* v_inst_2442_, lean_object* v_stx_2443_){
_start:
{
lean_object* v___x_2444_; 
v___x_2444_ = l_Lean_Html_Syntax_Attr_view___redArg(v_inst_2441_, v_inst_2442_, v_stx_2443_);
return v___x_2444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_of___redArg___boxed(lean_object* v_inst_2445_, lean_object* v_inst_2446_, lean_object* v_stx_2447_){
_start:
{
lean_object* v_res_2448_; 
v_res_2448_ = l_Lean_Html_Syntax_AttrView_of___redArg(v_inst_2445_, v_inst_2446_, v_stx_2447_);
lean_dec(v_stx_2447_);
return v_res_2448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_of(lean_object* v_m_2449_, lean_object* v_inst_2450_, lean_object* v_inst_2451_, lean_object* v_stx_2452_){
_start:
{
lean_object* v___x_2453_; 
v___x_2453_ = l_Lean_Html_Syntax_Attr_view___redArg(v_inst_2450_, v_inst_2451_, v_stx_2452_);
return v___x_2453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_AttrView_of___boxed(lean_object* v_m_2454_, lean_object* v_inst_2455_, lean_object* v_inst_2456_, lean_object* v_stx_2457_){
_start:
{
lean_object* v_res_2458_; 
v_res_2458_ = l_Lean_Html_Syntax_AttrView_of(v_m_2454_, v_inst_2455_, v_inst_2456_, v_stx_2457_);
lean_dec(v_stx_2457_);
return v_res_2458_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_elementWith_formatter___lam__0(lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_){
_start:
{
return l_Lean_PrettyPrinter_Formatter_pushLine___redArg(v___y_2487_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_elementWith_formatter___lam__0___boxed(lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_){
_start:
{
lean_object* v_res_2498_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_elementWith_formatter___lam__0(v___y_2493_, v___y_2494_, v___y_2495_, v___y_2496_);
v_res_2498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2498_, 0, _res.v0);
}
lean_dec(v___y_2496_);
lean_dec_ref(v___y_2495_);
lean_dec(v___y_2494_);
lean_dec_ref(v___y_2493_);
return v_res_2498_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith_formatter___closed__5(void){
_start:
{
lean_object* v___x_2510_; lean_object* v___f_2511_; lean_object* v___x_2512_; 
v___x_2510_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_attr_formatter___boxed), 5, 0);
v___f_2511_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__0));
v___x_2512_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_2512_, 0, v___f_2511_);
lean_closure_set(v___x_2512_, 1, v___x_2510_);
return v___x_2512_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith_formatter___closed__6(void){
_start:
{
lean_object* v___x_2513_; lean_object* v___x_2514_; 
v___x_2513_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith_formatter___closed__5, &l_Lean_Html_Syntax_elementWith_formatter___closed__5_once, _init_l_Lean_Html_Syntax_elementWith_formatter___closed__5);
v___x_2514_ = lean_alloc_closure((void*)(l_Lean_Parser_many_formatter___boxed), 6, 1);
lean_closure_set(v___x_2514_, 0, v___x_2513_);
return v___x_2514_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith_formatter___closed__16(void){
_start:
{
lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___x_2542_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__15));
v___x_2543_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_tagName_formatter___boxed), 5, 0);
v___x_2544_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_2544_, 0, v___x_2543_);
lean_closure_set(v___x_2544_, 1, v___x_2542_);
return v___x_2544_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith_formatter___closed__17(void){
_start:
{
lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; 
v___x_2545_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith_formatter___closed__16, &l_Lean_Html_Syntax_elementWith_formatter___closed__16_once, _init_l_Lean_Html_Syntax_elementWith_formatter___closed__16);
v___x_2546_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__14));
v___x_2547_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_2547_, 0, v___x_2546_);
lean_closure_set(v___x_2547_, 1, v___x_2545_);
return v___x_2547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_elementWith_formatter(lean_object* v_content_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_){
_start:
{
lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; 
v___x_2554_ = ((lean_object*)(l_Lean_Html_Syntax_elementKind___closed__1));
v___x_2555_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__4));
v___x_2556_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_tagName_formatter___boxed), 5, 0);
v___x_2557_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith_formatter___closed__6, &l_Lean_Html_Syntax_elementWith_formatter___closed__6_once, _init_l_Lean_Html_Syntax_elementWith_formatter___closed__6);
v___x_2558_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__8));
v___x_2559_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__10));
v___x_2560_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith_formatter___closed__17, &l_Lean_Html_Syntax_elementWith_formatter___closed__17_once, _init_l_Lean_Html_Syntax_elementWith_formatter___closed__17);
v___x_2561_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_2561_, 0, v_content_2548_);
lean_closure_set(v___x_2561_, 1, v___x_2560_);
v___x_2562_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_2562_, 0, v___x_2559_);
lean_closure_set(v___x_2562_, 1, v___x_2561_);
v___x_2563_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_orelse_formatter___boxed), 7, 2);
lean_closure_set(v___x_2563_, 0, v___x_2558_);
lean_closure_set(v___x_2563_, 1, v___x_2562_);
v___x_2564_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_2564_, 0, v___x_2557_);
lean_closure_set(v___x_2564_, 1, v___x_2563_);
v___x_2565_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_2565_, 0, v___x_2556_);
lean_closure_set(v___x_2565_, 1, v___x_2564_);
v___x_2566_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Formatter_andthen_formatter___boxed), 7, 2);
lean_closure_set(v___x_2566_, 0, v___x_2555_);
lean_closure_set(v___x_2566_, 1, v___x_2565_);
return l_Lean_PrettyPrinter_Formatter_node_formatter(v___x_2554_, v___x_2566_, v_a_2549_, v_a_2550_, v_a_2551_, v_a_2552_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_elementWith_formatter___boxed(lean_object* v_content_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_){
_start:
{
lean_object* v_res_2575_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_elementWith_formatter(v_content_2569_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_);
v_res_2575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2575_, 0, _res.v0);
}
lean_dec(v_a_2573_);
lean_dec_ref(v_a_2572_);
lean_dec(v_a_2571_);
lean_dec_ref(v_a_2570_);
return v_res_2575_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith_parenthesizer___closed__2(void){
_start:
{
lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; 
v___x_2579_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_attr_parenthesizer___boxed), 5, 0);
v___x_2580_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_parenthesizer___closed__1));
v___x_2581_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed), 7, 2);
lean_closure_set(v___x_2581_, 0, v___x_2580_);
lean_closure_set(v___x_2581_, 1, v___x_2579_);
return v___x_2581_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith_parenthesizer___closed__3(void){
_start:
{
lean_object* v___x_2582_; lean_object* v___x_2583_; 
v___x_2582_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__2, &l_Lean_Html_Syntax_elementWith_parenthesizer___closed__2_once, _init_l_Lean_Html_Syntax_elementWith_parenthesizer___closed__2);
v___x_2583_ = lean_alloc_closure((void*)(l_Lean_Parser_many_parenthesizer___boxed), 6, 1);
lean_closure_set(v___x_2583_, 0, v___x_2582_);
return v___x_2583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_elementWith_parenthesizer(lean_object* v_content_2596_, lean_object* v_a_2597_, lean_object* v_a_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_){
_start:
{
lean_object* v___f_2602_; lean_object* v___x_2603_; lean_object* v___f_2604_; lean_object* v___x_2605_; lean_object* v___f_2606_; lean_object* v___f_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; 
v___f_2602_ = ((lean_object*)(l_Lean_Html_Syntax_attr_parenthesizer___closed__0));
v___x_2603_ = ((lean_object*)(l_Lean_Html_Syntax_elementKind___closed__1));
v___f_2604_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_parenthesizer___closed__0));
v___x_2605_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith_parenthesizer___closed__3, &l_Lean_Html_Syntax_elementWith_parenthesizer___closed__3_once, _init_l_Lean_Html_Syntax_elementWith_parenthesizer___closed__3);
v___f_2606_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_parenthesizer___closed__4));
v___f_2607_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_parenthesizer___closed__5));
v___x_2608_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_parenthesizer___closed__8));
v___x_2609_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed), 7, 2);
lean_closure_set(v___x_2609_, 0, v_content_2596_);
lean_closure_set(v___x_2609_, 1, v___x_2608_);
v___x_2610_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed), 7, 2);
lean_closure_set(v___x_2610_, 0, v___f_2607_);
lean_closure_set(v___x_2610_, 1, v___x_2609_);
v___x_2611_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Parenthesizer_orelse_parenthesizer___boxed), 7, 2);
lean_closure_set(v___x_2611_, 0, v___f_2606_);
lean_closure_set(v___x_2611_, 1, v___x_2610_);
v___x_2612_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed), 7, 2);
lean_closure_set(v___x_2612_, 0, v___x_2605_);
lean_closure_set(v___x_2612_, 1, v___x_2611_);
v___x_2613_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed), 7, 2);
lean_closure_set(v___x_2613_, 0, v___f_2602_);
lean_closure_set(v___x_2613_, 1, v___x_2612_);
v___x_2614_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_Parenthesizer_andthen_parenthesizer___boxed), 7, 2);
lean_closure_set(v___x_2614_, 0, v___f_2604_);
lean_closure_set(v___x_2614_, 1, v___x_2613_);
return l_Lean_PrettyPrinter_Parenthesizer_node_parenthesizer(v___x_2603_, v___x_2614_, v_a_2597_, v_a_2598_, v_a_2599_, v_a_2600_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_elementWith_parenthesizer___boxed(lean_object* v_content_2617_, lean_object* v_a_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_){
_start:
{
lean_object* v_res_2623_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_elementWith_parenthesizer(v_content_2617_, v_a_2618_, v_a_2619_, v_a_2620_, v_a_2621_);
v_res_2623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2623_, 0, _res.v0);
}
lean_dec(v_a_2621_);
lean_dec_ref(v_a_2620_);
lean_dec(v_a_2619_);
lean_dec_ref(v_a_2618_);
return v_res_2623_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith___closed__0(void){
_start:
{
lean_object* v___x_2624_; uint8_t v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; 
v___x_2624_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__3));
v___x_2625_ = 0;
v___x_2626_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__1));
v___x_2627_ = l_Lean_Html_Syntax_rawSymbol(v___x_2626_, v___x_2625_, v___x_2624_);
return v___x_2627_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith___closed__1(void){
_start:
{
lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; 
v___x_2628_ = l_Lean_Html_Syntax_attr;
v___x_2629_ = l_Lean_Parser_skip;
v___x_2630_ = l_Lean_Parser_andthen(v___x_2629_, v___x_2628_);
return v___x_2630_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith___closed__2(void){
_start:
{
lean_object* v___x_2631_; lean_object* v___x_2632_; 
v___x_2631_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith___closed__1, &l_Lean_Html_Syntax_elementWith___closed__1_once, _init_l_Lean_Html_Syntax_elementWith___closed__1);
v___x_2632_ = l_Lean_Parser_many(v___x_2631_);
return v___x_2632_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith___closed__3(void){
_start:
{
lean_object* v___x_2633_; uint8_t v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; 
v___x_2633_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected));
v___x_2634_ = 0;
v___x_2635_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__7));
v___x_2636_ = l_Lean_Html_Syntax_rawSymbol(v___x_2635_, v___x_2634_, v___x_2633_);
return v___x_2636_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith___closed__4(void){
_start:
{
lean_object* v___x_2637_; uint8_t v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; 
v___x_2637_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected));
v___x_2638_ = 0;
v___x_2639_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__9));
v___x_2640_ = l_Lean_Html_Syntax_rawSymbol(v___x_2639_, v___x_2638_, v___x_2637_);
return v___x_2640_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith___closed__5(void){
_start:
{
lean_object* v___x_2641_; uint8_t v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; 
v___x_2641_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__13));
v___x_2642_ = 0;
v___x_2643_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__11));
v___x_2644_ = l_Lean_Html_Syntax_rawSymbol(v___x_2643_, v___x_2642_, v___x_2641_);
return v___x_2644_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith___closed__6(void){
_start:
{
lean_object* v___x_2645_; uint8_t v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; 
v___x_2645_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_elementWith_expected___closed__3));
v___x_2646_ = 0;
v___x_2647_ = ((lean_object*)(l_Lean_Html_Syntax_elementWith_formatter___closed__9));
v___x_2648_ = l_Lean_Html_Syntax_rawSymbol(v___x_2647_, v___x_2646_, v___x_2645_);
return v___x_2648_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith___closed__7(void){
_start:
{
lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; 
v___x_2649_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith___closed__6, &l_Lean_Html_Syntax_elementWith___closed__6_once, _init_l_Lean_Html_Syntax_elementWith___closed__6);
v___x_2650_ = l_Lean_Html_Syntax_tagName;
v___x_2651_ = l_Lean_Parser_andthen(v___x_2650_, v___x_2649_);
return v___x_2651_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_elementWith___closed__8(void){
_start:
{
lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; 
v___x_2652_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith___closed__7, &l_Lean_Html_Syntax_elementWith___closed__7_once, _init_l_Lean_Html_Syntax_elementWith___closed__7);
v___x_2653_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith___closed__5, &l_Lean_Html_Syntax_elementWith___closed__5_once, _init_l_Lean_Html_Syntax_elementWith___closed__5);
v___x_2654_ = l_Lean_Parser_andthen(v___x_2653_, v___x_2652_);
return v___x_2654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_elementWith(lean_object* v_content_2655_){
_start:
{
lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; 
v___x_2656_ = ((lean_object*)(l_Lean_Html_Syntax_elementKind___closed__1));
v___x_2657_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith___closed__0, &l_Lean_Html_Syntax_elementWith___closed__0_once, _init_l_Lean_Html_Syntax_elementWith___closed__0);
v___x_2658_ = l_Lean_Html_Syntax_tagName;
v___x_2659_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith___closed__2, &l_Lean_Html_Syntax_elementWith___closed__2_once, _init_l_Lean_Html_Syntax_elementWith___closed__2);
v___x_2660_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith___closed__3, &l_Lean_Html_Syntax_elementWith___closed__3_once, _init_l_Lean_Html_Syntax_elementWith___closed__3);
v___x_2661_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith___closed__4, &l_Lean_Html_Syntax_elementWith___closed__4_once, _init_l_Lean_Html_Syntax_elementWith___closed__4);
v___x_2662_ = lean_obj_once(&l_Lean_Html_Syntax_elementWith___closed__8, &l_Lean_Html_Syntax_elementWith___closed__8_once, _init_l_Lean_Html_Syntax_elementWith___closed__8);
v___x_2663_ = l_Lean_Parser_andthen(v_content_2655_, v___x_2662_);
v___x_2664_ = l_Lean_Parser_andthen(v___x_2661_, v___x_2663_);
v___x_2665_ = l_Lean_Parser_orelse(v___x_2660_, v___x_2664_);
v___x_2666_ = l_Lean_Parser_andthen(v___x_2659_, v___x_2665_);
v___x_2667_ = l_Lean_Parser_andthen(v___x_2658_, v___x_2666_);
v___x_2668_ = l_Lean_Parser_andthen(v___x_2657_, v___x_2667_);
v___x_2669_ = l_Lean_Parser_node(v___x_2656_, v___x_2668_);
return v___x_2669_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_2670_, lean_object* v_x_2671_, lean_object* v_x_2672_){
_start:
{
if (!lean_is_scalar(v_x_2672_))
{
lean_object* v_head_2673_; lean_object* v_tail_2674_; lean_object* v___x_2676_; uint8_t v_isShared_2677_; uint8_t v_isSharedCheck_2684_; 
v_head_2673_ = lean_ctor_get(v_x_2672_, 0);
v_tail_2674_ = lean_ctor_get(v_x_2672_, 1);
v_isSharedCheck_2684_ = !lean_is_exclusive(v_x_2672_);
if (v_isSharedCheck_2684_ == 0)
{
v___x_2676_ = v_x_2672_;
v_isShared_2677_ = v_isSharedCheck_2684_;
goto v_resetjp_2675_;
}
else
{
lean_inc(v_tail_2674_);
lean_inc(v_head_2673_);
lean_dec(v_x_2672_);
v___x_2676_ = lean_box(0);
v_isShared_2677_ = v_isSharedCheck_2684_;
goto v_resetjp_2675_;
}
v_resetjp_2675_:
{
lean_object* v___x_2679_; 
lean_inc(v_x_2670_);
if (v_isShared_2677_ == 0)
{
lean_ctor_set_tag(v___x_2676_, 5);
lean_ctor_set(v___x_2676_, 1, v_x_2670_);
lean_ctor_set(v___x_2676_, 0, v_x_2671_);
v___x_2679_ = v___x_2676_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2683_; 
v_reuseFailAlloc_2683_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2683_, 0, v_x_2671_);
lean_ctor_set(v_reuseFailAlloc_2683_, 1, v_x_2670_);
v___x_2679_ = v_reuseFailAlloc_2683_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
lean_object* v___x_2680_; lean_object* v___x_2681_; 
v___x_2680_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_head_2673_);
v___x_2681_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2681_, 0, v___x_2679_);
lean_ctor_set(v___x_2681_, 1, v___x_2680_);
v_x_2671_ = v___x_2681_;
v_x_2672_ = v_tail_2674_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2670_);
return v_x_2671_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0_spec__0_spec__1(lean_object* v_x_2685_, lean_object* v_x_2686_, lean_object* v_x_2687_){
_start:
{
if (!lean_is_scalar(v_x_2687_))
{
lean_object* v_head_2688_; lean_object* v_tail_2689_; lean_object* v___x_2691_; uint8_t v_isShared_2692_; uint8_t v_isSharedCheck_2699_; 
v_head_2688_ = lean_ctor_get(v_x_2687_, 0);
v_tail_2689_ = lean_ctor_get(v_x_2687_, 1);
v_isSharedCheck_2699_ = !lean_is_exclusive(v_x_2687_);
if (v_isSharedCheck_2699_ == 0)
{
v___x_2691_ = v_x_2687_;
v_isShared_2692_ = v_isSharedCheck_2699_;
goto v_resetjp_2690_;
}
else
{
lean_inc(v_tail_2689_);
lean_inc(v_head_2688_);
lean_dec(v_x_2687_);
v___x_2691_ = lean_box(0);
v_isShared_2692_ = v_isSharedCheck_2699_;
goto v_resetjp_2690_;
}
v_resetjp_2690_:
{
lean_object* v___x_2694_; 
lean_inc(v_x_2685_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set_tag(v___x_2691_, 5);
lean_ctor_set(v___x_2691_, 1, v_x_2685_);
lean_ctor_set(v___x_2691_, 0, v_x_2686_);
v___x_2694_ = v___x_2691_;
goto v_reusejp_2693_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v_x_2686_);
lean_ctor_set(v_reuseFailAlloc_2698_, 1, v_x_2685_);
v___x_2694_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2693_;
}
v_reusejp_2693_:
{
lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; 
v___x_2695_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_head_2688_);
v___x_2696_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2696_, 0, v___x_2694_);
lean_ctor_set(v___x_2696_, 1, v___x_2695_);
v___x_2697_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0_spec__0_spec__1_spec__2(v_x_2685_, v___x_2696_, v_tail_2689_);
return v___x_2697_;
}
}
}
else
{
lean_dec(v_x_2685_);
return v_x_2686_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0_spec__0(lean_object* v_x_2700_, lean_object* v_x_2701_){
_start:
{
if (!lean_is_scalar(v_x_2700_))
{
lean_object* v_tail_2703_; 
v_tail_2703_ = lean_ctor_get(v_x_2700_, 1);
if (!lean_is_scalar(v_tail_2703_))
{
lean_object* v_head_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; 
lean_inc_ref(v_tail_2703_);
v_head_2706_ = lean_ctor_get(v_x_2700_, 0);
lean_inc(v_head_2706_);
lean_dec_ref_known(v_x_2700_, 2);
v___x_2707_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_head_2706_);
v___x_2708_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0_spec__0_spec__1(v_x_2701_, v___x_2707_, v_tail_2703_);
return v___x_2708_;
}
else
{
lean_object* v_head_2704_; lean_object* v___x_2705_; 
lean_dec(v_x_2701_);
v_head_2704_ = lean_ctor_get(v_x_2700_, 0);
lean_inc(v_head_2704_);
lean_dec_ref_known(v_x_2700_, 2);
v___x_2705_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_head_2704_);
return v___x_2705_;
}
}
else
{
lean_object* v___x_2702_; 
lean_dec(v_x_2701_);
v___x_2702_ = lean_box(0);
return v___x_2702_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__3(void){
_start:
{
lean_object* v___x_2714_; lean_object* v___x_2715_; 
v___x_2714_ = ((lean_object*)(l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__0));
v___x_2715_ = lean_string_length(v___x_2714_);
return v___x_2715_;
}
}
static lean_object* _init_l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__4(void){
_start:
{
lean_object* v___x_2716_; lean_object* v___x_2717_; 
v___x_2716_ = lean_obj_once(&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__3, &l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__3_once, _init_l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__3);
v___x_2717_ = lean_nat_to_int(v___x_2716_);
return v___x_2717_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0(lean_object* v_xs_2725_){
_start:
{
lean_object* v___x_2726_; lean_object* v___x_2727_; uint8_t v___x_2728_; 
v___x_2726_ = lean_array_get_size(v_xs_2725_);
v___x_2727_ = lean_unsigned_to_nat(0u);
v___x_2728_ = lean_nat_dec_eq(v___x_2726_, v___x_2727_);
if (v___x_2728_ == 0)
{
lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; 
v___x_2729_ = lean_array_to_list(v_xs_2725_);
v___x_2730_ = ((lean_object*)(l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__1));
v___x_2731_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0_spec__0(v___x_2729_, v___x_2730_);
v___x_2732_ = lean_obj_once(&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__4, &l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__4_once, _init_l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__4);
v___x_2733_ = ((lean_object*)(l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__5));
v___x_2734_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2734_, 0, v___x_2733_);
lean_ctor_set(v___x_2734_, 1, v___x_2731_);
v___x_2735_ = ((lean_object*)(l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__6));
v___x_2736_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2736_, 0, v___x_2734_);
lean_ctor_set(v___x_2736_, 1, v___x_2735_);
v___x_2737_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2737_, 0, v___x_2732_);
lean_ctor_set(v___x_2737_, 1, v___x_2736_);
v___x_2738_ = l_Std_Format_fill(v___x_2737_);
return v___x_2738_;
}
else
{
lean_object* v___x_2739_; 
lean_dec_ref(v_xs_2725_);
v___x_2739_ = ((lean_object*)(l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__8));
return v___x_2739_;
}
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__6(void){
_start:
{
lean_object* v___x_2752_; lean_object* v___x_2753_; 
v___x_2752_ = lean_unsigned_to_nat(9u);
v___x_2753_ = lean_nat_to_int(v___x_2752_);
return v___x_2753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTagView_repr___redArg(lean_object* v_x_2757_){
_start:
{
lean_object* v_lt_2758_; lean_object* v_name_2759_; lean_object* v_attrs_2760_; lean_object* v_gt_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; uint8_t v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; 
v_lt_2758_ = lean_ctor_get(v_x_2757_, 0);
lean_inc(v_lt_2758_);
v_name_2759_ = lean_ctor_get(v_x_2757_, 1);
lean_inc(v_name_2759_);
v_attrs_2760_ = lean_ctor_get(v_x_2757_, 2);
lean_inc_ref(v_attrs_2760_);
v_gt_2761_ = lean_ctor_get(v_x_2757_, 3);
lean_inc(v_gt_2761_);
lean_dec_ref(v_x_2757_);
v___x_2762_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5));
v___x_2763_ = ((lean_object*)(l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__3));
v___x_2764_ = lean_obj_once(&l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__6, &l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__6_once, _init_l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__6);
v___x_2765_ = lean_unsigned_to_nat(0u);
v___x_2766_ = l_Lean_Syntax_instRepr_repr(v_lt_2758_, v___x_2765_);
v___x_2767_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2767_, 0, v___x_2764_);
lean_ctor_set(v___x_2767_, 1, v___x_2766_);
v___x_2768_ = 0;
v___x_2769_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2769_, 0, v___x_2767_);
lean_ctor_set_uint8(v___x_2769_, sizeof(void*)*1, v___x_2768_);
v___x_2770_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2770_, 0, v___x_2763_);
lean_ctor_set(v___x_2770_, 1, v___x_2769_);
v___x_2771_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__9));
v___x_2772_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2772_, 0, v___x_2770_);
lean_ctor_set(v___x_2772_, 1, v___x_2771_);
v___x_2773_ = lean_box(1);
v___x_2774_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2774_, 0, v___x_2772_);
lean_ctor_set(v___x_2774_, 1, v___x_2773_);
v___x_2775_ = ((lean_object*)(l_Lean_Html_Syntax_instReprValAttrView_repr___redArg___closed__1));
v___x_2776_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2776_, 0, v___x_2774_);
lean_ctor_set(v___x_2776_, 1, v___x_2775_);
v___x_2777_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2777_, 0, v___x_2776_);
lean_ctor_set(v___x_2777_, 1, v___x_2762_);
v___x_2778_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12);
v___x_2779_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_name_2759_);
v___x_2780_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2778_);
lean_ctor_set(v___x_2780_, 1, v___x_2779_);
v___x_2781_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2781_, 0, v___x_2780_);
lean_ctor_set_uint8(v___x_2781_, sizeof(void*)*1, v___x_2768_);
v___x_2782_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2782_, 0, v___x_2777_);
lean_ctor_set(v___x_2782_, 1, v___x_2781_);
v___x_2783_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2783_, 0, v___x_2782_);
lean_ctor_set(v___x_2783_, 1, v___x_2771_);
v___x_2784_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2784_, 0, v___x_2783_);
lean_ctor_set(v___x_2784_, 1, v___x_2773_);
v___x_2785_ = ((lean_object*)(l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__5));
v___x_2786_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2786_, 0, v___x_2784_);
lean_ctor_set(v___x_2786_, 1, v___x_2785_);
v___x_2787_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2787_, 0, v___x_2786_);
lean_ctor_set(v___x_2787_, 1, v___x_2762_);
v___x_2788_ = lean_obj_once(&l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__6, &l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__6_once, _init_l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__6);
v___x_2789_ = l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0(v_attrs_2760_);
v___x_2790_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2790_, 0, v___x_2788_);
lean_ctor_set(v___x_2790_, 1, v___x_2789_);
v___x_2791_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2791_, 0, v___x_2790_);
lean_ctor_set_uint8(v___x_2791_, sizeof(void*)*1, v___x_2768_);
v___x_2792_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2792_, 0, v___x_2787_);
lean_ctor_set(v___x_2792_, 1, v___x_2791_);
v___x_2793_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2793_, 0, v___x_2792_);
lean_ctor_set(v___x_2793_, 1, v___x_2771_);
v___x_2794_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2794_, 0, v___x_2793_);
lean_ctor_set(v___x_2794_, 1, v___x_2773_);
v___x_2795_ = ((lean_object*)(l_Lean_Html_Syntax_instReprTagView_repr___redArg___closed__8));
v___x_2796_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2794_);
lean_ctor_set(v___x_2796_, 1, v___x_2795_);
v___x_2797_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2797_, 0, v___x_2796_);
lean_ctor_set(v___x_2797_, 1, v___x_2762_);
v___x_2798_ = l_Lean_Syntax_instRepr_repr(v_gt_2761_, v___x_2765_);
v___x_2799_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2799_, 0, v___x_2764_);
lean_ctor_set(v___x_2799_, 1, v___x_2798_);
v___x_2800_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2800_, 0, v___x_2799_);
lean_ctor_set_uint8(v___x_2800_, sizeof(void*)*1, v___x_2768_);
v___x_2801_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2801_, 0, v___x_2797_);
lean_ctor_set(v___x_2801_, 1, v___x_2800_);
v___x_2802_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18);
v___x_2803_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__19));
v___x_2804_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2804_, 0, v___x_2803_);
lean_ctor_set(v___x_2804_, 1, v___x_2801_);
v___x_2805_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__20));
v___x_2806_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2806_, 0, v___x_2804_);
lean_ctor_set(v___x_2806_, 1, v___x_2805_);
v___x_2807_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2807_, 0, v___x_2802_);
lean_ctor_set(v___x_2807_, 1, v___x_2806_);
v___x_2808_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2808_, 0, v___x_2807_);
lean_ctor_set_uint8(v___x_2808_, sizeof(void*)*1, v___x_2768_);
return v___x_2808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTagView_repr(lean_object* v_x_2809_, lean_object* v_prec_2810_){
_start:
{
lean_object* v___x_2811_; 
v___x_2811_ = l_Lean_Html_Syntax_instReprTagView_repr___redArg(v_x_2809_);
return v___x_2811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTagView_repr___boxed(lean_object* v_x_2812_, lean_object* v_prec_2813_){
_start:
{
lean_object* v_res_2814_; 
v_res_2814_ = l_Lean_Html_Syntax_instReprTagView_repr(v_x_2812_, v_prec_2813_);
lean_dec(v_prec_2813_);
return v_res_2814_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0___redArg(lean_object* v_xs_2824_, lean_object* v_ys_2825_, lean_object* v_x_2826_){
_start:
{
lean_object* v_zero_2827_; uint8_t v_isZero_2828_; 
v_zero_2827_ = lean_unsigned_to_nat(0u);
v_isZero_2828_ = lean_nat_dec_eq(v_x_2826_, v_zero_2827_);
if (v_isZero_2828_ == 1)
{
lean_dec(v_x_2826_);
return v_isZero_2828_;
}
else
{
lean_object* v_one_2829_; lean_object* v_n_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; uint8_t v___x_2833_; 
v_one_2829_ = lean_unsigned_to_nat(1u);
v_n_2830_ = lean_nat_sub(v_x_2826_, v_one_2829_);
lean_dec(v_x_2826_);
v___x_2831_ = lean_array_fget_borrowed(v_xs_2824_, v_n_2830_);
v___x_2832_ = lean_array_fget_borrowed(v_ys_2825_, v_n_2830_);
v___x_2833_ = l_Lean_Syntax_structEq(v___x_2831_, v___x_2832_);
if (v___x_2833_ == 0)
{
lean_dec(v_n_2830_);
return v___x_2833_;
}
else
{
v_x_2826_ = v_n_2830_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0___redArg___boxed(lean_object* v_xs_2835_, lean_object* v_ys_2836_, lean_object* v_x_2837_){
_start:
{
uint8_t v_res_2838_; lean_object* v_r_2839_; 
v_res_2838_ = l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0___redArg(v_xs_2835_, v_ys_2836_, v_x_2837_);
lean_dec_ref(v_ys_2836_);
lean_dec_ref(v_xs_2835_);
v_r_2839_ = lean_box(v_res_2838_);
return v_r_2839_;
}
}
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqTagView_beq(lean_object* v_x_2840_, lean_object* v_x_2841_){
_start:
{
lean_object* v_lt_2842_; lean_object* v_name_2843_; lean_object* v_attrs_2844_; lean_object* v_gt_2845_; lean_object* v_lt_2846_; lean_object* v_name_2847_; lean_object* v_attrs_2848_; lean_object* v_gt_2849_; uint8_t v___x_2850_; 
v_lt_2842_ = lean_ctor_get(v_x_2840_, 0);
v_name_2843_ = lean_ctor_get(v_x_2840_, 1);
v_attrs_2844_ = lean_ctor_get(v_x_2840_, 2);
v_gt_2845_ = lean_ctor_get(v_x_2840_, 3);
v_lt_2846_ = lean_ctor_get(v_x_2841_, 0);
v_name_2847_ = lean_ctor_get(v_x_2841_, 1);
v_attrs_2848_ = lean_ctor_get(v_x_2841_, 2);
v_gt_2849_ = lean_ctor_get(v_x_2841_, 3);
v___x_2850_ = l_Lean_Syntax_structEq(v_lt_2842_, v_lt_2846_);
if (v___x_2850_ == 0)
{
return v___x_2850_;
}
else
{
uint8_t v___x_2851_; 
v___x_2851_ = l_Lean_Syntax_structEq(v_name_2843_, v_name_2847_);
if (v___x_2851_ == 0)
{
return v___x_2851_;
}
else
{
lean_object* v___x_2852_; lean_object* v___x_2853_; uint8_t v___x_2854_; 
v___x_2852_ = lean_array_get_size(v_attrs_2844_);
v___x_2853_ = lean_array_get_size(v_attrs_2848_);
v___x_2854_ = lean_nat_dec_eq(v___x_2852_, v___x_2853_);
if (v___x_2854_ == 0)
{
return v___x_2854_;
}
else
{
uint8_t v___x_2855_; 
v___x_2855_ = l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0___redArg(v_attrs_2844_, v_attrs_2848_, v___x_2852_);
if (v___x_2855_ == 0)
{
return v___x_2855_;
}
else
{
uint8_t v___x_2856_; 
v___x_2856_ = l_Lean_Syntax_structEq(v_gt_2845_, v_gt_2849_);
return v___x_2856_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqTagView_beq___boxed(lean_object* v_x_2857_, lean_object* v_x_2858_){
_start:
{
uint8_t v_res_2859_; lean_object* v_r_2860_; 
v_res_2859_ = l_Lean_Html_Syntax_instBEqTagView_beq(v_x_2857_, v_x_2858_);
lean_dec_ref(v_x_2858_);
lean_dec_ref(v_x_2857_);
v_r_2860_ = lean_box(v_res_2859_);
return v_r_2860_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0(lean_object* v_xs_2861_, lean_object* v_ys_2862_, lean_object* v_hsz_2863_, lean_object* v_x_2864_, lean_object* v_x_2865_){
_start:
{
uint8_t v___x_2866_; 
v___x_2866_ = l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0___redArg(v_xs_2861_, v_ys_2862_, v_x_2864_);
return v___x_2866_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0___boxed(lean_object* v_xs_2867_, lean_object* v_ys_2868_, lean_object* v_hsz_2869_, lean_object* v_x_2870_, lean_object* v_x_2871_){
_start:
{
uint8_t v_res_2872_; lean_object* v_r_2873_; 
v_res_2872_ = l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTagView_beq_spec__0(v_xs_2867_, v_ys_2868_, v_hsz_2869_, v_x_2870_, v_x_2871_);
lean_dec_ref(v_ys_2868_);
lean_dec_ref(v_xs_2867_);
v_r_2873_ = lean_box(v_res_2872_);
return v_r_2873_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0(lean_object* v_x_2882_, lean_object* v_x_2883_){
_start:
{
if (!lean_is_scalar(v_x_2882_))
{
lean_object* v_val_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; 
v_val_2885_ = lean_ctor_get(v_x_2882_, 0);
lean_inc(v_val_2885_);
lean_dec_ref_known(v_x_2882_, 1);
v___x_2886_ = ((lean_object*)(l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__3));
v___x_2887_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_val_2885_);
v___x_2888_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2888_, 0, v___x_2886_);
lean_ctor_set(v___x_2888_, 1, v___x_2887_);
v___x_2889_ = l_Repr_addAppParen(v___x_2888_, v_x_2883_);
return v___x_2889_;
}
else
{
lean_object* v___x_2884_; 
v___x_2884_ = ((lean_object*)(l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__1));
return v___x_2884_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___boxed(lean_object* v_x_2890_, lean_object* v_x_2891_){
_start:
{
lean_object* v_res_2892_; 
v_res_2892_ = l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0(v_x_2890_, v_x_2891_);
lean_dec(v_x_2891_);
return v_res_2892_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__1(lean_object* v_x_2893_, lean_object* v_x_2894_){
_start:
{
if (!lean_is_scalar(v_x_2893_))
{
lean_object* v_val_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; 
v_val_2896_ = lean_ctor_get(v_x_2893_, 0);
lean_inc(v_val_2896_);
lean_dec_ref_known(v_x_2893_, 1);
v___x_2897_ = ((lean_object*)(l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__3));
v___x_2898_ = l_Lean_Html_Syntax_instReprTagView_repr___redArg(v_val_2896_);
v___x_2899_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2899_, 0, v___x_2897_);
lean_ctor_set(v___x_2899_, 1, v___x_2898_);
v___x_2900_ = l_Repr_addAppParen(v___x_2899_, v_x_2894_);
return v___x_2900_;
}
else
{
lean_object* v___x_2895_; 
v___x_2895_ = ((lean_object*)(l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0___closed__1));
return v___x_2895_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__1___boxed(lean_object* v_x_2901_, lean_object* v_x_2902_){
_start:
{
lean_object* v_res_2903_; 
v_res_2903_ = l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__1(v_x_2901_, v_x_2902_);
lean_dec(v_x_2902_);
return v_res_2903_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__4(void){
_start:
{
lean_object* v___x_2913_; lean_object* v___x_2914_; 
v___x_2913_ = lean_unsigned_to_nat(12u);
v___x_2914_ = lean_nat_to_int(v___x_2913_);
return v___x_2914_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_2921_; lean_object* v___x_2922_; 
v___x_2921_ = lean_unsigned_to_nat(11u);
v___x_2922_ = lean_nat_to_int(v___x_2921_);
return v___x_2922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprElementView_repr___redArg(lean_object* v_x_2923_){
_start:
{
lean_object* v_startTag_2924_; lean_object* v_children_x3f_2925_; lean_object* v_endTag_x3f_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; uint8_t v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; 
v_startTag_2924_ = lean_ctor_get(v_x_2923_, 0);
lean_inc_ref(v_startTag_2924_);
v_children_x3f_2925_ = lean_ctor_get(v_x_2923_, 1);
lean_inc(v_children_x3f_2925_);
v_endTag_x3f_2926_ = lean_ctor_get(v_x_2923_, 2);
lean_inc(v_endTag_x3f_2926_);
lean_dec_ref(v_x_2923_);
v___x_2927_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__5));
v___x_2928_ = ((lean_object*)(l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__3));
v___x_2929_ = lean_obj_once(&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__4, &l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__4_once, _init_l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__4);
v___x_2930_ = lean_unsigned_to_nat(0u);
v___x_2931_ = l_Lean_Html_Syntax_instReprTagView_repr___redArg(v_startTag_2924_);
v___x_2932_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2932_, 0, v___x_2929_);
lean_ctor_set(v___x_2932_, 1, v___x_2931_);
v___x_2933_ = 0;
v___x_2934_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2934_, 0, v___x_2932_);
lean_ctor_set_uint8(v___x_2934_, sizeof(void*)*1, v___x_2933_);
v___x_2935_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2935_, 0, v___x_2928_);
lean_ctor_set(v___x_2935_, 1, v___x_2934_);
v___x_2936_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__9));
v___x_2937_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2937_, 0, v___x_2935_);
lean_ctor_set(v___x_2937_, 1, v___x_2936_);
v___x_2938_ = lean_box(1);
v___x_2939_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2939_, 0, v___x_2937_);
lean_ctor_set(v___x_2939_, 1, v___x_2938_);
v___x_2940_ = ((lean_object*)(l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__6));
v___x_2941_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2941_, 0, v___x_2939_);
lean_ctor_set(v___x_2941_, 1, v___x_2940_);
v___x_2942_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2942_, 0, v___x_2941_);
lean_ctor_set(v___x_2942_, 1, v___x_2927_);
v___x_2943_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__7, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__7_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__7);
v___x_2944_ = l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__0(v_children_x3f_2925_, v___x_2930_);
v___x_2945_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2945_, 0, v___x_2943_);
lean_ctor_set(v___x_2945_, 1, v___x_2944_);
v___x_2946_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2946_, 0, v___x_2945_);
lean_ctor_set_uint8(v___x_2946_, sizeof(void*)*1, v___x_2933_);
v___x_2947_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2947_, 0, v___x_2942_);
lean_ctor_set(v___x_2947_, 1, v___x_2946_);
v___x_2948_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2948_, 0, v___x_2947_);
lean_ctor_set(v___x_2948_, 1, v___x_2936_);
v___x_2949_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2948_);
lean_ctor_set(v___x_2949_, 1, v___x_2938_);
v___x_2950_ = ((lean_object*)(l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__8));
v___x_2951_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2951_, 0, v___x_2949_);
lean_ctor_set(v___x_2951_, 1, v___x_2950_);
v___x_2952_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2952_, 0, v___x_2951_);
lean_ctor_set(v___x_2952_, 1, v___x_2927_);
v___x_2953_ = lean_obj_once(&l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__9, &l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__9_once, _init_l_Lean_Html_Syntax_instReprElementView_repr___redArg___closed__9);
v___x_2954_ = l_Option_repr___at___00Lean_Html_Syntax_instReprElementView_repr_spec__1(v_endTag_x3f_2926_, v___x_2930_);
v___x_2955_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2955_, 0, v___x_2953_);
lean_ctor_set(v___x_2955_, 1, v___x_2954_);
v___x_2956_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2956_, 0, v___x_2955_);
lean_ctor_set_uint8(v___x_2956_, sizeof(void*)*1, v___x_2933_);
v___x_2957_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2957_, 0, v___x_2952_);
lean_ctor_set(v___x_2957_, 1, v___x_2956_);
v___x_2958_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18);
v___x_2959_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__19));
v___x_2960_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2960_, 0, v___x_2959_);
lean_ctor_set(v___x_2960_, 1, v___x_2957_);
v___x_2961_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__20));
v___x_2962_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2962_, 0, v___x_2960_);
lean_ctor_set(v___x_2962_, 1, v___x_2961_);
v___x_2963_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2963_, 0, v___x_2958_);
lean_ctor_set(v___x_2963_, 1, v___x_2962_);
v___x_2964_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2964_, 0, v___x_2963_);
lean_ctor_set_uint8(v___x_2964_, sizeof(void*)*1, v___x_2933_);
return v___x_2964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprElementView_repr(lean_object* v_x_2965_, lean_object* v_prec_2966_){
_start:
{
lean_object* v___x_2967_; 
v___x_2967_ = l_Lean_Html_Syntax_instReprElementView_repr___redArg(v_x_2965_);
return v___x_2967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprElementView_repr___boxed(lean_object* v_x_2968_, lean_object* v_prec_2969_){
_start:
{
lean_object* v_res_2970_; 
v_res_2970_ = l_Lean_Html_Syntax_instReprElementView_repr(v_x_2968_, v_prec_2969_);
lean_dec(v_prec_2969_);
return v_res_2970_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__0(lean_object* v_x_2978_, lean_object* v_x_2979_){
_start:
{
if (!lean_is_scalar(v_x_2978_))
{
if (!lean_is_scalar(v_x_2979_))
{
lean_object* v_val_2983_; lean_object* v_val_2984_; uint8_t v___x_2985_; 
v_val_2983_ = lean_ctor_get(v_x_2978_, 0);
v_val_2984_ = lean_ctor_get(v_x_2979_, 0);
v___x_2985_ = l_Lean_Syntax_structEq(v_val_2983_, v_val_2984_);
return v___x_2985_;
}
else
{
uint8_t v___x_2982_; 
v___x_2982_ = 0;
return v___x_2982_;
}
}
else
{
if (!lean_is_scalar(v_x_2979_))
{
uint8_t v___x_2981_; 
v___x_2981_ = 0;
return v___x_2981_;
}
else
{
uint8_t v___x_2980_; 
v___x_2980_ = 1;
return v___x_2980_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__0___boxed(lean_object* v_x_2986_, lean_object* v_x_2987_){
_start:
{
uint8_t v_res_2988_; lean_object* v_r_2989_; 
v_res_2988_ = l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__0(v_x_2986_, v_x_2987_);
lean_dec(v_x_2987_);
lean_dec(v_x_2986_);
v_r_2989_ = lean_box(v_res_2988_);
return v_r_2989_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__1(lean_object* v_x_2990_, lean_object* v_x_2991_){
_start:
{
if (!lean_is_scalar(v_x_2990_))
{
if (!lean_is_scalar(v_x_2991_))
{
lean_object* v_val_2995_; lean_object* v_val_2996_; uint8_t v___x_2997_; 
v_val_2995_ = lean_ctor_get(v_x_2990_, 0);
v_val_2996_ = lean_ctor_get(v_x_2991_, 0);
v___x_2997_ = l_Lean_Html_Syntax_instBEqTagView_beq(v_val_2995_, v_val_2996_);
return v___x_2997_;
}
else
{
uint8_t v___x_2994_; 
v___x_2994_ = 0;
return v___x_2994_;
}
}
else
{
if (!lean_is_scalar(v_x_2991_))
{
uint8_t v___x_2993_; 
v___x_2993_ = 0;
return v___x_2993_;
}
else
{
uint8_t v___x_2992_; 
v___x_2992_ = 1;
return v___x_2992_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__1___boxed(lean_object* v_x_2998_, lean_object* v_x_2999_){
_start:
{
uint8_t v_res_3000_; lean_object* v_r_3001_; 
v_res_3000_ = l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__1(v_x_2998_, v_x_2999_);
lean_dec(v_x_2999_);
lean_dec(v_x_2998_);
v_r_3001_ = lean_box(v_res_3000_);
return v_r_3001_;
}
}
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqElementView_beq(lean_object* v_x_3002_, lean_object* v_x_3003_){
_start:
{
lean_object* v_startTag_3004_; lean_object* v_children_x3f_3005_; lean_object* v_endTag_x3f_3006_; lean_object* v_startTag_3007_; lean_object* v_children_x3f_3008_; lean_object* v_endTag_x3f_3009_; uint8_t v___x_3010_; 
v_startTag_3004_ = lean_ctor_get(v_x_3002_, 0);
v_children_x3f_3005_ = lean_ctor_get(v_x_3002_, 1);
v_endTag_x3f_3006_ = lean_ctor_get(v_x_3002_, 2);
v_startTag_3007_ = lean_ctor_get(v_x_3003_, 0);
v_children_x3f_3008_ = lean_ctor_get(v_x_3003_, 1);
v_endTag_x3f_3009_ = lean_ctor_get(v_x_3003_, 2);
v___x_3010_ = l_Lean_Html_Syntax_instBEqTagView_beq(v_startTag_3004_, v_startTag_3007_);
if (v___x_3010_ == 0)
{
return v___x_3010_;
}
else
{
uint8_t v___x_3011_; 
v___x_3011_ = l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__0(v_children_x3f_3005_, v_children_x3f_3008_);
if (v___x_3011_ == 0)
{
return v___x_3011_;
}
else
{
uint8_t v___x_3012_; 
v___x_3012_ = l_instBEqOption_beq___at___00Lean_Html_Syntax_instBEqElementView_beq_spec__1(v_endTag_x3f_3006_, v_endTag_x3f_3009_);
return v___x_3012_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqElementView_beq___boxed(lean_object* v_x_3013_, lean_object* v_x_3014_){
_start:
{
uint8_t v_res_3015_; lean_object* v_r_3016_; 
v_res_3015_ = l_Lean_Html_Syntax_instBEqElementView_beq(v_x_3013_, v_x_3014_);
lean_dec_ref(v_x_3014_);
lean_dec_ref(v_x_3013_);
v_r_3016_ = lean_box(v_res_3015_);
return v_r_3016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Element_view___redArg___lam__0(lean_object* v_x_3019_){
_start:
{
lean_inc(v_x_3019_);
return v_x_3019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Element_view___redArg___lam__0___boxed(lean_object* v_x_3020_){
_start:
{
lean_object* v_res_3021_; 
v_res_3021_ = l_Lean_Html_Syntax_Element_view___redArg___lam__0(v_x_3020_);
lean_dec(v_x_3020_);
return v_res_3021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Element_view___redArg(lean_object* v_inst_3044_, lean_object* v_inst_3045_, lean_object* v_stx_3046_){
_start:
{
lean_object* v_toApplicative_3047_; lean_object* v_toMonadExceptOf_3048_; lean_object* v___x_3050_; uint8_t v_isShared_3051_; uint8_t v_isSharedCheck_3095_; 
v_toApplicative_3047_ = lean_ctor_get(v_inst_3044_, 0);
lean_inc_ref(v_toApplicative_3047_);
lean_dec_ref(v_inst_3044_);
v_toMonadExceptOf_3048_ = lean_ctor_get(v_inst_3045_, 0);
v_isSharedCheck_3095_ = !lean_is_exclusive(v_inst_3045_);
if (v_isSharedCheck_3095_ == 0)
{
lean_object* v_unused_3096_; lean_object* v_unused_3097_; 
v_unused_3096_ = lean_ctor_get(v_inst_3045_, 2);
lean_dec(v_unused_3096_);
v_unused_3097_ = lean_ctor_get(v_inst_3045_, 1);
lean_dec(v_unused_3097_);
v___x_3050_ = v_inst_3045_;
v_isShared_3051_ = v_isSharedCheck_3095_;
goto v_resetjp_3049_;
}
else
{
lean_inc(v_toMonadExceptOf_3048_);
lean_dec(v_inst_3045_);
v___x_3050_ = lean_box(0);
v_isShared_3051_ = v_isSharedCheck_3095_;
goto v_resetjp_3049_;
}
v_resetjp_3049_:
{
lean_object* v_toPure_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; uint8_t v___x_3055_; 
v_toPure_3052_ = lean_ctor_get(v_toApplicative_3047_, 1);
lean_inc(v_toPure_3052_);
lean_dec_ref(v_toApplicative_3047_);
lean_inc(v_stx_3046_);
v___x_3053_ = l_Lean_Syntax_getKind(v_stx_3046_);
v___x_3054_ = ((lean_object*)(l_Lean_Html_Syntax_elementKind___closed__1));
v___x_3055_ = lean_name_eq(v___x_3053_, v___x_3054_);
lean_dec(v___x_3053_);
if (v___x_3055_ == 0)
{
lean_object* v___x_3056_; 
lean_dec(v_toPure_3052_);
lean_del_object(v___x_3050_);
lean_dec(v_stx_3046_);
v___x_3056_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v_toMonadExceptOf_3048_);
return v___x_3056_;
}
else
{
lean_object* v___f_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; size_t v_sz_3062_; size_t v___x_3063_; lean_object* v_attrs_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v_startTag_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; uint8_t v___x_3074_; 
lean_dec_ref(v_toMonadExceptOf_3048_);
v___f_3057_ = ((lean_object*)(l_Lean_Html_Syntax_Element_view___redArg___closed__0));
v___x_3058_ = lean_unsigned_to_nat(2u);
v___x_3059_ = l_Lean_Syntax_getArg(v_stx_3046_, v___x_3058_);
v___x_3060_ = l_Lean_Syntax_getArgs(v___x_3059_);
lean_dec(v___x_3059_);
v___x_3061_ = ((lean_object*)(l_Lean_Html_Syntax_Element_view___redArg___closed__10));
v_sz_3062_ = lean_array_size(v___x_3060_);
v___x_3063_ = ((size_t)0ULL);
v_attrs_3064_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3061_, v___f_3057_, v_sz_3062_, v___x_3063_, v___x_3060_);
v___x_3065_ = lean_unsigned_to_nat(0u);
v___x_3066_ = l_Lean_Syntax_getArg(v_stx_3046_, v___x_3065_);
v___x_3067_ = lean_unsigned_to_nat(1u);
v___x_3068_ = l_Lean_Syntax_getArg(v_stx_3046_, v___x_3067_);
v___x_3069_ = lean_unsigned_to_nat(3u);
v___x_3070_ = l_Lean_Syntax_getArg(v_stx_3046_, v___x_3069_);
v_startTag_3071_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_startTag_3071_, 0, v___x_3066_);
lean_ctor_set(v_startTag_3071_, 1, v___x_3068_);
lean_ctor_set(v_startTag_3071_, 2, v_attrs_3064_);
lean_ctor_set(v_startTag_3071_, 3, v___x_3070_);
v___x_3072_ = l_Lean_Syntax_getNumArgs(v_stx_3046_);
v___x_3073_ = lean_unsigned_to_nat(4u);
v___x_3074_ = lean_nat_dec_eq(v___x_3072_, v___x_3073_);
lean_dec(v___x_3072_);
if (v___x_3074_ == 0)
{
lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v_endTag_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3087_; 
v___x_3075_ = lean_unsigned_to_nat(5u);
v___x_3076_ = l_Lean_Syntax_getArg(v_stx_3046_, v___x_3075_);
v___x_3077_ = lean_unsigned_to_nat(6u);
v___x_3078_ = l_Lean_Syntax_getArg(v_stx_3046_, v___x_3077_);
v___x_3079_ = ((lean_object*)(l_Lean_Html_Syntax_Element_view___redArg___closed__11));
v___x_3080_ = lean_unsigned_to_nat(7u);
v___x_3081_ = l_Lean_Syntax_getArg(v_stx_3046_, v___x_3080_);
v_endTag_3082_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_endTag_3082_, 0, v___x_3076_);
lean_ctor_set(v_endTag_3082_, 1, v___x_3078_);
lean_ctor_set(v_endTag_3082_, 2, v___x_3079_);
lean_ctor_set(v_endTag_3082_, 3, v___x_3081_);
v___x_3083_ = l_Lean_Syntax_getArg(v_stx_3046_, v___x_3073_);
lean_dec(v_stx_3046_);
v___x_3084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3084_, 0, v___x_3083_);
v___x_3085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3085_, 0, v_endTag_3082_);
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 2, v___x_3085_);
lean_ctor_set(v___x_3050_, 1, v___x_3084_);
lean_ctor_set(v___x_3050_, 0, v_startTag_3071_);
v___x_3087_ = v___x_3050_;
goto v_reusejp_3086_;
}
else
{
lean_object* v_reuseFailAlloc_3089_; 
v_reuseFailAlloc_3089_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3089_, 0, v_startTag_3071_);
lean_ctor_set(v_reuseFailAlloc_3089_, 1, v___x_3084_);
lean_ctor_set(v_reuseFailAlloc_3089_, 2, v___x_3085_);
v___x_3087_ = v_reuseFailAlloc_3089_;
goto v_reusejp_3086_;
}
v_reusejp_3086_:
{
lean_object* v___x_3088_; 
v___x_3088_ = lean_apply_2(v_toPure_3052_, lean_box(0), v___x_3087_);
return v___x_3088_;
}
}
else
{
lean_object* v___x_3090_; lean_object* v___x_3092_; 
lean_dec(v_stx_3046_);
v___x_3090_ = lean_box(0);
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 2, v___x_3090_);
lean_ctor_set(v___x_3050_, 1, v___x_3090_);
lean_ctor_set(v___x_3050_, 0, v_startTag_3071_);
v___x_3092_ = v___x_3050_;
goto v_reusejp_3091_;
}
else
{
lean_object* v_reuseFailAlloc_3094_; 
v_reuseFailAlloc_3094_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3094_, 0, v_startTag_3071_);
lean_ctor_set(v_reuseFailAlloc_3094_, 1, v___x_3090_);
lean_ctor_set(v_reuseFailAlloc_3094_, 2, v___x_3090_);
v___x_3092_ = v_reuseFailAlloc_3094_;
goto v_reusejp_3091_;
}
v_reusejp_3091_:
{
lean_object* v___x_3093_; 
v___x_3093_ = lean_apply_2(v_toPure_3052_, lean_box(0), v___x_3092_);
return v___x_3093_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Element_view(lean_object* v_m_3098_, lean_object* v_inst_3099_, lean_object* v_inst_3100_, lean_object* v_stx_3101_){
_start:
{
lean_object* v___x_3102_; 
v___x_3102_ = l_Lean_Html_Syntax_Element_view___redArg(v_inst_3099_, v_inst_3100_, v_stx_3101_);
return v___x_3102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ElementView_of___redArg(lean_object* v_inst_3103_, lean_object* v_inst_3104_, lean_object* v_stx_3105_){
_start:
{
lean_object* v___x_3106_; 
v___x_3106_ = l_Lean_Html_Syntax_Element_view___redArg(v_inst_3103_, v_inst_3104_, v_stx_3105_);
return v___x_3106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ElementView_of(lean_object* v_m_3107_, lean_object* v_inst_3108_, lean_object* v_inst_3109_, lean_object* v_stx_3110_){
_start:
{
lean_object* v___x_3111_; 
v___x_3111_ = l_Lean_Html_Syntax_Element_view___redArg(v_inst_3108_, v_inst_3109_, v_stx_3110_);
return v___x_3111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_contentWith___lam__0(lean_object* v___x_3112_, lean_object* v___x_3113_, lean_object* v_fn_3114_, lean_object* v_contentFn_3115_, lean_object* v_c_3116_, lean_object* v_s_3117_){
_start:
{
lean_object* v_toCacheableParserContext_3118_; lean_object* v_quotDepth_3119_; lean_object* v___x_3120_; uint8_t v___x_3121_; 
v_toCacheableParserContext_3118_ = lean_ctor_get(v_c_3116_, 2);
v_quotDepth_3119_ = lean_ctor_get(v_toCacheableParserContext_3118_, 1);
v___x_3120_ = lean_unsigned_to_nat(0u);
v___x_3121_ = lean_nat_dec_lt(v___x_3120_, v_quotDepth_3119_);
if (v___x_3121_ == 0)
{
lean_object* v___x_3122_; 
lean_dec_ref(v_contentFn_3115_);
lean_dec_ref(v_fn_3114_);
v___x_3122_ = l_Lean_Parser_nodeFn(v___x_3112_, v___x_3113_, v_c_3116_, v_s_3117_);
return v___x_3122_;
}
else
{
uint8_t v___x_3123_; lean_object* v___x_3124_; 
lean_dec_ref(v___x_3113_);
lean_dec(v___x_3112_);
v___x_3123_ = 1;
v___x_3124_ = l_Lean_Parser_withAntiquotFn(v_fn_3114_, v_contentFn_3115_, v___x_3123_, v_c_3116_, v_s_3117_);
return v___x_3124_;
}
}
}
static lean_object* _init_l_Lean_Html_Syntax_contentWith___closed__0(void){
_start:
{
uint8_t v___x_3125_; uint8_t v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v_antiquotP_3129_; 
v___x_3125_ = 0;
v___x_3126_ = 1;
v___x_3127_ = ((lean_object*)(l_Lean_Html_Syntax_contentKind___closed__1));
v___x_3128_ = ((lean_object*)(l_Lean_Html_Syntax_contentKind___closed__0));
v_antiquotP_3129_ = l_Lean_Parser_mkAntiquot(v___x_3128_, v___x_3127_, v___x_3126_, v___x_3125_);
return v_antiquotP_3129_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_contentWith___closed__1(void){
_start:
{
lean_object* v___x_3130_; lean_object* v___x_3131_; 
v___x_3130_ = l_Lean_Parser_skip;
v___x_3131_ = l_Lean_Html_Syntax_elementWith(v___x_3130_);
return v___x_3131_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_contentWith___closed__2(void){
_start:
{
uint8_t v___x_3132_; lean_object* v___x_3133_; 
v___x_3132_ = 0;
v___x_3133_ = l_Lean_Html_Syntax_interpMany(v___x_3132_);
return v___x_3133_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_contentWith___closed__3(void){
_start:
{
uint8_t v___x_3134_; lean_object* v___x_3135_; 
v___x_3134_ = 0;
v___x_3135_ = l_Lean_Html_Syntax_interp(v___x_3134_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_contentWith(lean_object* v_itemFn_3136_){
_start:
{
lean_object* v___x_3137_; lean_object* v_antiquotP_3138_; lean_object* v_info_3139_; lean_object* v_fn_3140_; lean_object* v___x_3141_; lean_object* v_info_3142_; lean_object* v___x_3143_; lean_object* v_info_3144_; lean_object* v___x_3145_; lean_object* v_info_3146_; lean_object* v___x_3147_; lean_object* v_info_3148_; lean_object* v___x_3149_; lean_object* v_info_3150_; lean_object* v___x_3151_; lean_object* v_contentFn_3152_; lean_object* v___f_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; 
v___x_3137_ = ((lean_object*)(l_Lean_Html_Syntax_contentKind___closed__1));
v_antiquotP_3138_ = lean_obj_once(&l_Lean_Html_Syntax_contentWith___closed__0, &l_Lean_Html_Syntax_contentWith___closed__0_once, _init_l_Lean_Html_Syntax_contentWith___closed__0);
v_info_3139_ = lean_ctor_get(v_antiquotP_3138_, 0);
v_fn_3140_ = lean_ctor_get(v_antiquotP_3138_, 1);
v___x_3141_ = lean_obj_once(&l_Lean_Html_Syntax_contentWith___closed__1, &l_Lean_Html_Syntax_contentWith___closed__1_once, _init_l_Lean_Html_Syntax_contentWith___closed__1);
v_info_3142_ = lean_ctor_get(v___x_3141_, 0);
v___x_3143_ = lean_obj_once(&l_Lean_Html_Syntax_contentWith___closed__2, &l_Lean_Html_Syntax_contentWith___closed__2_once, _init_l_Lean_Html_Syntax_contentWith___closed__2);
v_info_3144_ = lean_ctor_get(v___x_3143_, 0);
v___x_3145_ = lean_obj_once(&l_Lean_Html_Syntax_contentWith___closed__3, &l_Lean_Html_Syntax_contentWith___closed__3_once, _init_l_Lean_Html_Syntax_contentWith___closed__3);
v_info_3146_ = lean_ctor_get(v___x_3145_, 0);
v___x_3147_ = l_Lean_Html_Syntax_comment;
v_info_3148_ = lean_ctor_get(v___x_3147_, 0);
v___x_3149_ = l_Lean_Html_Syntax_text;
v_info_3150_ = lean_ctor_get(v___x_3149_, 0);
v___x_3151_ = lean_alloc_closure((void*)(l_Lean_Parser_manyAux), 3, 1);
lean_closure_set(v___x_3151_, 0, v_itemFn_3136_);
lean_inc_ref(v___x_3151_);
v_contentFn_3152_ = lean_alloc_closure((void*)(l_Lean_Parser_nodeFn), 4, 2);
lean_closure_set(v_contentFn_3152_, 0, v___x_3137_);
lean_closure_set(v_contentFn_3152_, 1, v___x_3151_);
lean_inc_ref(v_fn_3140_);
v___f_3153_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_contentWith___lam__0), 6, 4);
lean_closure_set(v___f_3153_, 0, v___x_3137_);
lean_closure_set(v___f_3153_, 1, v___x_3151_);
lean_closure_set(v___f_3153_, 2, v_fn_3140_);
lean_closure_set(v___f_3153_, 3, v_contentFn_3152_);
lean_inc_ref(v_info_3150_);
lean_inc_ref(v_info_3148_);
v___x_3154_ = l_Lean_Parser_andthenInfo(v_info_3148_, v_info_3150_);
lean_inc_ref(v_info_3146_);
v___x_3155_ = l_Lean_Parser_andthenInfo(v_info_3146_, v___x_3154_);
lean_inc_ref(v_info_3144_);
v___x_3156_ = l_Lean_Parser_andthenInfo(v_info_3144_, v___x_3155_);
lean_inc_ref(v_info_3142_);
v___x_3157_ = l_Lean_Parser_andthenInfo(v_info_3142_, v___x_3156_);
v___x_3158_ = l_Lean_Parser_noFirstTokenInfo(v___x_3157_);
v___x_3159_ = l_Lean_Parser_nodeInfo(v___x_3137_, v___x_3158_);
lean_inc_ref(v_info_3139_);
v___x_3160_ = l_Lean_Parser_orelseInfo(v_info_3139_, v___x_3159_);
v___x_3161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3161_, 0, v___x_3160_);
lean_ctor_set(v___x_3161_, 1, v___f_3153_);
return v___x_3161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_contentItemFn(lean_object* v_c_3163_, lean_object* v_s_3164_){
_start:
{
lean_object* v_toInputContext_3165_; lean_object* v_pos_3166_; lean_object* v_inputString_3167_; uint32_t v___x_3168_; uint32_t v___x_3169_; uint8_t v___x_3170_; 
v_toInputContext_3165_ = lean_ctor_get(v_c_3163_, 0);
v_pos_3166_ = lean_ctor_get(v_s_3164_, 2);
v_inputString_3167_ = lean_ctor_get(v_toInputContext_3165_, 0);
v___x_3168_ = lean_string_utf8_get(v_inputString_3167_, v_pos_3166_);
v___x_3169_ = 60;
v___x_3170_ = lean_uint32_dec_eq(v___x_3168_, v___x_3169_);
if (v___x_3170_ == 0)
{
uint32_t v___x_3171_; uint8_t v___x_3172_; 
v___x_3171_ = 123;
v___x_3172_ = lean_uint32_dec_eq(v___x_3168_, v___x_3171_);
if (v___x_3172_ == 0)
{
lean_object* v___x_3173_; lean_object* v_fn_3174_; lean_object* v___x_3175_; 
v___x_3173_ = l_Lean_Html_Syntax_text;
v_fn_3174_ = lean_ctor_get(v___x_3173_, 1);
lean_inc_ref(v_fn_3174_);
v___x_3175_ = lean_apply_2(v_fn_3174_, v_c_3163_, v_s_3164_);
return v___x_3175_;
}
else
{
lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v_fn_3179_; lean_object* v___x_3180_; 
v___x_3176_ = l_Lean_Html_Syntax_interpMany(v___x_3170_);
v___x_3177_ = l_Lean_Html_Syntax_interp(v___x_3170_);
v___x_3178_ = l_Lean_Parser_orelse(v___x_3176_, v___x_3177_);
v_fn_3179_ = lean_ctor_get(v___x_3178_, 1);
lean_inc_ref(v_fn_3179_);
lean_dec_ref(v___x_3178_);
v___x_3180_ = lean_apply_2(v_fn_3179_, v_c_3163_, v_s_3164_);
return v___x_3180_;
}
}
else
{
lean_object* v___x_3181_; lean_object* v___x_3182_; uint32_t v___x_3183_; uint32_t v___x_3184_; uint8_t v___x_3185_; 
v___x_3181_ = lean_unsigned_to_nat(1u);
v___x_3182_ = lean_nat_add(v_pos_3166_, v___x_3181_);
v___x_3183_ = lean_string_utf8_get(v_inputString_3167_, v___x_3182_);
lean_dec(v___x_3182_);
v___x_3184_ = 33;
v___x_3185_ = lean_uint32_dec_eq(v___x_3183_, v___x_3184_);
if (v___x_3185_ == 0)
{
uint32_t v___x_3186_; uint8_t v___x_3187_; 
v___x_3186_ = 47;
v___x_3187_ = lean_uint32_dec_eq(v___x_3183_, v___x_3186_);
if (v___x_3187_ == 0)
{
lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v_fn_3191_; lean_object* v___x_3192_; 
v___x_3188_ = lean_alloc_closure((void*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_contentItemFn), 2, 0);
v___x_3189_ = l_Lean_Html_Syntax_contentWith(v___x_3188_);
v___x_3190_ = l_Lean_Html_Syntax_elementWith(v___x_3189_);
v_fn_3191_ = lean_ctor_get(v___x_3190_, 1);
lean_inc_ref(v_fn_3191_);
lean_dec_ref(v___x_3190_);
v___x_3192_ = lean_apply_2(v_fn_3191_, v_c_3163_, v_s_3164_);
return v___x_3192_;
}
else
{
lean_object* v___x_3193_; lean_object* v___x_3194_; 
lean_dec_ref(v_c_3163_);
v___x_3193_ = ((lean_object*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_contentItemFn___closed__0));
v___x_3194_ = l_Lean_Parser_ParserState_mkError(v_s_3164_, v___x_3193_);
return v___x_3194_;
}
}
else
{
lean_object* v___x_3195_; lean_object* v_fn_3196_; lean_object* v___x_3197_; 
v___x_3195_ = l_Lean_Html_Syntax_comment;
v_fn_3196_ = lean_ctor_get(v___x_3195_, 1);
lean_inc_ref(v_fn_3196_);
v___x_3197_ = lean_apply_2(v_fn_3196_, v_c_3163_, v_s_3164_);
return v___x_3197_;
}
}
}
}
static lean_object* _init_l_Lean_Html_Syntax_content___closed__1(void){
_start:
{
lean_object* v___x_3199_; lean_object* v___x_3200_; 
v___x_3199_ = ((lean_object*)(l_Lean_Html_Syntax_content___closed__0));
v___x_3200_ = l_Lean_Html_Syntax_contentWith(v___x_3199_);
return v___x_3200_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_content(void){
_start:
{
lean_object* v___x_3201_; 
v___x_3201_ = lean_obj_once(&l_Lean_Html_Syntax_content___closed__1, &l_Lean_Html_Syntax_content___closed__1_once, _init_l_Lean_Html_Syntax_content___closed__1);
return v___x_3201_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0___redArg(lean_object* v___y_3202_){
_start:
{
lean_object* v___x_3204_; lean_object* v_stxTrav_3205_; lean_object* v_cur_3206_; uint8_t v_tag_3207_; 
v___x_3204_ = lean_st_ref_get(v___y_3202_);
v_stxTrav_3205_ = lean_ctor_get(v___x_3204_, 0);
lean_inc_ref(v_stxTrav_3205_);
lean_dec(v___x_3204_);
v_cur_3206_ = lean_ctor_get(v_stxTrav_3205_, 0);
lean_inc(v_cur_3206_);
lean_dec_ref(v_stxTrav_3205_);
v_tag_3207_ = 0;
struct lean_results_1 _res = {v_cur_3206_, v_tag_3207_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0___redArg___boxed(lean_object* v___y_3208_, lean_object* v___y_3209_){
_start:
{
lean_object* v_res_3210_; 
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0___redArg(v___y_3208_);
v_res_3210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3210_, 0, _res.v0);
}
lean_dec(v___y_3208_);
return v_res_3210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0(lean_object* v___y_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_){
_start:
{
return l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0___redArg(v___y_3212_);
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0___boxed(lean_object* v___y_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_){
_start:
{
lean_object* v_res_3223_; 
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0(v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_);
v_res_3223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3223_, 0, _res.v0);
}
lean_dec(v___y_3221_);
lean_dec_ref(v___y_3220_);
lean_dec(v___y_3219_);
lean_dec_ref(v___y_3218_);
return v_res_3223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3___redArg(lean_object* v_msg_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_){
_start:
{
lean_object* v_ref_3228_; lean_object* v___y_3229_; uint8_t v___y_3230_; lean_object* v___x_3231_; uint8_t v_tag_3232_; 
v_ref_3228_ = lean_ctor_get(v___y_3225_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1(v_msg_3224_, v___y_3225_, v___y_3226_);
v___y_3229_ = _res.v0;
v___y_3230_ = _res.v1;
}
lean_inc(v_ref_3228_);
v___x_3231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3231_, 0, v_ref_3228_);
lean_ctor_set(v___x_3231_, 1, v___y_3229_);
v_tag_3232_ = 1;
struct lean_results_1 _res = {v___x_3231_, v_tag_3232_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3___redArg___boxed(lean_object* v_msg_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_){
_start:
{
lean_object* v_res_3237_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3___redArg(v_msg_3233_, v___y_3234_, v___y_3235_);
v_res_3237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3237_, 0, _res.v0);
}
lean_dec(v___y_3235_);
lean_dec_ref(v___y_3234_);
return v_res_3237_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_contentItem_parenthesizer___closed__1(void){
_start:
{
lean_object* v___x_3239_; lean_object* v___x_3240_; 
v___x_3239_ = ((lean_object*)(l_Lean_Html_Syntax_contentItem_parenthesizer___closed__0));
v___x_3240_ = l_Lean_stringToMessageData(v___x_3239_);
return v___x_3240_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_contentItem_parenthesizer___closed__3(void){
_start:
{
lean_object* v___x_3242_; lean_object* v___x_3243_; 
v___x_3242_ = ((lean_object*)(l_Lean_Html_Syntax_contentItem_parenthesizer___closed__2));
v___x_3243_ = l_Lean_stringToMessageData(v___x_3242_);
return v___x_3243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1___boxed(lean_object* v_n_3244_, lean_object* v_i_3245_, lean_object* v_a_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_){
_start:
{
lean_object* v_res_3252_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1(v_n_3244_, v_i_3245_, v_a_3246_, v___y_3247_, v___y_3248_, v___y_3249_, v___y_3250_);
v_res_3252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3252_, 0, _res.v0);
}
lean_dec(v___y_3250_);
lean_dec_ref(v___y_3249_);
lean_dec(v___y_3248_);
lean_dec_ref(v___y_3247_);
lean_dec(v_n_3244_);
return v_res_3252_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_content_parenthesizer___lam__0(lean_object* v___x_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_){
_start:
{
lean_object* v___y_3259_; uint8_t v___y_3260_; 
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_Parenthesizer_checkKind___redArg(v___x_3253_, v___y_3255_, v___y_3256_, v___y_3257_);
v___y_3259_ = _res.v0;
v___y_3260_ = _res.v1;
}
if (v___y_3260_ == 0)
{
lean_object* v___y_3261_; uint8_t v___y_3262_; 
lean_dec(v___y_3259_);
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0___redArg(v___y_3255_);
v___y_3261_ = _res.v0;
v___y_3262_ = _res.v1;
}
if (v___y_3262_ == 0)
{
lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; 
v___x_3263_ = l_Lean_Syntax_getArgs(v___y_3261_);
lean_dec(v___y_3261_);
v___x_3264_ = lean_array_get_size(v___x_3263_);
lean_dec_ref(v___x_3263_);
v___x_3265_ = lean_alloc_closure((void*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1___boxed), 8, 3);
lean_closure_set(v___x_3265_, 0, v___x_3264_);
lean_closure_set(v___x_3265_, 1, v___x_3264_);
lean_closure_set(v___x_3265_, 2, lean_box(0));
return l_Lean_PrettyPrinter_Parenthesizer_visitArgs(v___x_3265_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_);
}
else
{
uint8_t v_tag_3268_; 
v_tag_3268_ = 1;
struct lean_results_1 _res = {v___y_3261_, v_tag_3268_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3259_, v___y_3260_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_content_parenthesizer___lam__0___boxed(lean_object* v___x_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_){
_start:
{
lean_object* v_res_3275_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_content_parenthesizer___lam__0(v___x_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_);
v_res_3275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3275_, 0, _res.v0);
}
lean_dec(v___y_3273_);
lean_dec_ref(v___y_3272_);
lean_dec(v___y_3271_);
lean_dec_ref(v___y_3270_);
return v_res_3275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_content_parenthesizer(lean_object* v_a_3283_, lean_object* v_a_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_){
_start:
{
lean_object* v___x_3288_; lean_object* v___f_3289_; lean_object* v___x_3290_; 
v___x_3288_ = ((lean_object*)(l_Lean_Html_Syntax_contentKind___closed__1));
v___f_3289_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_content_parenthesizer___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3289_, 0, v___x_3288_);
v___x_3290_ = ((lean_object*)(l_Lean_Html_Syntax_content_parenthesizer___closed__0));
return l_Lean_PrettyPrinter_Parenthesizer_withAntiquot_parenthesizer(v___x_3290_, v___f_3289_, v_a_3283_, v_a_3284_, v_a_3285_, v_a_3286_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_content_parenthesizer___boxed(lean_object* v_a_3293_, lean_object* v_a_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_, lean_object* v_a_3297_){
_start:
{
lean_object* v_res_3298_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_content_parenthesizer(v_a_3293_, v_a_3294_, v_a_3295_, v_a_3296_);
v_res_3298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3298_, 0, _res.v0);
}
lean_dec(v_a_3296_);
lean_dec_ref(v_a_3295_);
lean_dec(v_a_3294_);
lean_dec_ref(v_a_3293_);
return v_res_3298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_contentItem_parenthesizer(lean_object* v_a_3299_, lean_object* v_a_3300_, lean_object* v_a_3301_, lean_object* v_a_3302_){
_start:
{
lean_object* v___y_3304_; uint8_t v___y_3305_; 
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_parenthesizer_spec__0___redArg(v_a_3300_);
v___y_3304_ = _res.v0;
v___y_3305_ = _res.v1;
}
if (v___y_3305_ == 0)
{
lean_object* v___x_3306_; lean_object* v___x_3307_; uint8_t v___x_3308_; 
v___x_3306_ = l_Lean_Syntax_getKind(v___y_3304_);
v___x_3307_ = ((lean_object*)(l_Lean_Html_Syntax_text___closed__1));
v___x_3308_ = lean_name_eq(v___x_3306_, v___x_3307_);
if (v___x_3308_ == 0)
{
lean_object* v___x_3309_; uint8_t v___x_3310_; 
v___x_3309_ = ((lean_object*)(l_Lean_Html_Syntax_comment___closed__1));
v___x_3310_ = lean_name_eq(v___x_3306_, v___x_3309_);
if (v___x_3310_ == 0)
{
lean_object* v___x_3311_; uint8_t v___x_3312_; 
v___x_3311_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__4));
v___x_3312_ = lean_name_eq(v___x_3306_, v___x_3311_);
if (v___x_3312_ == 0)
{
lean_object* v___x_3313_; uint8_t v___x_3314_; 
v___x_3313_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__1));
v___x_3314_ = lean_name_eq(v___x_3306_, v___x_3313_);
if (v___x_3314_ == 0)
{
lean_object* v___x_3315_; uint8_t v___x_3316_; 
v___x_3315_ = ((lean_object*)(l_Lean_Html_Syntax_elementKind___closed__1));
v___x_3316_ = lean_name_eq(v___x_3306_, v___x_3315_);
if (v___x_3316_ == 0)
{
lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; 
v___x_3317_ = lean_obj_once(&l_Lean_Html_Syntax_contentItem_parenthesizer___closed__1, &l_Lean_Html_Syntax_contentItem_parenthesizer___closed__1_once, _init_l_Lean_Html_Syntax_contentItem_parenthesizer___closed__1);
v___x_3318_ = l_Lean_MessageData_ofName(v___x_3306_);
v___x_3319_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3319_, 0, v___x_3317_);
lean_ctor_set(v___x_3319_, 1, v___x_3318_);
v___x_3320_ = lean_obj_once(&l_Lean_Html_Syntax_contentItem_parenthesizer___closed__3, &l_Lean_Html_Syntax_contentItem_parenthesizer___closed__3_once, _init_l_Lean_Html_Syntax_contentItem_parenthesizer___closed__3);
v___x_3321_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3321_, 0, v___x_3319_);
lean_ctor_set(v___x_3321_, 1, v___x_3320_);
return l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3___redArg(v___x_3321_, v_a_3301_, v_a_3302_);
}
else
{
lean_object* v___x_3324_; 
lean_dec(v___x_3306_);
v___x_3324_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_content_parenthesizer___boxed), 5, 0);
return l_Lean_Html_Syntax_elementWith_parenthesizer(v___x_3324_, v_a_3299_, v_a_3300_, v_a_3301_, v_a_3302_);
}
}
else
{
lean_dec(v___x_3306_);
return l_Lean_Html_Syntax_interpMany_parenthesizer___redArg(v_a_3299_, v_a_3300_, v_a_3301_, v_a_3302_);
}
}
else
{
lean_dec(v___x_3306_);
return l_Lean_Html_Syntax_interp_parenthesizer___redArg(v_a_3299_, v_a_3300_, v_a_3301_, v_a_3302_);
}
}
else
{
lean_dec(v___x_3306_);
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_3300_);
}
}
else
{
lean_dec(v___x_3306_);
return l_Lean_PrettyPrinter_Parenthesizer_visitToken___redArg(v_a_3300_);
}
}
else
{
uint8_t v_tag_3335_; 
v_tag_3335_ = 1;
struct lean_results_1 _res = {v___y_3304_, v_tag_3335_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1___redArg(lean_object* v_i_3336_, lean_object* v___y_3337_, lean_object* v___y_3338_, lean_object* v___y_3339_, lean_object* v___y_3340_){
_start:
{
lean_object* v_zero_3342_; uint8_t v_isZero_3343_; 
v_zero_3342_ = lean_unsigned_to_nat(0u);
v_isZero_3343_ = lean_nat_dec_eq(v_i_3336_, v_zero_3342_);
if (v_isZero_3343_ == 1)
{
lean_object* v___x_3344_; uint8_t v_tag_3345_; 
lean_dec(v_i_3336_);
v___x_3344_ = lean_box(0);
v_tag_3345_ = 0;
struct lean_results_1 _res = {v___x_3344_, v_tag_3345_};
return _res;
}
else
{
lean_object* v_one_3346_; lean_object* v_n_3347_; lean_object* v___y_3348_; uint8_t v___y_3349_; 
v_one_3346_ = lean_unsigned_to_nat(1u);
v_n_3347_ = lean_nat_sub(v_i_3336_, v_one_3346_);
lean_dec(v_i_3336_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_contentItem_parenthesizer(v___y_3337_, v___y_3338_, v___y_3339_, v___y_3340_);
v___y_3348_ = _res.v0;
v___y_3349_ = _res.v1;
}
if (v___y_3349_ == 0)
{
lean_dec(v___y_3348_);
v_i_3336_ = v_n_3347_;
goto _start;
}
else
{
lean_dec(v_n_3347_);
struct lean_results_1 _res = {v___y_3348_, v___y_3349_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1(lean_object* v_n_3352_, lean_object* v_i_3353_, lean_object* v_a_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_, lean_object* v___y_3358_){
_start:
{
return l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1___redArg(v_i_3353_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1___redArg___boxed(lean_object* v_i_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_){
_start:
{
lean_object* v_res_3368_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_parenthesizer_spec__1___redArg(v_i_3362_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_);
v_res_3368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3368_, 0, _res.v0);
}
lean_dec(v___y_3366_);
lean_dec_ref(v___y_3365_);
lean_dec(v___y_3364_);
lean_dec_ref(v___y_3363_);
return v_res_3368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_contentItem_parenthesizer___boxed(lean_object* v_a_3369_, lean_object* v_a_3370_, lean_object* v_a_3371_, lean_object* v_a_3372_, lean_object* v_a_3373_){
_start:
{
lean_object* v_res_3374_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_contentItem_parenthesizer(v_a_3369_, v_a_3370_, v_a_3371_, v_a_3372_);
v_res_3374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3374_, 0, _res.v0);
}
lean_dec(v_a_3372_);
lean_dec_ref(v_a_3371_);
lean_dec(v_a_3370_);
lean_dec_ref(v_a_3369_);
return v_res_3374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3(lean_object* v_00_u03b1_3375_, lean_object* v_msg_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_){
_start:
{
return l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3___redArg(v_msg_3376_, v___y_3379_, v___y_3380_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3___boxed(lean_object* v_00_u03b1_3384_, lean_object* v_msg_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_){
_start:
{
lean_object* v_res_3391_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_parenthesizer_spec__3(v_00_u03b1_3384_, v_msg_3385_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_);
v_res_3391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3391_, 0, _res.v0);
}
lean_dec(v___y_3389_);
lean_dec_ref(v___y_3388_);
lean_dec(v___y_3387_);
lean_dec_ref(v___y_3386_);
return v_res_3391_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0___redArg(lean_object* v___y_3392_){
_start:
{
lean_object* v___x_3394_; lean_object* v_stxTrav_3395_; lean_object* v_cur_3396_; uint8_t v_tag_3397_; 
v___x_3394_ = lean_st_ref_get(v___y_3392_);
v_stxTrav_3395_ = lean_ctor_get(v___x_3394_, 0);
lean_inc_ref(v_stxTrav_3395_);
lean_dec(v___x_3394_);
v_cur_3396_ = lean_ctor_get(v_stxTrav_3395_, 0);
lean_inc(v_cur_3396_);
lean_dec_ref(v_stxTrav_3395_);
v_tag_3397_ = 0;
struct lean_results_1 _res = {v_cur_3396_, v_tag_3397_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0___redArg___boxed(lean_object* v___y_3398_, lean_object* v___y_3399_){
_start:
{
lean_object* v_res_3400_; 
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0___redArg(v___y_3398_);
v_res_3400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3400_, 0, _res.v0);
}
lean_dec(v___y_3398_);
return v_res_3400_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0(lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_){
_start:
{
return l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0___redArg(v___y_3402_);
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0___boxed(lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_){
_start:
{
lean_object* v_res_3413_; 
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0(v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_);
v_res_3413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3413_, 0, _res.v0);
}
lean_dec(v___y_3411_);
lean_dec_ref(v___y_3410_);
lean_dec(v___y_3409_);
lean_dec_ref(v___y_3408_);
return v_res_3413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3___redArg(lean_object* v_msg_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_){
_start:
{
lean_object* v_ref_3418_; lean_object* v___y_3419_; uint8_t v___y_3420_; lean_object* v___x_3421_; uint8_t v_tag_3422_; 
v_ref_3418_ = lean_ctor_get(v___y_3415_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Html_Syntax_decodeCharacterReferenceAt_spec__0_spec__0_spec__1(v_msg_3414_, v___y_3415_, v___y_3416_);
v___y_3419_ = _res.v0;
v___y_3420_ = _res.v1;
}
lean_inc(v_ref_3418_);
v___x_3421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3421_, 0, v_ref_3418_);
lean_ctor_set(v___x_3421_, 1, v___y_3419_);
v_tag_3422_ = 1;
struct lean_results_1 _res = {v___x_3421_, v_tag_3422_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3___redArg___boxed(lean_object* v_msg_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_){
_start:
{
lean_object* v_res_3427_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3___redArg(v_msg_3423_, v___y_3424_, v___y_3425_);
v_res_3427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3427_, 0, _res.v0);
}
lean_dec(v___y_3425_);
lean_dec_ref(v___y_3424_);
return v_res_3427_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1___boxed(lean_object* v_n_3428_, lean_object* v_i_3429_, lean_object* v_a_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_){
_start:
{
lean_object* v_res_3436_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1(v_n_3428_, v_i_3429_, v_a_3430_, v___y_3431_, v___y_3432_, v___y_3433_, v___y_3434_);
v_res_3436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3436_, 0, _res.v0);
}
lean_dec(v___y_3434_);
lean_dec_ref(v___y_3433_);
lean_dec(v___y_3432_);
lean_dec_ref(v___y_3431_);
lean_dec(v_n_3428_);
return v_res_3436_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_content_formatter___lam__0(lean_object* v___x_3437_, lean_object* v___y_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_){
_start:
{
lean_object* v___y_3443_; uint8_t v___y_3444_; 
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_Formatter_checkKind___redArg(v___x_3437_, v___y_3439_, v___y_3440_, v___y_3441_);
v___y_3443_ = _res.v0;
v___y_3444_ = _res.v1;
}
if (v___y_3444_ == 0)
{
lean_object* v___y_3445_; uint8_t v___y_3446_; 
lean_dec(v___y_3443_);
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0___redArg(v___y_3439_);
v___y_3445_ = _res.v0;
v___y_3446_ = _res.v1;
}
if (v___y_3446_ == 0)
{
lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; 
v___x_3447_ = l_Lean_Syntax_getArgs(v___y_3445_);
lean_dec(v___y_3445_);
v___x_3448_ = lean_array_get_size(v___x_3447_);
lean_dec_ref(v___x_3447_);
v___x_3449_ = lean_alloc_closure((void*)(l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1___boxed), 8, 3);
lean_closure_set(v___x_3449_, 0, v___x_3448_);
lean_closure_set(v___x_3449_, 1, v___x_3448_);
lean_closure_set(v___x_3449_, 2, lean_box(0));
return l_Lean_PrettyPrinter_Formatter_visitArgs(v___x_3449_, v___y_3438_, v___y_3439_, v___y_3440_, v___y_3441_);
}
else
{
uint8_t v_tag_3452_; 
v_tag_3452_ = 1;
struct lean_results_1 _res = {v___y_3445_, v_tag_3452_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3443_, v___y_3444_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_content_formatter___lam__0___boxed(lean_object* v___x_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_){
_start:
{
lean_object* v_res_3459_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_content_formatter___lam__0(v___x_3453_, v___y_3454_, v___y_3455_, v___y_3456_, v___y_3457_);
v_res_3459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3459_, 0, _res.v0);
}
lean_dec(v___y_3457_);
lean_dec_ref(v___y_3456_);
lean_dec(v___y_3455_);
lean_dec_ref(v___y_3454_);
return v_res_3459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_content_formatter(lean_object* v_a_3467_, lean_object* v_a_3468_, lean_object* v_a_3469_, lean_object* v_a_3470_){
_start:
{
lean_object* v___x_3472_; lean_object* v___f_3473_; lean_object* v___x_3474_; 
v___x_3472_ = ((lean_object*)(l_Lean_Html_Syntax_contentKind___closed__1));
v___f_3473_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_content_formatter___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3473_, 0, v___x_3472_);
v___x_3474_ = ((lean_object*)(l_Lean_Html_Syntax_content_formatter___closed__0));
return l_Lean_PrettyPrinter_Formatter_orelse_formatter(v___x_3474_, v___f_3473_, v_a_3467_, v_a_3468_, v_a_3469_, v_a_3470_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_content_formatter___boxed(lean_object* v_a_3477_, lean_object* v_a_3478_, lean_object* v_a_3479_, lean_object* v_a_3480_, lean_object* v_a_3481_){
_start:
{
lean_object* v_res_3482_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_content_formatter(v_a_3477_, v_a_3478_, v_a_3479_, v_a_3480_);
v_res_3482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3482_, 0, _res.v0);
}
lean_dec(v_a_3480_);
lean_dec_ref(v_a_3479_);
lean_dec(v_a_3478_);
lean_dec_ref(v_a_3477_);
return v_res_3482_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_contentItem_formatter(lean_object* v_a_3483_, lean_object* v_a_3484_, lean_object* v_a_3485_, lean_object* v_a_3486_){
_start:
{
lean_object* v___y_3488_; uint8_t v___y_3489_; 
{
struct lean_results_1 _res = l_Lean_Syntax_MonadTraverser_getCur___at___00Lean_Html_Syntax_content_formatter_spec__0___redArg(v_a_3484_);
v___y_3488_ = _res.v0;
v___y_3489_ = _res.v1;
}
if (v___y_3489_ == 0)
{
lean_object* v___x_3490_; lean_object* v___x_3491_; uint8_t v___x_3492_; 
v___x_3490_ = l_Lean_Syntax_getKind(v___y_3488_);
v___x_3491_ = ((lean_object*)(l_Lean_Html_Syntax_text___closed__1));
v___x_3492_ = lean_name_eq(v___x_3490_, v___x_3491_);
if (v___x_3492_ == 0)
{
lean_object* v___x_3493_; uint8_t v___x_3494_; 
v___x_3493_ = ((lean_object*)(l_Lean_Html_Syntax_comment___closed__1));
v___x_3494_ = lean_name_eq(v___x_3490_, v___x_3493_);
if (v___x_3494_ == 0)
{
lean_object* v___x_3495_; uint8_t v___x_3496_; 
v___x_3495_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__4));
v___x_3496_ = lean_name_eq(v___x_3490_, v___x_3495_);
if (v___x_3496_ == 0)
{
lean_object* v___x_3497_; uint8_t v___x_3498_; 
v___x_3497_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__1));
v___x_3498_ = lean_name_eq(v___x_3490_, v___x_3497_);
if (v___x_3498_ == 0)
{
lean_object* v___x_3499_; uint8_t v___x_3500_; 
v___x_3499_ = ((lean_object*)(l_Lean_Html_Syntax_elementKind___closed__1));
v___x_3500_ = lean_name_eq(v___x_3490_, v___x_3499_);
if (v___x_3500_ == 0)
{
lean_object* v___x_3501_; lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; 
v___x_3501_ = lean_obj_once(&l_Lean_Html_Syntax_contentItem_parenthesizer___closed__1, &l_Lean_Html_Syntax_contentItem_parenthesizer___closed__1_once, _init_l_Lean_Html_Syntax_contentItem_parenthesizer___closed__1);
v___x_3502_ = l_Lean_MessageData_ofName(v___x_3490_);
v___x_3503_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3503_, 0, v___x_3501_);
lean_ctor_set(v___x_3503_, 1, v___x_3502_);
v___x_3504_ = lean_obj_once(&l_Lean_Html_Syntax_contentItem_parenthesizer___closed__3, &l_Lean_Html_Syntax_contentItem_parenthesizer___closed__3_once, _init_l_Lean_Html_Syntax_contentItem_parenthesizer___closed__3);
v___x_3505_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3505_, 0, v___x_3503_);
lean_ctor_set(v___x_3505_, 1, v___x_3504_);
return l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3___redArg(v___x_3505_, v_a_3485_, v_a_3486_);
}
else
{
lean_object* v___x_3508_; 
lean_dec(v___x_3490_);
v___x_3508_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_content_formatter___boxed), 5, 0);
return l_Lean_Html_Syntax_elementWith_formatter(v___x_3508_, v_a_3483_, v_a_3484_, v_a_3485_, v_a_3486_);
}
}
else
{
lean_dec(v___x_3490_);
return l_Lean_Html_Syntax_interpMany_formatter(v___x_3494_, v_a_3483_, v_a_3484_, v_a_3485_, v_a_3486_);
}
}
else
{
lean_dec(v___x_3490_);
return l_Lean_Html_Syntax_interp_formatter(v___x_3494_, v_a_3483_, v_a_3484_, v_a_3485_, v_a_3486_);
}
}
else
{
lean_dec(v___x_3490_);
return l_Lean_Html_Syntax_comment_formatter(v_a_3483_, v_a_3484_, v_a_3485_, v_a_3486_);
}
}
else
{
lean_dec(v___x_3490_);
return l_Lean_Html_Syntax_text_formatter(v_a_3483_, v_a_3484_, v_a_3485_, v_a_3486_);
}
}
else
{
uint8_t v_tag_3519_; 
v_tag_3519_ = 1;
struct lean_results_1 _res = {v___y_3488_, v_tag_3519_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1___redArg(lean_object* v_i_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_){
_start:
{
lean_object* v_zero_3526_; uint8_t v_isZero_3527_; 
v_zero_3526_ = lean_unsigned_to_nat(0u);
v_isZero_3527_ = lean_nat_dec_eq(v_i_3520_, v_zero_3526_);
if (v_isZero_3527_ == 1)
{
lean_object* v___x_3528_; uint8_t v_tag_3529_; 
lean_dec(v_i_3520_);
v___x_3528_ = lean_box(0);
v_tag_3529_ = 0;
struct lean_results_1 _res = {v___x_3528_, v_tag_3529_};
return _res;
}
else
{
lean_object* v_one_3530_; lean_object* v_n_3531_; lean_object* v___y_3532_; uint8_t v___y_3533_; 
v_one_3530_ = lean_unsigned_to_nat(1u);
v_n_3531_ = lean_nat_sub(v_i_3520_, v_one_3530_);
lean_dec(v_i_3520_);
{
struct lean_results_1 _res = l_Lean_Html_Syntax_contentItem_formatter(v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_);
v___y_3532_ = _res.v0;
v___y_3533_ = _res.v1;
}
if (v___y_3533_ == 0)
{
lean_dec(v___y_3532_);
v_i_3520_ = v_n_3531_;
goto _start;
}
else
{
lean_dec(v_n_3531_);
struct lean_results_1 _res = {v___y_3532_, v___y_3533_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1(lean_object* v_n_3536_, lean_object* v_i_3537_, lean_object* v_a_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_){
_start:
{
return l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1___redArg(v_i_3537_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1___redArg___boxed(lean_object* v_i_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_){
_start:
{
lean_object* v_res_3552_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Html_Syntax_content_formatter_spec__1___redArg(v_i_3546_, v___y_3547_, v___y_3548_, v___y_3549_, v___y_3550_);
v_res_3552_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3552_, 0, _res.v0);
}
lean_dec(v___y_3550_);
lean_dec_ref(v___y_3549_);
lean_dec(v___y_3548_);
lean_dec_ref(v___y_3547_);
return v_res_3552_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_contentItem_formatter___boxed(lean_object* v_a_3553_, lean_object* v_a_3554_, lean_object* v_a_3555_, lean_object* v_a_3556_, lean_object* v_a_3557_){
_start:
{
lean_object* v_res_3558_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_contentItem_formatter(v_a_3553_, v_a_3554_, v_a_3555_, v_a_3556_);
v_res_3558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3558_, 0, _res.v0);
}
lean_dec(v_a_3556_);
lean_dec_ref(v_a_3555_);
lean_dec(v_a_3554_);
lean_dec_ref(v_a_3553_);
return v_res_3558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3(lean_object* v_00_u03b1_3559_, lean_object* v_msg_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_){
_start:
{
return l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3___redArg(v_msg_3560_, v___y_3563_, v___y_3564_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3___boxed(lean_object* v_00_u03b1_3568_, lean_object* v_msg_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_){
_start:
{
lean_object* v_res_3575_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Html_Syntax_contentItem_formatter_spec__3(v_00_u03b1_3568_, v_msg_3569_, v___y_3570_, v___y_3571_, v___y_3572_, v___y_3573_);
v_res_3575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3575_, 0, _res.v0);
}
lean_dec(v___y_3573_);
lean_dec_ref(v___y_3572_);
lean_dec(v___y_3571_);
lean_dec_ref(v___y_3570_);
return v_res_3575_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_element_formatter(lean_object* v_a_3577_, lean_object* v_a_3578_, lean_object* v_a_3579_, lean_object* v_a_3580_){
_start:
{
lean_object* v___x_3582_; 
v___x_3582_ = ((lean_object*)(l_Lean_Html_Syntax_element_formatter___closed__0));
return l_Lean_Html_Syntax_elementWith_formatter(v___x_3582_, v_a_3577_, v_a_3578_, v_a_3579_, v_a_3580_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_element_formatter___boxed(lean_object* v_a_3585_, lean_object* v_a_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_){
_start:
{
lean_object* v_res_3590_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_element_formatter(v_a_3585_, v_a_3586_, v_a_3587_, v_a_3588_);
v_res_3590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3590_, 0, _res.v0);
}
lean_dec(v_a_3588_);
lean_dec_ref(v_a_3587_);
lean_dec(v_a_3586_);
lean_dec_ref(v_a_3585_);
return v_res_3590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_element_parenthesizer(lean_object* v_a_3592_, lean_object* v_a_3593_, lean_object* v_a_3594_, lean_object* v_a_3595_){
_start:
{
lean_object* v___x_3597_; 
v___x_3597_ = ((lean_object*)(l_Lean_Html_Syntax_element_parenthesizer___closed__0));
return l_Lean_Html_Syntax_elementWith_parenthesizer(v___x_3597_, v_a_3592_, v_a_3593_, v_a_3594_, v_a_3595_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_element_parenthesizer___boxed(lean_object* v_a_3600_, lean_object* v_a_3601_, lean_object* v_a_3602_, lean_object* v_a_3603_, lean_object* v_a_3604_){
_start:
{
lean_object* v_res_3605_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_element_parenthesizer(v_a_3600_, v_a_3601_, v_a_3602_, v_a_3603_);
v_res_3605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3605_, 0, _res.v0);
}
lean_dec(v_a_3603_);
lean_dec_ref(v_a_3602_);
lean_dec(v_a_3601_);
lean_dec_ref(v_a_3600_);
return v_res_3605_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_element___closed__0(void){
_start:
{
lean_object* v___x_3606_; lean_object* v___x_3607_; 
v___x_3606_ = l_Lean_Html_Syntax_content;
v___x_3607_ = l_Lean_Html_Syntax_elementWith(v___x_3606_);
return v___x_3607_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_element(void){
_start:
{
lean_object* v___x_3608_; 
v___x_3608_ = lean_obj_once(&l_Lean_Html_Syntax_element___closed__0, &l_Lean_Html_Syntax_element___closed__0_once, _init_l_Lean_Html_Syntax_element___closed__0);
return v___x_3608_;
}
}
LEAN_EXPORT lean_object* l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0(lean_object* v_x_3615_, lean_object* v_x_3616_){
_start:
{
if (lean_ptr_tag(v_x_3615_) == 0)
{
lean_object* v_val_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; 
v_val_3617_ = lean_ctor_get(v_x_3615_, 0);
lean_inc(v_val_3617_);
lean_dec_ref_known(v_x_3615_, 1);
v___x_3618_ = ((lean_object*)(l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__1));
v___x_3619_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_val_3617_);
v___x_3620_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3620_, 0, v___x_3618_);
lean_ctor_set(v___x_3620_, 1, v___x_3619_);
v___x_3621_ = l_Repr_addAppParen(v___x_3620_, v_x_3616_);
return v___x_3621_;
}
else
{
lean_object* v_val_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; 
v_val_3622_ = lean_ctor_get(v_x_3615_, 0);
lean_inc(v_val_3622_);
lean_dec_ref_known(v_x_3615_, 1);
v___x_3623_ = ((lean_object*)(l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___closed__3));
v___x_3624_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_val_3622_);
v___x_3625_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3625_, 0, v___x_3623_);
lean_ctor_set(v___x_3625_, 1, v___x_3624_);
v___x_3626_ = l_Repr_addAppParen(v___x_3625_, v_x_3616_);
return v___x_3626_;
}
}
}
LEAN_EXPORT lean_object* l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0___boxed(lean_object* v_x_3627_, lean_object* v_x_3628_){
_start:
{
lean_object* v_res_3629_; 
v_res_3629_ = l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0(v_x_3627_, v_x_3628_);
lean_dec(v_x_3628_);
return v_res_3629_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1___lam__0(lean_object* v___y_3630_){
_start:
{
lean_object* v___x_3631_; lean_object* v___x_3632_; 
v___x_3631_ = lean_unsigned_to_nat(0u);
v___x_3632_ = l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0(v___y_3630_, v___x_3631_);
return v___x_3632_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1_spec__2_spec__3(lean_object* v_x_3633_, lean_object* v_x_3634_, lean_object* v_x_3635_){
_start:
{
if (!lean_is_scalar(v_x_3635_))
{
lean_object* v_head_3636_; lean_object* v_tail_3637_; lean_object* v___x_3639_; uint8_t v_isShared_3640_; uint8_t v_isSharedCheck_3648_; 
v_head_3636_ = lean_ctor_get(v_x_3635_, 0);
v_tail_3637_ = lean_ctor_get(v_x_3635_, 1);
v_isSharedCheck_3648_ = !lean_is_exclusive(v_x_3635_);
if (v_isSharedCheck_3648_ == 0)
{
v___x_3639_ = v_x_3635_;
v_isShared_3640_ = v_isSharedCheck_3648_;
goto v_resetjp_3638_;
}
else
{
lean_inc(v_tail_3637_);
lean_inc(v_head_3636_);
lean_dec(v_x_3635_);
v___x_3639_ = lean_box(0);
v_isShared_3640_ = v_isSharedCheck_3648_;
goto v_resetjp_3638_;
}
v_resetjp_3638_:
{
lean_object* v___x_3642_; 
lean_inc(v_x_3633_);
if (v_isShared_3640_ == 0)
{
lean_ctor_set_tag(v___x_3639_, 5);
lean_ctor_set(v___x_3639_, 1, v_x_3633_);
lean_ctor_set(v___x_3639_, 0, v_x_3634_);
v___x_3642_ = v___x_3639_;
goto v_reusejp_3641_;
}
else
{
lean_object* v_reuseFailAlloc_3647_; 
v_reuseFailAlloc_3647_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3647_, 0, v_x_3634_);
lean_ctor_set(v_reuseFailAlloc_3647_, 1, v_x_3633_);
v___x_3642_ = v_reuseFailAlloc_3647_;
goto v_reusejp_3641_;
}
v_reusejp_3641_:
{
lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; 
v___x_3643_ = lean_unsigned_to_nat(0u);
v___x_3644_ = l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0(v_head_3636_, v___x_3643_);
v___x_3645_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3645_, 0, v___x_3642_);
lean_ctor_set(v___x_3645_, 1, v___x_3644_);
v_x_3634_ = v___x_3645_;
v_x_3635_ = v_tail_3637_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3633_);
return v_x_3634_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1_spec__2(lean_object* v_x_3649_, lean_object* v_x_3650_, lean_object* v_x_3651_){
_start:
{
if (!lean_is_scalar(v_x_3651_))
{
lean_object* v_head_3652_; lean_object* v_tail_3653_; lean_object* v___x_3655_; uint8_t v_isShared_3656_; uint8_t v_isSharedCheck_3664_; 
v_head_3652_ = lean_ctor_get(v_x_3651_, 0);
v_tail_3653_ = lean_ctor_get(v_x_3651_, 1);
v_isSharedCheck_3664_ = !lean_is_exclusive(v_x_3651_);
if (v_isSharedCheck_3664_ == 0)
{
v___x_3655_ = v_x_3651_;
v_isShared_3656_ = v_isSharedCheck_3664_;
goto v_resetjp_3654_;
}
else
{
lean_inc(v_tail_3653_);
lean_inc(v_head_3652_);
lean_dec(v_x_3651_);
v___x_3655_ = lean_box(0);
v_isShared_3656_ = v_isSharedCheck_3664_;
goto v_resetjp_3654_;
}
v_resetjp_3654_:
{
lean_object* v___x_3658_; 
lean_inc(v_x_3649_);
if (v_isShared_3656_ == 0)
{
lean_ctor_set_tag(v___x_3655_, 5);
lean_ctor_set(v___x_3655_, 1, v_x_3649_);
lean_ctor_set(v___x_3655_, 0, v_x_3650_);
v___x_3658_ = v___x_3655_;
goto v_reusejp_3657_;
}
else
{
lean_object* v_reuseFailAlloc_3663_; 
v_reuseFailAlloc_3663_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3663_, 0, v_x_3650_);
lean_ctor_set(v_reuseFailAlloc_3663_, 1, v_x_3649_);
v___x_3658_ = v_reuseFailAlloc_3663_;
goto v_reusejp_3657_;
}
v_reusejp_3657_:
{
lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; 
v___x_3659_ = lean_unsigned_to_nat(0u);
v___x_3660_ = l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0(v_head_3652_, v___x_3659_);
v___x_3661_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3661_, 0, v___x_3658_);
lean_ctor_set(v___x_3661_, 1, v___x_3660_);
v___x_3662_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1_spec__2_spec__3(v_x_3649_, v___x_3661_, v_tail_3653_);
return v___x_3662_;
}
}
}
else
{
lean_dec(v_x_3649_);
return v_x_3650_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1(lean_object* v_x_3665_, lean_object* v_x_3666_){
_start:
{
if (!lean_is_scalar(v_x_3665_))
{
lean_object* v_tail_3668_; 
v_tail_3668_ = lean_ctor_get(v_x_3665_, 1);
if (!lean_is_scalar(v_tail_3668_))
{
lean_object* v_head_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; 
lean_inc_ref(v_tail_3668_);
v_head_3671_ = lean_ctor_get(v_x_3665_, 0);
lean_inc(v_head_3671_);
lean_dec_ref_known(v_x_3665_, 2);
v___x_3672_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1___lam__0(v_head_3671_);
v___x_3673_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1_spec__2(v_x_3666_, v___x_3672_, v_tail_3668_);
return v___x_3673_;
}
else
{
lean_object* v_head_3669_; lean_object* v___x_3670_; 
lean_dec(v_x_3666_);
v_head_3669_ = lean_ctor_get(v_x_3665_, 0);
lean_inc(v_head_3669_);
lean_dec_ref_known(v_x_3665_, 2);
v___x_3670_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1___lam__0(v_head_3669_);
return v___x_3670_;
}
}
else
{
lean_object* v___x_3667_; 
lean_dec(v_x_3666_);
v___x_3667_ = lean_box(0);
return v___x_3667_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0(lean_object* v_xs_3674_){
_start:
{
lean_object* v___x_3675_; lean_object* v___x_3676_; uint8_t v___x_3677_; 
v___x_3675_ = lean_array_get_size(v_xs_3674_);
v___x_3676_ = lean_unsigned_to_nat(0u);
v___x_3677_ = lean_nat_dec_eq(v___x_3675_, v___x_3676_);
if (v___x_3677_ == 0)
{
lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; 
v___x_3678_ = lean_array_to_list(v_xs_3674_);
v___x_3679_ = ((lean_object*)(l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__1));
v___x_3680_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1(v___x_3678_, v___x_3679_);
v___x_3681_ = lean_obj_once(&l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__4, &l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__4_once, _init_l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__4);
v___x_3682_ = ((lean_object*)(l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__5));
v___x_3683_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3683_, 0, v___x_3682_);
lean_ctor_set(v___x_3683_, 1, v___x_3680_);
v___x_3684_ = ((lean_object*)(l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__6));
v___x_3685_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3685_, 0, v___x_3683_);
lean_ctor_set(v___x_3685_, 1, v___x_3684_);
v___x_3686_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3686_, 0, v___x_3681_);
lean_ctor_set(v___x_3686_, 1, v___x_3685_);
v___x_3687_ = l_Std_Format_fill(v___x_3686_);
return v___x_3687_;
}
else
{
lean_object* v___x_3688_; 
lean_dec_ref(v_xs_3674_);
v___x_3688_ = ((lean_object*)(l_Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0___closed__8));
return v___x_3688_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg(lean_object* v_x_3698_){
_start:
{
lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; uint8_t v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; 
v___x_3699_ = ((lean_object*)(l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg___closed__3));
v___x_3700_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__12);
v___x_3701_ = l_Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0(v_x_3698_);
v___x_3702_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3702_, 0, v___x_3700_);
lean_ctor_set(v___x_3702_, 1, v___x_3701_);
v___x_3703_ = 0;
v___x_3704_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3704_, 0, v___x_3702_);
lean_ctor_set_uint8(v___x_3704_, sizeof(void*)*1, v___x_3703_);
v___x_3705_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3705_, 0, v___x_3699_);
lean_ctor_set(v___x_3705_, 1, v___x_3704_);
v___x_3706_ = lean_obj_once(&l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18, &l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18_once, _init_l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__18);
v___x_3707_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__19));
v___x_3708_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3708_, 0, v___x_3707_);
lean_ctor_set(v___x_3708_, 1, v___x_3705_);
v___x_3709_ = ((lean_object*)(l_Lean_Html_Syntax_instReprInterpView_repr___redArg___closed__20));
v___x_3710_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3710_, 0, v___x_3708_);
lean_ctor_set(v___x_3710_, 1, v___x_3709_);
v___x_3711_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3711_, 0, v___x_3706_);
lean_ctor_set(v___x_3711_, 1, v___x_3710_);
v___x_3712_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3712_, 0, v___x_3711_);
lean_ctor_set_uint8(v___x_3712_, sizeof(void*)*1, v___x_3703_);
return v___x_3712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTextCommentsView_repr(lean_object* v_x_3713_, lean_object* v_prec_3714_){
_start:
{
lean_object* v___x_3715_; 
v___x_3715_ = l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg(v_x_3713_);
return v___x_3715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprTextCommentsView_repr___boxed(lean_object* v_x_3716_, lean_object* v_prec_3717_){
_start:
{
lean_object* v_res_3718_; 
v_res_3718_ = l_Lean_Html_Syntax_instReprTextCommentsView_repr(v_x_3716_, v_prec_3717_);
lean_dec(v_prec_3717_);
return v_res_3718_;
}
}
LEAN_EXPORT uint8_t l_Sum_instBEq_beq___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__0(lean_object* v_x_3725_, lean_object* v_x_3726_){
_start:
{
if (lean_ptr_tag(v_x_3725_) == 0)
{
if (lean_ptr_tag(v_x_3726_) == 0)
{
lean_object* v_val_3727_; lean_object* v_val_3728_; uint8_t v___x_3729_; 
v_val_3727_ = lean_ctor_get(v_x_3725_, 0);
v_val_3728_ = lean_ctor_get(v_x_3726_, 0);
v___x_3729_ = l_Lean_Syntax_structEq(v_val_3727_, v_val_3728_);
return v___x_3729_;
}
else
{
uint8_t v___x_3730_; 
v___x_3730_ = 0;
return v___x_3730_;
}
}
else
{
if (lean_ptr_tag(v_x_3726_) == 0)
{
uint8_t v___x_3731_; 
v___x_3731_ = 0;
return v___x_3731_;
}
else
{
lean_object* v_val_3732_; lean_object* v_val_3733_; uint8_t v___x_3734_; 
v_val_3732_ = lean_ctor_get(v_x_3725_, 0);
v_val_3733_ = lean_ctor_get(v_x_3726_, 0);
v___x_3734_ = l_Lean_Syntax_structEq(v_val_3732_, v_val_3733_);
return v___x_3734_;
}
}
}
}
LEAN_EXPORT lean_object* l_Sum_instBEq_beq___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__0___boxed(lean_object* v_x_3735_, lean_object* v_x_3736_){
_start:
{
uint8_t v_res_3737_; lean_object* v_r_3738_; 
v_res_3737_ = l_Sum_instBEq_beq___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__0(v_x_3735_, v_x_3736_);
lean_dec_ref(v_x_3736_);
lean_dec_ref(v_x_3735_);
v_r_3738_ = lean_box(v_res_3737_);
return v_r_3738_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1___redArg(lean_object* v_xs_3739_, lean_object* v_ys_3740_, lean_object* v_x_3741_){
_start:
{
lean_object* v_zero_3742_; uint8_t v_isZero_3743_; 
v_zero_3742_ = lean_unsigned_to_nat(0u);
v_isZero_3743_ = lean_nat_dec_eq(v_x_3741_, v_zero_3742_);
if (v_isZero_3743_ == 1)
{
lean_dec(v_x_3741_);
return v_isZero_3743_;
}
else
{
lean_object* v_one_3744_; lean_object* v_n_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; uint8_t v___x_3748_; 
v_one_3744_ = lean_unsigned_to_nat(1u);
v_n_3745_ = lean_nat_sub(v_x_3741_, v_one_3744_);
lean_dec(v_x_3741_);
v___x_3746_ = lean_array_fget_borrowed(v_xs_3739_, v_n_3745_);
v___x_3747_ = lean_array_fget_borrowed(v_ys_3740_, v_n_3745_);
v___x_3748_ = l_Sum_instBEq_beq___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__0(v___x_3746_, v___x_3747_);
if (v___x_3748_ == 0)
{
lean_dec(v_n_3745_);
return v___x_3748_;
}
else
{
v_x_3741_ = v_n_3745_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1___redArg___boxed(lean_object* v_xs_3750_, lean_object* v_ys_3751_, lean_object* v_x_3752_){
_start:
{
uint8_t v_res_3753_; lean_object* v_r_3754_; 
v_res_3753_ = l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1___redArg(v_xs_3750_, v_ys_3751_, v_x_3752_);
lean_dec_ref(v_ys_3751_);
lean_dec_ref(v_xs_3750_);
v_r_3754_ = lean_box(v_res_3753_);
return v_r_3754_;
}
}
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqTextCommentsView_beq(lean_object* v_x_3755_, lean_object* v_x_3756_){
_start:
{
lean_object* v___x_3757_; lean_object* v___x_3758_; uint8_t v___x_3759_; 
v___x_3757_ = lean_array_get_size(v_x_3755_);
v___x_3758_ = lean_array_get_size(v_x_3756_);
v___x_3759_ = lean_nat_dec_eq(v___x_3757_, v___x_3758_);
if (v___x_3759_ == 0)
{
return v___x_3759_;
}
else
{
uint8_t v___x_3760_; 
v___x_3760_ = l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1___redArg(v_x_3755_, v_x_3756_, v___x_3757_);
return v___x_3760_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqTextCommentsView_beq___boxed(lean_object* v_x_3761_, lean_object* v_x_3762_){
_start:
{
uint8_t v_res_3763_; lean_object* v_r_3764_; 
v_res_3763_ = l_Lean_Html_Syntax_instBEqTextCommentsView_beq(v_x_3761_, v_x_3762_);
lean_dec_ref(v_x_3762_);
lean_dec_ref(v_x_3761_);
v_r_3764_ = lean_box(v_res_3763_);
return v_r_3764_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1(lean_object* v_xs_3765_, lean_object* v_ys_3766_, lean_object* v_hsz_3767_, lean_object* v_x_3768_, lean_object* v_x_3769_){
_start:
{
uint8_t v___x_3770_; 
v___x_3770_ = l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1___redArg(v_xs_3765_, v_ys_3766_, v_x_3768_);
return v___x_3770_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1___boxed(lean_object* v_xs_3771_, lean_object* v_ys_3772_, lean_object* v_hsz_3773_, lean_object* v_x_3774_, lean_object* v_x_3775_){
_start:
{
uint8_t v_res_3776_; lean_object* v_r_3777_; 
v_res_3776_ = l_Array_isEqvAux___at___00Lean_Html_Syntax_instBEqTextCommentsView_beq_spec__1(v_xs_3771_, v_ys_3772_, v_hsz_3773_, v_x_3774_, v_x_3775_);
lean_dec_ref(v_ys_3772_);
lean_dec_ref(v_xs_3771_);
v_r_3777_ = lean_box(v_res_3776_);
return v_r_3777_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Html_Syntax_TextCommentsView_getText_spec__0(lean_object* v_as_3780_, size_t v_sz_3781_, size_t v_i_3782_, lean_object* v_b_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_){
_start:
{
lean_object* v_a_3788_; uint8_t v___x_3793_; 
v___x_3793_ = lean_usize_dec_lt(v_i_3782_, v_sz_3781_);
if (v___x_3793_ == 0)
{
uint8_t v_tag_3794_; 
v_tag_3794_ = 0;
struct lean_results_1 _res = {v_b_3783_, v_tag_3794_};
return _res;
}
else
{
lean_object* v_a_3795_; 
v_a_3795_ = lean_array_uget_borrowed(v_as_3780_, v_i_3782_);
if (lean_obj_tag(v_a_3795_) == 0)
{
lean_object* v_val_3796_; lean_object* v_toCold_3797_; lean_object* v_currRecDepth_3798_; lean_object* v_ref_3799_; uint16_t v_optionFlags_3800_; uint8_t v_suppressElabErrors_3801_; uint8_t v_checkDeprecated_3802_; uint8_t v_isRecordingDeps_3803_; lean_object* v_ref_3804_; lean_object* v___x_3805_; lean_object* v___y_3806_; uint8_t v___y_3807_; 
v_val_3796_ = lean_ctor_get(v_a_3795_, 0);
v_toCold_3797_ = lean_ctor_get(v___y_3784_, 0);
v_currRecDepth_3798_ = lean_ctor_get(v___y_3784_, 1);
v_ref_3799_ = lean_ctor_get(v___y_3784_, 2);
v_optionFlags_3800_ = lean_ctor_get_uint16(v___y_3784_, sizeof(void*)*3);
v_suppressElabErrors_3801_ = lean_ctor_get_uint8(v___y_3784_, sizeof(void*)*3 + 2);
v_checkDeprecated_3802_ = lean_ctor_get_uint8(v___y_3784_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3803_ = lean_ctor_get_uint8(v___y_3784_, sizeof(void*)*3 + 4);
v_ref_3804_ = l_Lean_replaceRef(v_val_3796_, v_ref_3799_);
lean_inc(v_currRecDepth_3798_);
lean_inc_ref(v_toCold_3797_);
v___x_3805_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3805_, 0, v_toCold_3797_);
lean_ctor_set(v___x_3805_, 1, v_currRecDepth_3798_);
lean_ctor_set(v___x_3805_, 2, v_ref_3804_);
lean_ctor_set_uint16(v___x_3805_, sizeof(void*)*3, v_optionFlags_3800_);
lean_ctor_set_uint8(v___x_3805_, sizeof(void*)*3 + 2, v_suppressElabErrors_3801_);
lean_ctor_set_uint8(v___x_3805_, sizeof(void*)*3 + 3, v_checkDeprecated_3802_);
lean_ctor_set_uint8(v___x_3805_, sizeof(void*)*3 + 4, v_isRecordingDeps_3803_);
lean_inc(v_val_3796_);
{
struct lean_results_1 _res = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_push(v_b_3783_, v_val_3796_, v___x_3805_, v___y_3785_);
v___y_3806_ = _res.v0;
v___y_3807_ = _res.v1;
}
lean_dec_ref_known(v___x_3805_, 3);
if (v___y_3807_ == 0)
{
v_a_3788_ = v___y_3806_;
goto v___jp_3787_;
}
else
{
struct lean_results_1 _res = {v___y_3806_, v___y_3807_};
return _res;
}
}
else
{
v_a_3788_ = v_b_3783_;
goto v___jp_3787_;
}
}
v___jp_3787_:
{
size_t v___x_3789_; size_t v___x_3790_; 
v___x_3789_ = ((size_t)1ULL);
v___x_3790_ = lean_usize_add(v_i_3782_, v___x_3789_);
v_i_3782_ = v___x_3790_;
v_b_3783_ = v_a_3788_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Html_Syntax_TextCommentsView_getText_spec__0___boxed(lean_object* v_as_3808_, lean_object* v_sz_3809_, lean_object* v_i_3810_, lean_object* v_b_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_){
_start:
{
size_t v_sz_boxed_3815_; size_t v_i_boxed_3816_; lean_object* v_res_3817_; 
v_sz_boxed_3815_ = lean_unbox_usize(v_sz_3809_);
lean_dec(v_sz_3809_);
v_i_boxed_3816_ = lean_unbox_usize(v_i_3810_);
lean_dec(v_i_3810_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Html_Syntax_TextCommentsView_getText_spec__0(v_as_3808_, v_sz_boxed_3815_, v_i_boxed_3816_, v_b_3811_, v___y_3812_, v___y_3813_);
v_res_3817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3817_, 0, _res.v0);
}
lean_dec(v___y_3813_);
lean_dec_ref(v___y_3812_);
lean_dec_ref(v_as_3808_);
return v_res_3817_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_TextCommentsView_getText(lean_object* v_v_3821_, lean_object* v_a_3822_, lean_object* v_a_3823_){
_start:
{
lean_object* v_acc_3825_; size_t v_sz_3826_; size_t v___x_3827_; lean_object* v___y_3828_; uint8_t v___y_3829_; 
v_acc_3825_ = ((lean_object*)(l_Lean_Html_Syntax_TextCommentsView_getText___closed__0));
v_sz_3826_ = lean_array_size(v_v_3821_);
v___x_3827_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Html_Syntax_TextCommentsView_getText_spec__0(v_v_3821_, v_sz_3826_, v___x_3827_, v_acc_3825_, v_a_3822_, v_a_3823_);
v___y_3828_ = _res.v0;
v___y_3829_ = _res.v1;
}
if (v___y_3829_ == 0)
{
lean_object* v___x_3830_; uint8_t v_tag_3831_; 
v___x_3830_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_TextAcc_finish(v___y_3828_);
v_tag_3831_ = 0;
struct lean_results_1 _res = {v___x_3830_, v_tag_3831_};
return _res;
}
else
{
uint8_t v_tag_3832_; 
v_tag_3832_ = 1;
struct lean_results_1 _res = {v___y_3828_, v_tag_3832_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TextCommentsView_getText___boxed(lean_object* v_v_3833_, lean_object* v_a_3834_, lean_object* v_a_3835_, lean_object* v_a_3836_){
_start:
{
lean_object* v_res_3837_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_TextCommentsView_getText(v_v_3833_, v_a_3834_, v_a_3835_);
v_res_3837_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3837_, 0, _res.v0);
}
lean_dec(v_a_3835_);
lean_dec_ref(v_a_3834_);
lean_dec_ref(v_v_3833_);
return v_res_3837_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___lam__0(lean_object* v_self_3838_){
_start:
{
lean_inc(v_self_3838_);
return v_self_3838_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___lam__0___boxed(lean_object* v_self_3839_){
_start:
{
lean_object* v_res_3840_; 
v_res_3840_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___lam__0(v_self_3839_);
lean_dec(v_self_3839_);
return v_res_3840_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0(size_t v_sz_3842_, size_t v_i_3843_, lean_object* v_bs_3844_){
_start:
{
uint8_t v___x_3845_; 
v___x_3845_ = lean_usize_dec_lt(v_i_3843_, v_sz_3842_);
if (v___x_3845_ == 0)
{
return v_bs_3844_;
}
else
{
lean_object* v___f_3846_; lean_object* v_v_3847_; lean_object* v___x_3848_; lean_object* v_bs_x27_3849_; lean_object* v___x_3850_; size_t v___x_3851_; size_t v___x_3852_; lean_object* v___x_3853_; 
v___f_3846_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___closed__0));
v_v_3847_ = lean_array_uget(v_bs_3844_, v_i_3843_);
v___x_3848_ = lean_unsigned_to_nat(0u);
v_bs_x27_3849_ = lean_array_uset(v_bs_3844_, v_i_3843_, v___x_3848_);
v___x_3850_ = l_Sum_elim___redArg(v___f_3846_, v___f_3846_, v_v_3847_);
v___x_3851_ = ((size_t)1ULL);
v___x_3852_ = lean_usize_add(v_i_3843_, v___x_3851_);
v___x_3853_ = lean_array_uset(v_bs_x27_3849_, v_i_3843_, v___x_3850_);
v_i_3843_ = v___x_3852_;
v_bs_3844_ = v___x_3853_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0___boxed(lean_object* v_sz_3855_, lean_object* v_i_3856_, lean_object* v_bs_3857_){
_start:
{
size_t v_sz_boxed_3858_; size_t v_i_boxed_3859_; lean_object* v_res_3860_; 
v_sz_boxed_3858_ = lean_unbox_usize(v_sz_3855_);
lean_dec(v_sz_3855_);
v_i_boxed_3859_ = lean_unbox_usize(v_i_3856_);
lean_dec(v_i_3856_);
v_res_3860_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0(v_sz_boxed_3858_, v_i_boxed_3859_, v_bs_3857_);
return v_res_3860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_TextCommentsView_getSyntax(lean_object* v_v_3864_){
_start:
{
size_t v_sz_3865_; size_t v___x_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; 
v_sz_3865_ = lean_array_size(v_v_3864_);
v___x_3866_ = ((size_t)0ULL);
v___x_3867_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Html_Syntax_TextCommentsView_getSyntax_spec__0(v_sz_3865_, v___x_3866_, v_v_3864_);
v___x_3868_ = ((lean_object*)(l_Lean_Html_Syntax_TextCommentsView_getSyntax___closed__1));
v___x_3869_ = lean_box(2);
v___x_3870_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3870_, 0, v___x_3869_);
lean_ctor_set(v___x_3870_, 1, v___x_3868_);
lean_ctor_set(v___x_3870_, 2, v___x_3867_);
return v___x_3870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_ctorIdx___impl(lean_object* v_x_3871_){
_start:
{
lean_object* v___x_3872_; 
v___x_3872_ = lean_obj_tag_nat(v_x_3871_);
return v___x_3872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_ctorIdx___impl___boxed(lean_object* v_x_3873_){
_start:
{
lean_object* v_res_3874_; 
v_res_3874_ = l_Lean_Html_Syntax_ContentItemView_ctorIdx___impl(v_x_3873_);
lean_dec_ref(v_x_3873_);
return v_res_3874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_ctorElim___redArg(lean_object* v_t_3875_, lean_object* v_k_3876_){
_start:
{
switch(lean_ptr_tag(v_t_3875_))
{
case 0:
{
lean_object* v_stx_3877_; lean_object* v___x_3878_; 
v_stx_3877_ = lean_ctor_get(v_t_3875_, 0);
lean_inc(v_stx_3877_);
lean_dec_ref_known(v_t_3875_, 1);
v___x_3878_ = lean_apply_1(v_k_3876_, v_stx_3877_);
return v___x_3878_;
}
case 1:
{
lean_object* v_stx_3879_; lean_object* v___x_3880_; 
v_stx_3879_ = lean_ctor_get(v_t_3875_, 0);
lean_inc_ref(v_stx_3879_);
lean_dec_ref_known(v_t_3875_, 1);
v___x_3880_ = lean_apply_1(v_k_3876_, v_stx_3879_);
return v___x_3880_;
}
case 2:
{
uint8_t v_isMany_3881_; lean_object* v_stx_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; 
v_isMany_3881_ = lean_ctor_get_uint8(v_t_3875_, sizeof(void*)*1);
v_stx_3882_ = lean_ctor_get(v_t_3875_, 0);
lean_inc(v_stx_3882_);
lean_dec_ref_known(v_t_3875_, 1);
v___x_3883_ = lean_box(v_isMany_3881_);
v___x_3884_ = lean_apply_2(v_k_3876_, v___x_3883_, v_stx_3882_);
return v___x_3884_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_ctorElim(lean_object* v_motive_3885_, lean_object* v_ctorIdx_3886_, lean_object* v_t_3887_, lean_object* v_h_3888_, lean_object* v_k_3889_){
_start:
{
lean_object* v___x_3890_; 
v___x_3890_ = l_Lean_Html_Syntax_ContentItemView_ctorElim___redArg(v_t_3887_, v_k_3889_);
return v___x_3890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_ctorElim___boxed(lean_object* v_motive_3891_, lean_object* v_ctorIdx_3892_, lean_object* v_t_3893_, lean_object* v_h_3894_, lean_object* v_k_3895_){
_start:
{
lean_object* v_res_3896_; 
v_res_3896_ = l_Lean_Html_Syntax_ContentItemView_ctorElim(v_motive_3891_, v_ctorIdx_3892_, v_t_3893_, v_h_3894_, v_k_3895_);
lean_dec(v_ctorIdx_3892_);
return v_res_3896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_element_elim___redArg(lean_object* v_t_3897_, lean_object* v_element_3898_){
_start:
{
lean_object* v___x_3899_; 
v___x_3899_ = l_Lean_Html_Syntax_ContentItemView_ctorElim___redArg(v_t_3897_, v_element_3898_);
return v___x_3899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_element_elim(lean_object* v_motive_3900_, lean_object* v_t_3901_, lean_object* v_h_3902_, lean_object* v_element_3903_){
_start:
{
lean_object* v___x_3904_; 
v___x_3904_ = l_Lean_Html_Syntax_ContentItemView_ctorElim___redArg(v_t_3901_, v_element_3903_);
return v___x_3904_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_textComments_elim___redArg(lean_object* v_t_3905_, lean_object* v_textComments_3906_){
_start:
{
lean_object* v___x_3907_; 
v___x_3907_ = l_Lean_Html_Syntax_ContentItemView_ctorElim___redArg(v_t_3905_, v_textComments_3906_);
return v___x_3907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_textComments_elim(lean_object* v_motive_3908_, lean_object* v_t_3909_, lean_object* v_h_3910_, lean_object* v_textComments_3911_){
_start:
{
lean_object* v___x_3912_; 
v___x_3912_ = l_Lean_Html_Syntax_ContentItemView_ctorElim___redArg(v_t_3909_, v_textComments_3911_);
return v___x_3912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_interp_elim___redArg(lean_object* v_t_3913_, lean_object* v_interp_3914_){
_start:
{
lean_object* v___x_3915_; 
v___x_3915_ = l_Lean_Html_Syntax_ContentItemView_ctorElim___redArg(v_t_3913_, v_interp_3914_);
return v___x_3915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_ContentItemView_interp_elim(lean_object* v_motive_3916_, lean_object* v_t_3917_, lean_object* v_h_3918_, lean_object* v_interp_3919_){
_start:
{
lean_object* v___x_3920_; 
v___x_3920_ = l_Lean_Html_Syntax_ContentItemView_ctorElim___redArg(v_t_3917_, v_interp_3919_);
return v___x_3920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr(lean_object* v_x_3939_, lean_object* v_prec_3940_){
_start:
{
switch(lean_ptr_tag(v_x_3939_))
{
case 0:
{
lean_object* v_stx_3941_; lean_object* v___y_3943_; lean_object* v___x_3951_; uint8_t v___x_3952_; 
v_stx_3941_ = lean_ctor_get(v_x_3939_, 0);
lean_inc(v_stx_3941_);
lean_dec_ref_known(v_x_3939_, 1);
v___x_3951_ = lean_unsigned_to_nat(1024u);
v___x_3952_ = lean_nat_dec_le(v___x_3951_, v_prec_3940_);
if (v___x_3952_ == 0)
{
lean_object* v___x_3953_; 
v___x_3953_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3);
v___y_3943_ = v___x_3953_;
goto v___jp_3942_;
}
else
{
lean_object* v___x_3954_; 
v___x_3954_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4);
v___y_3943_ = v___x_3954_;
goto v___jp_3942_;
}
v___jp_3942_:
{
lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; uint8_t v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; 
v___x_3944_ = ((lean_object*)(l_Lean_Html_Syntax_instReprContentItemView_repr___closed__2));
v___x_3945_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_stx_3941_);
v___x_3946_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3946_, 0, v___x_3944_);
lean_ctor_set(v___x_3946_, 1, v___x_3945_);
lean_inc(v___y_3943_);
v___x_3947_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3947_, 0, v___y_3943_);
lean_ctor_set(v___x_3947_, 1, v___x_3946_);
v___x_3948_ = 0;
v___x_3949_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3949_, 0, v___x_3947_);
lean_ctor_set_uint8(v___x_3949_, sizeof(void*)*1, v___x_3948_);
v___x_3950_ = l_Repr_addAppParen(v___x_3949_, v_prec_3940_);
return v___x_3950_;
}
}
case 1:
{
lean_object* v_stx_3955_; lean_object* v___y_3957_; lean_object* v___x_3965_; uint8_t v___x_3966_; 
v_stx_3955_ = lean_ctor_get(v_x_3939_, 0);
lean_inc_ref(v_stx_3955_);
lean_dec_ref_known(v_x_3939_, 1);
v___x_3965_ = lean_unsigned_to_nat(1024u);
v___x_3966_ = lean_nat_dec_le(v___x_3965_, v_prec_3940_);
if (v___x_3966_ == 0)
{
lean_object* v___x_3967_; 
v___x_3967_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3);
v___y_3957_ = v___x_3967_;
goto v___jp_3956_;
}
else
{
lean_object* v___x_3968_; 
v___x_3968_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4);
v___y_3957_ = v___x_3968_;
goto v___jp_3956_;
}
v___jp_3956_:
{
lean_object* v___x_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; uint8_t v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; 
v___x_3958_ = ((lean_object*)(l_Lean_Html_Syntax_instReprContentItemView_repr___closed__5));
v___x_3959_ = l_Lean_Html_Syntax_instReprTextCommentsView_repr___redArg(v_stx_3955_);
v___x_3960_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3960_, 0, v___x_3958_);
lean_ctor_set(v___x_3960_, 1, v___x_3959_);
lean_inc(v___y_3957_);
v___x_3961_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3961_, 0, v___y_3957_);
lean_ctor_set(v___x_3961_, 1, v___x_3960_);
v___x_3962_ = 0;
v___x_3963_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3963_, 0, v___x_3961_);
lean_ctor_set_uint8(v___x_3963_, sizeof(void*)*1, v___x_3962_);
v___x_3964_ = l_Repr_addAppParen(v___x_3963_, v_prec_3940_);
return v___x_3964_;
}
}
case 2:
{
uint8_t v_isMany_3969_; lean_object* v_stx_3970_; lean_object* v___x_3972_; uint8_t v_isShared_3973_; uint8_t v_isSharedCheck_3993_; 
v_isMany_3969_ = lean_ctor_get_uint8(v_x_3939_, sizeof(void*)*1);
v_stx_3970_ = lean_ctor_get(v_x_3939_, 0);
v_isSharedCheck_3993_ = !lean_is_exclusive(v_x_3939_);
if (v_isSharedCheck_3993_ == 0)
{
v___x_3972_ = v_x_3939_;
v_isShared_3973_ = v_isSharedCheck_3993_;
goto v_resetjp_3971_;
}
else
{
lean_inc(v_stx_3970_);
lean_dec(v_x_3939_);
v___x_3972_ = lean_box(0);
v_isShared_3973_ = v_isSharedCheck_3993_;
goto v_resetjp_3971_;
}
v_resetjp_3971_:
{
lean_object* v___y_3975_; lean_object* v___x_3989_; uint8_t v___x_3990_; 
v___x_3989_ = lean_unsigned_to_nat(1024u);
v___x_3990_ = lean_nat_dec_le(v___x_3989_, v_prec_3940_);
if (v___x_3990_ == 0)
{
lean_object* v___x_3991_; 
v___x_3991_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__3);
v___y_3975_ = v___x_3991_;
goto v___jp_3974_;
}
else
{
lean_object* v___x_3992_; 
v___x_3992_ = lean_obj_once(&l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4, &l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4_once, _init_l_Lean_Html_Syntax_instReprAttrValView_repr___closed__4);
v___y_3975_ = v___x_3992_;
goto v___jp_3974_;
}
v___jp_3974_:
{
lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; uint8_t v___x_3984_; lean_object* v___x_3986_; 
v___x_3976_ = lean_box(1);
v___x_3977_ = ((lean_object*)(l_Lean_Html_Syntax_instReprContentItemView_repr___closed__8));
v___x_3978_ = l_Bool_repr___redArg(v_isMany_3969_);
v___x_3979_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3979_, 0, v___x_3977_);
lean_ctor_set(v___x_3979_, 1, v___x_3978_);
v___x_3980_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3980_, 0, v___x_3979_);
lean_ctor_set(v___x_3980_, 1, v___x_3976_);
v___x_3981_ = l_Lean_Syntax_instReprTSyntax_repr___redArg(v_stx_3970_);
v___x_3982_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3982_, 0, v___x_3980_);
lean_ctor_set(v___x_3982_, 1, v___x_3981_);
lean_inc(v___y_3975_);
v___x_3983_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3983_, 0, v___y_3975_);
lean_ctor_set(v___x_3983_, 1, v___x_3982_);
v___x_3984_ = 0;
if (v_isShared_3973_ == 0)
{
lean_ctor_set_tag(v___x_3972_, 6);
lean_ctor_set(v___x_3972_, 0, v___x_3983_);
v___x_3986_ = v___x_3972_;
goto v_reusejp_3985_;
}
else
{
lean_object* v_reuseFailAlloc_3988_; 
v_reuseFailAlloc_3988_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v_reuseFailAlloc_3988_, 0, v___x_3983_);
v___x_3986_ = v_reuseFailAlloc_3988_;
goto v_reusejp_3985_;
}
v_reusejp_3985_:
{
lean_object* v___x_3987_; 
lean_ctor_set_uint8(v___x_3986_, sizeof(void*)*1, v___x_3984_);
v___x_3987_ = l_Repr_addAppParen(v___x_3986_, v_prec_3940_);
return v___x_3987_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instReprContentItemView_repr___boxed(lean_object* v_x_3994_, lean_object* v_prec_3995_){
_start:
{
lean_object* v_res_3996_; 
v_res_3996_ = l_Lean_Html_Syntax_instReprContentItemView_repr(v_x_3994_, v_prec_3995_);
lean_dec(v_prec_3995_);
return v_res_3996_;
}
}
LEAN_EXPORT uint8_t l_Lean_Html_Syntax_instBEqContentItemView_beq(lean_object* v_x_4003_, lean_object* v_x_4004_){
_start:
{
switch(lean_ptr_tag(v_x_4003_))
{
case 0:
{
if (lean_ptr_tag(v_x_4004_) == 0)
{
lean_object* v_stx_4005_; lean_object* v_stx_4006_; uint8_t v___x_4007_; 
v_stx_4005_ = lean_ctor_get(v_x_4003_, 0);
v_stx_4006_ = lean_ctor_get(v_x_4004_, 0);
v___x_4007_ = l_Lean_Syntax_structEq(v_stx_4005_, v_stx_4006_);
return v___x_4007_;
}
else
{
uint8_t v___x_4008_; 
v___x_4008_ = 0;
return v___x_4008_;
}
}
case 1:
{
if (lean_ptr_tag(v_x_4004_) == 1)
{
lean_object* v_stx_4009_; lean_object* v_stx_4010_; uint8_t v___x_4011_; 
v_stx_4009_ = lean_ctor_get(v_x_4003_, 0);
v_stx_4010_ = lean_ctor_get(v_x_4004_, 0);
v___x_4011_ = l_Lean_Html_Syntax_instBEqTextCommentsView_beq(v_stx_4009_, v_stx_4010_);
return v___x_4011_;
}
else
{
uint8_t v___x_4012_; 
v___x_4012_ = 0;
return v___x_4012_;
}
}
case 2:
{
if (lean_ptr_tag(v_x_4004_) == 2)
{
uint8_t v_isMany_4013_; 
v_isMany_4013_ = lean_ctor_get_uint8(v_x_4004_, sizeof(void*)*1);
if (v_isMany_4013_ == 0)
{
uint8_t v_isMany_4014_; 
v_isMany_4014_ = lean_ctor_get_uint8(v_x_4003_, sizeof(void*)*1);
if (v_isMany_4014_ == 0)
{
lean_object* v_stx_4015_; lean_object* v_stx_4016_; uint8_t v___x_4017_; 
v_stx_4015_ = lean_ctor_get(v_x_4003_, 0);
v_stx_4016_ = lean_ctor_get(v_x_4004_, 0);
v___x_4017_ = l_Lean_Syntax_structEq(v_stx_4015_, v_stx_4016_);
return v___x_4017_;
}
else
{
return v_isMany_4013_;
}
}
else
{
uint8_t v_isMany_4018_; 
v_isMany_4018_ = lean_ctor_get_uint8(v_x_4003_, sizeof(void*)*1);
if (v_isMany_4018_ == 0)
{
return v_isMany_4018_;
}
else
{
lean_object* v_stx_4019_; lean_object* v_stx_4020_; uint8_t v___x_4021_; 
v_stx_4019_ = lean_ctor_get(v_x_4003_, 0);
v_stx_4020_ = lean_ctor_get(v_x_4004_, 0);
v___x_4021_ = l_Lean_Syntax_structEq(v_stx_4019_, v_stx_4020_);
return v___x_4021_;
}
}
}
else
{
uint8_t v___x_4022_; 
v___x_4022_ = 0;
return v___x_4022_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_instBEqContentItemView_beq___boxed(lean_object* v_x_4023_, lean_object* v_x_4024_){
_start:
{
uint8_t v_res_4025_; lean_object* v_r_4026_; 
v_res_4025_ = l_Lean_Html_Syntax_instBEqContentItemView_beq(v_x_4023_, v_x_4024_);
lean_dec_ref(v_x_4024_);
lean_dec_ref(v_x_4023_);
v_r_4026_ = lean_box(v_res_4025_);
return v_r_4026_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem___redArg___lam__0(lean_object* v_stx_4029_, lean_object* v_withRef_4030_, lean_object* v___y_4031_, lean_object* v_oldRef_4032_){
_start:
{
lean_object* v_ref_4033_; lean_object* v___x_4034_; 
v_ref_4033_ = l_Lean_replaceRef(v_stx_4029_, v_oldRef_4032_);
v___x_4034_ = lean_apply_3(v_withRef_4030_, lean_box(0), v_ref_4033_, v___y_4031_);
return v___x_4034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem___redArg___lam__0___boxed(lean_object* v_stx_4035_, lean_object* v_withRef_4036_, lean_object* v___y_4037_, lean_object* v_oldRef_4038_){
_start:
{
lean_object* v_res_4039_; 
v_res_4039_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem___redArg___lam__0(v_stx_4035_, v_withRef_4036_, v___y_4037_, v_oldRef_4038_);
lean_dec(v_oldRef_4038_);
lean_dec(v_stx_4035_);
return v_res_4039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem___redArg(lean_object* v_inst_4040_, lean_object* v_inst_4041_, lean_object* v_stx_4042_){
_start:
{
lean_object* v_toMonadExceptOf_4043_; lean_object* v_toMonadRef_4044_; lean_object* v_toApplicative_4045_; lean_object* v_toBind_4046_; lean_object* v___y_4048_; lean_object* v_toPure_4053_; lean_object* v_k_4054_; lean_object* v___x_4055_; uint8_t v___x_4056_; 
v_toMonadExceptOf_4043_ = lean_ctor_get(v_inst_4041_, 0);
lean_inc_ref(v_toMonadExceptOf_4043_);
v_toMonadRef_4044_ = lean_ctor_get(v_inst_4041_, 1);
lean_inc_ref(v_toMonadRef_4044_);
lean_dec_ref(v_inst_4041_);
v_toApplicative_4045_ = lean_ctor_get(v_inst_4040_, 0);
lean_inc_ref(v_toApplicative_4045_);
v_toBind_4046_ = lean_ctor_get(v_inst_4040_, 1);
lean_inc(v_toBind_4046_);
lean_dec_ref(v_inst_4040_);
v_toPure_4053_ = lean_ctor_get(v_toApplicative_4045_, 1);
lean_inc(v_toPure_4053_);
lean_dec_ref(v_toApplicative_4045_);
lean_inc(v_stx_4042_);
v_k_4054_ = l_Lean_Syntax_getKind(v_stx_4042_);
v___x_4055_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__4));
v___x_4056_ = lean_name_eq(v_k_4054_, v___x_4055_);
if (v___x_4056_ == 0)
{
lean_object* v___x_4057_; uint8_t v___x_4058_; 
v___x_4057_ = ((lean_object*)(l_Lean_Html_Syntax_interpMany_formatter___closed__1));
v___x_4058_ = lean_name_eq(v_k_4054_, v___x_4057_);
if (v___x_4058_ == 0)
{
lean_object* v___x_4059_; uint8_t v___x_4060_; 
v___x_4059_ = ((lean_object*)(l_Lean_Html_Syntax_elementKind___closed__1));
v___x_4060_ = lean_name_eq(v_k_4054_, v___x_4059_);
lean_dec(v_k_4054_);
if (v___x_4060_ == 0)
{
lean_object* v___x_4061_; 
lean_dec(v_toPure_4053_);
v___x_4061_ = l_Lean_Elab_throwUnsupportedSyntax___redArg(v_toMonadExceptOf_4043_);
v___y_4048_ = v___x_4061_;
goto v___jp_4047_;
}
else
{
lean_object* v___x_4062_; lean_object* v___x_4063_; 
lean_dec_ref(v_toMonadExceptOf_4043_);
lean_inc(v_stx_4042_);
v___x_4062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4062_, 0, v_stx_4042_);
v___x_4063_ = lean_apply_2(v_toPure_4053_, lean_box(0), v___x_4062_);
v___y_4048_ = v___x_4063_;
goto v___jp_4047_;
}
}
else
{
lean_object* v___x_4064_; lean_object* v___x_4065_; 
lean_dec(v_k_4054_);
lean_dec_ref(v_toMonadExceptOf_4043_);
lean_inc(v_stx_4042_);
v___x_4064_ = lean_alloc_ctor(2, 1, 1);
lean_ctor_set(v___x_4064_, 0, v_stx_4042_);
lean_ctor_set_uint8(v___x_4064_, sizeof(void*)*1, v___x_4058_);
v___x_4065_ = lean_apply_2(v_toPure_4053_, lean_box(0), v___x_4064_);
v___y_4048_ = v___x_4065_;
goto v___jp_4047_;
}
}
else
{
uint8_t v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; 
lean_dec(v_k_4054_);
lean_dec_ref(v_toMonadExceptOf_4043_);
v___x_4066_ = 0;
lean_inc(v_stx_4042_);
v___x_4067_ = lean_alloc_ctor(2, 1, 1);
lean_ctor_set(v___x_4067_, 0, v_stx_4042_);
lean_ctor_set_uint8(v___x_4067_, sizeof(void*)*1, v___x_4066_);
v___x_4068_ = lean_apply_2(v_toPure_4053_, lean_box(0), v___x_4067_);
v___y_4048_ = v___x_4068_;
goto v___jp_4047_;
}
v___jp_4047_:
{
lean_object* v_getRef_4049_; lean_object* v_withRef_4050_; lean_object* v___f_4051_; lean_object* v___x_4052_; 
v_getRef_4049_ = lean_ctor_get(v_toMonadRef_4044_, 0);
lean_inc(v_getRef_4049_);
v_withRef_4050_ = lean_ctor_get(v_toMonadRef_4044_, 1);
lean_inc(v_withRef_4050_);
lean_dec_ref(v_toMonadRef_4044_);
v___f_4051_ = lean_alloc_closure((void*)(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_4051_, 0, v_stx_4042_);
lean_closure_set(v___f_4051_, 1, v_withRef_4050_);
lean_closure_set(v___f_4051_, 2, v___y_4048_);
v___x_4052_ = lean_apply_4(v_toBind_4046_, lean_box(0), lean_box(0), v_getRef_4049_, v___f_4051_);
return v___x_4052_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem(lean_object* v_m_4069_, lean_object* v_inst_4070_, lean_object* v_inst_4071_, lean_object* v_stx_4072_){
_start:
{
lean_object* v___x_4073_; 
v___x_4073_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem___redArg(v_inst_4070_, v_inst_4071_, v_stx_4072_);
return v___x_4073_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg___lam__0(lean_object* v___x_4074_, lean_object* v_tcs_4075_, lean_object* v_toPure_4076_, lean_object* v_____do__lift_4077_){
_start:
{
lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; 
v___x_4078_ = lean_array_push(v___x_4074_, v_____do__lift_4077_);
v___x_4079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4079_, 0, v___x_4078_);
lean_ctor_set(v___x_4079_, 1, v_tcs_4075_);
v___x_4080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4080_, 0, v___x_4079_);
v___x_4081_ = lean_apply_2(v_toPure_4076_, lean_box(0), v___x_4080_);
return v___x_4081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg___lam__1(lean_object* v_tcs_4082_, lean_object* v_toPure_4083_, lean_object* v_inst_4084_, lean_object* v_inst_4085_, lean_object* v_toBind_4086_, lean_object* v_a_4087_, lean_object* v_x_4088_, lean_object* v___y_4089_){
_start:
{
lean_object* v_fst_4090_; lean_object* v_snd_4091_; lean_object* v___x_4093_; uint8_t v_isShared_4094_; uint8_t v_isSharedCheck_4119_; 
v_fst_4090_ = lean_ctor_get(v___y_4089_, 0);
v_snd_4091_ = lean_ctor_get(v___y_4089_, 1);
v_isSharedCheck_4119_ = !lean_is_exclusive(v___y_4089_);
if (v_isSharedCheck_4119_ == 0)
{
v___x_4093_ = v___y_4089_;
v_isShared_4094_ = v_isSharedCheck_4119_;
goto v_resetjp_4092_;
}
else
{
lean_inc(v_snd_4091_);
lean_inc(v_fst_4090_);
lean_dec(v___y_4089_);
v___x_4093_ = lean_box(0);
v_isShared_4094_ = v_isSharedCheck_4119_;
goto v_resetjp_4092_;
}
v_resetjp_4092_:
{
lean_object* v___x_4095_; lean_object* v___x_4096_; uint8_t v___x_4097_; 
lean_inc(v_a_4087_);
v___x_4095_ = l_Lean_Syntax_getKind(v_a_4087_);
v___x_4096_ = ((lean_object*)(l_Lean_Html_Syntax_text___closed__1));
v___x_4097_ = lean_name_eq(v___x_4095_, v___x_4096_);
if (v___x_4097_ == 0)
{
lean_object* v___x_4098_; uint8_t v___x_4099_; 
v___x_4098_ = ((lean_object*)(l_Lean_Html_Syntax_comment___closed__1));
v___x_4099_ = lean_name_eq(v___x_4095_, v___x_4098_);
lean_dec(v___x_4095_);
if (v___x_4099_ == 0)
{
lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___f_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; 
lean_del_object(v___x_4093_);
v___x_4100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4100_, 0, v_snd_4091_);
v___x_4101_ = lean_array_push(v_fst_4090_, v___x_4100_);
v___f_4102_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_Content_view___redArg___lam__0), 4, 3);
lean_closure_set(v___f_4102_, 0, v___x_4101_);
lean_closure_set(v___f_4102_, 1, v_tcs_4082_);
lean_closure_set(v___f_4102_, 2, v_toPure_4083_);
v___x_4103_ = l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_Content_view_viewItem___redArg(v_inst_4084_, v_inst_4085_, v_a_4087_);
v___x_4104_ = lean_apply_4(v_toBind_4086_, lean_box(0), lean_box(0), v___x_4103_, v___f_4102_);
return v___x_4104_;
}
else
{
lean_object* v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4108_; 
lean_dec(v_toBind_4086_);
lean_dec_ref(v_inst_4085_);
lean_dec_ref(v_inst_4084_);
lean_dec_ref(v_tcs_4082_);
v___x_4105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4105_, 0, v_a_4087_);
v___x_4106_ = lean_array_push(v_snd_4091_, v___x_4105_);
if (v_isShared_4094_ == 0)
{
lean_ctor_set(v___x_4093_, 1, v___x_4106_);
v___x_4108_ = v___x_4093_;
goto v_reusejp_4107_;
}
else
{
lean_object* v_reuseFailAlloc_4111_; 
v_reuseFailAlloc_4111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4111_, 0, v_fst_4090_);
lean_ctor_set(v_reuseFailAlloc_4111_, 1, v___x_4106_);
v___x_4108_ = v_reuseFailAlloc_4111_;
goto v_reusejp_4107_;
}
v_reusejp_4107_:
{
lean_object* v___x_4109_; lean_object* v___x_4110_; 
v___x_4109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4109_, 0, v___x_4108_);
v___x_4110_ = lean_apply_2(v_toPure_4083_, lean_box(0), v___x_4109_);
return v___x_4110_;
}
}
}
else
{
lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___x_4115_; 
lean_dec(v___x_4095_);
lean_dec(v_toBind_4086_);
lean_dec_ref(v_inst_4085_);
lean_dec_ref(v_inst_4084_);
lean_dec_ref(v_tcs_4082_);
v___x_4112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4112_, 0, v_a_4087_);
v___x_4113_ = lean_array_push(v_snd_4091_, v___x_4112_);
if (v_isShared_4094_ == 0)
{
lean_ctor_set(v___x_4093_, 1, v___x_4113_);
v___x_4115_ = v___x_4093_;
goto v_reusejp_4114_;
}
else
{
lean_object* v_reuseFailAlloc_4118_; 
v_reuseFailAlloc_4118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4118_, 0, v_fst_4090_);
lean_ctor_set(v_reuseFailAlloc_4118_, 1, v___x_4113_);
v___x_4115_ = v_reuseFailAlloc_4118_;
goto v_reusejp_4114_;
}
v_reusejp_4114_:
{
lean_object* v___x_4116_; lean_object* v___x_4117_; 
v___x_4116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4116_, 0, v___x_4115_);
v___x_4117_ = lean_apply_2(v_toPure_4083_, lean_box(0), v___x_4116_);
return v___x_4117_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg___lam__2(lean_object* v___x_4120_, lean_object* v_toPure_4121_, lean_object* v_____s_4122_){
_start:
{
lean_object* v_fst_4123_; lean_object* v_snd_4124_; lean_object* v___x_4125_; uint8_t v___x_4126_; 
v_fst_4123_ = lean_ctor_get(v_____s_4122_, 0);
lean_inc(v_fst_4123_);
v_snd_4124_ = lean_ctor_get(v_____s_4122_, 1);
lean_inc(v_snd_4124_);
lean_dec_ref(v_____s_4122_);
v___x_4125_ = lean_array_get_size(v_snd_4124_);
v___x_4126_ = lean_nat_dec_eq(v___x_4125_, v___x_4120_);
if (v___x_4126_ == 0)
{
lean_object* v___x_4127_; lean_object* v_items_4128_; lean_object* v___x_4129_; 
v___x_4127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4127_, 0, v_snd_4124_);
v_items_4128_ = lean_array_push(v_fst_4123_, v___x_4127_);
v___x_4129_ = lean_apply_2(v_toPure_4121_, lean_box(0), v_items_4128_);
return v___x_4129_;
}
else
{
lean_object* v___x_4130_; 
lean_dec(v_snd_4124_);
v___x_4130_ = lean_apply_2(v_toPure_4121_, lean_box(0), v_fst_4123_);
return v___x_4130_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg___lam__2___boxed(lean_object* v___x_4131_, lean_object* v_toPure_4132_, lean_object* v_____s_4133_){
_start:
{
lean_object* v_res_4134_; 
v_res_4134_ = l_Lean_Html_Syntax_Content_view___redArg___lam__2(v___x_4131_, v_toPure_4132_, v_____s_4133_);
lean_dec(v___x_4131_);
return v_res_4134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg(lean_object* v_inst_4139_, lean_object* v_inst_4140_, lean_object* v_c_4141_){
_start:
{
lean_object* v_toApplicative_4142_; lean_object* v_toBind_4143_; lean_object* v_toPure_4144_; lean_object* v___x_4145_; lean_object* v_items_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___f_4149_; lean_object* v___f_4150_; size_t v_sz_4151_; size_t v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; 
v_toApplicative_4142_ = lean_ctor_get(v_inst_4139_, 0);
v_toBind_4143_ = lean_ctor_get(v_inst_4139_, 1);
lean_inc_n(v_toBind_4143_, 2);
v_toPure_4144_ = lean_ctor_get(v_toApplicative_4142_, 1);
v___x_4145_ = lean_unsigned_to_nat(0u);
v_items_4146_ = ((lean_object*)(l_Lean_Html_Syntax_Content_view___redArg___closed__0));
v___x_4147_ = l_Lean_Syntax_getArgs(v_c_4141_);
v___x_4148_ = ((lean_object*)(l_Lean_Html_Syntax_Content_view___redArg___closed__1));
lean_inc_ref(v_inst_4139_);
lean_inc_n(v_toPure_4144_, 2);
v___f_4149_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_Content_view___redArg___lam__1), 8, 5);
lean_closure_set(v___f_4149_, 0, v_items_4146_);
lean_closure_set(v___f_4149_, 1, v_toPure_4144_);
lean_closure_set(v___f_4149_, 2, v_inst_4139_);
lean_closure_set(v___f_4149_, 3, v_inst_4140_);
lean_closure_set(v___f_4149_, 4, v_toBind_4143_);
v___f_4150_ = lean_alloc_closure((void*)(l_Lean_Html_Syntax_Content_view___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4150_, 0, v___x_4145_);
lean_closure_set(v___f_4150_, 1, v_toPure_4144_);
v_sz_4151_ = lean_array_size(v___x_4147_);
v___x_4152_ = ((size_t)0ULL);
v___x_4153_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_4139_, v___x_4147_, v___f_4149_, v_sz_4151_, v___x_4152_, v___x_4148_);
v___x_4154_ = lean_apply_4(v_toBind_4143_, lean_box(0), lean_box(0), v___x_4153_, v___f_4150_);
return v___x_4154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___redArg___boxed(lean_object* v_inst_4155_, lean_object* v_inst_4156_, lean_object* v_c_4157_){
_start:
{
lean_object* v_res_4158_; 
v_res_4158_ = l_Lean_Html_Syntax_Content_view___redArg(v_inst_4155_, v_inst_4156_, v_c_4157_);
lean_dec(v_c_4157_);
return v_res_4158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view(lean_object* v_m_4159_, lean_object* v_inst_4160_, lean_object* v_inst_4161_, lean_object* v_c_4162_){
_start:
{
lean_object* v___x_4163_; 
v___x_4163_ = l_Lean_Html_Syntax_Content_view___redArg(v_inst_4160_, v_inst_4161_, v_c_4162_);
return v___x_4163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_Content_view___boxed(lean_object* v_m_4164_, lean_object* v_inst_4165_, lean_object* v_inst_4166_, lean_object* v_c_4167_){
_start:
{
lean_object* v_res_4168_; 
v_res_4168_ = l_Lean_Html_Syntax_Content_view(v_m_4164_, v_inst_4165_, v_inst_4166_, v_c_4167_);
lean_dec(v_c_4167_);
return v_res_4168_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_html_x25___closed__2(void){
_start:
{
uint8_t v___x_4175_; uint8_t v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; lean_object* v___x_4179_; 
v___x_4175_ = 0;
v___x_4176_ = 1;
v___x_4177_ = ((lean_object*)(l_Lean_Html_Syntax_html_x25___closed__1));
v___x_4178_ = ((lean_object*)(l_Lean_Html_Syntax_html_x25___closed__0));
v___x_4179_ = l_Lean_Parser_mkAntiquot(v___x_4178_, v___x_4177_, v___x_4176_, v___x_4175_);
return v___x_4179_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_html_x25___closed__3(void){
_start:
{
lean_object* v___x_4180_; lean_object* v___x_4181_; 
v___x_4180_ = ((lean_object*)(l_Lean_Html_Syntax_html_x25___closed__0));
v___x_4181_ = l_Lean_Parser_symbol(v___x_4180_);
return v___x_4181_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_html_x25___closed__6(void){
_start:
{
lean_object* v___x_4186_; uint8_t v___x_4187_; lean_object* v___x_4188_; lean_object* v___x_4189_; 
v___x_4186_ = ((lean_object*)(l_Lean_Html_Syntax_html_x25___closed__5));
v___x_4187_ = 0;
v___x_4188_ = ((lean_object*)(l_Lean_Html_Syntax_interp_formatter___closed__5));
v___x_4189_ = l_Lean_Html_Syntax_rawSymbol(v___x_4188_, v___x_4187_, v___x_4186_);
return v___x_4189_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_html_x25___closed__7(void){
_start:
{
lean_object* v___x_4190_; lean_object* v___x_4191_; 
v___x_4190_ = ((lean_object*)(l_Lean_Html_Syntax_interpWith_formatter___closed__1));
v___x_4191_ = l_Lean_Parser_symbol(v___x_4190_);
return v___x_4191_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_html_x25___closed__8(void){
_start:
{
lean_object* v___x_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; 
v___x_4192_ = lean_obj_once(&l_Lean_Html_Syntax_html_x25___closed__7, &l_Lean_Html_Syntax_html_x25___closed__7_once, _init_l_Lean_Html_Syntax_html_x25___closed__7);
v___x_4193_ = l_Lean_Html_Syntax_content;
v___x_4194_ = l_Lean_Parser_andthen(v___x_4193_, v___x_4192_);
return v___x_4194_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_html_x25___closed__9(void){
_start:
{
lean_object* v___x_4195_; lean_object* v___x_4196_; lean_object* v___x_4197_; 
v___x_4195_ = lean_obj_once(&l_Lean_Html_Syntax_html_x25___closed__8, &l_Lean_Html_Syntax_html_x25___closed__8_once, _init_l_Lean_Html_Syntax_html_x25___closed__8);
v___x_4196_ = lean_obj_once(&l_Lean_Html_Syntax_html_x25___closed__6, &l_Lean_Html_Syntax_html_x25___closed__6_once, _init_l_Lean_Html_Syntax_html_x25___closed__6);
v___x_4197_ = l_Lean_Parser_andthen(v___x_4196_, v___x_4195_);
return v___x_4197_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_html_x25___closed__10(void){
_start:
{
lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; 
v___x_4198_ = lean_obj_once(&l_Lean_Html_Syntax_html_x25___closed__9, &l_Lean_Html_Syntax_html_x25___closed__9_once, _init_l_Lean_Html_Syntax_html_x25___closed__9);
v___x_4199_ = lean_obj_once(&l_Lean_Html_Syntax_html_x25___closed__3, &l_Lean_Html_Syntax_html_x25___closed__3_once, _init_l_Lean_Html_Syntax_html_x25___closed__3);
v___x_4200_ = l_Lean_Parser_andthen(v___x_4199_, v___x_4198_);
return v___x_4200_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_html_x25___closed__11(void){
_start:
{
lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; 
v___x_4201_ = lean_obj_once(&l_Lean_Html_Syntax_html_x25___closed__10, &l_Lean_Html_Syntax_html_x25___closed__10_once, _init_l_Lean_Html_Syntax_html_x25___closed__10);
v___x_4202_ = lean_unsigned_to_nat(1024u);
v___x_4203_ = ((lean_object*)(l_Lean_Html_Syntax_html_x25___closed__1));
v___x_4204_ = l_Lean_Parser_leadingNode(v___x_4203_, v___x_4202_, v___x_4201_);
return v___x_4204_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_html_x25___closed__12(void){
_start:
{
lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; 
v___x_4205_ = lean_obj_once(&l_Lean_Html_Syntax_html_x25___closed__11, &l_Lean_Html_Syntax_html_x25___closed__11_once, _init_l_Lean_Html_Syntax_html_x25___closed__11);
v___x_4206_ = lean_obj_once(&l_Lean_Html_Syntax_html_x25___closed__2, &l_Lean_Html_Syntax_html_x25___closed__2_once, _init_l_Lean_Html_Syntax_html_x25___closed__2);
v___x_4207_ = l_Lean_Parser_withAntiquot(v___x_4206_, v___x_4205_);
return v___x_4207_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_html_x25___closed__13(void){
_start:
{
lean_object* v___x_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; 
v___x_4208_ = lean_obj_once(&l_Lean_Html_Syntax_html_x25___closed__12, &l_Lean_Html_Syntax_html_x25___closed__12_once, _init_l_Lean_Html_Syntax_html_x25___closed__12);
v___x_4209_ = ((lean_object*)(l_Lean_Html_Syntax_html_x25___closed__1));
v___x_4210_ = l_Lean_Parser_withCache(v___x_4209_, v___x_4208_);
return v___x_4210_;
}
}
static lean_object* _init_l_Lean_Html_Syntax_html_x25(void){
_start:
{
lean_object* v___x_4211_; 
v___x_4211_ = lean_obj_once(&l_Lean_Html_Syntax_html_x25___closed__13, &l_Lean_Html_Syntax_html_x25___closed__13_once, _init_l_Lean_Html_Syntax_html_x25___closed__13);
return v___x_4211_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_html_x25_formatter(lean_object* v_a_4241_, lean_object* v_a_4242_, lean_object* v_a_4243_, lean_object* v_a_4244_){
_start:
{
lean_object* v___x_4246_; lean_object* v___x_4247_; 
v___x_4246_ = ((lean_object*)(l_Lean_Html_Syntax_html_x25_formatter___closed__0));
v___x_4247_ = ((lean_object*)(l_Lean_Html_Syntax_html_x25_formatter___closed__7));
return l_Lean_PrettyPrinter_Formatter_orelse_formatter(v___x_4246_, v___x_4247_, v_a_4241_, v_a_4242_, v_a_4243_, v_a_4244_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_html_x25_formatter___boxed(lean_object* v_a_4250_, lean_object* v_a_4251_, lean_object* v_a_4252_, lean_object* v_a_4253_, lean_object* v_a_4254_){
_start:
{
lean_object* v_res_4255_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_html_x25_formatter(v_a_4250_, v_a_4251_, v_a_4252_, v_a_4253_);
v_res_4255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4255_, 0, _res.v0);
}
lean_dec(v_a_4253_);
lean_dec_ref(v_a_4252_);
lean_dec(v_a_4251_);
lean_dec_ref(v_a_4250_);
return v_res_4255_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Html_Syntax_html_x25_parenthesizer(lean_object* v_a_4282_, lean_object* v_a_4283_, lean_object* v_a_4284_, lean_object* v_a_4285_){
_start:
{
lean_object* v___x_4287_; lean_object* v___x_4288_; 
v___x_4287_ = ((lean_object*)(l_Lean_Html_Syntax_html_x25_parenthesizer___closed__0));
v___x_4288_ = ((lean_object*)(l_Lean_Html_Syntax_html_x25_parenthesizer___closed__7));
return l_Lean_PrettyPrinter_Parenthesizer_withAntiquot_parenthesizer(v___x_4287_, v___x_4288_, v_a_4282_, v_a_4283_, v_a_4284_, v_a_4285_);
}
}
LEAN_EXPORT lean_object* l_Lean_Html_Syntax_html_x25_parenthesizer___boxed(lean_object* v_a_4291_, lean_object* v_a_4292_, lean_object* v_a_4293_, lean_object* v_a_4294_, lean_object* v_a_4295_){
_start:
{
lean_object* v_res_4296_; 
{
struct lean_results_1 _res = l_Lean_Html_Syntax_html_x25_parenthesizer(v_a_4291_, v_a_4292_, v_a_4293_, v_a_4294_);
v_res_4296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4296_, 0, _res.v0);
}
lean_dec(v_a_4294_);
lean_dec_ref(v_a_4293_);
lean_dec(v_a_4292_);
lean_dec_ref(v_a_4291_);
return v_res_4296_;
}
}
lean_object* runtime_initialize_Init_Prelude(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Html_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Prelude(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1___boxed__const__1 = _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__1___boxed__const__1);
l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2___boxed__const__1 = _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__2___boxed__const__1);
l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3___boxed__const__1 = _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_text_isTextChar___closed__3___boxed__const__1);
l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0___boxed__const__1 = _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__0___boxed__const__1);
l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1___boxed__const__1 = _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_tagName_isTagNameChar___closed__1___boxed__const__1);
l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0___boxed__const__1 = _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__0___boxed__const__1);
l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3___boxed__const__1 = _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__3___boxed__const__1);
l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4___boxed__const__1 = _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__4___boxed__const__1);
l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5___boxed__const__1 = _init_l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5___boxed__const__1();
lean_mark_persistent(l___private_Lean_Data_Html_Syntax_0__Lean_Html_Syntax_attrName_isAttrNameChar___closed__5___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Data_Sum_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Hint(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Html_Spec(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Html_CharRef(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Html_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Data_Sum_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Hint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Html_Spec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Html_CharRef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Html_Syntax_text = _init_l_Lean_Html_Syntax_text();
lean_mark_persistent(l_Lean_Html_Syntax_text);
l_Lean_Html_Syntax_comment = _init_l_Lean_Html_Syntax_comment();
lean_mark_persistent(l_Lean_Html_Syntax_comment);
l_Lean_Html_Syntax_tagName = _init_l_Lean_Html_Syntax_tagName();
lean_mark_persistent(l_Lean_Html_Syntax_tagName);
l_Lean_Html_Syntax_attrName = _init_l_Lean_Html_Syntax_attrName();
lean_mark_persistent(l_Lean_Html_Syntax_attrName);
l_Lean_Html_Syntax_attrVal = _init_l_Lean_Html_Syntax_attrVal();
lean_mark_persistent(l_Lean_Html_Syntax_attrVal);
l_Lean_Html_Syntax_attr = _init_l_Lean_Html_Syntax_attr();
lean_mark_persistent(l_Lean_Html_Syntax_attr);
l_Lean_Html_Syntax_content = _init_l_Lean_Html_Syntax_content();
lean_mark_persistent(l_Lean_Html_Syntax_content);
l_Lean_Html_Syntax_element = _init_l_Lean_Html_Syntax_element();
lean_mark_persistent(l_Lean_Html_Syntax_element);
l_Lean_Html_Syntax_html_x25 = _init_l_Lean_Html_Syntax_html_x25();
lean_mark_persistent(l_Lean_Html_Syntax_html_x25);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Prelude(uint8_t builtin);
lean_object* initialize_Init_Data_Sum_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Hint(uint8_t builtin);
lean_object* initialize_Lean_Data_Html_Spec(uint8_t builtin);
lean_object* initialize_Lean_Data_Html_CharRef(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Html_Syntax(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Prelude(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Sum_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Hint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Html_Spec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Html_CharRef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Html_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Html_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Html_Syntax(builtin);
}
#ifdef __cplusplus
}
#endif
