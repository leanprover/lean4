// Lean compiler output
// Module: Init.Data.List.Basic
// Imports: public import Init.Data.List.Notation public import Init.Data.Zero public import Init.Grind.Tactics public import Init.SimpLemmas import Init.Data.Nat.Basic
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
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_List_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instBEq___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_instBEq(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isEqv___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isEqv___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isEqv(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isEqv___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_decidableLex___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_decidableLex___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_decidableLex(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_decidableLex___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instLT___redArg();
LEAN_EXPORT lean_object* l_List_instLT___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_instLT(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_decidableLT___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_decidableLT___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_decidableLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_decidableLT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instLE___redArg();
LEAN_EXPORT lean_object* l_List_instLE___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_instLE(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_decidableLE___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_decidableLE___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_decidableLE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_decidableLE___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_lex___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_List_lex___auto__1___closed__0 = (const lean_object*)&l_List_lex___auto__1___closed__0_value;
static const lean_string_object l_List_lex___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_List_lex___auto__1___closed__1 = (const lean_object*)&l_List_lex___auto__1___closed__1_value;
static const lean_string_object l_List_lex___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_List_lex___auto__1___closed__2 = (const lean_object*)&l_List_lex___auto__1___closed__2_value;
static const lean_string_object l_List_lex___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_List_lex___auto__1___closed__3 = (const lean_object*)&l_List_lex___auto__1___closed__3_value;
static const lean_ctor_object l_List_lex___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_lex___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_lex___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__4_value_aux_0),((lean_object*)&l_List_lex___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_lex___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__4_value_aux_1),((lean_object*)&l_List_lex___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_lex___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__4_value_aux_2),((lean_object*)&l_List_lex___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_List_lex___auto__1___closed__4 = (const lean_object*)&l_List_lex___auto__1___closed__4_value;
static const lean_array_object l_List_lex___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_lex___auto__1___closed__5 = (const lean_object*)&l_List_lex___auto__1___closed__5_value;
static const lean_string_object l_List_lex___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_List_lex___auto__1___closed__6 = (const lean_object*)&l_List_lex___auto__1___closed__6_value;
static const lean_ctor_object l_List_lex___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_lex___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_lex___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__7_value_aux_0),((lean_object*)&l_List_lex___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_lex___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__7_value_aux_1),((lean_object*)&l_List_lex___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_lex___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__7_value_aux_2),((lean_object*)&l_List_lex___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_List_lex___auto__1___closed__7 = (const lean_object*)&l_List_lex___auto__1___closed__7_value;
static const lean_string_object l_List_lex___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_List_lex___auto__1___closed__8 = (const lean_object*)&l_List_lex___auto__1___closed__8_value;
static const lean_ctor_object l_List_lex___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_lex___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_List_lex___auto__1___closed__9 = (const lean_object*)&l_List_lex___auto__1___closed__9_value;
static const lean_string_object l_List_lex___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_List_lex___auto__1___closed__10 = (const lean_object*)&l_List_lex___auto__1___closed__10_value;
static const lean_ctor_object l_List_lex___auto__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_lex___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_lex___auto__1___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__11_value_aux_0),((lean_object*)&l_List_lex___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_lex___auto__1___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__11_value_aux_1),((lean_object*)&l_List_lex___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_lex___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__11_value_aux_2),((lean_object*)&l_List_lex___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_List_lex___auto__1___closed__11 = (const lean_object*)&l_List_lex___auto__1___closed__11_value;
static lean_once_cell_t l_List_lex___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__12;
static lean_once_cell_t l_List_lex___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__13;
static const lean_string_object l_List_lex___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_List_lex___auto__1___closed__14 = (const lean_object*)&l_List_lex___auto__1___closed__14_value;
static const lean_string_object l_List_lex___auto__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l_List_lex___auto__1___closed__15 = (const lean_object*)&l_List_lex___auto__1___closed__15_value;
static const lean_ctor_object l_List_lex___auto__1___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_lex___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_lex___auto__1___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__16_value_aux_0),((lean_object*)&l_List_lex___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_lex___auto__1___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__16_value_aux_1),((lean_object*)&l_List_lex___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_List_lex___auto__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__16_value_aux_2),((lean_object*)&l_List_lex___auto__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(124, 9, 161, 194, 227, 100, 20, 110)}};
static const lean_object* l_List_lex___auto__1___closed__16 = (const lean_object*)&l_List_lex___auto__1___closed__16_value;
static const lean_string_object l_List_lex___auto__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l_List_lex___auto__1___closed__17 = (const lean_object*)&l_List_lex___auto__1___closed__17_value;
static const lean_ctor_object l_List_lex___auto__1___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_lex___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_lex___auto__1___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__18_value_aux_0),((lean_object*)&l_List_lex___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_lex___auto__1___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__18_value_aux_1),((lean_object*)&l_List_lex___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_List_lex___auto__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__18_value_aux_2),((lean_object*)&l_List_lex___auto__1___closed__17_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l_List_lex___auto__1___closed__18 = (const lean_object*)&l_List_lex___auto__1___closed__18_value;
static const lean_string_object l_List_lex___auto__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_List_lex___auto__1___closed__19 = (const lean_object*)&l_List_lex___auto__1___closed__19_value;
static lean_once_cell_t l_List_lex___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__20;
static lean_once_cell_t l_List_lex___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__21;
static const lean_string_object l_List_lex___auto__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l_List_lex___auto__1___closed__22 = (const lean_object*)&l_List_lex___auto__1___closed__22_value;
static const lean_ctor_object l_List_lex___auto__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_lex___auto__1___closed__22_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l_List_lex___auto__1___closed__23 = (const lean_object*)&l_List_lex___auto__1___closed__23_value;
static const lean_string_object l_List_lex___auto__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[anonymous]"};
static const lean_object* l_List_lex___auto__1___closed__24 = (const lean_object*)&l_List_lex___auto__1___closed__24_value;
static const lean_ctor_object l_List_lex___auto__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__24_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(11) << 1) | 1))}};
static const lean_object* l_List_lex___auto__1___closed__25 = (const lean_object*)&l_List_lex___auto__1___closed__25_value;
static const lean_ctor_object l_List_lex___auto__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 3}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_List_lex___auto__1___closed__25_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_lex___auto__1___closed__26 = (const lean_object*)&l_List_lex___auto__1___closed__26_value;
static lean_once_cell_t l_List_lex___auto__1___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__27;
static lean_once_cell_t l_List_lex___auto__1___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__28;
static lean_once_cell_t l_List_lex___auto__1___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__29;
static lean_once_cell_t l_List_lex___auto__1___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__30;
static lean_once_cell_t l_List_lex___auto__1___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__31;
static const lean_string_object l_List_lex___auto__1___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "term_<_"};
static const lean_object* l_List_lex___auto__1___closed__32 = (const lean_object*)&l_List_lex___auto__1___closed__32_value;
static const lean_ctor_object l_List_lex___auto__1___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_lex___auto__1___closed__32_value),LEAN_SCALAR_PTR_LITERAL(192, 242, 106, 74, 199, 131, 133, 95)}};
static const lean_object* l_List_lex___auto__1___closed__33 = (const lean_object*)&l_List_lex___auto__1___closed__33_value;
static const lean_string_object l_List_lex___auto__1___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cdot"};
static const lean_object* l_List_lex___auto__1___closed__34 = (const lean_object*)&l_List_lex___auto__1___closed__34_value;
static const lean_ctor_object l_List_lex___auto__1___closed__35_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_lex___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_lex___auto__1___closed__35_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__35_value_aux_0),((lean_object*)&l_List_lex___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_lex___auto__1___closed__35_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__35_value_aux_1),((lean_object*)&l_List_lex___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_List_lex___auto__1___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_lex___auto__1___closed__35_value_aux_2),((lean_object*)&l_List_lex___auto__1___closed__34_value),LEAN_SCALAR_PTR_LITERAL(215, 94, 65, 66, 49, 100, 151, 85)}};
static const lean_object* l_List_lex___auto__1___closed__35 = (const lean_object*)&l_List_lex___auto__1___closed__35_value;
static const lean_string_object l_List_lex___auto__1___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "·"};
static const lean_object* l_List_lex___auto__1___closed__36 = (const lean_object*)&l_List_lex___auto__1___closed__36_value;
static lean_once_cell_t l_List_lex___auto__1___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__37;
static lean_once_cell_t l_List_lex___auto__1___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__38;
static lean_once_cell_t l_List_lex___auto__1___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__39;
static lean_once_cell_t l_List_lex___auto__1___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__40;
static lean_once_cell_t l_List_lex___auto__1___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__41;
static const lean_string_object l_List_lex___auto__1___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "<"};
static const lean_object* l_List_lex___auto__1___closed__42 = (const lean_object*)&l_List_lex___auto__1___closed__42_value;
static lean_once_cell_t l_List_lex___auto__1___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__43;
static lean_once_cell_t l_List_lex___auto__1___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__44;
static lean_once_cell_t l_List_lex___auto__1___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__45;
static lean_once_cell_t l_List_lex___auto__1___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__46;
static lean_once_cell_t l_List_lex___auto__1___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__47;
static const lean_string_object l_List_lex___auto__1___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_List_lex___auto__1___closed__48 = (const lean_object*)&l_List_lex___auto__1___closed__48_value;
static lean_once_cell_t l_List_lex___auto__1___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__49;
static lean_once_cell_t l_List_lex___auto__1___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__50;
static lean_once_cell_t l_List_lex___auto__1___closed__51_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__51;
static lean_once_cell_t l_List_lex___auto__1___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__52;
static lean_once_cell_t l_List_lex___auto__1___closed__53_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__53;
static lean_once_cell_t l_List_lex___auto__1___closed__54_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__54;
static lean_once_cell_t l_List_lex___auto__1___closed__55_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__55;
static lean_once_cell_t l_List_lex___auto__1___closed__56_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__56;
static lean_once_cell_t l_List_lex___auto__1___closed__57_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__57;
static lean_once_cell_t l_List_lex___auto__1___closed__58_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__58;
static lean_once_cell_t l_List_lex___auto__1___closed__59_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_lex___auto__1___closed__59;
LEAN_EXPORT lean_object* l_List_lex___auto__1;
LEAN_EXPORT uint8_t l_List_lex___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_lex___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_lex(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_lex___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_getLast___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_getLast___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_getLast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_getLast___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_getLast_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_getLast_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_getLast_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_getLast_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_getLastD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_getLastD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_getLastD(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_getLastD___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_head___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_head___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_head(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_head___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_head_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_head_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_head_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_head_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_headD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_headD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_headD(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_headD___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_tail___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_tail___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_tail(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_tail___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_tail_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_tail_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_tail_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_tail_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_tailD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_tailD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_tailD(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_tailD___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_reverseAux___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_reverseAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_reverse___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_reverse(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_appendTR(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_List_instAppend___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_List_appendTR, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_List_instAppend___redArg___closed__0 = (const lean_object*)&l_List_instAppend___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_instAppend___redArg();
LEAN_EXPORT lean_object* l_List_instAppend___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_instAppend(lean_object*);
LEAN_EXPORT lean_object* l_List_singleton___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_singleton(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_replicateTR_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_replicateTR_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_replicateTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_replicateTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_leftpadTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_leftpadTR___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_leftpadTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_leftpadTR___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rightpad___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rightpad___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rightpad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_rightpad___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l_List_instEmptyCollection___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_instEmptyCollection(lean_object*);
LEAN_EXPORT uint8_t l_List_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_List_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_isEmpty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isEmpty___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_contains___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_contains(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instMembership___redArg();
LEAN_EXPORT lean_object* l_List_instMembership___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_instMembership(lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableMemOfLawfulBEq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableMemOfLawfulBEq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableMemOfLawfulBEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableMemOfLawfulBEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_decidableBEx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_decidableBEx___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_decidableBEx(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_decidableBEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_decidableBAll___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_decidableBAll___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_decidableBAll(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_decidableBAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_drop___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_drop___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_drop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_drop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_dropWhile___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_dropWhile(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_partition_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_partition_loop(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_partition___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_partition___redArg___closed__0 = (const lean_object*)&l_List_partition___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_partition___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_partition(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instHasSubset___redArg();
LEAN_EXPORT lean_object* l_List_instHasSubset___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_instHasSubset(lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableRelSubsetOfDecidableEq___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableRelSubsetOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableRelSubsetOfDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableRelSubsetOfDecidableEq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableRelSubsetOfDecidableEq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableRelSubsetOfDecidableEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_term___x3c_x2b___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l_List_term___x3c_x2b___00__closed__0 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__0_value;
static const lean_string_object l_List_term___x3c_x2b___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_<+_"};
static const lean_object* l_List_term___x3c_x2b___00__closed__1 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__1_value;
static const lean_ctor_object l_List_term___x3c_x2b___00__closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_List_term___x3c_x2b___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b___00__closed__2_value_aux_0),((lean_object*)&l_List_term___x3c_x2b___00__closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 196, 185, 53, 62, 139, 215, 69)}};
static const lean_object* l_List_term___x3c_x2b___00__closed__2 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__2_value;
static const lean_string_object l_List_term___x3c_x2b___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_List_term___x3c_x2b___00__closed__3 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__3_value;
static const lean_ctor_object l_List_term___x3c_x2b___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__3_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_List_term___x3c_x2b___00__closed__4 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__4_value;
static const lean_string_object l_List_term___x3c_x2b___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " <+ "};
static const lean_object* l_List_term___x3c_x2b___00__closed__5 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__5_value;
static const lean_ctor_object l_List_term___x3c_x2b___00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b___00__closed__5_value)}};
static const lean_object* l_List_term___x3c_x2b___00__closed__6 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__6_value;
static const lean_string_object l_List_term___x3c_x2b___00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_List_term___x3c_x2b___00__closed__7 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__7_value;
static const lean_ctor_object l_List_term___x3c_x2b___00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__7_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_List_term___x3c_x2b___00__closed__8 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__8_value;
static const lean_ctor_object l_List_term___x3c_x2b___00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b___00__closed__8_value),((lean_object*)(((size_t)(51) << 1) | 1))}};
static const lean_object* l_List_term___x3c_x2b___00__closed__9 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__9_value;
static const lean_ctor_object l_List_term___x3c_x2b___00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b___00__closed__4_value),((lean_object*)&l_List_term___x3c_x2b___00__closed__6_value),((lean_object*)&l_List_term___x3c_x2b___00__closed__9_value)}};
static const lean_object* l_List_term___x3c_x2b___00__closed__10 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__10_value;
static const lean_ctor_object l_List_term___x3c_x2b___00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 4}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b___00__closed__2_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__10_value)}};
static const lean_object* l_List_term___x3c_x2b___00__closed__11 = (const lean_object*)&l_List_term___x3c_x2b___00__closed__11_value;
LEAN_EXPORT const lean_object* l_List_term___x3c_x2b__ = (const lean_object*)&l_List_term___x3c_x2b___00__closed__11_value;
static const lean_string_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__0 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__0_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_lex___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1_value_aux_0),((lean_object*)&l_List_lex___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1_value_aux_1),((lean_object*)&l_List_lex___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1_value_aux_2),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1_value;
static const lean_string_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Sublist"};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__2 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__2_value;
static lean_once_cell_t l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__3;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(137, 57, 174, 210, 111, 90, 29, 55)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__4 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__4_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__5_value_aux_0),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(71, 22, 78, 3, 46, 110, 14, 182)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__5 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__5_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__6 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__6_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__5_value)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__7 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__7_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__8 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__8_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__7_value),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__8_value)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__9 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__9_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__6_value),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__9_value)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__10 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__10_value;
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__0 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__0_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1_value;
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isSublist___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isSublist___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isSublist(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isSublist___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_term___x3c_x2b_x3a___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term_<+:_"};
static const lean_object* l_List_term___x3c_x2b_x3a___00__closed__0 = (const lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__0_value;
static const lean_ctor_object l_List_term___x3c_x2b_x3a___00__closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_List_term___x3c_x2b_x3a___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__1_value_aux_0),((lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(236, 46, 199, 175, 86, 17, 90, 157)}};
static const lean_object* l_List_term___x3c_x2b_x3a___00__closed__1 = (const lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__1_value;
static const lean_string_object l_List_term___x3c_x2b_x3a___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " <+: "};
static const lean_object* l_List_term___x3c_x2b_x3a___00__closed__2 = (const lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__2_value;
static const lean_ctor_object l_List_term___x3c_x2b_x3a___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__2_value)}};
static const lean_object* l_List_term___x3c_x2b_x3a___00__closed__3 = (const lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__3_value;
static const lean_ctor_object l_List_term___x3c_x2b_x3a___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b___00__closed__4_value),((lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__3_value),((lean_object*)&l_List_term___x3c_x2b___00__closed__9_value)}};
static const lean_object* l_List_term___x3c_x2b_x3a___00__closed__4 = (const lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__4_value;
static const lean_ctor_object l_List_term___x3c_x2b_x3a___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 4}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__1_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__4_value)}};
static const lean_object* l_List_term___x3c_x2b_x3a___00__closed__5 = (const lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__5_value;
LEAN_EXPORT const lean_object* l_List_term___x3c_x2b_x3a__ = (const lean_object*)&l_List_term___x3c_x2b_x3a___00__closed__5_value;
static const lean_string_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "IsPrefix"};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__0 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__0_value;
static lean_once_cell_t l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__1;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 111, 237, 222, 126, 19, 59, 60)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__2 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__2_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__3_value_aux_0),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 46, 95, 235, 1, 49, 30, 153)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__3 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__3_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__4 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__4_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__5 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__5_value;
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsPrefix__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsPrefix__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isPrefixOf___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPrefixOf___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isPrefixOf(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPrefixOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isSuffixOf___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isSuffixOf___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isSuffixOf(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isSuffixOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isSuffixOf_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isSuffixOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_term___x3c_x3a_x2b___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term_<:+_"};
static const lean_object* l_List_term___x3c_x3a_x2b___00__closed__0 = (const lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__0_value;
static const lean_ctor_object l_List_term___x3c_x3a_x2b___00__closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_List_term___x3c_x3a_x2b___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__1_value_aux_0),((lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 113, 2, 132, 68, 188, 186, 46)}};
static const lean_object* l_List_term___x3c_x3a_x2b___00__closed__1 = (const lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__1_value;
static const lean_string_object l_List_term___x3c_x3a_x2b___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " <:+ "};
static const lean_object* l_List_term___x3c_x3a_x2b___00__closed__2 = (const lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__2_value;
static const lean_ctor_object l_List_term___x3c_x3a_x2b___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__2_value)}};
static const lean_object* l_List_term___x3c_x3a_x2b___00__closed__3 = (const lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__3_value;
static const lean_ctor_object l_List_term___x3c_x3a_x2b___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b___00__closed__4_value),((lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__3_value),((lean_object*)&l_List_term___x3c_x2b___00__closed__9_value)}};
static const lean_object* l_List_term___x3c_x3a_x2b___00__closed__4 = (const lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__4_value;
static const lean_ctor_object l_List_term___x3c_x3a_x2b___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 4}, .m_objs = {((lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__1_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__4_value)}};
static const lean_object* l_List_term___x3c_x3a_x2b___00__closed__5 = (const lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__5_value;
LEAN_EXPORT const lean_object* l_List_term___x3c_x3a_x2b__ = (const lean_object*)&l_List_term___x3c_x3a_x2b___00__closed__5_value;
static const lean_string_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "IsSuffix"};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__0 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__0_value;
static lean_once_cell_t l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__1;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 165, 175, 201, 24, 12, 223, 31)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__2 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__2_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__3_value_aux_0),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 140, 134, 30, 20, 233, 184, 173)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__3 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__3_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__4 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__4_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__5 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__5_value;
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsSuffix__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsSuffix__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_term___x3c_x3a_x2b_x3a___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "term_<:+:_"};
static const lean_object* l_List_term___x3c_x3a_x2b_x3a___00__closed__0 = (const lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__0_value;
static const lean_ctor_object l_List_term___x3c_x3a_x2b_x3a___00__closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_List_term___x3c_x3a_x2b_x3a___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__1_value_aux_0),((lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(102, 100, 205, 176, 23, 167, 63, 78)}};
static const lean_object* l_List_term___x3c_x3a_x2b_x3a___00__closed__1 = (const lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__1_value;
static const lean_string_object l_List_term___x3c_x3a_x2b_x3a___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " <:+: "};
static const lean_object* l_List_term___x3c_x3a_x2b_x3a___00__closed__2 = (const lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__2_value;
static const lean_ctor_object l_List_term___x3c_x3a_x2b_x3a___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__2_value)}};
static const lean_object* l_List_term___x3c_x3a_x2b_x3a___00__closed__3 = (const lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__3_value;
static const lean_ctor_object l_List_term___x3c_x3a_x2b_x3a___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b___00__closed__4_value),((lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__3_value),((lean_object*)&l_List_term___x3c_x2b___00__closed__9_value)}};
static const lean_object* l_List_term___x3c_x3a_x2b_x3a___00__closed__4 = (const lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__4_value;
static const lean_ctor_object l_List_term___x3c_x3a_x2b_x3a___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 4}, .m_objs = {((lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__1_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__4_value)}};
static const lean_object* l_List_term___x3c_x3a_x2b_x3a___00__closed__5 = (const lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__5_value;
LEAN_EXPORT const lean_object* l_List_term___x3c_x3a_x2b_x3a__ = (const lean_object*)&l_List_term___x3c_x3a_x2b_x3a___00__closed__5_value;
static const lean_string_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "IsInfix"};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__0 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__0_value;
static lean_once_cell_t l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__1;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(163, 240, 110, 175, 10, 19, 61, 151)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__2 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__2_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__3_value_aux_0),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 172, 213, 72, 247, 99, 170, 125)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__3 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__3_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__4 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__4_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__5 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__5_value;
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsInfix__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsInfix__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isInfixOf__internal___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isInfixOf__internal___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isInfixOf__internal(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isInfixOf__internal___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitAt_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitAt_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitAt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitAt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidablePairwise___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidablePairwise___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidablePairwise(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidablePairwise___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_nodupDecidable___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_nodupDecidable___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_nodupDecidable___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_nodupDecidable___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_nodupDecidable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_nodupDecidable___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTailIdx___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTailIdx___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTailIdx(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyTailIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyHead___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_modifyHead(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findSome_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findSome_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findIdx_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findIdx_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findIdx(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_idxOf___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_idxOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_idxOf___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_idxOf(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findIdx_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_idxOf_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_idxOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_finIdxOf_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_finIdxOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_countP_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_countP_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_countP___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_countP(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_count___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_count(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_lookup___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_lookup(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_term___x7e___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "term_~_"};
static const lean_object* l_List_term___x7e___00__closed__0 = (const lean_object*)&l_List_term___x7e___00__closed__0_value;
static const lean_ctor_object l_List_term___x7e___00__closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_List_term___x7e___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_term___x7e___00__closed__1_value_aux_0),((lean_object*)&l_List_term___x7e___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(136, 66, 91, 28, 235, 133, 125, 244)}};
static const lean_object* l_List_term___x7e___00__closed__1 = (const lean_object*)&l_List_term___x7e___00__closed__1_value;
static const lean_string_object l_List_term___x7e___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " ~ "};
static const lean_object* l_List_term___x7e___00__closed__2 = (const lean_object*)&l_List_term___x7e___00__closed__2_value;
static const lean_ctor_object l_List_term___x7e___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_List_term___x7e___00__closed__2_value)}};
static const lean_object* l_List_term___x7e___00__closed__3 = (const lean_object*)&l_List_term___x7e___00__closed__3_value;
static const lean_ctor_object l_List_term___x7e___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_List_term___x3c_x2b___00__closed__4_value),((lean_object*)&l_List_term___x7e___00__closed__3_value),((lean_object*)&l_List_term___x3c_x2b___00__closed__9_value)}};
static const lean_object* l_List_term___x7e___00__closed__4 = (const lean_object*)&l_List_term___x7e___00__closed__4_value;
static const lean_ctor_object l_List_term___x7e___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 4}, .m_objs = {((lean_object*)&l_List_term___x7e___00__closed__1_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l_List_term___x7e___00__closed__4_value)}};
static const lean_object* l_List_term___x7e___00__closed__5 = (const lean_object*)&l_List_term___x7e___00__closed__5_value;
LEAN_EXPORT const lean_object* l_List_term___x7e__ = (const lean_object*)&l_List_term___x7e___00__closed__5_value;
static const lean_string_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Perm"};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__0 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__0_value;
static lean_once_cell_t l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__1;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 39, 207, 243, 25, 131, 84, 93)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__2 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__2_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_term___x3c_x2b___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__3_value_aux_0),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(115, 187, 193, 253, 117, 51, 247, 91)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__3 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__3_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__4 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__4_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__3_value)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__5 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__5_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__6 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__6_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__5_value),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__6_value)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__7 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__7_value;
static const lean_ctor_object l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__4_value),((lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__7_value)}};
static const lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__8 = (const lean_object*)&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__8_value;
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Perm__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Perm__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00List_or_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00List_or_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_or(lean_object*);
LEAN_EXPORT lean_object* l_List_or___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00List_and_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00List_and_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_and(lean_object*);
LEAN_EXPORT lean_object* l_List_and___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithAll___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithAll___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithAll___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_range_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_range(lean_object*);
LEAN_EXPORT lean_object* l_List_min_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_min_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_min___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_min(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_max_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_max_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_max___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_max(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseDupsBy_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseDupsBy_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00List_eraseDupsBy_loop_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00List_eraseDupsBy_loop_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseDupsBy___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseDupsBy(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_eraseDups___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseDups___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseDups___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseDups(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseRepsBy_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseRepsBy_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseRepsBy___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseRepsBy(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseReps___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_eraseReps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_span_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_span_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_span___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_span(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitBy_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitBy_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitBy___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitBy(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_removeAll___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_removeAll___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_removeAll___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_removeAll(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_range_x27TR_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_range_x27TR_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_range_x27TR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_range_x27TR___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instBEq___redArg(lean_object* v_inst_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_alloc_closure((void*)(l_List_beq___boxed), 4, 2);
lean_closure_set(v___x_2_, 0, lean_box(0));
lean_closure_set(v___x_2_, 1, v_inst_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_List_instBEq(lean_object* v_00_u03b1_3_, lean_object* v_inst_4_){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = lean_alloc_closure((void*)(l_List_beq___boxed), 4, 2);
lean_closure_set(v___x_5_, 0, lean_box(0));
lean_closure_set(v___x_5_, 1, v_inst_4_);
return v___x_5_;
}
}
LEAN_EXPORT uint8_t l_List_isEqv___redArg(lean_object* v_x_6_, lean_object* v_x_7_, lean_object* v_x_8_){
_start:
{
if (lean_obj_tag(v_x_6_) == 0)
{
lean_dec_ref(v_x_8_);
if (lean_obj_tag(v_x_7_) == 0)
{
uint8_t v___x_9_; 
v___x_9_ = 1;
return v___x_9_;
}
else
{
uint8_t v___x_10_; 
lean_dec_ref_known(v_x_7_, 2);
v___x_10_ = 0;
return v___x_10_;
}
}
else
{
if (lean_obj_tag(v_x_7_) == 0)
{
uint8_t v___x_11_; 
lean_dec_ref_known(v_x_6_, 2);
lean_dec_ref(v_x_8_);
v___x_11_ = 0;
return v___x_11_;
}
else
{
lean_object* v_head_12_; lean_object* v_tail_13_; lean_object* v_head_14_; lean_object* v_tail_15_; lean_object* v___x_16_; uint8_t v___x_17_; 
v_head_12_ = lean_ctor_get(v_x_6_, 0);
lean_inc(v_head_12_);
v_tail_13_ = lean_ctor_get(v_x_6_, 1);
lean_inc(v_tail_13_);
lean_dec_ref_known(v_x_6_, 2);
v_head_14_ = lean_ctor_get(v_x_7_, 0);
lean_inc(v_head_14_);
v_tail_15_ = lean_ctor_get(v_x_7_, 1);
lean_inc(v_tail_15_);
lean_dec_ref_known(v_x_7_, 2);
lean_inc_ref(v_x_8_);
v___x_16_ = lean_apply_2(v_x_8_, v_head_12_, v_head_14_);
v___x_17_ = lean_unbox(v___x_16_);
if (v___x_17_ == 0)
{
uint8_t v___x_18_; 
lean_dec(v_tail_15_);
lean_dec(v_tail_13_);
lean_dec_ref(v_x_8_);
v___x_18_ = lean_unbox(v___x_16_);
return v___x_18_;
}
else
{
v_x_6_ = v_tail_13_;
v_x_7_ = v_tail_15_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_isEqv___redArg___boxed(lean_object* v_x_20_, lean_object* v_x_21_, lean_object* v_x_22_){
_start:
{
uint8_t v_res_23_; lean_object* v_r_24_; 
v_res_23_ = l_List_isEqv___redArg(v_x_20_, v_x_21_, v_x_22_);
v_r_24_ = lean_box(v_res_23_);
return v_r_24_;
}
}
LEAN_EXPORT uint8_t l_List_isEqv(lean_object* v_00_u03b1_25_, lean_object* v_x_26_, lean_object* v_x_27_, lean_object* v_x_28_){
_start:
{
uint8_t v___x_29_; 
v___x_29_ = l_List_isEqv___redArg(v_x_26_, v_x_27_, v_x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_List_isEqv___boxed(lean_object* v_00_u03b1_30_, lean_object* v_x_31_, lean_object* v_x_32_, lean_object* v_x_33_){
_start:
{
uint8_t v_res_34_; lean_object* v_r_35_; 
v_res_34_ = l_List_isEqv(v_00_u03b1_30_, v_x_31_, v_x_32_, v_x_33_);
v_r_35_ = lean_box(v_res_34_);
return v_r_35_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLex___redArg(lean_object* v_inst_36_, lean_object* v_h_37_, lean_object* v_x_38_, lean_object* v_x_39_){
_start:
{
if (lean_obj_tag(v_x_38_) == 0)
{
lean_dec_ref(v_h_37_);
lean_dec_ref(v_inst_36_);
if (lean_obj_tag(v_x_39_) == 0)
{
uint8_t v___x_40_; 
v___x_40_ = 0;
return v___x_40_;
}
else
{
uint8_t v___x_41_; 
lean_dec_ref_known(v_x_39_, 2);
v___x_41_ = 1;
return v___x_41_;
}
}
else
{
if (lean_obj_tag(v_x_39_) == 0)
{
uint8_t v___x_42_; 
lean_dec_ref_known(v_x_38_, 2);
lean_dec_ref(v_h_37_);
lean_dec_ref(v_inst_36_);
v___x_42_ = 0;
return v___x_42_;
}
else
{
lean_object* v_head_43_; lean_object* v_tail_44_; lean_object* v_head_45_; lean_object* v_tail_46_; lean_object* v_decide_47_; uint8_t v___x_48_; 
v_head_43_ = lean_ctor_get(v_x_38_, 0);
lean_inc_n(v_head_43_, 2);
v_tail_44_ = lean_ctor_get(v_x_38_, 1);
lean_inc(v_tail_44_);
lean_dec_ref_known(v_x_38_, 2);
v_head_45_ = lean_ctor_get(v_x_39_, 0);
lean_inc_n(v_head_45_, 2);
v_tail_46_ = lean_ctor_get(v_x_39_, 1);
lean_inc(v_tail_46_);
lean_dec_ref_known(v_x_39_, 2);
lean_inc_ref(v_h_37_);
v_decide_47_ = lean_apply_2(v_h_37_, v_head_43_, v_head_45_);
v___x_48_ = lean_unbox(v_decide_47_);
if (v___x_48_ == 0)
{
lean_object* v___x_49_; uint8_t v___x_50_; 
lean_inc_ref(v_inst_36_);
v___x_49_ = lean_apply_2(v_inst_36_, v_head_43_, v_head_45_);
v___x_50_ = lean_unbox(v___x_49_);
if (v___x_50_ == 0)
{
uint8_t v___x_51_; 
lean_dec(v_tail_46_);
lean_dec(v_tail_44_);
lean_dec_ref(v_h_37_);
lean_dec_ref(v_inst_36_);
v___x_51_ = lean_unbox(v___x_49_);
return v___x_51_;
}
else
{
uint8_t v_decide_52_; 
v_decide_52_ = l_List_decidableLex___redArg(v_inst_36_, v_h_37_, v_tail_44_, v_tail_46_);
if (v_decide_52_ == 0)
{
return v_decide_52_;
}
else
{
uint8_t v___x_53_; 
v___x_53_ = lean_unbox(v___x_49_);
return v___x_53_;
}
}
}
else
{
uint8_t v___x_54_; 
lean_dec(v_tail_46_);
lean_dec(v_head_45_);
lean_dec(v_tail_44_);
lean_dec(v_head_43_);
lean_dec_ref(v_h_37_);
lean_dec_ref(v_inst_36_);
v___x_54_ = lean_unbox(v_decide_47_);
return v___x_54_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_decidableLex___redArg___boxed(lean_object* v_inst_55_, lean_object* v_h_56_, lean_object* v_x_57_, lean_object* v_x_58_){
_start:
{
uint8_t v_res_59_; lean_object* v_r_60_; 
v_res_59_ = l_List_decidableLex___redArg(v_inst_55_, v_h_56_, v_x_57_, v_x_58_);
v_r_60_ = lean_box(v_res_59_);
return v_r_60_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLex(lean_object* v_00_u03b1_61_, lean_object* v_inst_62_, lean_object* v_r_63_, lean_object* v_h_64_, lean_object* v_x_65_, lean_object* v_x_66_){
_start:
{
uint8_t v___x_67_; 
v___x_67_ = l_List_decidableLex___redArg(v_inst_62_, v_h_64_, v_x_65_, v_x_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_List_decidableLex___boxed(lean_object* v_00_u03b1_68_, lean_object* v_inst_69_, lean_object* v_r_70_, lean_object* v_h_71_, lean_object* v_x_72_, lean_object* v_x_73_){
_start:
{
uint8_t v_res_74_; lean_object* v_r_75_; 
v_res_74_ = l_List_decidableLex(v_00_u03b1_68_, v_inst_69_, v_r_70_, v_h_71_, v_x_72_, v_x_73_);
v_r_75_ = lean_box(v_res_74_);
return v_r_75_;
}
}
LEAN_EXPORT lean_object* l_List_instLT___redArg(){
_start:
{
lean_object* v___x_77_; 
v___x_77_ = lean_box(0);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_List_instLT___redArg___boxed(lean_object* v___dummy_78_){
_start:
{
lean_object* v_res_79_; 
v_res_79_ = l_List_instLT___redArg();
return v_res_79_;
}
}
LEAN_EXPORT lean_object* l_List_instLT(lean_object* v_00_u03b1_80_, lean_object* v_inst_81_){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = lean_box(0);
return v___x_82_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLT___redArg(lean_object* v_inst_83_, lean_object* v_inst_84_, lean_object* v_l_u2081_85_, lean_object* v_l_u2082_86_){
_start:
{
uint8_t v___x_87_; 
v___x_87_ = l_List_decidableLex___redArg(v_inst_83_, v_inst_84_, v_l_u2081_85_, v_l_u2082_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_List_decidableLT___redArg___boxed(lean_object* v_inst_88_, lean_object* v_inst_89_, lean_object* v_l_u2081_90_, lean_object* v_l_u2082_91_){
_start:
{
uint8_t v_res_92_; lean_object* v_r_93_; 
v_res_92_ = l_List_decidableLT___redArg(v_inst_88_, v_inst_89_, v_l_u2081_90_, v_l_u2082_91_);
v_r_93_ = lean_box(v_res_92_);
return v_r_93_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLT(lean_object* v_00_u03b1_94_, lean_object* v_inst_95_, lean_object* v_inst_96_, lean_object* v_inst_97_, lean_object* v_l_u2081_98_, lean_object* v_l_u2082_99_){
_start:
{
uint8_t v___x_100_; 
v___x_100_ = l_List_decidableLex___redArg(v_inst_95_, v_inst_97_, v_l_u2081_98_, v_l_u2082_99_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_List_decidableLT___boxed(lean_object* v_00_u03b1_101_, lean_object* v_inst_102_, lean_object* v_inst_103_, lean_object* v_inst_104_, lean_object* v_l_u2081_105_, lean_object* v_l_u2082_106_){
_start:
{
uint8_t v_res_107_; lean_object* v_r_108_; 
v_res_107_ = l_List_decidableLT(v_00_u03b1_101_, v_inst_102_, v_inst_103_, v_inst_104_, v_l_u2081_105_, v_l_u2082_106_);
v_r_108_ = lean_box(v_res_107_);
return v_r_108_;
}
}
LEAN_EXPORT lean_object* l_List_instLE___redArg(){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = lean_box(0);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_List_instLE___redArg___boxed(lean_object* v___dummy_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = l_List_instLE___redArg();
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_List_instLE(lean_object* v_00_u03b1_113_, lean_object* v_inst_114_){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = lean_box(0);
return v___x_115_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLE___redArg(lean_object* v_inst_116_, lean_object* v_inst_117_, lean_object* v_l_u2081_118_, lean_object* v_l_u2082_119_){
_start:
{
uint8_t v___x_120_; 
v___x_120_ = l_List_decidableLex___redArg(v_inst_116_, v_inst_117_, v_l_u2082_119_, v_l_u2081_118_);
if (v___x_120_ == 0)
{
uint8_t v___x_121_; 
v___x_121_ = 1;
return v___x_121_;
}
else
{
uint8_t v___x_122_; 
v___x_122_ = 0;
return v___x_122_;
}
}
}
LEAN_EXPORT lean_object* l_List_decidableLE___redArg___boxed(lean_object* v_inst_123_, lean_object* v_inst_124_, lean_object* v_l_u2081_125_, lean_object* v_l_u2082_126_){
_start:
{
uint8_t v_res_127_; lean_object* v_r_128_; 
v_res_127_ = l_List_decidableLE___redArg(v_inst_123_, v_inst_124_, v_l_u2081_125_, v_l_u2082_126_);
v_r_128_ = lean_box(v_res_127_);
return v_r_128_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLE(lean_object* v_00_u03b1_129_, lean_object* v_inst_130_, lean_object* v_inst_131_, lean_object* v_inst_132_, lean_object* v_l_u2081_133_, lean_object* v_l_u2082_134_){
_start:
{
uint8_t v___x_135_; 
v___x_135_ = l_List_decidableLE___redArg(v_inst_130_, v_inst_132_, v_l_u2081_133_, v_l_u2082_134_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_List_decidableLE___boxed(lean_object* v_00_u03b1_136_, lean_object* v_inst_137_, lean_object* v_inst_138_, lean_object* v_inst_139_, lean_object* v_l_u2081_140_, lean_object* v_l_u2082_141_){
_start:
{
uint8_t v_res_142_; lean_object* v_r_143_; 
v_res_142_ = l_List_decidableLE(v_00_u03b1_136_, v_inst_137_, v_inst_138_, v_inst_139_, v_l_u2081_140_, v_l_u2082_141_);
v_r_143_ = lean_box(v_res_142_);
return v_r_143_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__12(void){
_start:
{
lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_170_ = ((lean_object*)(l_List_lex___auto__1___closed__10));
v___x_171_ = l_Lean_mkAtom(v___x_170_);
return v___x_171_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__13(void){
_start:
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_172_ = lean_obj_once(&l_List_lex___auto__1___closed__12, &l_List_lex___auto__1___closed__12_once, _init_l_List_lex___auto__1___closed__12);
v___x_173_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_174_ = lean_array_push(v___x_173_, v___x_172_);
return v___x_174_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__20(void){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = ((lean_object*)(l_List_lex___auto__1___closed__19));
v___x_190_ = l_Lean_mkAtom(v___x_189_);
return v___x_190_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__21(void){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_191_ = lean_obj_once(&l_List_lex___auto__1___closed__20, &l_List_lex___auto__1___closed__20_once, _init_l_List_lex___auto__1___closed__20);
v___x_192_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_193_ = lean_array_push(v___x_192_, v___x_191_);
return v___x_193_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__27(void){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_207_ = ((lean_object*)(l_List_lex___auto__1___closed__26));
v___x_208_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_209_ = lean_array_push(v___x_208_, v___x_207_);
return v___x_209_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__28(void){
_start:
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_210_ = lean_obj_once(&l_List_lex___auto__1___closed__27, &l_List_lex___auto__1___closed__27_once, _init_l_List_lex___auto__1___closed__27);
v___x_211_ = ((lean_object*)(l_List_lex___auto__1___closed__23));
v___x_212_ = lean_box(2);
v___x_213_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
lean_ctor_set(v___x_213_, 1, v___x_211_);
lean_ctor_set(v___x_213_, 2, v___x_210_);
return v___x_213_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__29(void){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_214_ = lean_obj_once(&l_List_lex___auto__1___closed__28, &l_List_lex___auto__1___closed__28_once, _init_l_List_lex___auto__1___closed__28);
v___x_215_ = lean_obj_once(&l_List_lex___auto__1___closed__21, &l_List_lex___auto__1___closed__21_once, _init_l_List_lex___auto__1___closed__21);
v___x_216_ = lean_array_push(v___x_215_, v___x_214_);
return v___x_216_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__30(void){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_217_ = lean_obj_once(&l_List_lex___auto__1___closed__29, &l_List_lex___auto__1___closed__29_once, _init_l_List_lex___auto__1___closed__29);
v___x_218_ = ((lean_object*)(l_List_lex___auto__1___closed__18));
v___x_219_ = lean_box(2);
v___x_220_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_220_, 0, v___x_219_);
lean_ctor_set(v___x_220_, 1, v___x_218_);
lean_ctor_set(v___x_220_, 2, v___x_217_);
return v___x_220_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__31(void){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_221_ = lean_obj_once(&l_List_lex___auto__1___closed__30, &l_List_lex___auto__1___closed__30_once, _init_l_List_lex___auto__1___closed__30);
v___x_222_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_223_ = lean_array_push(v___x_222_, v___x_221_);
return v___x_223_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__37(void){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_234_ = ((lean_object*)(l_List_lex___auto__1___closed__36));
v___x_235_ = l_Lean_mkAtom(v___x_234_);
return v___x_235_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__38(void){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_236_ = lean_obj_once(&l_List_lex___auto__1___closed__37, &l_List_lex___auto__1___closed__37_once, _init_l_List_lex___auto__1___closed__37);
v___x_237_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_238_ = lean_array_push(v___x_237_, v___x_236_);
return v___x_238_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__39(void){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_239_ = lean_obj_once(&l_List_lex___auto__1___closed__28, &l_List_lex___auto__1___closed__28_once, _init_l_List_lex___auto__1___closed__28);
v___x_240_ = lean_obj_once(&l_List_lex___auto__1___closed__38, &l_List_lex___auto__1___closed__38_once, _init_l_List_lex___auto__1___closed__38);
v___x_241_ = lean_array_push(v___x_240_, v___x_239_);
return v___x_241_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__40(void){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_242_ = lean_obj_once(&l_List_lex___auto__1___closed__39, &l_List_lex___auto__1___closed__39_once, _init_l_List_lex___auto__1___closed__39);
v___x_243_ = ((lean_object*)(l_List_lex___auto__1___closed__35));
v___x_244_ = lean_box(2);
v___x_245_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
lean_ctor_set(v___x_245_, 1, v___x_243_);
lean_ctor_set(v___x_245_, 2, v___x_242_);
return v___x_245_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__41(void){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_246_ = lean_obj_once(&l_List_lex___auto__1___closed__40, &l_List_lex___auto__1___closed__40_once, _init_l_List_lex___auto__1___closed__40);
v___x_247_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_248_ = lean_array_push(v___x_247_, v___x_246_);
return v___x_248_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__43(void){
_start:
{
lean_object* v___x_250_; lean_object* v___x_251_; 
v___x_250_ = ((lean_object*)(l_List_lex___auto__1___closed__42));
v___x_251_ = l_Lean_mkAtom(v___x_250_);
return v___x_251_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__44(void){
_start:
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_252_ = lean_obj_once(&l_List_lex___auto__1___closed__43, &l_List_lex___auto__1___closed__43_once, _init_l_List_lex___auto__1___closed__43);
v___x_253_ = lean_obj_once(&l_List_lex___auto__1___closed__41, &l_List_lex___auto__1___closed__41_once, _init_l_List_lex___auto__1___closed__41);
v___x_254_ = lean_array_push(v___x_253_, v___x_252_);
return v___x_254_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__45(void){
_start:
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_255_ = lean_obj_once(&l_List_lex___auto__1___closed__40, &l_List_lex___auto__1___closed__40_once, _init_l_List_lex___auto__1___closed__40);
v___x_256_ = lean_obj_once(&l_List_lex___auto__1___closed__44, &l_List_lex___auto__1___closed__44_once, _init_l_List_lex___auto__1___closed__44);
v___x_257_ = lean_array_push(v___x_256_, v___x_255_);
return v___x_257_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__46(void){
_start:
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
v___x_258_ = lean_obj_once(&l_List_lex___auto__1___closed__45, &l_List_lex___auto__1___closed__45_once, _init_l_List_lex___auto__1___closed__45);
v___x_259_ = ((lean_object*)(l_List_lex___auto__1___closed__33));
v___x_260_ = lean_box(2);
v___x_261_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_261_, 0, v___x_260_);
lean_ctor_set(v___x_261_, 1, v___x_259_);
lean_ctor_set(v___x_261_, 2, v___x_258_);
return v___x_261_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__47(void){
_start:
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
v___x_262_ = lean_obj_once(&l_List_lex___auto__1___closed__46, &l_List_lex___auto__1___closed__46_once, _init_l_List_lex___auto__1___closed__46);
v___x_263_ = lean_obj_once(&l_List_lex___auto__1___closed__31, &l_List_lex___auto__1___closed__31_once, _init_l_List_lex___auto__1___closed__31);
v___x_264_ = lean_array_push(v___x_263_, v___x_262_);
return v___x_264_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__49(void){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_266_ = ((lean_object*)(l_List_lex___auto__1___closed__48));
v___x_267_ = l_Lean_mkAtom(v___x_266_);
return v___x_267_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__50(void){
_start:
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_268_ = lean_obj_once(&l_List_lex___auto__1___closed__49, &l_List_lex___auto__1___closed__49_once, _init_l_List_lex___auto__1___closed__49);
v___x_269_ = lean_obj_once(&l_List_lex___auto__1___closed__47, &l_List_lex___auto__1___closed__47_once, _init_l_List_lex___auto__1___closed__47);
v___x_270_ = lean_array_push(v___x_269_, v___x_268_);
return v___x_270_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__51(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_271_ = lean_obj_once(&l_List_lex___auto__1___closed__50, &l_List_lex___auto__1___closed__50_once, _init_l_List_lex___auto__1___closed__50);
v___x_272_ = ((lean_object*)(l_List_lex___auto__1___closed__16));
v___x_273_ = lean_box(2);
v___x_274_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_274_, 0, v___x_273_);
lean_ctor_set(v___x_274_, 1, v___x_272_);
lean_ctor_set(v___x_274_, 2, v___x_271_);
return v___x_274_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__52(void){
_start:
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_275_ = lean_obj_once(&l_List_lex___auto__1___closed__51, &l_List_lex___auto__1___closed__51_once, _init_l_List_lex___auto__1___closed__51);
v___x_276_ = lean_obj_once(&l_List_lex___auto__1___closed__13, &l_List_lex___auto__1___closed__13_once, _init_l_List_lex___auto__1___closed__13);
v___x_277_ = lean_array_push(v___x_276_, v___x_275_);
return v___x_277_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__53(void){
_start:
{
lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_278_ = lean_obj_once(&l_List_lex___auto__1___closed__52, &l_List_lex___auto__1___closed__52_once, _init_l_List_lex___auto__1___closed__52);
v___x_279_ = ((lean_object*)(l_List_lex___auto__1___closed__11));
v___x_280_ = lean_box(2);
v___x_281_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
lean_ctor_set(v___x_281_, 1, v___x_279_);
lean_ctor_set(v___x_281_, 2, v___x_278_);
return v___x_281_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__54(void){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_282_ = lean_obj_once(&l_List_lex___auto__1___closed__53, &l_List_lex___auto__1___closed__53_once, _init_l_List_lex___auto__1___closed__53);
v___x_283_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_284_ = lean_array_push(v___x_283_, v___x_282_);
return v___x_284_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__55(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_285_ = lean_obj_once(&l_List_lex___auto__1___closed__54, &l_List_lex___auto__1___closed__54_once, _init_l_List_lex___auto__1___closed__54);
v___x_286_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_287_ = lean_box(2);
v___x_288_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
lean_ctor_set(v___x_288_, 1, v___x_286_);
lean_ctor_set(v___x_288_, 2, v___x_285_);
return v___x_288_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__56(void){
_start:
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_289_ = lean_obj_once(&l_List_lex___auto__1___closed__55, &l_List_lex___auto__1___closed__55_once, _init_l_List_lex___auto__1___closed__55);
v___x_290_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_291_ = lean_array_push(v___x_290_, v___x_289_);
return v___x_291_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__57(void){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_292_ = lean_obj_once(&l_List_lex___auto__1___closed__56, &l_List_lex___auto__1___closed__56_once, _init_l_List_lex___auto__1___closed__56);
v___x_293_ = ((lean_object*)(l_List_lex___auto__1___closed__7));
v___x_294_ = lean_box(2);
v___x_295_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
lean_ctor_set(v___x_295_, 1, v___x_293_);
lean_ctor_set(v___x_295_, 2, v___x_292_);
return v___x_295_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__58(void){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_296_ = lean_obj_once(&l_List_lex___auto__1___closed__57, &l_List_lex___auto__1___closed__57_once, _init_l_List_lex___auto__1___closed__57);
v___x_297_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_298_ = lean_array_push(v___x_297_, v___x_296_);
return v___x_298_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__59(void){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_299_ = lean_obj_once(&l_List_lex___auto__1___closed__58, &l_List_lex___auto__1___closed__58_once, _init_l_List_lex___auto__1___closed__58);
v___x_300_ = ((lean_object*)(l_List_lex___auto__1___closed__4));
v___x_301_ = lean_box(2);
v___x_302_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_302_, 0, v___x_301_);
lean_ctor_set(v___x_302_, 1, v___x_300_);
lean_ctor_set(v___x_302_, 2, v___x_299_);
return v___x_302_;
}
}
static lean_object* _init_l_List_lex___auto__1(void){
_start:
{
lean_object* v___x_303_; 
v___x_303_ = lean_obj_once(&l_List_lex___auto__1___closed__59, &l_List_lex___auto__1___closed__59_once, _init_l_List_lex___auto__1___closed__59);
return v___x_303_;
}
}
LEAN_EXPORT uint8_t l_List_lex___redArg(lean_object* v_inst_304_, lean_object* v_l_u2081_305_, lean_object* v_l_u2082_306_, lean_object* v_lt_307_){
_start:
{
if (lean_obj_tag(v_l_u2081_305_) == 0)
{
lean_dec_ref(v_lt_307_);
lean_dec_ref(v_inst_304_);
if (lean_obj_tag(v_l_u2082_306_) == 0)
{
uint8_t v___x_308_; 
v___x_308_ = 0;
return v___x_308_;
}
else
{
uint8_t v___x_309_; 
lean_dec_ref_known(v_l_u2082_306_, 2);
v___x_309_ = 1;
return v___x_309_;
}
}
else
{
if (lean_obj_tag(v_l_u2082_306_) == 0)
{
uint8_t v___x_310_; 
lean_dec_ref_known(v_l_u2081_305_, 2);
lean_dec_ref(v_lt_307_);
lean_dec_ref(v_inst_304_);
v___x_310_ = 0;
return v___x_310_;
}
else
{
lean_object* v_head_311_; lean_object* v_tail_312_; lean_object* v_head_313_; lean_object* v_tail_314_; lean_object* v___x_315_; uint8_t v___x_316_; 
v_head_311_ = lean_ctor_get(v_l_u2081_305_, 0);
lean_inc_n(v_head_311_, 2);
v_tail_312_ = lean_ctor_get(v_l_u2081_305_, 1);
lean_inc(v_tail_312_);
lean_dec_ref_known(v_l_u2081_305_, 2);
v_head_313_ = lean_ctor_get(v_l_u2082_306_, 0);
lean_inc_n(v_head_313_, 2);
v_tail_314_ = lean_ctor_get(v_l_u2082_306_, 1);
lean_inc(v_tail_314_);
lean_dec_ref_known(v_l_u2082_306_, 2);
lean_inc_ref(v_lt_307_);
v___x_315_ = lean_apply_2(v_lt_307_, v_head_311_, v_head_313_);
v___x_316_ = lean_unbox(v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; uint8_t v___x_318_; 
lean_inc_ref(v_inst_304_);
v___x_317_ = lean_apply_2(v_inst_304_, v_head_311_, v_head_313_);
v___x_318_ = lean_unbox(v___x_317_);
if (v___x_318_ == 0)
{
uint8_t v___x_319_; 
lean_dec(v_tail_314_);
lean_dec(v_tail_312_);
lean_dec_ref(v_lt_307_);
lean_dec_ref(v_inst_304_);
v___x_319_ = lean_unbox(v___x_317_);
return v___x_319_;
}
else
{
v_l_u2081_305_ = v_tail_312_;
v_l_u2082_306_ = v_tail_314_;
goto _start;
}
}
else
{
uint8_t v___x_321_; 
lean_dec(v_tail_314_);
lean_dec(v_head_313_);
lean_dec(v_tail_312_);
lean_dec(v_head_311_);
lean_dec_ref(v_lt_307_);
lean_dec_ref(v_inst_304_);
v___x_321_ = lean_unbox(v___x_315_);
return v___x_321_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_lex___redArg___boxed(lean_object* v_inst_322_, lean_object* v_l_u2081_323_, lean_object* v_l_u2082_324_, lean_object* v_lt_325_){
_start:
{
uint8_t v_res_326_; lean_object* v_r_327_; 
v_res_326_ = l_List_lex___redArg(v_inst_322_, v_l_u2081_323_, v_l_u2082_324_, v_lt_325_);
v_r_327_ = lean_box(v_res_326_);
return v_r_327_;
}
}
LEAN_EXPORT uint8_t l_List_lex(lean_object* v_00_u03b1_328_, lean_object* v_inst_329_, lean_object* v_l_u2081_330_, lean_object* v_l_u2082_331_, lean_object* v_lt_332_){
_start:
{
uint8_t v___x_333_; 
v___x_333_ = l_List_lex___redArg(v_inst_329_, v_l_u2081_330_, v_l_u2082_331_, v_lt_332_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_List_lex___boxed(lean_object* v_00_u03b1_334_, lean_object* v_inst_335_, lean_object* v_l_u2081_336_, lean_object* v_l_u2082_337_, lean_object* v_lt_338_){
_start:
{
uint8_t v_res_339_; lean_object* v_r_340_; 
v_res_339_ = l_List_lex(v_00_u03b1_334_, v_inst_335_, v_l_u2081_336_, v_l_u2082_337_, v_lt_338_);
v_r_340_ = lean_box(v_res_339_);
return v_r_340_;
}
}
LEAN_EXPORT lean_object* l_List_getLast___redArg(lean_object* v_x_341_){
_start:
{
lean_object* v_tail_342_; 
v_tail_342_ = lean_ctor_get(v_x_341_, 1);
if (lean_obj_tag(v_tail_342_) == 0)
{
lean_object* v_head_343_; 
v_head_343_ = lean_ctor_get(v_x_341_, 0);
lean_inc(v_head_343_);
return v_head_343_;
}
else
{
v_x_341_ = v_tail_342_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_getLast___redArg___boxed(lean_object* v_x_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l_List_getLast___redArg(v_x_345_);
lean_dec(v_x_345_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_List_getLast(lean_object* v_00_u03b1_347_, lean_object* v_x_348_, lean_object* v_x_349_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = l_List_getLast___redArg(v_x_348_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_List_getLast___boxed(lean_object* v_00_u03b1_351_, lean_object* v_x_352_, lean_object* v_x_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l_List_getLast(v_00_u03b1_351_, v_x_352_, v_x_353_);
lean_dec(v_x_352_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l_List_getLast_x3f___redArg(lean_object* v_x_355_){
_start:
{
if (lean_obj_tag(v_x_355_) == 0)
{
lean_object* v___x_356_; 
v___x_356_ = lean_box(0);
return v___x_356_;
}
else
{
lean_object* v___x_357_; lean_object* v___x_358_; 
v___x_357_ = l_List_getLast___redArg(v_x_355_);
v___x_358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
return v___x_358_;
}
}
}
LEAN_EXPORT lean_object* l_List_getLast_x3f___redArg___boxed(lean_object* v_x_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l_List_getLast_x3f___redArg(v_x_359_);
lean_dec(v_x_359_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_List_getLast_x3f(lean_object* v_00_u03b1_361_, lean_object* v_x_362_){
_start:
{
lean_object* v___x_363_; 
v___x_363_ = l_List_getLast_x3f___redArg(v_x_362_);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l_List_getLast_x3f___boxed(lean_object* v_00_u03b1_364_, lean_object* v_x_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_List_getLast_x3f(v_00_u03b1_364_, v_x_365_);
lean_dec(v_x_365_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l_List_getLastD___redArg(lean_object* v_x_367_, lean_object* v_x_368_){
_start:
{
if (lean_obj_tag(v_x_367_) == 0)
{
lean_inc(v_x_368_);
return v_x_368_;
}
else
{
lean_object* v___x_369_; 
v___x_369_ = l_List_getLast___redArg(v_x_367_);
return v___x_369_;
}
}
}
LEAN_EXPORT lean_object* l_List_getLastD___redArg___boxed(lean_object* v_x_370_, lean_object* v_x_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_List_getLastD___redArg(v_x_370_, v_x_371_);
lean_dec(v_x_371_);
lean_dec(v_x_370_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_List_getLastD(lean_object* v_00_u03b1_373_, lean_object* v_x_374_, lean_object* v_x_375_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = l_List_getLastD___redArg(v_x_374_, v_x_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_List_getLastD___boxed(lean_object* v_00_u03b1_377_, lean_object* v_x_378_, lean_object* v_x_379_){
_start:
{
lean_object* v_res_380_; 
v_res_380_ = l_List_getLastD(v_00_u03b1_377_, v_x_378_, v_x_379_);
lean_dec(v_x_379_);
lean_dec(v_x_378_);
return v_res_380_;
}
}
LEAN_EXPORT lean_object* l_List_head___redArg(lean_object* v_x_381_){
_start:
{
lean_object* v_head_382_; 
v_head_382_ = lean_ctor_get(v_x_381_, 0);
lean_inc(v_head_382_);
return v_head_382_;
}
}
LEAN_EXPORT lean_object* l_List_head___redArg___boxed(lean_object* v_x_383_){
_start:
{
lean_object* v_res_384_; 
v_res_384_ = l_List_head___redArg(v_x_383_);
lean_dec(v_x_383_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l_List_head(lean_object* v_00_u03b1_385_, lean_object* v_x_386_, lean_object* v_x_387_){
_start:
{
lean_object* v_head_388_; 
v_head_388_ = lean_ctor_get(v_x_386_, 0);
lean_inc(v_head_388_);
return v_head_388_;
}
}
LEAN_EXPORT lean_object* l_List_head___boxed(lean_object* v_00_u03b1_389_, lean_object* v_x_390_, lean_object* v_x_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = l_List_head(v_00_u03b1_389_, v_x_390_, v_x_391_);
lean_dec(v_x_390_);
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l_List_head_x3f___redArg(lean_object* v_x_393_){
_start:
{
if (lean_obj_tag(v_x_393_) == 0)
{
lean_object* v___x_394_; 
v___x_394_ = lean_box(0);
return v___x_394_;
}
else
{
lean_object* v_head_395_; lean_object* v___x_396_; 
v_head_395_ = lean_ctor_get(v_x_393_, 0);
lean_inc(v_head_395_);
v___x_396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_396_, 0, v_head_395_);
return v___x_396_;
}
}
}
LEAN_EXPORT lean_object* l_List_head_x3f___redArg___boxed(lean_object* v_x_397_){
_start:
{
lean_object* v_res_398_; 
v_res_398_ = l_List_head_x3f___redArg(v_x_397_);
lean_dec(v_x_397_);
return v_res_398_;
}
}
LEAN_EXPORT lean_object* l_List_head_x3f(lean_object* v_00_u03b1_399_, lean_object* v_x_400_){
_start:
{
lean_object* v___x_401_; 
v___x_401_ = l_List_head_x3f___redArg(v_x_400_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l_List_head_x3f___boxed(lean_object* v_00_u03b1_402_, lean_object* v_x_403_){
_start:
{
lean_object* v_res_404_; 
v_res_404_ = l_List_head_x3f(v_00_u03b1_402_, v_x_403_);
lean_dec(v_x_403_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l_List_headD___redArg(lean_object* v_x_405_, lean_object* v_x_406_){
_start:
{
if (lean_obj_tag(v_x_405_) == 0)
{
lean_inc(v_x_406_);
return v_x_406_;
}
else
{
lean_object* v_head_407_; 
v_head_407_ = lean_ctor_get(v_x_405_, 0);
lean_inc(v_head_407_);
return v_head_407_;
}
}
}
LEAN_EXPORT lean_object* l_List_headD___redArg___boxed(lean_object* v_x_408_, lean_object* v_x_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l_List_headD___redArg(v_x_408_, v_x_409_);
lean_dec(v_x_409_);
lean_dec(v_x_408_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l_List_headD(lean_object* v_00_u03b1_411_, lean_object* v_x_412_, lean_object* v_x_413_){
_start:
{
if (lean_obj_tag(v_x_412_) == 0)
{
lean_inc(v_x_413_);
return v_x_413_;
}
else
{
lean_object* v_head_414_; 
v_head_414_ = lean_ctor_get(v_x_412_, 0);
lean_inc(v_head_414_);
return v_head_414_;
}
}
}
LEAN_EXPORT lean_object* l_List_headD___boxed(lean_object* v_00_u03b1_415_, lean_object* v_x_416_, lean_object* v_x_417_){
_start:
{
lean_object* v_res_418_; 
v_res_418_ = l_List_headD(v_00_u03b1_415_, v_x_416_, v_x_417_);
lean_dec(v_x_417_);
lean_dec(v_x_416_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_List_tail___redArg(lean_object* v_x_419_){
_start:
{
if (lean_obj_tag(v_x_419_) == 0)
{
return v_x_419_;
}
else
{
lean_object* v_tail_420_; 
v_tail_420_ = lean_ctor_get(v_x_419_, 1);
lean_inc(v_tail_420_);
return v_tail_420_;
}
}
}
LEAN_EXPORT lean_object* l_List_tail___redArg___boxed(lean_object* v_x_421_){
_start:
{
lean_object* v_res_422_; 
v_res_422_ = l_List_tail___redArg(v_x_421_);
lean_dec(v_x_421_);
return v_res_422_;
}
}
LEAN_EXPORT lean_object* l_List_tail(lean_object* v_00_u03b1_423_, lean_object* v_x_424_){
_start:
{
if (lean_obj_tag(v_x_424_) == 0)
{
return v_x_424_;
}
else
{
lean_object* v_tail_425_; 
v_tail_425_ = lean_ctor_get(v_x_424_, 1);
lean_inc(v_tail_425_);
return v_tail_425_;
}
}
}
LEAN_EXPORT lean_object* l_List_tail___boxed(lean_object* v_00_u03b1_426_, lean_object* v_x_427_){
_start:
{
lean_object* v_res_428_; 
v_res_428_ = l_List_tail(v_00_u03b1_426_, v_x_427_);
lean_dec(v_x_427_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l_List_tail_x3f___redArg(lean_object* v_x_429_){
_start:
{
if (lean_obj_tag(v_x_429_) == 0)
{
lean_object* v___x_430_; 
v___x_430_ = lean_box(0);
return v___x_430_;
}
else
{
lean_object* v_tail_431_; lean_object* v___x_432_; 
v_tail_431_ = lean_ctor_get(v_x_429_, 1);
lean_inc(v_tail_431_);
v___x_432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_432_, 0, v_tail_431_);
return v___x_432_;
}
}
}
LEAN_EXPORT lean_object* l_List_tail_x3f___redArg___boxed(lean_object* v_x_433_){
_start:
{
lean_object* v_res_434_; 
v_res_434_ = l_List_tail_x3f___redArg(v_x_433_);
lean_dec(v_x_433_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l_List_tail_x3f(lean_object* v_00_u03b1_435_, lean_object* v_x_436_){
_start:
{
lean_object* v___x_437_; 
v___x_437_ = l_List_tail_x3f___redArg(v_x_436_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_List_tail_x3f___boxed(lean_object* v_00_u03b1_438_, lean_object* v_x_439_){
_start:
{
lean_object* v_res_440_; 
v_res_440_ = l_List_tail_x3f(v_00_u03b1_438_, v_x_439_);
lean_dec(v_x_439_);
return v_res_440_;
}
}
LEAN_EXPORT lean_object* l_List_tailD___redArg(lean_object* v_l_441_, lean_object* v_fallback_442_){
_start:
{
if (lean_obj_tag(v_l_441_) == 0)
{
lean_inc(v_fallback_442_);
return v_fallback_442_;
}
else
{
lean_object* v_tail_443_; 
v_tail_443_ = lean_ctor_get(v_l_441_, 1);
lean_inc(v_tail_443_);
return v_tail_443_;
}
}
}
LEAN_EXPORT lean_object* l_List_tailD___redArg___boxed(lean_object* v_l_444_, lean_object* v_fallback_445_){
_start:
{
lean_object* v_res_446_; 
v_res_446_ = l_List_tailD___redArg(v_l_444_, v_fallback_445_);
lean_dec(v_fallback_445_);
lean_dec(v_l_444_);
return v_res_446_;
}
}
LEAN_EXPORT lean_object* l_List_tailD(lean_object* v_00_u03b1_447_, lean_object* v_l_448_, lean_object* v_fallback_449_){
_start:
{
if (lean_obj_tag(v_l_448_) == 0)
{
lean_inc(v_fallback_449_);
return v_fallback_449_;
}
else
{
lean_object* v_tail_450_; 
v_tail_450_ = lean_ctor_get(v_l_448_, 1);
lean_inc(v_tail_450_);
return v_tail_450_;
}
}
}
LEAN_EXPORT lean_object* l_List_tailD___boxed(lean_object* v_00_u03b1_451_, lean_object* v_l_452_, lean_object* v_fallback_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l_List_tailD(v_00_u03b1_451_, v_l_452_, v_fallback_453_);
lean_dec(v_fallback_453_);
lean_dec(v_l_452_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_List_reverseAux___redArg(lean_object* v_x_455_, lean_object* v_x_456_){
_start:
{
if (lean_obj_tag(v_x_455_) == 0)
{
return v_x_456_;
}
else
{
lean_object* v_head_457_; lean_object* v_tail_458_; lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_466_; 
v_head_457_ = lean_ctor_get(v_x_455_, 0);
v_tail_458_ = lean_ctor_get(v_x_455_, 1);
v_isSharedCheck_466_ = !lean_is_exclusive(v_x_455_);
if (v_isSharedCheck_466_ == 0)
{
v___x_460_ = v_x_455_;
v_isShared_461_ = v_isSharedCheck_466_;
goto v_resetjp_459_;
}
else
{
lean_inc(v_tail_458_);
lean_inc(v_head_457_);
lean_dec(v_x_455_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_466_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_463_; 
if (v_isShared_461_ == 0)
{
lean_ctor_set(v___x_460_, 1, v_x_456_);
v___x_463_ = v___x_460_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v_head_457_);
lean_ctor_set(v_reuseFailAlloc_465_, 1, v_x_456_);
v___x_463_ = v_reuseFailAlloc_465_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
v_x_455_ = v_tail_458_;
v_x_456_ = v___x_463_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_reverseAux(lean_object* v_00_u03b1_467_, lean_object* v_x_468_, lean_object* v_x_469_){
_start:
{
lean_object* v___x_470_; 
v___x_470_ = l_List_reverseAux___redArg(v_x_468_, v_x_469_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_List_reverse___redArg(lean_object* v_as_471_){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = lean_box(0);
v___x_473_ = l_List_reverseAux___redArg(v_as_471_, v___x_472_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l_List_reverse(lean_object* v_00_u03b1_474_, lean_object* v_as_475_){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = l_List_reverse___redArg(v_as_475_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_List_appendTR___redArg(lean_object* v_as_477_, lean_object* v_bs_478_){
_start:
{
lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_479_ = l_List_reverse___redArg(v_as_477_);
v___x_480_ = l_List_reverseAux___redArg(v___x_479_, v_bs_478_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_List_appendTR(lean_object* v_00_u03b1_481_, lean_object* v_as_482_, lean_object* v_bs_483_){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = l_List_appendTR___redArg(v_as_482_, v_bs_483_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_List_instAppend___redArg(){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = ((lean_object*)(l_List_instAppend___redArg___closed__0));
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_List_instAppend___redArg___boxed(lean_object* v___dummy_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_List_instAppend___redArg();
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_List_instAppend(lean_object* v_00_u03b1_490_){
_start:
{
lean_object* v___x_491_; 
v___x_491_ = ((lean_object*)(l_List_instAppend___redArg___closed__0));
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l_List_singleton___redArg(lean_object* v_a_492_){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_493_ = lean_box(0);
v___x_494_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_494_, 0, v_a_492_);
lean_ctor_set(v___x_494_, 1, v___x_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_List_singleton(lean_object* v_00_u03b1_495_, lean_object* v_a_496_){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_497_ = lean_box(0);
v___x_498_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_498_, 0, v_a_496_);
lean_ctor_set(v___x_498_, 1, v___x_497_);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___redArg(lean_object* v_f_499_, lean_object* v_a_500_, lean_object* v_a_501_){
_start:
{
if (lean_obj_tag(v_a_500_) == 0)
{
lean_object* v___x_502_; 
lean_dec(v_f_499_);
v___x_502_ = l_List_reverse___redArg(v_a_501_);
return v___x_502_;
}
else
{
lean_object* v_head_503_; lean_object* v_tail_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_513_; 
v_head_503_ = lean_ctor_get(v_a_500_, 0);
v_tail_504_ = lean_ctor_get(v_a_500_, 1);
v_isSharedCheck_513_ = !lean_is_exclusive(v_a_500_);
if (v_isSharedCheck_513_ == 0)
{
v___x_506_ = v_a_500_;
v_isShared_507_ = v_isSharedCheck_513_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_tail_504_);
lean_inc(v_head_503_);
lean_dec(v_a_500_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_513_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v___x_508_; lean_object* v___x_510_; 
lean_inc(v_f_499_);
v___x_508_ = lean_apply_1(v_f_499_, v_head_503_);
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 1, v_a_501_);
lean_ctor_set(v___x_506_, 0, v___x_508_);
v___x_510_ = v___x_506_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_512_, 1, v_a_501_);
v___x_510_ = v_reuseFailAlloc_512_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
v_a_500_ = v_tail_504_;
v_a_501_ = v___x_510_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop(lean_object* v_00_u03b1_514_, lean_object* v_00_u03b2_515_, lean_object* v_f_516_, lean_object* v_a_517_, lean_object* v_a_518_){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = l_List_mapTR_loop___redArg(v_f_516_, v_a_517_, v_a_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR___redArg(lean_object* v_f_520_, lean_object* v_as_521_){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_522_ = lean_box(0);
v___x_523_ = l_List_mapTR_loop___redArg(v_f_520_, v_as_521_, v___x_522_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR(lean_object* v_00_u03b1_524_, lean_object* v_00_u03b2_525_, lean_object* v_f_526_, lean_object* v_as_527_){
_start:
{
lean_object* v___x_528_; lean_object* v___x_529_; 
v___x_528_ = lean_box(0);
v___x_529_ = l_List_mapTR_loop___redArg(v_f_526_, v_as_527_, v___x_528_);
return v___x_529_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___redArg(lean_object* v_p_530_, lean_object* v_a_531_, lean_object* v_a_532_){
_start:
{
if (lean_obj_tag(v_a_531_) == 0)
{
lean_object* v___x_533_; 
lean_dec_ref(v_p_530_);
v___x_533_ = l_List_reverse___redArg(v_a_532_);
return v___x_533_;
}
else
{
lean_object* v_head_534_; lean_object* v_tail_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_546_; 
v_head_534_ = lean_ctor_get(v_a_531_, 0);
v_tail_535_ = lean_ctor_get(v_a_531_, 1);
v_isSharedCheck_546_ = !lean_is_exclusive(v_a_531_);
if (v_isSharedCheck_546_ == 0)
{
v___x_537_ = v_a_531_;
v_isShared_538_ = v_isSharedCheck_546_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_tail_535_);
lean_inc(v_head_534_);
lean_dec(v_a_531_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_546_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v___x_539_; uint8_t v___x_540_; 
lean_inc_ref(v_p_530_);
lean_inc(v_head_534_);
v___x_539_ = lean_apply_1(v_p_530_, v_head_534_);
v___x_540_ = lean_unbox(v___x_539_);
if (v___x_540_ == 0)
{
lean_del_object(v___x_537_);
lean_dec(v_head_534_);
v_a_531_ = v_tail_535_;
goto _start;
}
else
{
lean_object* v___x_543_; 
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 1, v_a_532_);
v___x_543_ = v___x_537_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v_head_534_);
lean_ctor_set(v_reuseFailAlloc_545_, 1, v_a_532_);
v___x_543_ = v_reuseFailAlloc_545_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
v_a_531_ = v_tail_535_;
v_a_532_ = v___x_543_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop(lean_object* v_00_u03b1_547_, lean_object* v_p_548_, lean_object* v_a_549_, lean_object* v_a_550_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = l_List_filterTR_loop___redArg(v_p_548_, v_a_549_, v_a_550_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR___redArg(lean_object* v_p_552_, lean_object* v_as_553_){
_start:
{
lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_554_ = lean_box(0);
v___x_555_ = l_List_filterTR_loop___redArg(v_p_552_, v_as_553_, v___x_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR(lean_object* v_00_u03b1_556_, lean_object* v_p_557_, lean_object* v_as_558_){
_start:
{
lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_559_ = lean_box(0);
v___x_560_ = l_List_filterTR_loop___redArg(v_p_557_, v_as_558_, v___x_559_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l_List_replicateTR_loop___redArg(lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_){
_start:
{
lean_object* v_zero_564_; uint8_t v_isZero_565_; 
v_zero_564_ = lean_unsigned_to_nat(0u);
v_isZero_565_ = lean_nat_dec_eq(v_a_562_, v_zero_564_);
if (v_isZero_565_ == 1)
{
lean_dec(v_a_562_);
lean_dec(v_a_561_);
return v_a_563_;
}
else
{
lean_object* v_one_566_; lean_object* v_n_567_; lean_object* v___x_568_; 
v_one_566_ = lean_unsigned_to_nat(1u);
v_n_567_ = lean_nat_sub(v_a_562_, v_one_566_);
lean_dec(v_a_562_);
lean_inc(v_a_561_);
v___x_568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_568_, 0, v_a_561_);
lean_ctor_set(v___x_568_, 1, v_a_563_);
v_a_562_ = v_n_567_;
v_a_563_ = v___x_568_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_replicateTR_loop(lean_object* v_00_u03b1_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_){
_start:
{
lean_object* v___x_574_; 
v___x_574_ = l_List_replicateTR_loop___redArg(v_a_571_, v_a_572_, v_a_573_);
return v___x_574_;
}
}
LEAN_EXPORT lean_object* l_List_replicateTR___redArg(lean_object* v_n_575_, lean_object* v_a_576_){
_start:
{
lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_577_ = lean_box(0);
v___x_578_ = l_List_replicateTR_loop___redArg(v_a_576_, v_n_575_, v___x_577_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_List_replicateTR(lean_object* v_00_u03b1_579_, lean_object* v_n_580_, lean_object* v_a_581_){
_start:
{
lean_object* v___x_582_; 
v___x_582_ = l_List_replicateTR___redArg(v_n_580_, v_a_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_List_leftpadTR___redArg(lean_object* v_n_583_, lean_object* v_a_584_, lean_object* v_l_585_){
_start:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_586_ = l_List_lengthTR___redArg(v_l_585_);
v___x_587_ = lean_nat_sub(v_n_583_, v___x_586_);
lean_dec(v___x_586_);
v___x_588_ = l_List_replicateTR_loop___redArg(v_a_584_, v___x_587_, v_l_585_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_List_leftpadTR___redArg___boxed(lean_object* v_n_589_, lean_object* v_a_590_, lean_object* v_l_591_){
_start:
{
lean_object* v_res_592_; 
v_res_592_ = l_List_leftpadTR___redArg(v_n_589_, v_a_590_, v_l_591_);
lean_dec(v_n_589_);
return v_res_592_;
}
}
LEAN_EXPORT lean_object* l_List_leftpadTR(lean_object* v_00_u03b1_593_, lean_object* v_n_594_, lean_object* v_a_595_, lean_object* v_l_596_){
_start:
{
lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_597_ = l_List_lengthTR___redArg(v_l_596_);
v___x_598_ = lean_nat_sub(v_n_594_, v___x_597_);
lean_dec(v___x_597_);
v___x_599_ = l_List_replicateTR_loop___redArg(v_a_595_, v___x_598_, v_l_596_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_List_leftpadTR___boxed(lean_object* v_00_u03b1_600_, lean_object* v_n_601_, lean_object* v_a_602_, lean_object* v_l_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l_List_leftpadTR(v_00_u03b1_600_, v_n_601_, v_a_602_, v_l_603_);
lean_dec(v_n_601_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l_List_rightpad___redArg(lean_object* v_n_605_, lean_object* v_a_606_, lean_object* v_l_607_){
_start:
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_608_ = l_List_lengthTR___redArg(v_l_607_);
v___x_609_ = lean_nat_sub(v_n_605_, v___x_608_);
lean_dec(v___x_608_);
v___x_610_ = l_List_replicateTR___redArg(v___x_609_, v_a_606_);
v___x_611_ = l_List_appendTR___redArg(v_l_607_, v___x_610_);
return v___x_611_;
}
}
LEAN_EXPORT lean_object* l_List_rightpad___redArg___boxed(lean_object* v_n_612_, lean_object* v_a_613_, lean_object* v_l_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l_List_rightpad___redArg(v_n_612_, v_a_613_, v_l_614_);
lean_dec(v_n_612_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l_List_rightpad(lean_object* v_00_u03b1_616_, lean_object* v_n_617_, lean_object* v_a_618_, lean_object* v_l_619_){
_start:
{
lean_object* v___x_620_; 
v___x_620_ = l_List_rightpad___redArg(v_n_617_, v_a_618_, v_l_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_List_rightpad___boxed(lean_object* v_00_u03b1_621_, lean_object* v_n_622_, lean_object* v_a_623_, lean_object* v_l_624_){
_start:
{
lean_object* v_res_625_; 
v_res_625_ = l_List_rightpad(v_00_u03b1_621_, v_n_622_, v_a_623_, v_l_624_);
lean_dec(v_n_622_);
return v_res_625_;
}
}
LEAN_EXPORT lean_object* l_List_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = lean_box(0);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l_List_instEmptyCollection___redArg___boxed(lean_object* v___dummy_628_){
_start:
{
lean_object* v_res_629_; 
v_res_629_ = l_List_instEmptyCollection___redArg();
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_List_instEmptyCollection(lean_object* v_00_u03b1_630_){
_start:
{
lean_object* v___x_631_; 
v___x_631_ = lean_box(0);
return v___x_631_;
}
}
LEAN_EXPORT uint8_t l_List_isEmpty___redArg(lean_object* v_x_632_){
_start:
{
if (lean_obj_tag(v_x_632_) == 0)
{
uint8_t v___x_633_; 
v___x_633_ = 1;
return v___x_633_;
}
else
{
uint8_t v___x_634_; 
v___x_634_ = 0;
return v___x_634_;
}
}
}
LEAN_EXPORT lean_object* l_List_isEmpty___redArg___boxed(lean_object* v_x_635_){
_start:
{
uint8_t v_res_636_; lean_object* v_r_637_; 
v_res_636_ = l_List_isEmpty___redArg(v_x_635_);
lean_dec(v_x_635_);
v_r_637_ = lean_box(v_res_636_);
return v_r_637_;
}
}
LEAN_EXPORT uint8_t l_List_isEmpty(lean_object* v_00_u03b1_638_, lean_object* v_x_639_){
_start:
{
uint8_t v___x_640_; 
v___x_640_ = l_List_isEmpty___redArg(v_x_639_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* l_List_isEmpty___boxed(lean_object* v_00_u03b1_641_, lean_object* v_x_642_){
_start:
{
uint8_t v_res_643_; lean_object* v_r_644_; 
v_res_643_ = l_List_isEmpty(v_00_u03b1_641_, v_x_642_);
lean_dec(v_x_642_);
v_r_644_ = lean_box(v_res_643_);
return v_r_644_;
}
}
LEAN_EXPORT uint8_t l_List_elem___redArg(lean_object* v_inst_645_, lean_object* v_a_646_, lean_object* v_x_647_){
_start:
{
if (lean_obj_tag(v_x_647_) == 0)
{
uint8_t v___x_648_; 
lean_dec(v_a_646_);
lean_dec_ref(v_inst_645_);
v___x_648_ = 0;
return v___x_648_;
}
else
{
lean_object* v_head_649_; lean_object* v_tail_650_; lean_object* v___x_651_; uint8_t v___x_652_; 
v_head_649_ = lean_ctor_get(v_x_647_, 0);
lean_inc(v_head_649_);
v_tail_650_ = lean_ctor_get(v_x_647_, 1);
lean_inc(v_tail_650_);
lean_dec_ref_known(v_x_647_, 2);
lean_inc_ref(v_inst_645_);
lean_inc(v_a_646_);
v___x_651_ = lean_apply_2(v_inst_645_, v_a_646_, v_head_649_);
v___x_652_ = lean_unbox(v___x_651_);
if (v___x_652_ == 0)
{
v_x_647_ = v_tail_650_;
goto _start;
}
else
{
uint8_t v___x_654_; 
lean_dec(v_tail_650_);
lean_dec(v_a_646_);
lean_dec_ref(v_inst_645_);
v___x_654_ = lean_unbox(v___x_651_);
return v___x_654_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___redArg___boxed(lean_object* v_inst_655_, lean_object* v_a_656_, lean_object* v_x_657_){
_start:
{
uint8_t v_res_658_; lean_object* v_r_659_; 
v_res_658_ = l_List_elem___redArg(v_inst_655_, v_a_656_, v_x_657_);
v_r_659_ = lean_box(v_res_658_);
return v_r_659_;
}
}
LEAN_EXPORT uint8_t l_List_elem(lean_object* v_00_u03b1_660_, lean_object* v_inst_661_, lean_object* v_a_662_, lean_object* v_x_663_){
_start:
{
uint8_t v___x_664_; 
v___x_664_ = l_List_elem___redArg(v_inst_661_, v_a_662_, v_x_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_List_elem___boxed(lean_object* v_00_u03b1_665_, lean_object* v_inst_666_, lean_object* v_a_667_, lean_object* v_x_668_){
_start:
{
uint8_t v_res_669_; lean_object* v_r_670_; 
v_res_669_ = l_List_elem(v_00_u03b1_665_, v_inst_666_, v_a_667_, v_x_668_);
v_r_670_ = lean_box(v_res_669_);
return v_r_670_;
}
}
LEAN_EXPORT uint8_t l_List_contains___redArg(lean_object* v_inst_671_, lean_object* v_as_672_, lean_object* v_a_673_){
_start:
{
uint8_t v___x_674_; 
v___x_674_ = l_List_elem___redArg(v_inst_671_, v_a_673_, v_as_672_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l_List_contains___redArg___boxed(lean_object* v_inst_675_, lean_object* v_as_676_, lean_object* v_a_677_){
_start:
{
uint8_t v_res_678_; lean_object* v_r_679_; 
v_res_678_ = l_List_contains___redArg(v_inst_675_, v_as_676_, v_a_677_);
v_r_679_ = lean_box(v_res_678_);
return v_r_679_;
}
}
LEAN_EXPORT uint8_t l_List_contains(lean_object* v_00_u03b1_680_, lean_object* v_inst_681_, lean_object* v_as_682_, lean_object* v_a_683_){
_start:
{
uint8_t v___x_684_; 
v___x_684_ = l_List_elem___redArg(v_inst_681_, v_a_683_, v_as_682_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_List_contains___boxed(lean_object* v_00_u03b1_685_, lean_object* v_inst_686_, lean_object* v_as_687_, lean_object* v_a_688_){
_start:
{
uint8_t v_res_689_; lean_object* v_r_690_; 
v_res_689_ = l_List_contains(v_00_u03b1_685_, v_inst_686_, v_as_687_, v_a_688_);
v_r_690_ = lean_box(v_res_689_);
return v_r_690_;
}
}
LEAN_EXPORT lean_object* l_List_instMembership___redArg(){
_start:
{
lean_object* v___x_692_; 
v___x_692_ = lean_box(0);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_List_instMembership___redArg___boxed(lean_object* v___dummy_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_List_instMembership___redArg();
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_List_instMembership(lean_object* v_00_u03b1_695_){
_start:
{
lean_object* v___x_696_; 
v___x_696_ = lean_box(0);
return v___x_696_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableMemOfLawfulBEq___redArg(lean_object* v_inst_697_, lean_object* v_a_698_, lean_object* v_as_699_){
_start:
{
uint8_t v___x_700_; 
v___x_700_ = l_List_elem___redArg(v_inst_697_, v_a_698_, v_as_699_);
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableMemOfLawfulBEq___redArg___boxed(lean_object* v_inst_701_, lean_object* v_a_702_, lean_object* v_as_703_){
_start:
{
uint8_t v_res_704_; lean_object* v_r_705_; 
v_res_704_ = l_List_instDecidableMemOfLawfulBEq___redArg(v_inst_701_, v_a_702_, v_as_703_);
v_r_705_ = lean_box(v_res_704_);
return v_r_705_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableMemOfLawfulBEq(lean_object* v_00_u03b1_706_, lean_object* v_inst_707_, lean_object* v_inst_708_, lean_object* v_a_709_, lean_object* v_as_710_){
_start:
{
uint8_t v___x_711_; 
v___x_711_ = l_List_elem___redArg(v_inst_707_, v_a_709_, v_as_710_);
return v___x_711_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableMemOfLawfulBEq___boxed(lean_object* v_00_u03b1_712_, lean_object* v_inst_713_, lean_object* v_inst_714_, lean_object* v_a_715_, lean_object* v_as_716_){
_start:
{
uint8_t v_res_717_; lean_object* v_r_718_; 
v_res_717_ = l_List_instDecidableMemOfLawfulBEq(v_00_u03b1_712_, v_inst_713_, v_inst_714_, v_a_715_, v_as_716_);
v_r_718_ = lean_box(v_res_717_);
return v_r_718_;
}
}
LEAN_EXPORT uint8_t l_List_decidableBEx___redArg(lean_object* v_inst_719_, lean_object* v_x_720_){
_start:
{
if (lean_obj_tag(v_x_720_) == 0)
{
uint8_t v___x_721_; 
lean_dec_ref(v_inst_719_);
v___x_721_ = 0;
return v___x_721_;
}
else
{
lean_object* v_head_722_; lean_object* v_tail_723_; lean_object* v___x_724_; uint8_t v___x_725_; 
v_head_722_ = lean_ctor_get(v_x_720_, 0);
lean_inc(v_head_722_);
v_tail_723_ = lean_ctor_get(v_x_720_, 1);
lean_inc(v_tail_723_);
lean_dec_ref_known(v_x_720_, 2);
lean_inc_ref(v_inst_719_);
v___x_724_ = lean_apply_1(v_inst_719_, v_head_722_);
v___x_725_ = lean_unbox(v___x_724_);
if (v___x_725_ == 0)
{
uint8_t v_decide_726_; 
v_decide_726_ = l_List_decidableBEx___redArg(v_inst_719_, v_tail_723_);
if (v_decide_726_ == 0)
{
uint8_t v___x_727_; 
v___x_727_ = lean_unbox(v___x_724_);
return v___x_727_;
}
else
{
return v_decide_726_;
}
}
else
{
uint8_t v___x_728_; 
lean_dec(v_tail_723_);
lean_dec_ref(v_inst_719_);
v___x_728_ = lean_unbox(v___x_724_);
return v___x_728_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_decidableBEx___redArg___boxed(lean_object* v_inst_729_, lean_object* v_x_730_){
_start:
{
uint8_t v_res_731_; lean_object* v_r_732_; 
v_res_731_ = l_List_decidableBEx___redArg(v_inst_729_, v_x_730_);
v_r_732_ = lean_box(v_res_731_);
return v_r_732_;
}
}
LEAN_EXPORT uint8_t l_List_decidableBEx(lean_object* v_00_u03b1_733_, lean_object* v_p_734_, lean_object* v_inst_735_, lean_object* v_x_736_){
_start:
{
uint8_t v___x_737_; 
v___x_737_ = l_List_decidableBEx___redArg(v_inst_735_, v_x_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_List_decidableBEx___boxed(lean_object* v_00_u03b1_738_, lean_object* v_p_739_, lean_object* v_inst_740_, lean_object* v_x_741_){
_start:
{
uint8_t v_res_742_; lean_object* v_r_743_; 
v_res_742_ = l_List_decidableBEx(v_00_u03b1_738_, v_p_739_, v_inst_740_, v_x_741_);
v_r_743_ = lean_box(v_res_742_);
return v_r_743_;
}
}
LEAN_EXPORT uint8_t l_List_decidableBAll___redArg(lean_object* v_inst_744_, lean_object* v_x_745_){
_start:
{
if (lean_obj_tag(v_x_745_) == 0)
{
uint8_t v___x_746_; 
lean_dec_ref(v_inst_744_);
v___x_746_ = 1;
return v___x_746_;
}
else
{
lean_object* v_head_747_; lean_object* v_tail_748_; lean_object* v___x_749_; uint8_t v___x_750_; 
v_head_747_ = lean_ctor_get(v_x_745_, 0);
lean_inc(v_head_747_);
v_tail_748_ = lean_ctor_get(v_x_745_, 1);
lean_inc(v_tail_748_);
lean_dec_ref_known(v_x_745_, 2);
lean_inc_ref(v_inst_744_);
v___x_749_ = lean_apply_1(v_inst_744_, v_head_747_);
v___x_750_ = lean_unbox(v___x_749_);
if (v___x_750_ == 0)
{
uint8_t v___x_751_; 
lean_dec(v_tail_748_);
lean_dec_ref(v_inst_744_);
v___x_751_ = lean_unbox(v___x_749_);
return v___x_751_;
}
else
{
uint8_t v_decide_752_; 
v_decide_752_ = l_List_decidableBAll___redArg(v_inst_744_, v_tail_748_);
if (v_decide_752_ == 0)
{
return v_decide_752_;
}
else
{
uint8_t v___x_753_; 
v___x_753_ = lean_unbox(v___x_749_);
return v___x_753_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_decidableBAll___redArg___boxed(lean_object* v_inst_754_, lean_object* v_x_755_){
_start:
{
uint8_t v_res_756_; lean_object* v_r_757_; 
v_res_756_ = l_List_decidableBAll___redArg(v_inst_754_, v_x_755_);
v_r_757_ = lean_box(v_res_756_);
return v_r_757_;
}
}
LEAN_EXPORT uint8_t l_List_decidableBAll(lean_object* v_00_u03b1_758_, lean_object* v_p_759_, lean_object* v_inst_760_, lean_object* v_x_761_){
_start:
{
uint8_t v___x_762_; 
v___x_762_ = l_List_decidableBAll___redArg(v_inst_760_, v_x_761_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_List_decidableBAll___boxed(lean_object* v_00_u03b1_763_, lean_object* v_p_764_, lean_object* v_inst_765_, lean_object* v_x_766_){
_start:
{
uint8_t v_res_767_; lean_object* v_r_768_; 
v_res_767_ = l_List_decidableBAll(v_00_u03b1_763_, v_p_764_, v_inst_765_, v_x_766_);
v_r_768_ = lean_box(v_res_767_);
return v_r_768_;
}
}
LEAN_EXPORT lean_object* l_List_drop___redArg(lean_object* v_x_769_, lean_object* v_x_770_){
_start:
{
lean_object* v_zero_771_; uint8_t v_isZero_772_; 
v_zero_771_ = lean_unsigned_to_nat(0u);
v_isZero_772_ = lean_nat_dec_eq(v_x_769_, v_zero_771_);
if (v_isZero_772_ == 1)
{
lean_dec(v_x_769_);
lean_inc(v_x_770_);
return v_x_770_;
}
else
{
if (lean_obj_tag(v_x_770_) == 0)
{
lean_dec(v_x_769_);
return v_x_770_;
}
else
{
lean_object* v_tail_773_; lean_object* v_one_774_; lean_object* v_n_775_; 
v_tail_773_ = lean_ctor_get(v_x_770_, 1);
v_one_774_ = lean_unsigned_to_nat(1u);
v_n_775_ = lean_nat_sub(v_x_769_, v_one_774_);
lean_dec(v_x_769_);
v_x_769_ = v_n_775_;
v_x_770_ = v_tail_773_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_drop___redArg___boxed(lean_object* v_x_777_, lean_object* v_x_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l_List_drop___redArg(v_x_777_, v_x_778_);
lean_dec(v_x_778_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_List_drop(lean_object* v_00_u03b1_780_, lean_object* v_x_781_, lean_object* v_x_782_){
_start:
{
lean_object* v___x_783_; 
v___x_783_ = l_List_drop___redArg(v_x_781_, v_x_782_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l_List_drop___boxed(lean_object* v_00_u03b1_784_, lean_object* v_x_785_, lean_object* v_x_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_List_drop(v_00_u03b1_784_, v_x_785_, v_x_786_);
lean_dec(v_x_786_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l_List_dropWhile___redArg(lean_object* v_p_788_, lean_object* v_x_789_){
_start:
{
if (lean_obj_tag(v_x_789_) == 0)
{
lean_dec_ref(v_p_788_);
return v_x_789_;
}
else
{
lean_object* v_head_790_; lean_object* v_tail_791_; lean_object* v___x_792_; uint8_t v___x_793_; 
v_head_790_ = lean_ctor_get(v_x_789_, 0);
v_tail_791_ = lean_ctor_get(v_x_789_, 1);
lean_inc_ref(v_p_788_);
lean_inc(v_head_790_);
v___x_792_ = lean_apply_1(v_p_788_, v_head_790_);
v___x_793_ = lean_unbox(v___x_792_);
if (v___x_793_ == 0)
{
lean_dec_ref(v_p_788_);
return v_x_789_;
}
else
{
lean_inc(v_tail_791_);
lean_dec_ref_known(v_x_789_, 2);
v_x_789_ = v_tail_791_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_dropWhile(lean_object* v_00_u03b1_795_, lean_object* v_p_796_, lean_object* v_x_797_){
_start:
{
lean_object* v___x_798_; 
v___x_798_ = l_List_dropWhile___redArg(v_p_796_, v_x_797_);
return v___x_798_;
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___redArg(lean_object* v_p_799_, lean_object* v_a_800_, lean_object* v_a_801_){
_start:
{
if (lean_obj_tag(v_a_800_) == 0)
{
lean_object* v_fst_802_; lean_object* v_snd_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_812_; 
lean_dec_ref(v_p_799_);
v_fst_802_ = lean_ctor_get(v_a_801_, 0);
v_snd_803_ = lean_ctor_get(v_a_801_, 1);
v_isSharedCheck_812_ = !lean_is_exclusive(v_a_801_);
if (v_isSharedCheck_812_ == 0)
{
v___x_805_ = v_a_801_;
v_isShared_806_ = v_isSharedCheck_812_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_snd_803_);
lean_inc(v_fst_802_);
lean_dec(v_a_801_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_812_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_810_; 
v___x_807_ = l_List_reverse___redArg(v_fst_802_);
v___x_808_ = l_List_reverse___redArg(v_snd_803_);
if (v_isShared_806_ == 0)
{
lean_ctor_set(v___x_805_, 1, v___x_808_);
lean_ctor_set(v___x_805_, 0, v___x_807_);
v___x_810_ = v___x_805_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v___x_807_);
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
else
{
lean_object* v_head_813_; lean_object* v_tail_814_; lean_object* v___x_816_; uint8_t v_isShared_817_; uint8_t v_isSharedCheck_840_; 
v_head_813_ = lean_ctor_get(v_a_800_, 0);
v_tail_814_ = lean_ctor_get(v_a_800_, 1);
v_isSharedCheck_840_ = !lean_is_exclusive(v_a_800_);
if (v_isSharedCheck_840_ == 0)
{
v___x_816_ = v_a_800_;
v_isShared_817_ = v_isSharedCheck_840_;
goto v_resetjp_815_;
}
else
{
lean_inc(v_tail_814_);
lean_inc(v_head_813_);
lean_dec(v_a_800_);
v___x_816_ = lean_box(0);
v_isShared_817_ = v_isSharedCheck_840_;
goto v_resetjp_815_;
}
v_resetjp_815_:
{
lean_object* v_fst_818_; lean_object* v_snd_819_; lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_839_; 
v_fst_818_ = lean_ctor_get(v_a_801_, 0);
v_snd_819_ = lean_ctor_get(v_a_801_, 1);
v_isSharedCheck_839_ = !lean_is_exclusive(v_a_801_);
if (v_isSharedCheck_839_ == 0)
{
v___x_821_ = v_a_801_;
v_isShared_822_ = v_isSharedCheck_839_;
goto v_resetjp_820_;
}
else
{
lean_inc(v_snd_819_);
lean_inc(v_fst_818_);
lean_dec(v_a_801_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_839_;
goto v_resetjp_820_;
}
v_resetjp_820_:
{
lean_object* v___x_823_; uint8_t v___x_824_; 
lean_inc_ref(v_p_799_);
lean_inc(v_head_813_);
v___x_823_ = lean_apply_1(v_p_799_, v_head_813_);
v___x_824_ = lean_unbox(v___x_823_);
if (v___x_824_ == 0)
{
lean_object* v___x_826_; 
if (v_isShared_817_ == 0)
{
lean_ctor_set(v___x_816_, 1, v_snd_819_);
v___x_826_ = v___x_816_;
goto v_reusejp_825_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v_head_813_);
lean_ctor_set(v_reuseFailAlloc_831_, 1, v_snd_819_);
v___x_826_ = v_reuseFailAlloc_831_;
goto v_reusejp_825_;
}
v_reusejp_825_:
{
lean_object* v___x_828_; 
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v___x_826_);
v___x_828_ = v___x_821_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v_fst_818_);
lean_ctor_set(v_reuseFailAlloc_830_, 1, v___x_826_);
v___x_828_ = v_reuseFailAlloc_830_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
v_a_800_ = v_tail_814_;
v_a_801_ = v___x_828_;
goto _start;
}
}
}
else
{
lean_object* v___x_833_; 
if (v_isShared_817_ == 0)
{
lean_ctor_set(v___x_816_, 1, v_fst_818_);
v___x_833_ = v___x_816_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v_head_813_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v_fst_818_);
v___x_833_ = v_reuseFailAlloc_838_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
lean_object* v___x_835_; 
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 0, v___x_833_);
v___x_835_ = v___x_821_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v___x_833_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_snd_819_);
v___x_835_ = v_reuseFailAlloc_837_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
v_a_800_ = v_tail_814_;
v_a_801_ = v___x_835_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_partition_loop(lean_object* v_00_u03b1_841_, lean_object* v_p_842_, lean_object* v_a_843_, lean_object* v_a_844_){
_start:
{
lean_object* v___x_845_; 
v___x_845_ = l_List_partition_loop___redArg(v_p_842_, v_a_843_, v_a_844_);
return v___x_845_;
}
}
LEAN_EXPORT lean_object* l_List_partition___redArg(lean_object* v_p_848_, lean_object* v_as_849_){
_start:
{
lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_850_ = ((lean_object*)(l_List_partition___redArg___closed__0));
v___x_851_ = l_List_partition_loop___redArg(v_p_848_, v_as_849_, v___x_850_);
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l_List_partition(lean_object* v_00_u03b1_852_, lean_object* v_p_853_, lean_object* v_as_854_){
_start:
{
lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_855_ = ((lean_object*)(l_List_partition___redArg___closed__0));
v___x_856_ = l_List_partition_loop___redArg(v_p_853_, v_as_854_, v___x_855_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l_List_instHasSubset___redArg(){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = lean_box(0);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_List_instHasSubset___redArg___boxed(lean_object* v___dummy_859_){
_start:
{
lean_object* v_res_860_; 
v_res_860_ = l_List_instHasSubset___redArg();
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l_List_instHasSubset(lean_object* v_00_u03b1_861_){
_start:
{
lean_object* v___x_862_; 
v___x_862_ = lean_box(0);
return v___x_862_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableRelSubsetOfDecidableEq___redArg___lam__0(lean_object* v___f_863_, lean_object* v_x_864_, lean_object* v_a_865_){
_start:
{
uint8_t v___x_866_; 
v___x_866_ = l_List_elem___redArg(v___f_863_, v_a_865_, v_x_864_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableRelSubsetOfDecidableEq___redArg___lam__0___boxed(lean_object* v___f_867_, lean_object* v_x_868_, lean_object* v_a_869_){
_start:
{
uint8_t v_res_870_; lean_object* v_r_871_; 
v_res_870_ = l_List_instDecidableRelSubsetOfDecidableEq___redArg___lam__0(v___f_867_, v_x_868_, v_a_869_);
v_r_871_ = lean_box(v_res_870_);
return v_r_871_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableRelSubsetOfDecidableEq___redArg(lean_object* v_inst_872_, lean_object* v_x_873_, lean_object* v_x_874_){
_start:
{
lean_object* v___f_875_; lean_object* v___f_876_; uint8_t v___x_877_; 
v___f_875_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_875_, 0, v_inst_872_);
v___f_876_ = lean_alloc_closure((void*)(l_List_instDecidableRelSubsetOfDecidableEq___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_876_, 0, v___f_875_);
lean_closure_set(v___f_876_, 1, v_x_874_);
v___x_877_ = l_List_decidableBAll___redArg(v___f_876_, v_x_873_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableRelSubsetOfDecidableEq___redArg___boxed(lean_object* v_inst_878_, lean_object* v_x_879_, lean_object* v_x_880_){
_start:
{
uint8_t v_res_881_; lean_object* v_r_882_; 
v_res_881_ = l_List_instDecidableRelSubsetOfDecidableEq___redArg(v_inst_878_, v_x_879_, v_x_880_);
v_r_882_ = lean_box(v_res_881_);
return v_r_882_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableRelSubsetOfDecidableEq(lean_object* v_00_u03b1_883_, lean_object* v_inst_884_, lean_object* v_x_885_, lean_object* v_x_886_){
_start:
{
uint8_t v___x_887_; 
v___x_887_ = l_List_instDecidableRelSubsetOfDecidableEq___redArg(v_inst_884_, v_x_885_, v_x_886_);
return v___x_887_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableRelSubsetOfDecidableEq___boxed(lean_object* v_00_u03b1_888_, lean_object* v_inst_889_, lean_object* v_x_890_, lean_object* v_x_891_){
_start:
{
uint8_t v_res_892_; lean_object* v_r_893_; 
v_res_892_ = l_List_instDecidableRelSubsetOfDecidableEq(v_00_u03b1_888_, v_inst_889_, v_x_890_, v_x_891_);
v_r_893_ = lean_box(v_res_892_);
return v_r_893_;
}
}
static lean_object* _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__3(void){
_start:
{
lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_927_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__2));
v___x_928_ = l_String_toRawSubstring_x27(v___x_927_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1(lean_object* v_x_948_, lean_object* v_a_949_, lean_object* v_a_950_){
_start:
{
lean_object* v___x_951_; uint8_t v___x_952_; 
v___x_951_ = ((lean_object*)(l_List_term___x3c_x2b___00__closed__2));
lean_inc(v_x_948_);
v___x_952_ = l_Lean_Syntax_isOfKind(v_x_948_, v___x_951_);
if (v___x_952_ == 0)
{
lean_object* v___x_953_; lean_object* v___x_954_; 
lean_dec(v_x_948_);
v___x_953_ = lean_box(1);
v___x_954_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_954_, 0, v___x_953_);
lean_ctor_set(v___x_954_, 1, v_a_950_);
return v___x_954_;
}
else
{
lean_object* v_quotContext_955_; lean_object* v_currMacroScope_956_; lean_object* v_ref_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; uint8_t v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v_quotContext_955_ = lean_ctor_get(v_a_949_, 1);
v_currMacroScope_956_ = lean_ctor_get(v_a_949_, 2);
v_ref_957_ = lean_ctor_get(v_a_949_, 5);
v___x_958_ = lean_unsigned_to_nat(0u);
v___x_959_ = l_Lean_Syntax_getArg(v_x_948_, v___x_958_);
v___x_960_ = lean_unsigned_to_nat(2u);
v___x_961_ = l_Lean_Syntax_getArg(v_x_948_, v___x_960_);
lean_dec(v_x_948_);
v___x_962_ = 0;
v___x_963_ = l_Lean_SourceInfo_fromRef(v_ref_957_, v___x_962_);
v___x_964_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
v___x_965_ = lean_obj_once(&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__3, &l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__3_once, _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__3);
v___x_966_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__4));
lean_inc(v_currMacroScope_956_);
lean_inc(v_quotContext_955_);
v___x_967_ = l_Lean_addMacroScope(v_quotContext_955_, v___x_966_, v_currMacroScope_956_);
v___x_968_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__10));
lean_inc_n(v___x_963_, 2);
v___x_969_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_969_, 0, v___x_963_);
lean_ctor_set(v___x_969_, 1, v___x_965_);
lean_ctor_set(v___x_969_, 2, v___x_967_);
lean_ctor_set(v___x_969_, 3, v___x_968_);
v___x_970_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_971_ = l_Lean_Syntax_node2(v___x_963_, v___x_970_, v___x_959_, v___x_961_);
v___x_972_ = l_Lean_Syntax_node2(v___x_963_, v___x_964_, v___x_969_, v___x_971_);
v___x_973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
lean_ctor_set(v___x_973_, 1, v_a_950_);
return v___x_973_;
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___boxed(lean_object* v_x_974_, lean_object* v_a_975_, lean_object* v_a_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1(v_x_974_, v_a_975_, v_a_976_);
lean_dec_ref(v_a_975_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1(lean_object* v_x_981_, lean_object* v_a_982_, lean_object* v_a_983_){
_start:
{
lean_object* v___x_984_; uint8_t v___x_985_; 
v___x_984_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
lean_inc(v_x_981_);
v___x_985_ = l_Lean_Syntax_isOfKind(v_x_981_, v___x_984_);
if (v___x_985_ == 0)
{
lean_object* v___x_986_; lean_object* v___x_987_; 
lean_dec(v_x_981_);
v___x_986_ = lean_box(0);
v___x_987_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_987_, 0, v___x_986_);
lean_ctor_set(v___x_987_, 1, v_a_983_);
return v___x_987_;
}
else
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; uint8_t v___x_991_; 
v___x_988_ = lean_unsigned_to_nat(0u);
v___x_989_ = l_Lean_Syntax_getArg(v_x_981_, v___x_988_);
v___x_990_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1));
lean_inc(v___x_989_);
v___x_991_ = l_Lean_Syntax_isOfKind(v___x_989_, v___x_990_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; lean_object* v___x_993_; 
lean_dec(v___x_989_);
lean_dec(v_x_981_);
v___x_992_ = lean_box(0);
v___x_993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_993_, 0, v___x_992_);
lean_ctor_set(v___x_993_, 1, v_a_983_);
return v___x_993_;
}
else
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; uint8_t v___x_997_; 
v___x_994_ = lean_unsigned_to_nat(1u);
v___x_995_ = l_Lean_Syntax_getArg(v_x_981_, v___x_994_);
lean_dec(v_x_981_);
v___x_996_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_995_);
v___x_997_ = l_Lean_Syntax_matchesNull(v___x_995_, v___x_996_);
if (v___x_997_ == 0)
{
lean_object* v___x_998_; lean_object* v___x_999_; 
lean_dec(v___x_995_);
lean_dec(v___x_989_);
v___x_998_ = lean_box(0);
v___x_999_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_999_, 0, v___x_998_);
lean_ctor_set(v___x_999_, 1, v_a_983_);
return v___x_999_;
}
else
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v_ref_1002_; uint8_t v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; 
v___x_1000_ = l_Lean_Syntax_getArg(v___x_995_, v___x_988_);
v___x_1001_ = l_Lean_Syntax_getArg(v___x_995_, v___x_994_);
lean_dec(v___x_995_);
v_ref_1002_ = l_Lean_replaceRef(v___x_989_, v_a_982_);
lean_dec(v___x_989_);
v___x_1003_ = 0;
v___x_1004_ = l_Lean_SourceInfo_fromRef(v_ref_1002_, v___x_1003_);
lean_dec(v_ref_1002_);
v___x_1005_ = ((lean_object*)(l_List_term___x3c_x2b___00__closed__2));
v___x_1006_ = ((lean_object*)(l_List_term___x3c_x2b___00__closed__5));
lean_inc(v___x_1004_);
v___x_1007_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1007_, 0, v___x_1004_);
lean_ctor_set(v___x_1007_, 1, v___x_1006_);
v___x_1008_ = l_Lean_Syntax_node3(v___x_1004_, v___x_1005_, v___x_1000_, v___x_1007_, v___x_1001_);
v___x_1009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1008_);
lean_ctor_set(v___x_1009_, 1, v_a_983_);
return v___x_1009_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___boxed(lean_object* v_x_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_){
_start:
{
lean_object* v_res_1013_; 
v_res_1013_ = l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1(v_x_1010_, v_a_1011_, v_a_1012_);
lean_dec(v_a_1011_);
return v_res_1013_;
}
}
LEAN_EXPORT uint8_t l_List_isSublist___redArg(lean_object* v_inst_1014_, lean_object* v_x_1015_, lean_object* v_x_1016_){
_start:
{
if (lean_obj_tag(v_x_1015_) == 0)
{
uint8_t v___x_1017_; 
lean_dec(v_x_1016_);
lean_dec_ref(v_inst_1014_);
v___x_1017_ = 1;
return v___x_1017_;
}
else
{
if (lean_obj_tag(v_x_1016_) == 0)
{
uint8_t v___x_1018_; 
lean_dec_ref_known(v_x_1015_, 2);
lean_dec_ref(v_inst_1014_);
v___x_1018_ = 0;
return v___x_1018_;
}
else
{
lean_object* v_head_1019_; lean_object* v_tail_1020_; lean_object* v_head_1021_; lean_object* v_tail_1022_; lean_object* v___x_1023_; uint8_t v___x_1024_; 
v_head_1019_ = lean_ctor_get(v_x_1015_, 0);
v_tail_1020_ = lean_ctor_get(v_x_1015_, 1);
v_head_1021_ = lean_ctor_get(v_x_1016_, 0);
lean_inc(v_head_1021_);
v_tail_1022_ = lean_ctor_get(v_x_1016_, 1);
lean_inc(v_tail_1022_);
lean_dec_ref_known(v_x_1016_, 2);
lean_inc_ref(v_inst_1014_);
lean_inc(v_head_1019_);
v___x_1023_ = lean_apply_2(v_inst_1014_, v_head_1019_, v_head_1021_);
v___x_1024_ = lean_unbox(v___x_1023_);
if (v___x_1024_ == 0)
{
v_x_1016_ = v_tail_1022_;
goto _start;
}
else
{
lean_inc(v_tail_1020_);
lean_dec_ref_known(v_x_1015_, 2);
v_x_1015_ = v_tail_1020_;
v_x_1016_ = v_tail_1022_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_isSublist___redArg___boxed(lean_object* v_inst_1027_, lean_object* v_x_1028_, lean_object* v_x_1029_){
_start:
{
uint8_t v_res_1030_; lean_object* v_r_1031_; 
v_res_1030_ = l_List_isSublist___redArg(v_inst_1027_, v_x_1028_, v_x_1029_);
v_r_1031_ = lean_box(v_res_1030_);
return v_r_1031_;
}
}
LEAN_EXPORT uint8_t l_List_isSublist(lean_object* v_00_u03b1_1032_, lean_object* v_inst_1033_, lean_object* v_x_1034_, lean_object* v_x_1035_){
_start:
{
uint8_t v___x_1036_; 
v___x_1036_ = l_List_isSublist___redArg(v_inst_1033_, v_x_1034_, v_x_1035_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_List_isSublist___boxed(lean_object* v_00_u03b1_1037_, lean_object* v_inst_1038_, lean_object* v_x_1039_, lean_object* v_x_1040_){
_start:
{
uint8_t v_res_1041_; lean_object* v_r_1042_; 
v_res_1041_ = l_List_isSublist(v_00_u03b1_1037_, v_inst_1038_, v_x_1039_, v_x_1040_);
v_r_1042_ = lean_box(v_res_1041_);
return v_r_1042_;
}
}
static lean_object* _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__1(void){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1060_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__0));
v___x_1061_ = l_String_toRawSubstring_x27(v___x_1060_);
return v___x_1061_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1(lean_object* v_x_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_){
_start:
{
lean_object* v___x_1076_; uint8_t v___x_1077_; 
v___x_1076_ = ((lean_object*)(l_List_term___x3c_x2b_x3a___00__closed__1));
lean_inc(v_x_1073_);
v___x_1077_ = l_Lean_Syntax_isOfKind(v_x_1073_, v___x_1076_);
if (v___x_1077_ == 0)
{
lean_object* v___x_1078_; lean_object* v___x_1079_; 
lean_dec(v_x_1073_);
v___x_1078_ = lean_box(1);
v___x_1079_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1079_, 0, v___x_1078_);
lean_ctor_set(v___x_1079_, 1, v_a_1075_);
return v___x_1079_;
}
else
{
lean_object* v_quotContext_1080_; lean_object* v_currMacroScope_1081_; lean_object* v_ref_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; uint8_t v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
v_quotContext_1080_ = lean_ctor_get(v_a_1074_, 1);
v_currMacroScope_1081_ = lean_ctor_get(v_a_1074_, 2);
v_ref_1082_ = lean_ctor_get(v_a_1074_, 5);
v___x_1083_ = lean_unsigned_to_nat(0u);
v___x_1084_ = l_Lean_Syntax_getArg(v_x_1073_, v___x_1083_);
v___x_1085_ = lean_unsigned_to_nat(2u);
v___x_1086_ = l_Lean_Syntax_getArg(v_x_1073_, v___x_1085_);
lean_dec(v_x_1073_);
v___x_1087_ = 0;
v___x_1088_ = l_Lean_SourceInfo_fromRef(v_ref_1082_, v___x_1087_);
v___x_1089_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
v___x_1090_ = lean_obj_once(&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__1, &l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__1_once, _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__1);
v___x_1091_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__2));
lean_inc(v_currMacroScope_1081_);
lean_inc(v_quotContext_1080_);
v___x_1092_ = l_Lean_addMacroScope(v_quotContext_1080_, v___x_1091_, v_currMacroScope_1081_);
v___x_1093_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__5));
lean_inc_n(v___x_1088_, 2);
v___x_1094_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1088_);
lean_ctor_set(v___x_1094_, 1, v___x_1090_);
lean_ctor_set(v___x_1094_, 2, v___x_1092_);
lean_ctor_set(v___x_1094_, 3, v___x_1093_);
v___x_1095_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_1096_ = l_Lean_Syntax_node2(v___x_1088_, v___x_1095_, v___x_1084_, v___x_1086_);
v___x_1097_ = l_Lean_Syntax_node2(v___x_1088_, v___x_1089_, v___x_1094_, v___x_1096_);
v___x_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1097_);
lean_ctor_set(v___x_1098_, 1, v_a_1075_);
return v___x_1098_;
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___boxed(lean_object* v_x_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_){
_start:
{
lean_object* v_res_1102_; 
v_res_1102_ = l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1(v_x_1099_, v_a_1100_, v_a_1101_);
lean_dec_ref(v_a_1100_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsPrefix__1(lean_object* v_x_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v___x_1106_; uint8_t v___x_1107_; 
v___x_1106_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
lean_inc(v_x_1103_);
v___x_1107_ = l_Lean_Syntax_isOfKind(v_x_1103_, v___x_1106_);
if (v___x_1107_ == 0)
{
lean_object* v___x_1108_; lean_object* v___x_1109_; 
lean_dec(v_x_1103_);
v___x_1108_ = lean_box(0);
v___x_1109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1109_, 0, v___x_1108_);
lean_ctor_set(v___x_1109_, 1, v_a_1105_);
return v___x_1109_;
}
else
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v___x_1113_; 
v___x_1110_ = lean_unsigned_to_nat(0u);
v___x_1111_ = l_Lean_Syntax_getArg(v_x_1103_, v___x_1110_);
v___x_1112_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1));
lean_inc(v___x_1111_);
v___x_1113_ = l_Lean_Syntax_isOfKind(v___x_1111_, v___x_1112_);
if (v___x_1113_ == 0)
{
lean_object* v___x_1114_; lean_object* v___x_1115_; 
lean_dec(v___x_1111_);
lean_dec(v_x_1103_);
v___x_1114_ = lean_box(0);
v___x_1115_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1115_, 0, v___x_1114_);
lean_ctor_set(v___x_1115_, 1, v_a_1105_);
return v___x_1115_;
}
else
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; uint8_t v___x_1119_; 
v___x_1116_ = lean_unsigned_to_nat(1u);
v___x_1117_ = l_Lean_Syntax_getArg(v_x_1103_, v___x_1116_);
lean_dec(v_x_1103_);
v___x_1118_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1117_);
v___x_1119_ = l_Lean_Syntax_matchesNull(v___x_1117_, v___x_1118_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1120_; lean_object* v___x_1121_; 
lean_dec(v___x_1117_);
lean_dec(v___x_1111_);
v___x_1120_ = lean_box(0);
v___x_1121_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1121_, 0, v___x_1120_);
lean_ctor_set(v___x_1121_, 1, v_a_1105_);
return v___x_1121_;
}
else
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v_ref_1124_; uint8_t v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1122_ = l_Lean_Syntax_getArg(v___x_1117_, v___x_1110_);
v___x_1123_ = l_Lean_Syntax_getArg(v___x_1117_, v___x_1116_);
lean_dec(v___x_1117_);
v_ref_1124_ = l_Lean_replaceRef(v___x_1111_, v_a_1104_);
lean_dec(v___x_1111_);
v___x_1125_ = 0;
v___x_1126_ = l_Lean_SourceInfo_fromRef(v_ref_1124_, v___x_1125_);
lean_dec(v_ref_1124_);
v___x_1127_ = ((lean_object*)(l_List_term___x3c_x2b_x3a___00__closed__1));
v___x_1128_ = ((lean_object*)(l_List_term___x3c_x2b_x3a___00__closed__2));
lean_inc(v___x_1126_);
v___x_1129_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1129_, 0, v___x_1126_);
lean_ctor_set(v___x_1129_, 1, v___x_1128_);
v___x_1130_ = l_Lean_Syntax_node3(v___x_1126_, v___x_1127_, v___x_1122_, v___x_1129_, v___x_1123_);
v___x_1131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
lean_ctor_set(v___x_1131_, 1, v_a_1105_);
return v___x_1131_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsPrefix__1___boxed(lean_object* v_x_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_List___aux__Init__Data__List__Basic______unexpand__List__IsPrefix__1(v_x_1132_, v_a_1133_, v_a_1134_);
lean_dec(v_a_1133_);
return v_res_1135_;
}
}
LEAN_EXPORT uint8_t l_List_isPrefixOf___redArg(lean_object* v_inst_1136_, lean_object* v_x_1137_, lean_object* v_x_1138_){
_start:
{
if (lean_obj_tag(v_x_1137_) == 0)
{
uint8_t v___x_1139_; 
lean_dec(v_x_1138_);
lean_dec_ref(v_inst_1136_);
v___x_1139_ = 1;
return v___x_1139_;
}
else
{
if (lean_obj_tag(v_x_1138_) == 0)
{
uint8_t v___x_1140_; 
lean_dec_ref_known(v_x_1137_, 2);
lean_dec_ref(v_inst_1136_);
v___x_1140_ = 0;
return v___x_1140_;
}
else
{
lean_object* v_head_1141_; lean_object* v_tail_1142_; lean_object* v_head_1143_; lean_object* v_tail_1144_; lean_object* v___x_1145_; uint8_t v___x_1146_; 
v_head_1141_ = lean_ctor_get(v_x_1137_, 0);
lean_inc(v_head_1141_);
v_tail_1142_ = lean_ctor_get(v_x_1137_, 1);
lean_inc(v_tail_1142_);
lean_dec_ref_known(v_x_1137_, 2);
v_head_1143_ = lean_ctor_get(v_x_1138_, 0);
lean_inc(v_head_1143_);
v_tail_1144_ = lean_ctor_get(v_x_1138_, 1);
lean_inc(v_tail_1144_);
lean_dec_ref_known(v_x_1138_, 2);
lean_inc_ref(v_inst_1136_);
v___x_1145_ = lean_apply_2(v_inst_1136_, v_head_1141_, v_head_1143_);
v___x_1146_ = lean_unbox(v___x_1145_);
if (v___x_1146_ == 0)
{
uint8_t v___x_1147_; 
lean_dec(v_tail_1144_);
lean_dec(v_tail_1142_);
lean_dec_ref(v_inst_1136_);
v___x_1147_ = lean_unbox(v___x_1145_);
return v___x_1147_;
}
else
{
v_x_1137_ = v_tail_1142_;
v_x_1138_ = v_tail_1144_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf___redArg___boxed(lean_object* v_inst_1149_, lean_object* v_x_1150_, lean_object* v_x_1151_){
_start:
{
uint8_t v_res_1152_; lean_object* v_r_1153_; 
v_res_1152_ = l_List_isPrefixOf___redArg(v_inst_1149_, v_x_1150_, v_x_1151_);
v_r_1153_ = lean_box(v_res_1152_);
return v_r_1153_;
}
}
LEAN_EXPORT uint8_t l_List_isPrefixOf(lean_object* v_00_u03b1_1154_, lean_object* v_inst_1155_, lean_object* v_x_1156_, lean_object* v_x_1157_){
_start:
{
uint8_t v___x_1158_; 
v___x_1158_ = l_List_isPrefixOf___redArg(v_inst_1155_, v_x_1156_, v_x_1157_);
return v___x_1158_;
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf___boxed(lean_object* v_00_u03b1_1159_, lean_object* v_inst_1160_, lean_object* v_x_1161_, lean_object* v_x_1162_){
_start:
{
uint8_t v_res_1163_; lean_object* v_r_1164_; 
v_res_1163_ = l_List_isPrefixOf(v_00_u03b1_1159_, v_inst_1160_, v_x_1161_, v_x_1162_);
v_r_1164_ = lean_box(v_res_1163_);
return v_r_1164_;
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f___redArg(lean_object* v_inst_1165_, lean_object* v_x_1166_, lean_object* v_x_1167_){
_start:
{
if (lean_obj_tag(v_x_1166_) == 0)
{
lean_object* v___x_1168_; 
lean_dec_ref(v_inst_1165_);
v___x_1168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1168_, 0, v_x_1167_);
return v___x_1168_;
}
else
{
if (lean_obj_tag(v_x_1167_) == 0)
{
lean_object* v___x_1169_; 
lean_dec_ref_known(v_x_1166_, 2);
lean_dec_ref(v_inst_1165_);
v___x_1169_ = lean_box(0);
return v___x_1169_;
}
else
{
lean_object* v_head_1170_; lean_object* v_tail_1171_; lean_object* v_head_1172_; lean_object* v_tail_1173_; lean_object* v___x_1174_; uint8_t v___x_1175_; 
v_head_1170_ = lean_ctor_get(v_x_1166_, 0);
lean_inc(v_head_1170_);
v_tail_1171_ = lean_ctor_get(v_x_1166_, 1);
lean_inc(v_tail_1171_);
lean_dec_ref_known(v_x_1166_, 2);
v_head_1172_ = lean_ctor_get(v_x_1167_, 0);
lean_inc(v_head_1172_);
v_tail_1173_ = lean_ctor_get(v_x_1167_, 1);
lean_inc(v_tail_1173_);
lean_dec_ref_known(v_x_1167_, 2);
lean_inc_ref(v_inst_1165_);
v___x_1174_ = lean_apply_2(v_inst_1165_, v_head_1170_, v_head_1172_);
v___x_1175_ = lean_unbox(v___x_1174_);
if (v___x_1175_ == 0)
{
lean_object* v___x_1176_; 
lean_dec(v_tail_1173_);
lean_dec(v_tail_1171_);
lean_dec_ref(v_inst_1165_);
v___x_1176_ = lean_box(0);
return v___x_1176_;
}
else
{
v_x_1166_ = v_tail_1171_;
v_x_1167_ = v_tail_1173_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f(lean_object* v_00_u03b1_1178_, lean_object* v_inst_1179_, lean_object* v_x_1180_, lean_object* v_x_1181_){
_start:
{
lean_object* v___x_1182_; 
v___x_1182_ = l_List_isPrefixOf_x3f___redArg(v_inst_1179_, v_x_1180_, v_x_1181_);
return v___x_1182_;
}
}
LEAN_EXPORT uint8_t l_List_isSuffixOf___redArg(lean_object* v_inst_1183_, lean_object* v_l_u2081_1184_, lean_object* v_l_u2082_1185_){
_start:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; uint8_t v___x_1188_; 
v___x_1186_ = l_List_reverse___redArg(v_l_u2081_1184_);
v___x_1187_ = l_List_reverse___redArg(v_l_u2082_1185_);
v___x_1188_ = l_List_isPrefixOf___redArg(v_inst_1183_, v___x_1186_, v___x_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_List_isSuffixOf___redArg___boxed(lean_object* v_inst_1189_, lean_object* v_l_u2081_1190_, lean_object* v_l_u2082_1191_){
_start:
{
uint8_t v_res_1192_; lean_object* v_r_1193_; 
v_res_1192_ = l_List_isSuffixOf___redArg(v_inst_1189_, v_l_u2081_1190_, v_l_u2082_1191_);
v_r_1193_ = lean_box(v_res_1192_);
return v_r_1193_;
}
}
LEAN_EXPORT uint8_t l_List_isSuffixOf(lean_object* v_00_u03b1_1194_, lean_object* v_inst_1195_, lean_object* v_l_u2081_1196_, lean_object* v_l_u2082_1197_){
_start:
{
uint8_t v___x_1198_; 
v___x_1198_ = l_List_isSuffixOf___redArg(v_inst_1195_, v_l_u2081_1196_, v_l_u2082_1197_);
return v___x_1198_;
}
}
LEAN_EXPORT lean_object* l_List_isSuffixOf___boxed(lean_object* v_00_u03b1_1199_, lean_object* v_inst_1200_, lean_object* v_l_u2081_1201_, lean_object* v_l_u2082_1202_){
_start:
{
uint8_t v_res_1203_; lean_object* v_r_1204_; 
v_res_1203_ = l_List_isSuffixOf(v_00_u03b1_1199_, v_inst_1200_, v_l_u2081_1201_, v_l_u2082_1202_);
v_r_1204_ = lean_box(v_res_1203_);
return v_r_1204_;
}
}
LEAN_EXPORT lean_object* l_List_isSuffixOf_x3f___redArg(lean_object* v_inst_1205_, lean_object* v_l_u2081_1206_, lean_object* v_l_u2082_1207_){
_start:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1208_ = l_List_reverse___redArg(v_l_u2081_1206_);
v___x_1209_ = l_List_reverse___redArg(v_l_u2082_1207_);
v___x_1210_ = l_List_isPrefixOf_x3f___redArg(v_inst_1205_, v___x_1208_, v___x_1209_);
if (lean_obj_tag(v___x_1210_) == 0)
{
return v___x_1210_;
}
else
{
lean_object* v_val_1211_; lean_object* v___x_1213_; uint8_t v_isShared_1214_; uint8_t v_isSharedCheck_1219_; 
v_val_1211_ = lean_ctor_get(v___x_1210_, 0);
v_isSharedCheck_1219_ = !lean_is_exclusive(v___x_1210_);
if (v_isSharedCheck_1219_ == 0)
{
v___x_1213_ = v___x_1210_;
v_isShared_1214_ = v_isSharedCheck_1219_;
goto v_resetjp_1212_;
}
else
{
lean_inc(v_val_1211_);
lean_dec(v___x_1210_);
v___x_1213_ = lean_box(0);
v_isShared_1214_ = v_isSharedCheck_1219_;
goto v_resetjp_1212_;
}
v_resetjp_1212_:
{
lean_object* v___x_1215_; lean_object* v___x_1217_; 
v___x_1215_ = l_List_reverse___redArg(v_val_1211_);
if (v_isShared_1214_ == 0)
{
lean_ctor_set(v___x_1213_, 0, v___x_1215_);
v___x_1217_ = v___x_1213_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v___x_1215_);
v___x_1217_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
return v___x_1217_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_isSuffixOf_x3f(lean_object* v_00_u03b1_1220_, lean_object* v_inst_1221_, lean_object* v_l_u2081_1222_, lean_object* v_l_u2082_1223_){
_start:
{
lean_object* v___x_1224_; 
v___x_1224_ = l_List_isSuffixOf_x3f___redArg(v_inst_1221_, v_l_u2081_1222_, v_l_u2082_1223_);
return v___x_1224_;
}
}
static lean_object* _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__1(void){
_start:
{
lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1242_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__0));
v___x_1243_ = l_String_toRawSubstring_x27(v___x_1242_);
return v___x_1243_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1(lean_object* v_x_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_){
_start:
{
lean_object* v___x_1258_; uint8_t v___x_1259_; 
v___x_1258_ = ((lean_object*)(l_List_term___x3c_x3a_x2b___00__closed__1));
lean_inc(v_x_1255_);
v___x_1259_ = l_Lean_Syntax_isOfKind(v_x_1255_, v___x_1258_);
if (v___x_1259_ == 0)
{
lean_object* v___x_1260_; lean_object* v___x_1261_; 
lean_dec(v_x_1255_);
v___x_1260_ = lean_box(1);
v___x_1261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1261_, 0, v___x_1260_);
lean_ctor_set(v___x_1261_, 1, v_a_1257_);
return v___x_1261_;
}
else
{
lean_object* v_quotContext_1262_; lean_object* v_currMacroScope_1263_; lean_object* v_ref_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; uint8_t v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
v_quotContext_1262_ = lean_ctor_get(v_a_1256_, 1);
v_currMacroScope_1263_ = lean_ctor_get(v_a_1256_, 2);
v_ref_1264_ = lean_ctor_get(v_a_1256_, 5);
v___x_1265_ = lean_unsigned_to_nat(0u);
v___x_1266_ = l_Lean_Syntax_getArg(v_x_1255_, v___x_1265_);
v___x_1267_ = lean_unsigned_to_nat(2u);
v___x_1268_ = l_Lean_Syntax_getArg(v_x_1255_, v___x_1267_);
lean_dec(v_x_1255_);
v___x_1269_ = 0;
v___x_1270_ = l_Lean_SourceInfo_fromRef(v_ref_1264_, v___x_1269_);
v___x_1271_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
v___x_1272_ = lean_obj_once(&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__1, &l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__1_once, _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__1);
v___x_1273_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__2));
lean_inc(v_currMacroScope_1263_);
lean_inc(v_quotContext_1262_);
v___x_1274_ = l_Lean_addMacroScope(v_quotContext_1262_, v___x_1273_, v_currMacroScope_1263_);
v___x_1275_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__5));
lean_inc_n(v___x_1270_, 2);
v___x_1276_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1270_);
lean_ctor_set(v___x_1276_, 1, v___x_1272_);
lean_ctor_set(v___x_1276_, 2, v___x_1274_);
lean_ctor_set(v___x_1276_, 3, v___x_1275_);
v___x_1277_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_1278_ = l_Lean_Syntax_node2(v___x_1270_, v___x_1277_, v___x_1266_, v___x_1268_);
v___x_1279_ = l_Lean_Syntax_node2(v___x_1270_, v___x_1271_, v___x_1276_, v___x_1278_);
v___x_1280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
lean_ctor_set(v___x_1280_, 1, v_a_1257_);
return v___x_1280_;
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___boxed(lean_object* v_x_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_){
_start:
{
lean_object* v_res_1284_; 
v_res_1284_ = l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1(v_x_1281_, v_a_1282_, v_a_1283_);
lean_dec_ref(v_a_1282_);
return v_res_1284_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsSuffix__1(lean_object* v_x_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_){
_start:
{
lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1288_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
lean_inc(v_x_1285_);
v___x_1289_ = l_Lean_Syntax_isOfKind(v_x_1285_, v___x_1288_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1290_; lean_object* v___x_1291_; 
lean_dec(v_x_1285_);
v___x_1290_ = lean_box(0);
v___x_1291_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1291_, 0, v___x_1290_);
lean_ctor_set(v___x_1291_, 1, v_a_1287_);
return v___x_1291_;
}
else
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; uint8_t v___x_1295_; 
v___x_1292_ = lean_unsigned_to_nat(0u);
v___x_1293_ = l_Lean_Syntax_getArg(v_x_1285_, v___x_1292_);
v___x_1294_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1));
lean_inc(v___x_1293_);
v___x_1295_ = l_Lean_Syntax_isOfKind(v___x_1293_, v___x_1294_);
if (v___x_1295_ == 0)
{
lean_object* v___x_1296_; lean_object* v___x_1297_; 
lean_dec(v___x_1293_);
lean_dec(v_x_1285_);
v___x_1296_ = lean_box(0);
v___x_1297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1296_);
lean_ctor_set(v___x_1297_, 1, v_a_1287_);
return v___x_1297_;
}
else
{
lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; uint8_t v___x_1301_; 
v___x_1298_ = lean_unsigned_to_nat(1u);
v___x_1299_ = l_Lean_Syntax_getArg(v_x_1285_, v___x_1298_);
lean_dec(v_x_1285_);
v___x_1300_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1299_);
v___x_1301_ = l_Lean_Syntax_matchesNull(v___x_1299_, v___x_1300_);
if (v___x_1301_ == 0)
{
lean_object* v___x_1302_; lean_object* v___x_1303_; 
lean_dec(v___x_1299_);
lean_dec(v___x_1293_);
v___x_1302_ = lean_box(0);
v___x_1303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1302_);
lean_ctor_set(v___x_1303_, 1, v_a_1287_);
return v___x_1303_;
}
else
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v_ref_1306_; uint8_t v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___x_1304_ = l_Lean_Syntax_getArg(v___x_1299_, v___x_1292_);
v___x_1305_ = l_Lean_Syntax_getArg(v___x_1299_, v___x_1298_);
lean_dec(v___x_1299_);
v_ref_1306_ = l_Lean_replaceRef(v___x_1293_, v_a_1286_);
lean_dec(v___x_1293_);
v___x_1307_ = 0;
v___x_1308_ = l_Lean_SourceInfo_fromRef(v_ref_1306_, v___x_1307_);
lean_dec(v_ref_1306_);
v___x_1309_ = ((lean_object*)(l_List_term___x3c_x3a_x2b___00__closed__1));
v___x_1310_ = ((lean_object*)(l_List_term___x3c_x3a_x2b___00__closed__2));
lean_inc(v___x_1308_);
v___x_1311_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1311_, 0, v___x_1308_);
lean_ctor_set(v___x_1311_, 1, v___x_1310_);
v___x_1312_ = l_Lean_Syntax_node3(v___x_1308_, v___x_1309_, v___x_1304_, v___x_1311_, v___x_1305_);
v___x_1313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1313_, 0, v___x_1312_);
lean_ctor_set(v___x_1313_, 1, v_a_1287_);
return v___x_1313_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsSuffix__1___boxed(lean_object* v_x_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_){
_start:
{
lean_object* v_res_1317_; 
v_res_1317_ = l_List___aux__Init__Data__List__Basic______unexpand__List__IsSuffix__1(v_x_1314_, v_a_1315_, v_a_1316_);
lean_dec(v_a_1315_);
return v_res_1317_;
}
}
static lean_object* _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__1(void){
_start:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1335_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__0));
v___x_1336_ = l_String_toRawSubstring_x27(v___x_1335_);
return v___x_1336_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1(lean_object* v_x_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_){
_start:
{
lean_object* v___x_1351_; uint8_t v___x_1352_; 
v___x_1351_ = ((lean_object*)(l_List_term___x3c_x3a_x2b_x3a___00__closed__1));
lean_inc(v_x_1348_);
v___x_1352_ = l_Lean_Syntax_isOfKind(v_x_1348_, v___x_1351_);
if (v___x_1352_ == 0)
{
lean_object* v___x_1353_; lean_object* v___x_1354_; 
lean_dec(v_x_1348_);
v___x_1353_ = lean_box(1);
v___x_1354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1354_, 0, v___x_1353_);
lean_ctor_set(v___x_1354_, 1, v_a_1350_);
return v___x_1354_;
}
else
{
lean_object* v_quotContext_1355_; lean_object* v_currMacroScope_1356_; lean_object* v_ref_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; uint8_t v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v_quotContext_1355_ = lean_ctor_get(v_a_1349_, 1);
v_currMacroScope_1356_ = lean_ctor_get(v_a_1349_, 2);
v_ref_1357_ = lean_ctor_get(v_a_1349_, 5);
v___x_1358_ = lean_unsigned_to_nat(0u);
v___x_1359_ = l_Lean_Syntax_getArg(v_x_1348_, v___x_1358_);
v___x_1360_ = lean_unsigned_to_nat(2u);
v___x_1361_ = l_Lean_Syntax_getArg(v_x_1348_, v___x_1360_);
lean_dec(v_x_1348_);
v___x_1362_ = 0;
v___x_1363_ = l_Lean_SourceInfo_fromRef(v_ref_1357_, v___x_1362_);
v___x_1364_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
v___x_1365_ = lean_obj_once(&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__1, &l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__1_once, _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__1);
v___x_1366_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__2));
lean_inc(v_currMacroScope_1356_);
lean_inc(v_quotContext_1355_);
v___x_1367_ = l_Lean_addMacroScope(v_quotContext_1355_, v___x_1366_, v_currMacroScope_1356_);
v___x_1368_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__5));
lean_inc_n(v___x_1363_, 2);
v___x_1369_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1369_, 0, v___x_1363_);
lean_ctor_set(v___x_1369_, 1, v___x_1365_);
lean_ctor_set(v___x_1369_, 2, v___x_1367_);
lean_ctor_set(v___x_1369_, 3, v___x_1368_);
v___x_1370_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_1371_ = l_Lean_Syntax_node2(v___x_1363_, v___x_1370_, v___x_1359_, v___x_1361_);
v___x_1372_ = l_Lean_Syntax_node2(v___x_1363_, v___x_1364_, v___x_1369_, v___x_1371_);
v___x_1373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1373_, 0, v___x_1372_);
lean_ctor_set(v___x_1373_, 1, v_a_1350_);
return v___x_1373_;
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___boxed(lean_object* v_x_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1(v_x_1374_, v_a_1375_, v_a_1376_);
lean_dec_ref(v_a_1375_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsInfix__1(lean_object* v_x_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_){
_start:
{
lean_object* v___x_1381_; uint8_t v___x_1382_; 
v___x_1381_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
lean_inc(v_x_1378_);
v___x_1382_ = l_Lean_Syntax_isOfKind(v_x_1378_, v___x_1381_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
lean_dec(v_x_1378_);
v___x_1383_ = lean_box(0);
v___x_1384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1383_);
lean_ctor_set(v___x_1384_, 1, v_a_1380_);
return v___x_1384_;
}
else
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; uint8_t v___x_1388_; 
v___x_1385_ = lean_unsigned_to_nat(0u);
v___x_1386_ = l_Lean_Syntax_getArg(v_x_1378_, v___x_1385_);
v___x_1387_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1));
lean_inc(v___x_1386_);
v___x_1388_ = l_Lean_Syntax_isOfKind(v___x_1386_, v___x_1387_);
if (v___x_1388_ == 0)
{
lean_object* v___x_1389_; lean_object* v___x_1390_; 
lean_dec(v___x_1386_);
lean_dec(v_x_1378_);
v___x_1389_ = lean_box(0);
v___x_1390_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1390_, 0, v___x_1389_);
lean_ctor_set(v___x_1390_, 1, v_a_1380_);
return v___x_1390_;
}
else
{
lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; uint8_t v___x_1394_; 
v___x_1391_ = lean_unsigned_to_nat(1u);
v___x_1392_ = l_Lean_Syntax_getArg(v_x_1378_, v___x_1391_);
lean_dec(v_x_1378_);
v___x_1393_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1392_);
v___x_1394_ = l_Lean_Syntax_matchesNull(v___x_1392_, v___x_1393_);
if (v___x_1394_ == 0)
{
lean_object* v___x_1395_; lean_object* v___x_1396_; 
lean_dec(v___x_1392_);
lean_dec(v___x_1386_);
v___x_1395_ = lean_box(0);
v___x_1396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1396_, 0, v___x_1395_);
lean_ctor_set(v___x_1396_, 1, v_a_1380_);
return v___x_1396_;
}
else
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v_ref_1399_; uint8_t v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1397_ = l_Lean_Syntax_getArg(v___x_1392_, v___x_1385_);
v___x_1398_ = l_Lean_Syntax_getArg(v___x_1392_, v___x_1391_);
lean_dec(v___x_1392_);
v_ref_1399_ = l_Lean_replaceRef(v___x_1386_, v_a_1379_);
lean_dec(v___x_1386_);
v___x_1400_ = 0;
v___x_1401_ = l_Lean_SourceInfo_fromRef(v_ref_1399_, v___x_1400_);
lean_dec(v_ref_1399_);
v___x_1402_ = ((lean_object*)(l_List_term___x3c_x3a_x2b_x3a___00__closed__1));
v___x_1403_ = ((lean_object*)(l_List_term___x3c_x3a_x2b_x3a___00__closed__2));
lean_inc(v___x_1401_);
v___x_1404_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1401_);
lean_ctor_set(v___x_1404_, 1, v___x_1403_);
v___x_1405_ = l_Lean_Syntax_node3(v___x_1401_, v___x_1402_, v___x_1397_, v___x_1404_, v___x_1398_);
v___x_1406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1405_);
lean_ctor_set(v___x_1406_, 1, v_a_1380_);
return v___x_1406_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsInfix__1___boxed(lean_object* v_x_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_){
_start:
{
lean_object* v_res_1410_; 
v_res_1410_ = l_List___aux__Init__Data__List__Basic______unexpand__List__IsInfix__1(v_x_1407_, v_a_1408_, v_a_1409_);
lean_dec(v_a_1408_);
return v_res_1410_;
}
}
LEAN_EXPORT uint8_t l_List_isInfixOf__internal___redArg(lean_object* v_inst_1411_, lean_object* v_l_u2081_1412_, lean_object* v_l_u2082_1413_){
_start:
{
uint8_t v___x_1414_; 
lean_inc(v_l_u2082_1413_);
lean_inc(v_l_u2081_1412_);
lean_inc_ref(v_inst_1411_);
v___x_1414_ = l_List_isPrefixOf___redArg(v_inst_1411_, v_l_u2081_1412_, v_l_u2082_1413_);
if (v___x_1414_ == 0)
{
if (lean_obj_tag(v_l_u2082_1413_) == 0)
{
lean_dec(v_l_u2081_1412_);
lean_dec_ref(v_inst_1411_);
return v___x_1414_;
}
else
{
lean_object* v_tail_1415_; 
v_tail_1415_ = lean_ctor_get(v_l_u2082_1413_, 1);
lean_inc(v_tail_1415_);
lean_dec_ref_known(v_l_u2082_1413_, 2);
v_l_u2082_1413_ = v_tail_1415_;
goto _start;
}
}
else
{
lean_dec(v_l_u2082_1413_);
lean_dec(v_l_u2081_1412_);
lean_dec_ref(v_inst_1411_);
return v___x_1414_;
}
}
}
LEAN_EXPORT lean_object* l_List_isInfixOf__internal___redArg___boxed(lean_object* v_inst_1417_, lean_object* v_l_u2081_1418_, lean_object* v_l_u2082_1419_){
_start:
{
uint8_t v_res_1420_; lean_object* v_r_1421_; 
v_res_1420_ = l_List_isInfixOf__internal___redArg(v_inst_1417_, v_l_u2081_1418_, v_l_u2082_1419_);
v_r_1421_ = lean_box(v_res_1420_);
return v_r_1421_;
}
}
LEAN_EXPORT uint8_t l_List_isInfixOf__internal(lean_object* v_00_u03b1_1422_, lean_object* v_inst_1423_, lean_object* v_l_u2081_1424_, lean_object* v_l_u2082_1425_){
_start:
{
uint8_t v___x_1426_; 
v___x_1426_ = l_List_isInfixOf__internal___redArg(v_inst_1423_, v_l_u2081_1424_, v_l_u2082_1425_);
return v___x_1426_;
}
}
LEAN_EXPORT lean_object* l_List_isInfixOf__internal___boxed(lean_object* v_00_u03b1_1427_, lean_object* v_inst_1428_, lean_object* v_l_u2081_1429_, lean_object* v_l_u2082_1430_){
_start:
{
uint8_t v_res_1431_; lean_object* v_r_1432_; 
v_res_1431_ = l_List_isInfixOf__internal(v_00_u03b1_1427_, v_inst_1428_, v_l_u2081_1429_, v_l_u2082_1430_);
v_r_1432_ = lean_box(v_res_1431_);
return v_r_1432_;
}
}
LEAN_EXPORT lean_object* l_List_splitAt_go___redArg(lean_object* v_l_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_){
_start:
{
if (lean_obj_tag(v_a_1434_) == 0)
{
lean_object* v___x_1437_; 
lean_dec(v_a_1436_);
lean_dec(v_a_1435_);
v___x_1437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1437_, 0, v_l_1433_);
lean_ctor_set(v___x_1437_, 1, v_a_1434_);
return v___x_1437_;
}
else
{
lean_object* v_head_1438_; lean_object* v_tail_1439_; lean_object* v_zero_1440_; uint8_t v_isZero_1441_; 
v_head_1438_ = lean_ctor_get(v_a_1434_, 0);
v_tail_1439_ = lean_ctor_get(v_a_1434_, 1);
v_zero_1440_ = lean_unsigned_to_nat(0u);
v_isZero_1441_ = lean_nat_dec_eq(v_a_1435_, v_zero_1440_);
if (v_isZero_1441_ == 1)
{
lean_object* v___x_1442_; lean_object* v___x_1443_; 
lean_dec(v_a_1435_);
lean_dec(v_l_1433_);
v___x_1442_ = l_List_reverse___redArg(v_a_1436_);
v___x_1443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1443_, 0, v___x_1442_);
lean_ctor_set(v___x_1443_, 1, v_a_1434_);
return v___x_1443_;
}
else
{
lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1453_; 
lean_inc(v_tail_1439_);
lean_inc(v_head_1438_);
v_isSharedCheck_1453_ = !lean_is_exclusive(v_a_1434_);
if (v_isSharedCheck_1453_ == 0)
{
lean_object* v_unused_1454_; lean_object* v_unused_1455_; 
v_unused_1454_ = lean_ctor_get(v_a_1434_, 1);
lean_dec(v_unused_1454_);
v_unused_1455_ = lean_ctor_get(v_a_1434_, 0);
lean_dec(v_unused_1455_);
v___x_1445_ = v_a_1434_;
v_isShared_1446_ = v_isSharedCheck_1453_;
goto v_resetjp_1444_;
}
else
{
lean_dec(v_a_1434_);
v___x_1445_ = lean_box(0);
v_isShared_1446_ = v_isSharedCheck_1453_;
goto v_resetjp_1444_;
}
v_resetjp_1444_:
{
lean_object* v_one_1447_; lean_object* v_n_1448_; lean_object* v___x_1450_; 
v_one_1447_ = lean_unsigned_to_nat(1u);
v_n_1448_ = lean_nat_sub(v_a_1435_, v_one_1447_);
lean_dec(v_a_1435_);
if (v_isShared_1446_ == 0)
{
lean_ctor_set(v___x_1445_, 1, v_a_1436_);
v___x_1450_ = v___x_1445_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v_head_1438_);
lean_ctor_set(v_reuseFailAlloc_1452_, 1, v_a_1436_);
v___x_1450_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
v_a_1434_ = v_tail_1439_;
v_a_1435_ = v_n_1448_;
v_a_1436_ = v___x_1450_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_splitAt_go(lean_object* v_00_u03b1_1456_, lean_object* v_l_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_){
_start:
{
lean_object* v___x_1461_; 
v___x_1461_ = l_List_splitAt_go___redArg(v_l_1457_, v_a_1458_, v_a_1459_, v_a_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_List_splitAt___redArg(lean_object* v_n_1462_, lean_object* v_l_1463_){
_start:
{
lean_object* v___x_1464_; lean_object* v___x_1465_; 
v___x_1464_ = lean_box(0);
lean_inc(v_l_1463_);
v___x_1465_ = l_List_splitAt_go___redArg(v_l_1463_, v_l_1463_, v_n_1462_, v___x_1464_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_List_splitAt(lean_object* v_00_u03b1_1466_, lean_object* v_n_1467_, lean_object* v_l_1468_){
_start:
{
lean_object* v___x_1469_; 
v___x_1469_ = l_List_splitAt___redArg(v_n_1467_, v_l_1468_);
return v___x_1469_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidablePairwise___redArg(lean_object* v_inst_1470_, lean_object* v_x_1471_){
_start:
{
if (lean_obj_tag(v_x_1471_) == 0)
{
uint8_t v___x_1472_; 
lean_dec_ref(v_inst_1470_);
v___x_1472_ = 1;
return v___x_1472_;
}
else
{
lean_object* v_head_1473_; lean_object* v_tail_1474_; uint8_t v_decide_1475_; 
v_head_1473_ = lean_ctor_get(v_x_1471_, 0);
lean_inc(v_head_1473_);
v_tail_1474_ = lean_ctor_get(v_x_1471_, 1);
lean_inc_n(v_tail_1474_, 2);
lean_dec_ref_known(v_x_1471_, 2);
lean_inc_ref(v_inst_1470_);
v_decide_1475_ = l_List_instDecidablePairwise___redArg(v_inst_1470_, v_tail_1474_);
if (v_decide_1475_ == 0)
{
lean_dec(v_tail_1474_);
lean_dec(v_head_1473_);
lean_dec_ref(v_inst_1470_);
return v_decide_1475_;
}
else
{
lean_object* v___x_1476_; uint8_t v_decide_1477_; 
v___x_1476_ = lean_apply_1(v_inst_1470_, v_head_1473_);
v_decide_1477_ = l_List_decidableBAll___redArg(v___x_1476_, v_tail_1474_);
return v_decide_1477_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_instDecidablePairwise___redArg___boxed(lean_object* v_inst_1478_, lean_object* v_x_1479_){
_start:
{
uint8_t v_res_1480_; lean_object* v_r_1481_; 
v_res_1480_ = l_List_instDecidablePairwise___redArg(v_inst_1478_, v_x_1479_);
v_r_1481_ = lean_box(v_res_1480_);
return v_r_1481_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidablePairwise(lean_object* v_00_u03b1_1482_, lean_object* v_R_1483_, lean_object* v_inst_1484_, lean_object* v_x_1485_){
_start:
{
uint8_t v___x_1486_; 
v___x_1486_ = l_List_instDecidablePairwise___redArg(v_inst_1484_, v_x_1485_);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidablePairwise___boxed(lean_object* v_00_u03b1_1487_, lean_object* v_R_1488_, lean_object* v_inst_1489_, lean_object* v_x_1490_){
_start:
{
uint8_t v_res_1491_; lean_object* v_r_1492_; 
v_res_1491_ = l_List_instDecidablePairwise(v_00_u03b1_1487_, v_R_1488_, v_inst_1489_, v_x_1490_);
v_r_1492_ = lean_box(v_res_1491_);
return v_r_1492_;
}
}
LEAN_EXPORT uint8_t l_List_nodupDecidable___redArg___lam__0(lean_object* v_inst_1493_, lean_object* v_a_1494_, lean_object* v_b_1495_){
_start:
{
lean_object* v___x_1496_; uint8_t v___x_1497_; 
v___x_1496_ = lean_apply_2(v_inst_1493_, v_a_1494_, v_b_1495_);
v___x_1497_ = lean_unbox(v___x_1496_);
if (v___x_1497_ == 0)
{
uint8_t v___x_1498_; 
v___x_1498_ = 1;
return v___x_1498_;
}
else
{
uint8_t v___x_1499_; 
v___x_1499_ = 0;
return v___x_1499_;
}
}
}
LEAN_EXPORT lean_object* l_List_nodupDecidable___redArg___lam__0___boxed(lean_object* v_inst_1500_, lean_object* v_a_1501_, lean_object* v_b_1502_){
_start:
{
uint8_t v_res_1503_; lean_object* v_r_1504_; 
v_res_1503_ = l_List_nodupDecidable___redArg___lam__0(v_inst_1500_, v_a_1501_, v_b_1502_);
v_r_1504_ = lean_box(v_res_1503_);
return v_r_1504_;
}
}
LEAN_EXPORT uint8_t l_List_nodupDecidable___redArg(lean_object* v_inst_1505_, lean_object* v_l_1506_){
_start:
{
lean_object* v___f_1507_; uint8_t v___x_1508_; 
v___f_1507_ = lean_alloc_closure((void*)(l_List_nodupDecidable___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1507_, 0, v_inst_1505_);
v___x_1508_ = l_List_instDecidablePairwise___redArg(v___f_1507_, v_l_1506_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l_List_nodupDecidable___redArg___boxed(lean_object* v_inst_1509_, lean_object* v_l_1510_){
_start:
{
uint8_t v_res_1511_; lean_object* v_r_1512_; 
v_res_1511_ = l_List_nodupDecidable___redArg(v_inst_1509_, v_l_1510_);
v_r_1512_ = lean_box(v_res_1511_);
return v_r_1512_;
}
}
LEAN_EXPORT uint8_t l_List_nodupDecidable(lean_object* v_00_u03b1_1513_, lean_object* v_inst_1514_, lean_object* v_l_1515_){
_start:
{
uint8_t v___x_1516_; 
v___x_1516_ = l_List_nodupDecidable___redArg(v_inst_1514_, v_l_1515_);
return v___x_1516_;
}
}
LEAN_EXPORT lean_object* l_List_nodupDecidable___boxed(lean_object* v_00_u03b1_1517_, lean_object* v_inst_1518_, lean_object* v_l_1519_){
_start:
{
uint8_t v_res_1520_; lean_object* v_r_1521_; 
v_res_1520_ = l_List_nodupDecidable(v_00_u03b1_1517_, v_inst_1518_, v_l_1519_);
v_r_1521_ = lean_box(v_res_1520_);
return v_r_1521_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go___redArg(lean_object* v_f_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_){
_start:
{
lean_object* v_zero_1525_; uint8_t v_isZero_1526_; 
v_zero_1525_ = lean_unsigned_to_nat(0u);
v_isZero_1526_ = lean_nat_dec_eq(v_a_1523_, v_zero_1525_);
if (v_isZero_1526_ == 1)
{
lean_object* v___x_1527_; 
v___x_1527_ = lean_apply_1(v_f_1522_, v_a_1524_);
return v___x_1527_;
}
else
{
if (lean_obj_tag(v_a_1524_) == 0)
{
lean_dec_ref(v_f_1522_);
return v_a_1524_;
}
else
{
lean_object* v_head_1528_; lean_object* v_tail_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1539_; 
v_head_1528_ = lean_ctor_get(v_a_1524_, 0);
v_tail_1529_ = lean_ctor_get(v_a_1524_, 1);
v_isSharedCheck_1539_ = !lean_is_exclusive(v_a_1524_);
if (v_isSharedCheck_1539_ == 0)
{
v___x_1531_ = v_a_1524_;
v_isShared_1532_ = v_isSharedCheck_1539_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_tail_1529_);
lean_inc(v_head_1528_);
lean_dec(v_a_1524_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1539_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v_one_1533_; lean_object* v_n_1534_; lean_object* v___x_1535_; lean_object* v___x_1537_; 
v_one_1533_ = lean_unsigned_to_nat(1u);
v_n_1534_ = lean_nat_sub(v_a_1523_, v_one_1533_);
v___x_1535_ = l_List_modifyTailIdx_go___redArg(v_f_1522_, v_n_1534_, v_tail_1529_);
lean_dec(v_n_1534_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 1, v___x_1535_);
v___x_1537_ = v___x_1531_;
goto v_reusejp_1536_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v_head_1528_);
lean_ctor_set(v_reuseFailAlloc_1538_, 1, v___x_1535_);
v___x_1537_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1536_;
}
v_reusejp_1536_:
{
return v___x_1537_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go___redArg___boxed(lean_object* v_f_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_){
_start:
{
lean_object* v_res_1543_; 
v_res_1543_ = l_List_modifyTailIdx_go___redArg(v_f_1540_, v_a_1541_, v_a_1542_);
lean_dec(v_a_1541_);
return v_res_1543_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go(lean_object* v_00_u03b1_1544_, lean_object* v_f_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_){
_start:
{
lean_object* v___x_1548_; 
v___x_1548_ = l_List_modifyTailIdx_go___redArg(v_f_1545_, v_a_1546_, v_a_1547_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go___boxed(lean_object* v_00_u03b1_1549_, lean_object* v_f_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_){
_start:
{
lean_object* v_res_1553_; 
v_res_1553_ = l_List_modifyTailIdx_go(v_00_u03b1_1549_, v_f_1550_, v_a_1551_, v_a_1552_);
lean_dec(v_a_1551_);
return v_res_1553_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx___redArg(lean_object* v_l_1554_, lean_object* v_i_1555_, lean_object* v_f_1556_){
_start:
{
lean_object* v___x_1557_; 
v___x_1557_ = l_List_modifyTailIdx_go___redArg(v_f_1556_, v_i_1555_, v_l_1554_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx___redArg___boxed(lean_object* v_l_1558_, lean_object* v_i_1559_, lean_object* v_f_1560_){
_start:
{
lean_object* v_res_1561_; 
v_res_1561_ = l_List_modifyTailIdx___redArg(v_l_1558_, v_i_1559_, v_f_1560_);
lean_dec(v_i_1559_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx(lean_object* v_00_u03b1_1562_, lean_object* v_l_1563_, lean_object* v_i_1564_, lean_object* v_f_1565_){
_start:
{
lean_object* v___x_1566_; 
v___x_1566_ = l_List_modifyTailIdx_go___redArg(v_f_1565_, v_i_1564_, v_l_1563_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx___boxed(lean_object* v_00_u03b1_1567_, lean_object* v_l_1568_, lean_object* v_i_1569_, lean_object* v_f_1570_){
_start:
{
lean_object* v_res_1571_; 
v_res_1571_ = l_List_modifyTailIdx(v_00_u03b1_1567_, v_l_1568_, v_i_1569_, v_f_1570_);
lean_dec(v_i_1569_);
return v_res_1571_;
}
}
LEAN_EXPORT lean_object* l_List_modifyHead___redArg(lean_object* v_f_1572_, lean_object* v_x_1573_){
_start:
{
if (lean_obj_tag(v_x_1573_) == 0)
{
lean_dec(v_f_1572_);
return v_x_1573_;
}
else
{
lean_object* v_head_1574_; lean_object* v_tail_1575_; lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1583_; 
v_head_1574_ = lean_ctor_get(v_x_1573_, 0);
v_tail_1575_ = lean_ctor_get(v_x_1573_, 1);
v_isSharedCheck_1583_ = !lean_is_exclusive(v_x_1573_);
if (v_isSharedCheck_1583_ == 0)
{
v___x_1577_ = v_x_1573_;
v_isShared_1578_ = v_isSharedCheck_1583_;
goto v_resetjp_1576_;
}
else
{
lean_inc(v_tail_1575_);
lean_inc(v_head_1574_);
lean_dec(v_x_1573_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1583_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v___x_1579_; lean_object* v___x_1581_; 
v___x_1579_ = lean_apply_1(v_f_1572_, v_head_1574_);
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 0, v___x_1579_);
v___x_1581_ = v___x_1577_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v___x_1579_);
lean_ctor_set(v_reuseFailAlloc_1582_, 1, v_tail_1575_);
v___x_1581_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
return v___x_1581_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_modifyHead(lean_object* v_00_u03b1_1584_, lean_object* v_f_1585_, lean_object* v_x_1586_){
_start:
{
if (lean_obj_tag(v_x_1586_) == 0)
{
lean_dec(v_f_1585_);
return v_x_1586_;
}
else
{
lean_object* v_head_1587_; lean_object* v_tail_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1596_; 
v_head_1587_ = lean_ctor_get(v_x_1586_, 0);
v_tail_1588_ = lean_ctor_get(v_x_1586_, 1);
v_isSharedCheck_1596_ = !lean_is_exclusive(v_x_1586_);
if (v_isSharedCheck_1596_ == 0)
{
v___x_1590_ = v_x_1586_;
v_isShared_1591_ = v_isSharedCheck_1596_;
goto v_resetjp_1589_;
}
else
{
lean_inc(v_tail_1588_);
lean_inc(v_head_1587_);
lean_dec(v_x_1586_);
v___x_1590_ = lean_box(0);
v_isShared_1591_ = v_isSharedCheck_1596_;
goto v_resetjp_1589_;
}
v_resetjp_1589_:
{
lean_object* v___x_1592_; lean_object* v___x_1594_; 
v___x_1592_ = lean_apply_1(v_f_1585_, v_head_1587_);
if (v_isShared_1591_ == 0)
{
lean_ctor_set(v___x_1590_, 0, v___x_1592_);
v___x_1594_ = v___x_1590_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v___x_1592_);
lean_ctor_set(v_reuseFailAlloc_1595_, 1, v_tail_1588_);
v___x_1594_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
return v___x_1594_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_insert___redArg(lean_object* v_inst_1597_, lean_object* v_a_1598_, lean_object* v_l_1599_){
_start:
{
uint8_t v___x_1600_; 
lean_inc(v_l_1599_);
lean_inc(v_a_1598_);
v___x_1600_ = l_List_elem___redArg(v_inst_1597_, v_a_1598_, v_l_1599_);
if (v___x_1600_ == 0)
{
lean_object* v___x_1601_; 
v___x_1601_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1601_, 0, v_a_1598_);
lean_ctor_set(v___x_1601_, 1, v_l_1599_);
return v___x_1601_;
}
else
{
lean_dec(v_a_1598_);
return v_l_1599_;
}
}
}
LEAN_EXPORT lean_object* l_List_insert(lean_object* v_00_u03b1_1602_, lean_object* v_inst_1603_, lean_object* v_a_1604_, lean_object* v_l_1605_){
_start:
{
uint8_t v___x_1606_; 
lean_inc(v_l_1605_);
lean_inc(v_a_1604_);
v___x_1606_ = l_List_elem___redArg(v_inst_1603_, v_a_1604_, v_l_1605_);
if (v___x_1606_ == 0)
{
lean_object* v___x_1607_; 
v___x_1607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1607_, 0, v_a_1604_);
lean_ctor_set(v___x_1607_, 1, v_l_1605_);
return v___x_1607_;
}
else
{
lean_dec(v_a_1604_);
return v_l_1605_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___redArg(lean_object* v_p_1608_, lean_object* v_x_1609_){
_start:
{
if (lean_obj_tag(v_x_1609_) == 0)
{
lean_object* v___x_1610_; 
lean_dec_ref(v_p_1608_);
v___x_1610_ = lean_box(0);
return v___x_1610_;
}
else
{
lean_object* v_head_1611_; lean_object* v_tail_1612_; lean_object* v___x_1613_; uint8_t v___x_1614_; 
v_head_1611_ = lean_ctor_get(v_x_1609_, 0);
lean_inc_n(v_head_1611_, 2);
v_tail_1612_ = lean_ctor_get(v_x_1609_, 1);
lean_inc(v_tail_1612_);
lean_dec_ref_known(v_x_1609_, 2);
lean_inc_ref(v_p_1608_);
v___x_1613_ = lean_apply_1(v_p_1608_, v_head_1611_);
v___x_1614_ = lean_unbox(v___x_1613_);
if (v___x_1614_ == 0)
{
lean_dec(v_head_1611_);
v_x_1609_ = v_tail_1612_;
goto _start;
}
else
{
lean_object* v___x_1616_; 
lean_dec(v_tail_1612_);
lean_dec_ref(v_p_1608_);
v___x_1616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1616_, 0, v_head_1611_);
return v___x_1616_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f(lean_object* v_00_u03b1_1617_, lean_object* v_p_1618_, lean_object* v_x_1619_){
_start:
{
lean_object* v___x_1620_; 
v___x_1620_ = l_List_find_x3f___redArg(v_p_1618_, v_x_1619_);
return v___x_1620_;
}
}
LEAN_EXPORT lean_object* l_List_findSome_x3f___redArg(lean_object* v_f_1621_, lean_object* v_x_1622_){
_start:
{
if (lean_obj_tag(v_x_1622_) == 0)
{
lean_object* v___x_1623_; 
lean_dec_ref(v_f_1621_);
v___x_1623_ = lean_box(0);
return v___x_1623_;
}
else
{
lean_object* v_head_1624_; lean_object* v_tail_1625_; lean_object* v___x_1626_; 
v_head_1624_ = lean_ctor_get(v_x_1622_, 0);
lean_inc(v_head_1624_);
v_tail_1625_ = lean_ctor_get(v_x_1622_, 1);
lean_inc(v_tail_1625_);
lean_dec_ref_known(v_x_1622_, 2);
lean_inc_ref(v_f_1621_);
v___x_1626_ = lean_apply_1(v_f_1621_, v_head_1624_);
if (lean_obj_tag(v___x_1626_) == 0)
{
v_x_1622_ = v_tail_1625_;
goto _start;
}
else
{
lean_dec(v_tail_1625_);
lean_dec_ref(v_f_1621_);
return v___x_1626_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findSome_x3f(lean_object* v_00_u03b1_1628_, lean_object* v_00_u03b2_1629_, lean_object* v_f_1630_, lean_object* v_x_1631_){
_start:
{
lean_object* v___x_1632_; 
v___x_1632_ = l_List_findSome_x3f___redArg(v_f_1630_, v_x_1631_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx_go___redArg(lean_object* v_p_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_){
_start:
{
if (lean_obj_tag(v_a_1634_) == 0)
{
lean_dec_ref(v_p_1633_);
return v_a_1635_;
}
else
{
lean_object* v_head_1636_; lean_object* v_tail_1637_; lean_object* v___x_1638_; uint8_t v___x_1639_; 
v_head_1636_ = lean_ctor_get(v_a_1634_, 0);
lean_inc(v_head_1636_);
v_tail_1637_ = lean_ctor_get(v_a_1634_, 1);
lean_inc(v_tail_1637_);
lean_dec_ref_known(v_a_1634_, 2);
lean_inc_ref(v_p_1633_);
v___x_1638_ = lean_apply_1(v_p_1633_, v_head_1636_);
v___x_1639_ = lean_unbox(v___x_1638_);
if (v___x_1639_ == 0)
{
lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1640_ = lean_unsigned_to_nat(1u);
v___x_1641_ = lean_nat_add(v_a_1635_, v___x_1640_);
lean_dec(v_a_1635_);
v_a_1634_ = v_tail_1637_;
v_a_1635_ = v___x_1641_;
goto _start;
}
else
{
lean_dec(v_tail_1637_);
lean_dec_ref(v_p_1633_);
return v_a_1635_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findIdx_go(lean_object* v_00_u03b1_1643_, lean_object* v_p_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_){
_start:
{
lean_object* v___x_1647_; 
v___x_1647_ = l_List_findIdx_go___redArg(v_p_1644_, v_a_1645_, v_a_1646_);
return v___x_1647_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx___redArg(lean_object* v_p_1648_, lean_object* v_l_1649_){
_start:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; 
v___x_1650_ = lean_unsigned_to_nat(0u);
v___x_1651_ = l_List_findIdx_go___redArg(v_p_1648_, v_l_1649_, v___x_1650_);
return v___x_1651_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx(lean_object* v_00_u03b1_1652_, lean_object* v_p_1653_, lean_object* v_l_1654_){
_start:
{
lean_object* v___x_1655_; lean_object* v___x_1656_; 
v___x_1655_ = lean_unsigned_to_nat(0u);
v___x_1656_ = l_List_findIdx_go___redArg(v_p_1653_, v_l_1654_, v___x_1655_);
return v___x_1656_;
}
}
LEAN_EXPORT uint8_t l_List_idxOf___redArg___lam__0(lean_object* v_inst_1657_, lean_object* v_a_1658_, lean_object* v_x_1659_){
_start:
{
lean_object* v___x_1660_; uint8_t v___x_1661_; 
v___x_1660_ = lean_apply_2(v_inst_1657_, v_x_1659_, v_a_1658_);
v___x_1661_ = lean_unbox(v___x_1660_);
return v___x_1661_;
}
}
LEAN_EXPORT lean_object* l_List_idxOf___redArg___lam__0___boxed(lean_object* v_inst_1662_, lean_object* v_a_1663_, lean_object* v_x_1664_){
_start:
{
uint8_t v_res_1665_; lean_object* v_r_1666_; 
v_res_1665_ = l_List_idxOf___redArg___lam__0(v_inst_1662_, v_a_1663_, v_x_1664_);
v_r_1666_ = lean_box(v_res_1665_);
return v_r_1666_;
}
}
LEAN_EXPORT lean_object* l_List_idxOf___redArg(lean_object* v_inst_1667_, lean_object* v_a_1668_, lean_object* v_l_1669_){
_start:
{
lean_object* v___f_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; 
v___f_1670_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1670_, 0, v_inst_1667_);
lean_closure_set(v___f_1670_, 1, v_a_1668_);
v___x_1671_ = lean_unsigned_to_nat(0u);
v___x_1672_ = l_List_findIdx_go___redArg(v___f_1670_, v_l_1669_, v___x_1671_);
return v___x_1672_;
}
}
LEAN_EXPORT lean_object* l_List_idxOf(lean_object* v_00_u03b1_1673_, lean_object* v_inst_1674_, lean_object* v_a_1675_, lean_object* v_l_1676_){
_start:
{
lean_object* v___x_1677_; 
v___x_1677_ = l_List_idxOf___redArg(v_inst_1674_, v_a_1675_, v_l_1676_);
return v___x_1677_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go___redArg(lean_object* v_p_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_){
_start:
{
if (lean_obj_tag(v_a_1679_) == 0)
{
lean_object* v___x_1681_; 
lean_dec(v_a_1680_);
lean_dec_ref(v_p_1678_);
v___x_1681_ = lean_box(0);
return v___x_1681_;
}
else
{
lean_object* v_head_1682_; lean_object* v_tail_1683_; lean_object* v___x_1684_; uint8_t v___x_1685_; 
v_head_1682_ = lean_ctor_get(v_a_1679_, 0);
lean_inc(v_head_1682_);
v_tail_1683_ = lean_ctor_get(v_a_1679_, 1);
lean_inc(v_tail_1683_);
lean_dec_ref_known(v_a_1679_, 2);
lean_inc_ref(v_p_1678_);
v___x_1684_ = lean_apply_1(v_p_1678_, v_head_1682_);
v___x_1685_ = lean_unbox(v___x_1684_);
if (v___x_1685_ == 0)
{
lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1686_ = lean_unsigned_to_nat(1u);
v___x_1687_ = lean_nat_add(v_a_1680_, v___x_1686_);
lean_dec(v_a_1680_);
v_a_1679_ = v_tail_1683_;
v_a_1680_ = v___x_1687_;
goto _start;
}
else
{
lean_object* v___x_1689_; 
lean_dec(v_tail_1683_);
lean_dec_ref(v_p_1678_);
v___x_1689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1689_, 0, v_a_1680_);
return v___x_1689_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go(lean_object* v_00_u03b1_1690_, lean_object* v_p_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_){
_start:
{
lean_object* v___x_1694_; 
v___x_1694_ = l_List_findIdx_x3f_go___redArg(v_p_1691_, v_a_1692_, v_a_1693_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f___redArg(lean_object* v_p_1695_, lean_object* v_l_1696_){
_start:
{
lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1697_ = lean_unsigned_to_nat(0u);
v___x_1698_ = l_List_findIdx_x3f_go___redArg(v_p_1695_, v_l_1696_, v___x_1697_);
return v___x_1698_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f(lean_object* v_00_u03b1_1699_, lean_object* v_p_1700_, lean_object* v_l_1701_){
_start:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; 
v___x_1702_ = lean_unsigned_to_nat(0u);
v___x_1703_ = l_List_findIdx_x3f_go___redArg(v_p_1700_, v_l_1701_, v___x_1702_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_List_idxOf_x3f___redArg(lean_object* v_inst_1704_, lean_object* v_a_1705_, lean_object* v_l_1706_){
_start:
{
lean_object* v___f_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___f_1707_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1707_, 0, v_inst_1704_);
lean_closure_set(v___f_1707_, 1, v_a_1705_);
v___x_1708_ = lean_unsigned_to_nat(0u);
v___x_1709_ = l_List_findIdx_x3f_go___redArg(v___f_1707_, v_l_1706_, v___x_1708_);
return v___x_1709_;
}
}
LEAN_EXPORT lean_object* l_List_idxOf_x3f(lean_object* v_00_u03b1_1710_, lean_object* v_inst_1711_, lean_object* v_a_1712_, lean_object* v_l_1713_){
_start:
{
lean_object* v___f_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___f_1714_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1714_, 0, v_inst_1711_);
lean_closure_set(v___f_1714_, 1, v_a_1712_);
v___x_1715_ = lean_unsigned_to_nat(0u);
v___x_1716_ = l_List_findIdx_x3f_go___redArg(v___f_1714_, v_l_1713_, v___x_1715_);
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f_go___redArg(lean_object* v_p_1717_, lean_object* v_l_x27_1718_, lean_object* v_i_1719_){
_start:
{
if (lean_obj_tag(v_l_x27_1718_) == 0)
{
lean_object* v___x_1720_; 
lean_dec(v_i_1719_);
lean_dec_ref(v_p_1717_);
v___x_1720_ = lean_box(0);
return v___x_1720_;
}
else
{
lean_object* v_head_1721_; lean_object* v_tail_1722_; lean_object* v___x_1723_; uint8_t v___x_1724_; 
v_head_1721_ = lean_ctor_get(v_l_x27_1718_, 0);
lean_inc(v_head_1721_);
v_tail_1722_ = lean_ctor_get(v_l_x27_1718_, 1);
lean_inc(v_tail_1722_);
lean_dec_ref_known(v_l_x27_1718_, 2);
lean_inc_ref(v_p_1717_);
v___x_1723_ = lean_apply_1(v_p_1717_, v_head_1721_);
v___x_1724_ = lean_unbox(v___x_1723_);
if (v___x_1724_ == 0)
{
lean_object* v___x_1725_; lean_object* v___x_1726_; 
v___x_1725_ = lean_unsigned_to_nat(1u);
v___x_1726_ = lean_nat_add(v_i_1719_, v___x_1725_);
lean_dec(v_i_1719_);
v_l_x27_1718_ = v_tail_1722_;
v_i_1719_ = v___x_1726_;
goto _start;
}
else
{
lean_object* v___x_1728_; 
lean_dec(v_tail_1722_);
lean_dec_ref(v_p_1717_);
v___x_1728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1728_, 0, v_i_1719_);
return v___x_1728_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f_go(lean_object* v_00_u03b1_1729_, lean_object* v_p_1730_, lean_object* v_l_1731_, lean_object* v_l_x27_1732_, lean_object* v_i_1733_, lean_object* v_h_1734_){
_start:
{
lean_object* v___x_1735_; 
v___x_1735_ = l_List_findFinIdx_x3f_go___redArg(v_p_1730_, v_l_x27_1732_, v_i_1733_);
return v___x_1735_;
}
}
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f_go___boxed(lean_object* v_00_u03b1_1736_, lean_object* v_p_1737_, lean_object* v_l_1738_, lean_object* v_l_x27_1739_, lean_object* v_i_1740_, lean_object* v_h_1741_){
_start:
{
lean_object* v_res_1742_; 
v_res_1742_ = l_List_findFinIdx_x3f_go(v_00_u03b1_1736_, v_p_1737_, v_l_1738_, v_l_x27_1739_, v_i_1740_, v_h_1741_);
lean_dec(v_l_1738_);
return v_res_1742_;
}
}
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f___redArg(lean_object* v_p_1743_, lean_object* v_l_1744_){
_start:
{
lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1745_ = lean_unsigned_to_nat(0u);
v___x_1746_ = l_List_findFinIdx_x3f_go___redArg(v_p_1743_, v_l_1744_, v___x_1745_);
return v___x_1746_;
}
}
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f(lean_object* v_00_u03b1_1747_, lean_object* v_p_1748_, lean_object* v_l_1749_){
_start:
{
lean_object* v___x_1750_; lean_object* v___x_1751_; 
v___x_1750_ = lean_unsigned_to_nat(0u);
v___x_1751_ = l_List_findFinIdx_x3f_go___redArg(v_p_1748_, v_l_1749_, v___x_1750_);
return v___x_1751_;
}
}
LEAN_EXPORT lean_object* l_List_finIdxOf_x3f___redArg(lean_object* v_inst_1752_, lean_object* v_a_1753_, lean_object* v_l_1754_){
_start:
{
lean_object* v___f_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v___f_1755_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1755_, 0, v_inst_1752_);
lean_closure_set(v___f_1755_, 1, v_a_1753_);
v___x_1756_ = lean_unsigned_to_nat(0u);
v___x_1757_ = l_List_findFinIdx_x3f_go___redArg(v___f_1755_, v_l_1754_, v___x_1756_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l_List_finIdxOf_x3f(lean_object* v_00_u03b1_1758_, lean_object* v_inst_1759_, lean_object* v_a_1760_, lean_object* v_l_1761_){
_start:
{
lean_object* v___f_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; 
v___f_1762_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1762_, 0, v_inst_1759_);
lean_closure_set(v___f_1762_, 1, v_a_1760_);
v___x_1763_ = lean_unsigned_to_nat(0u);
v___x_1764_ = l_List_findFinIdx_x3f_go___redArg(v___f_1762_, v_l_1761_, v___x_1763_);
return v___x_1764_;
}
}
LEAN_EXPORT lean_object* l_List_countP_go___redArg(lean_object* v_p_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_){
_start:
{
if (lean_obj_tag(v_a_1766_) == 0)
{
lean_dec_ref(v_p_1765_);
return v_a_1767_;
}
else
{
lean_object* v_head_1768_; lean_object* v_tail_1769_; lean_object* v___x_1770_; uint8_t v___x_1771_; 
v_head_1768_ = lean_ctor_get(v_a_1766_, 0);
lean_inc(v_head_1768_);
v_tail_1769_ = lean_ctor_get(v_a_1766_, 1);
lean_inc(v_tail_1769_);
lean_dec_ref_known(v_a_1766_, 2);
lean_inc_ref(v_p_1765_);
v___x_1770_ = lean_apply_1(v_p_1765_, v_head_1768_);
v___x_1771_ = lean_unbox(v___x_1770_);
if (v___x_1771_ == 0)
{
v_a_1766_ = v_tail_1769_;
goto _start;
}
else
{
lean_object* v___x_1773_; lean_object* v___x_1774_; 
v___x_1773_ = lean_unsigned_to_nat(1u);
v___x_1774_ = lean_nat_add(v_a_1767_, v___x_1773_);
lean_dec(v_a_1767_);
v_a_1766_ = v_tail_1769_;
v_a_1767_ = v___x_1774_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_countP_go(lean_object* v_00_u03b1_1776_, lean_object* v_p_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_){
_start:
{
lean_object* v___x_1780_; 
v___x_1780_ = l_List_countP_go___redArg(v_p_1777_, v_a_1778_, v_a_1779_);
return v___x_1780_;
}
}
LEAN_EXPORT lean_object* l_List_countP___redArg(lean_object* v_p_1781_, lean_object* v_l_1782_){
_start:
{
lean_object* v___x_1783_; lean_object* v___x_1784_; 
v___x_1783_ = lean_unsigned_to_nat(0u);
v___x_1784_ = l_List_countP_go___redArg(v_p_1781_, v_l_1782_, v___x_1783_);
return v___x_1784_;
}
}
LEAN_EXPORT lean_object* l_List_countP(lean_object* v_00_u03b1_1785_, lean_object* v_p_1786_, lean_object* v_l_1787_){
_start:
{
lean_object* v___x_1788_; lean_object* v___x_1789_; 
v___x_1788_ = lean_unsigned_to_nat(0u);
v___x_1789_ = l_List_countP_go___redArg(v_p_1786_, v_l_1787_, v___x_1788_);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l_List_count___redArg(lean_object* v_inst_1790_, lean_object* v_a_1791_, lean_object* v_l_1792_){
_start:
{
lean_object* v___f_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___f_1793_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1793_, 0, v_inst_1790_);
lean_closure_set(v___f_1793_, 1, v_a_1791_);
v___x_1794_ = lean_unsigned_to_nat(0u);
v___x_1795_ = l_List_countP_go___redArg(v___f_1793_, v_l_1792_, v___x_1794_);
return v___x_1795_;
}
}
LEAN_EXPORT lean_object* l_List_count(lean_object* v_00_u03b1_1796_, lean_object* v_inst_1797_, lean_object* v_a_1798_, lean_object* v_l_1799_){
_start:
{
lean_object* v___f_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; 
v___f_1800_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1800_, 0, v_inst_1797_);
lean_closure_set(v___f_1800_, 1, v_a_1798_);
v___x_1801_ = lean_unsigned_to_nat(0u);
v___x_1802_ = l_List_countP_go___redArg(v___f_1800_, v_l_1799_, v___x_1801_);
return v___x_1802_;
}
}
LEAN_EXPORT lean_object* l_List_lookup___redArg(lean_object* v_inst_1803_, lean_object* v_x_1804_, lean_object* v_x_1805_){
_start:
{
if (lean_obj_tag(v_x_1805_) == 0)
{
lean_object* v___x_1806_; 
lean_dec(v_x_1804_);
lean_dec_ref(v_inst_1803_);
v___x_1806_ = lean_box(0);
return v___x_1806_;
}
else
{
lean_object* v_head_1807_; lean_object* v_tail_1808_; lean_object* v_fst_1809_; lean_object* v_snd_1810_; lean_object* v___x_1811_; uint8_t v___x_1812_; 
v_head_1807_ = lean_ctor_get(v_x_1805_, 0);
lean_inc(v_head_1807_);
v_tail_1808_ = lean_ctor_get(v_x_1805_, 1);
lean_inc(v_tail_1808_);
lean_dec_ref_known(v_x_1805_, 2);
v_fst_1809_ = lean_ctor_get(v_head_1807_, 0);
lean_inc(v_fst_1809_);
v_snd_1810_ = lean_ctor_get(v_head_1807_, 1);
lean_inc(v_snd_1810_);
lean_dec(v_head_1807_);
lean_inc_ref(v_inst_1803_);
lean_inc(v_x_1804_);
v___x_1811_ = lean_apply_2(v_inst_1803_, v_x_1804_, v_fst_1809_);
v___x_1812_ = lean_unbox(v___x_1811_);
if (v___x_1812_ == 0)
{
lean_dec(v_snd_1810_);
v_x_1805_ = v_tail_1808_;
goto _start;
}
else
{
lean_object* v___x_1814_; 
lean_dec(v_tail_1808_);
lean_dec(v_x_1804_);
lean_dec_ref(v_inst_1803_);
v___x_1814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1814_, 0, v_snd_1810_);
return v___x_1814_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_lookup(lean_object* v_00_u03b1_1815_, lean_object* v_00_u03b2_1816_, lean_object* v_inst_1817_, lean_object* v_x_1818_, lean_object* v_x_1819_){
_start:
{
lean_object* v___x_1820_; 
v___x_1820_ = l_List_lookup___redArg(v_inst_1817_, v_x_1818_, v_x_1819_);
return v___x_1820_;
}
}
static lean_object* _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__1(void){
_start:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1838_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__0));
v___x_1839_ = l_String_toRawSubstring_x27(v___x_1838_);
return v___x_1839_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1(lean_object* v_x_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_){
_start:
{
lean_object* v___x_1862_; uint8_t v___x_1863_; 
v___x_1862_ = ((lean_object*)(l_List_term___x7e___00__closed__1));
lean_inc(v_x_1859_);
v___x_1863_ = l_Lean_Syntax_isOfKind(v_x_1859_, v___x_1862_);
if (v___x_1863_ == 0)
{
lean_object* v___x_1864_; lean_object* v___x_1865_; 
lean_dec(v_x_1859_);
v___x_1864_ = lean_box(1);
v___x_1865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1865_, 0, v___x_1864_);
lean_ctor_set(v___x_1865_, 1, v_a_1861_);
return v___x_1865_;
}
else
{
lean_object* v_quotContext_1866_; lean_object* v_currMacroScope_1867_; lean_object* v_ref_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; uint8_t v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; 
v_quotContext_1866_ = lean_ctor_get(v_a_1860_, 1);
v_currMacroScope_1867_ = lean_ctor_get(v_a_1860_, 2);
v_ref_1868_ = lean_ctor_get(v_a_1860_, 5);
v___x_1869_ = lean_unsigned_to_nat(0u);
v___x_1870_ = l_Lean_Syntax_getArg(v_x_1859_, v___x_1869_);
v___x_1871_ = lean_unsigned_to_nat(2u);
v___x_1872_ = l_Lean_Syntax_getArg(v_x_1859_, v___x_1871_);
lean_dec(v_x_1859_);
v___x_1873_ = 0;
v___x_1874_ = l_Lean_SourceInfo_fromRef(v_ref_1868_, v___x_1873_);
v___x_1875_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
v___x_1876_ = lean_obj_once(&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__1, &l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__1_once, _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__1);
v___x_1877_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__2));
lean_inc(v_currMacroScope_1867_);
lean_inc(v_quotContext_1866_);
v___x_1878_ = l_Lean_addMacroScope(v_quotContext_1866_, v___x_1877_, v_currMacroScope_1867_);
v___x_1879_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__8));
lean_inc_n(v___x_1874_, 2);
v___x_1880_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1874_);
lean_ctor_set(v___x_1880_, 1, v___x_1876_);
lean_ctor_set(v___x_1880_, 2, v___x_1878_);
lean_ctor_set(v___x_1880_, 3, v___x_1879_);
v___x_1881_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_1882_ = l_Lean_Syntax_node2(v___x_1874_, v___x_1881_, v___x_1870_, v___x_1872_);
v___x_1883_ = l_Lean_Syntax_node2(v___x_1874_, v___x_1875_, v___x_1880_, v___x_1882_);
v___x_1884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1884_, 0, v___x_1883_);
lean_ctor_set(v___x_1884_, 1, v_a_1861_);
return v___x_1884_;
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___boxed(lean_object* v_x_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_){
_start:
{
lean_object* v_res_1888_; 
v_res_1888_ = l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1(v_x_1885_, v_a_1886_, v_a_1887_);
lean_dec_ref(v_a_1886_);
return v_res_1888_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Perm__1(lean_object* v_x_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_){
_start:
{
lean_object* v___x_1892_; uint8_t v___x_1893_; 
v___x_1892_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
lean_inc(v_x_1889_);
v___x_1893_ = l_Lean_Syntax_isOfKind(v_x_1889_, v___x_1892_);
if (v___x_1893_ == 0)
{
lean_object* v___x_1894_; lean_object* v___x_1895_; 
lean_dec(v_x_1889_);
v___x_1894_ = lean_box(0);
v___x_1895_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1895_, 0, v___x_1894_);
lean_ctor_set(v___x_1895_, 1, v_a_1891_);
return v___x_1895_;
}
else
{
lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; uint8_t v___x_1899_; 
v___x_1896_ = lean_unsigned_to_nat(0u);
v___x_1897_ = l_Lean_Syntax_getArg(v_x_1889_, v___x_1896_);
v___x_1898_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1));
lean_inc(v___x_1897_);
v___x_1899_ = l_Lean_Syntax_isOfKind(v___x_1897_, v___x_1898_);
if (v___x_1899_ == 0)
{
lean_object* v___x_1900_; lean_object* v___x_1901_; 
lean_dec(v___x_1897_);
lean_dec(v_x_1889_);
v___x_1900_ = lean_box(0);
v___x_1901_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1900_);
lean_ctor_set(v___x_1901_, 1, v_a_1891_);
return v___x_1901_;
}
else
{
lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; uint8_t v___x_1905_; 
v___x_1902_ = lean_unsigned_to_nat(1u);
v___x_1903_ = l_Lean_Syntax_getArg(v_x_1889_, v___x_1902_);
lean_dec(v_x_1889_);
v___x_1904_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1903_);
v___x_1905_ = l_Lean_Syntax_matchesNull(v___x_1903_, v___x_1904_);
if (v___x_1905_ == 0)
{
lean_object* v___x_1906_; lean_object* v___x_1907_; 
lean_dec(v___x_1903_);
lean_dec(v___x_1897_);
v___x_1906_ = lean_box(0);
v___x_1907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1907_, 0, v___x_1906_);
lean_ctor_set(v___x_1907_, 1, v_a_1891_);
return v___x_1907_;
}
else
{
lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v_ref_1910_; uint8_t v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1908_ = l_Lean_Syntax_getArg(v___x_1903_, v___x_1896_);
v___x_1909_ = l_Lean_Syntax_getArg(v___x_1903_, v___x_1902_);
lean_dec(v___x_1903_);
v_ref_1910_ = l_Lean_replaceRef(v___x_1897_, v_a_1890_);
lean_dec(v___x_1897_);
v___x_1911_ = 0;
v___x_1912_ = l_Lean_SourceInfo_fromRef(v_ref_1910_, v___x_1911_);
lean_dec(v_ref_1910_);
v___x_1913_ = ((lean_object*)(l_List_term___x7e___00__closed__1));
v___x_1914_ = ((lean_object*)(l_List_term___x7e___00__closed__2));
lean_inc(v___x_1912_);
v___x_1915_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1915_, 0, v___x_1912_);
lean_ctor_set(v___x_1915_, 1, v___x_1914_);
v___x_1916_ = l_Lean_Syntax_node3(v___x_1912_, v___x_1913_, v___x_1908_, v___x_1915_, v___x_1909_);
v___x_1917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1917_, 0, v___x_1916_);
lean_ctor_set(v___x_1917_, 1, v_a_1891_);
return v___x_1917_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Perm__1___boxed(lean_object* v_x_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_){
_start:
{
lean_object* v_res_1921_; 
v_res_1921_ = l_List___aux__Init__Data__List__Basic______unexpand__List__Perm__1(v_x_1918_, v_a_1919_, v_a_1920_);
lean_dec(v_a_1919_);
return v_res_1921_;
}
}
LEAN_EXPORT uint8_t l_List_any___redArg(lean_object* v_x_1922_, lean_object* v_x_1923_){
_start:
{
if (lean_obj_tag(v_x_1922_) == 0)
{
uint8_t v___x_1924_; 
lean_dec_ref(v_x_1923_);
v___x_1924_ = 0;
return v___x_1924_;
}
else
{
lean_object* v_head_1925_; lean_object* v_tail_1926_; lean_object* v___x_1927_; uint8_t v___x_1928_; 
v_head_1925_ = lean_ctor_get(v_x_1922_, 0);
lean_inc(v_head_1925_);
v_tail_1926_ = lean_ctor_get(v_x_1922_, 1);
lean_inc(v_tail_1926_);
lean_dec_ref_known(v_x_1922_, 2);
lean_inc_ref(v_x_1923_);
v___x_1927_ = lean_apply_1(v_x_1923_, v_head_1925_);
v___x_1928_ = lean_unbox(v___x_1927_);
if (v___x_1928_ == 0)
{
v_x_1922_ = v_tail_1926_;
goto _start;
}
else
{
uint8_t v___x_1930_; 
lean_dec(v_tail_1926_);
lean_dec_ref(v_x_1923_);
v___x_1930_ = lean_unbox(v___x_1927_);
return v___x_1930_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___redArg___boxed(lean_object* v_x_1931_, lean_object* v_x_1932_){
_start:
{
uint8_t v_res_1933_; lean_object* v_r_1934_; 
v_res_1933_ = l_List_any___redArg(v_x_1931_, v_x_1932_);
v_r_1934_ = lean_box(v_res_1933_);
return v_r_1934_;
}
}
LEAN_EXPORT uint8_t l_List_any(lean_object* v_00_u03b1_1935_, lean_object* v_x_1936_, lean_object* v_x_1937_){
_start:
{
uint8_t v___x_1938_; 
v___x_1938_ = l_List_any___redArg(v_x_1936_, v_x_1937_);
return v___x_1938_;
}
}
LEAN_EXPORT lean_object* l_List_any___boxed(lean_object* v_00_u03b1_1939_, lean_object* v_x_1940_, lean_object* v_x_1941_){
_start:
{
uint8_t v_res_1942_; lean_object* v_r_1943_; 
v_res_1942_ = l_List_any(v_00_u03b1_1939_, v_x_1940_, v_x_1941_);
v_r_1943_ = lean_box(v_res_1942_);
return v_r_1943_;
}
}
LEAN_EXPORT uint8_t l_List_all___redArg(lean_object* v_x_1944_, lean_object* v_x_1945_){
_start:
{
if (lean_obj_tag(v_x_1944_) == 0)
{
uint8_t v___x_1946_; 
lean_dec_ref(v_x_1945_);
v___x_1946_ = 1;
return v___x_1946_;
}
else
{
lean_object* v_head_1947_; lean_object* v_tail_1948_; lean_object* v___x_1949_; uint8_t v___x_1950_; 
v_head_1947_ = lean_ctor_get(v_x_1944_, 0);
lean_inc(v_head_1947_);
v_tail_1948_ = lean_ctor_get(v_x_1944_, 1);
lean_inc(v_tail_1948_);
lean_dec_ref_known(v_x_1944_, 2);
lean_inc_ref(v_x_1945_);
v___x_1949_ = lean_apply_1(v_x_1945_, v_head_1947_);
v___x_1950_ = lean_unbox(v___x_1949_);
if (v___x_1950_ == 0)
{
uint8_t v___x_1951_; 
lean_dec(v_tail_1948_);
lean_dec_ref(v_x_1945_);
v___x_1951_ = lean_unbox(v___x_1949_);
return v___x_1951_;
}
else
{
v_x_1944_ = v_tail_1948_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___redArg___boxed(lean_object* v_x_1953_, lean_object* v_x_1954_){
_start:
{
uint8_t v_res_1955_; lean_object* v_r_1956_; 
v_res_1955_ = l_List_all___redArg(v_x_1953_, v_x_1954_);
v_r_1956_ = lean_box(v_res_1955_);
return v_r_1956_;
}
}
LEAN_EXPORT uint8_t l_List_all(lean_object* v_00_u03b1_1957_, lean_object* v_x_1958_, lean_object* v_x_1959_){
_start:
{
uint8_t v___x_1960_; 
v___x_1960_ = l_List_all___redArg(v_x_1958_, v_x_1959_);
return v___x_1960_;
}
}
LEAN_EXPORT lean_object* l_List_all___boxed(lean_object* v_00_u03b1_1961_, lean_object* v_x_1962_, lean_object* v_x_1963_){
_start:
{
uint8_t v_res_1964_; lean_object* v_r_1965_; 
v_res_1964_ = l_List_all(v_00_u03b1_1961_, v_x_1962_, v_x_1963_);
v_r_1965_ = lean_box(v_res_1964_);
return v_r_1965_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00List_or_spec__0(lean_object* v_x_1966_){
_start:
{
if (lean_obj_tag(v_x_1966_) == 0)
{
uint8_t v___x_1967_; 
v___x_1967_ = 0;
return v___x_1967_;
}
else
{
lean_object* v_head_1968_; uint8_t v___x_1969_; 
v_head_1968_ = lean_ctor_get(v_x_1966_, 0);
v___x_1969_ = lean_unbox(v_head_1968_);
if (v___x_1969_ == 0)
{
lean_object* v_tail_1970_; 
v_tail_1970_ = lean_ctor_get(v_x_1966_, 1);
v_x_1966_ = v_tail_1970_;
goto _start;
}
else
{
uint8_t v___x_1972_; 
v___x_1972_ = lean_unbox(v_head_1968_);
return v___x_1972_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00List_or_spec__0___boxed(lean_object* v_x_1973_){
_start:
{
uint8_t v_res_1974_; lean_object* v_r_1975_; 
v_res_1974_ = l_List_any___at___00List_or_spec__0(v_x_1973_);
lean_dec(v_x_1973_);
v_r_1975_ = lean_box(v_res_1974_);
return v_r_1975_;
}
}
LEAN_EXPORT uint8_t l_List_or(lean_object* v_bs_1976_){
_start:
{
uint8_t v___x_1977_; 
v___x_1977_ = l_List_any___at___00List_or_spec__0(v_bs_1976_);
return v___x_1977_;
}
}
LEAN_EXPORT lean_object* l_List_or___boxed(lean_object* v_bs_1978_){
_start:
{
uint8_t v_res_1979_; lean_object* v_r_1980_; 
v_res_1979_ = l_List_or(v_bs_1978_);
lean_dec(v_bs_1978_);
v_r_1980_ = lean_box(v_res_1979_);
return v_r_1980_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00List_and_spec__0(lean_object* v_x_1981_){
_start:
{
if (lean_obj_tag(v_x_1981_) == 0)
{
uint8_t v___x_1982_; 
v___x_1982_ = 1;
return v___x_1982_;
}
else
{
lean_object* v_head_1983_; uint8_t v___x_1984_; 
v_head_1983_ = lean_ctor_get(v_x_1981_, 0);
v___x_1984_ = lean_unbox(v_head_1983_);
if (v___x_1984_ == 0)
{
uint8_t v___x_1985_; 
v___x_1985_ = lean_unbox(v_head_1983_);
return v___x_1985_;
}
else
{
lean_object* v_tail_1986_; 
v_tail_1986_ = lean_ctor_get(v_x_1981_, 1);
v_x_1981_ = v_tail_1986_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00List_and_spec__0___boxed(lean_object* v_x_1988_){
_start:
{
uint8_t v_res_1989_; lean_object* v_r_1990_; 
v_res_1989_ = l_List_all___at___00List_and_spec__0(v_x_1988_);
lean_dec(v_x_1988_);
v_r_1990_ = lean_box(v_res_1989_);
return v_r_1990_;
}
}
LEAN_EXPORT uint8_t l_List_and(lean_object* v_bs_1991_){
_start:
{
uint8_t v___x_1992_; 
v___x_1992_ = l_List_all___at___00List_and_spec__0(v_bs_1991_);
return v___x_1992_;
}
}
LEAN_EXPORT lean_object* l_List_and___boxed(lean_object* v_bs_1993_){
_start:
{
uint8_t v_res_1994_; lean_object* v_r_1995_; 
v_res_1994_ = l_List_and(v_bs_1993_);
lean_dec(v_bs_1993_);
v_r_1995_ = lean_box(v_res_1994_);
return v_r_1995_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___redArg___lam__0(lean_object* v_f_1996_, lean_object* v_b_1997_){
_start:
{
lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; 
v___x_1998_ = lean_box(0);
v___x_1999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1999_, 0, v_b_1997_);
v___x_2000_ = lean_apply_2(v_f_1996_, v___x_1998_, v___x_1999_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___redArg___lam__1(lean_object* v_f_2001_, lean_object* v_a_2002_){
_start:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2003_, 0, v_a_2002_);
v___x_2004_ = lean_box(0);
v___x_2005_ = lean_apply_2(v_f_2001_, v___x_2003_, v___x_2004_);
return v___x_2005_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___redArg(lean_object* v_f_2006_, lean_object* v_x_2007_, lean_object* v_x_2008_){
_start:
{
if (lean_obj_tag(v_x_2007_) == 0)
{
lean_object* v___f_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; 
v___f_2009_ = lean_alloc_closure((void*)(l_List_zipWithAll___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2009_, 0, v_f_2006_);
v___x_2010_ = lean_box(0);
v___x_2011_ = l_List_mapTR_loop___redArg(v___f_2009_, v_x_2008_, v___x_2010_);
return v___x_2011_;
}
else
{
if (lean_obj_tag(v_x_2008_) == 0)
{
lean_object* v___f_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___f_2012_ = lean_alloc_closure((void*)(l_List_zipWithAll___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2012_, 0, v_f_2006_);
v___x_2013_ = lean_box(0);
v___x_2014_ = l_List_mapTR_loop___redArg(v___f_2012_, v_x_2007_, v___x_2013_);
return v___x_2014_;
}
else
{
lean_object* v_head_2015_; lean_object* v_tail_2016_; lean_object* v_head_2017_; lean_object* v_tail_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2029_; 
v_head_2015_ = lean_ctor_get(v_x_2007_, 0);
lean_inc(v_head_2015_);
v_tail_2016_ = lean_ctor_get(v_x_2007_, 1);
lean_inc(v_tail_2016_);
lean_dec_ref_known(v_x_2007_, 2);
v_head_2017_ = lean_ctor_get(v_x_2008_, 0);
v_tail_2018_ = lean_ctor_get(v_x_2008_, 1);
v_isSharedCheck_2029_ = !lean_is_exclusive(v_x_2008_);
if (v_isSharedCheck_2029_ == 0)
{
v___x_2020_ = v_x_2008_;
v_isShared_2021_ = v_isSharedCheck_2029_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_tail_2018_);
lean_inc(v_head_2017_);
lean_dec(v_x_2008_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2029_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2027_; 
v___x_2022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2022_, 0, v_head_2015_);
v___x_2023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2023_, 0, v_head_2017_);
lean_inc(v_f_2006_);
v___x_2024_ = lean_apply_2(v_f_2006_, v___x_2022_, v___x_2023_);
v___x_2025_ = l_List_zipWithAll___redArg(v_f_2006_, v_tail_2016_, v_tail_2018_);
if (v_isShared_2021_ == 0)
{
lean_ctor_set(v___x_2020_, 1, v___x_2025_);
lean_ctor_set(v___x_2020_, 0, v___x_2024_);
v___x_2027_ = v___x_2020_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v___x_2024_);
lean_ctor_set(v_reuseFailAlloc_2028_, 1, v___x_2025_);
v___x_2027_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
return v___x_2027_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll(lean_object* v_00_u03b1_2030_, lean_object* v_00_u03b2_2031_, lean_object* v_00_u03b3_2032_, lean_object* v_f_2033_, lean_object* v_x_2034_, lean_object* v_x_2035_){
_start:
{
lean_object* v___x_2036_; 
v___x_2036_ = l_List_zipWithAll___redArg(v_f_2033_, v_x_2034_, v_x_2035_);
return v___x_2036_;
}
}
LEAN_EXPORT lean_object* l_List_range_loop(lean_object* v_a_2037_, lean_object* v_a_2038_){
_start:
{
lean_object* v_zero_2039_; uint8_t v_isZero_2040_; 
v_zero_2039_ = lean_unsigned_to_nat(0u);
v_isZero_2040_ = lean_nat_dec_eq(v_a_2037_, v_zero_2039_);
if (v_isZero_2040_ == 1)
{
lean_dec(v_a_2037_);
return v_a_2038_;
}
else
{
lean_object* v_one_2041_; lean_object* v_n_2042_; lean_object* v___x_2043_; 
v_one_2041_ = lean_unsigned_to_nat(1u);
v_n_2042_ = lean_nat_sub(v_a_2037_, v_one_2041_);
lean_dec(v_a_2037_);
lean_inc(v_n_2042_);
v___x_2043_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2043_, 0, v_n_2042_);
lean_ctor_set(v___x_2043_, 1, v_a_2038_);
v_a_2037_ = v_n_2042_;
v_a_2038_ = v___x_2043_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_range(lean_object* v_n_2045_){
_start:
{
lean_object* v___x_2046_; lean_object* v___x_2047_; 
v___x_2046_ = lean_box(0);
v___x_2047_ = l_List_range_loop(v_n_2045_, v___x_2046_);
return v___x_2047_;
}
}
LEAN_EXPORT lean_object* l_List_min_x3f___redArg(lean_object* v_inst_2048_, lean_object* v_x_2049_){
_start:
{
if (lean_obj_tag(v_x_2049_) == 0)
{
lean_object* v___x_2050_; 
lean_dec(v_inst_2048_);
v___x_2050_ = lean_box(0);
return v___x_2050_;
}
else
{
lean_object* v_head_2051_; lean_object* v_tail_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; 
v_head_2051_ = lean_ctor_get(v_x_2049_, 0);
lean_inc(v_head_2051_);
v_tail_2052_ = lean_ctor_get(v_x_2049_, 1);
lean_inc(v_tail_2052_);
lean_dec_ref_known(v_x_2049_, 2);
v___x_2053_ = l_List_foldl___redArg(v_inst_2048_, v_head_2051_, v_tail_2052_);
v___x_2054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2054_, 0, v___x_2053_);
return v___x_2054_;
}
}
}
LEAN_EXPORT lean_object* l_List_min_x3f(lean_object* v_00_u03b1_2055_, lean_object* v_inst_2056_, lean_object* v_x_2057_){
_start:
{
lean_object* v___x_2058_; 
v___x_2058_ = l_List_min_x3f___redArg(v_inst_2056_, v_x_2057_);
return v___x_2058_;
}
}
LEAN_EXPORT lean_object* l_List_min___redArg(lean_object* v_inst_2059_, lean_object* v_x_2060_){
_start:
{
lean_object* v_head_2061_; lean_object* v_tail_2062_; lean_object* v___x_2063_; 
v_head_2061_ = lean_ctor_get(v_x_2060_, 0);
lean_inc(v_head_2061_);
v_tail_2062_ = lean_ctor_get(v_x_2060_, 1);
lean_inc(v_tail_2062_);
lean_dec(v_x_2060_);
v___x_2063_ = l_List_foldl___redArg(v_inst_2059_, v_head_2061_, v_tail_2062_);
return v___x_2063_;
}
}
LEAN_EXPORT lean_object* l_List_min(lean_object* v_00_u03b1_2064_, lean_object* v_inst_2065_, lean_object* v_x_2066_, lean_object* v_x_2067_){
_start:
{
lean_object* v___x_2068_; 
v___x_2068_ = l_List_min___redArg(v_inst_2065_, v_x_2066_);
return v___x_2068_;
}
}
LEAN_EXPORT lean_object* l_List_max_x3f___redArg(lean_object* v_inst_2069_, lean_object* v_x_2070_){
_start:
{
if (lean_obj_tag(v_x_2070_) == 0)
{
lean_object* v___x_2071_; 
lean_dec(v_inst_2069_);
v___x_2071_ = lean_box(0);
return v___x_2071_;
}
else
{
lean_object* v_head_2072_; lean_object* v_tail_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; 
v_head_2072_ = lean_ctor_get(v_x_2070_, 0);
lean_inc(v_head_2072_);
v_tail_2073_ = lean_ctor_get(v_x_2070_, 1);
lean_inc(v_tail_2073_);
lean_dec_ref_known(v_x_2070_, 2);
v___x_2074_ = l_List_foldl___redArg(v_inst_2069_, v_head_2072_, v_tail_2073_);
v___x_2075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2074_);
return v___x_2075_;
}
}
}
LEAN_EXPORT lean_object* l_List_max_x3f(lean_object* v_00_u03b1_2076_, lean_object* v_inst_2077_, lean_object* v_x_2078_){
_start:
{
lean_object* v___x_2079_; 
v___x_2079_ = l_List_max_x3f___redArg(v_inst_2077_, v_x_2078_);
return v___x_2079_;
}
}
LEAN_EXPORT lean_object* l_List_max___redArg(lean_object* v_inst_2080_, lean_object* v_x_2081_){
_start:
{
lean_object* v_head_2082_; lean_object* v_tail_2083_; lean_object* v___x_2084_; 
v_head_2082_ = lean_ctor_get(v_x_2081_, 0);
lean_inc(v_head_2082_);
v_tail_2083_ = lean_ctor_get(v_x_2081_, 1);
lean_inc(v_tail_2083_);
lean_dec(v_x_2081_);
v___x_2084_ = l_List_foldl___redArg(v_inst_2080_, v_head_2082_, v_tail_2083_);
return v___x_2084_;
}
}
LEAN_EXPORT lean_object* l_List_max(lean_object* v_00_u03b1_2085_, lean_object* v_inst_2086_, lean_object* v_x_2087_, lean_object* v_x_2088_){
_start:
{
lean_object* v___x_2089_; 
v___x_2089_ = l_List_max___redArg(v_inst_2086_, v_x_2087_);
return v___x_2089_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg(lean_object* v___x_2090_, lean_object* v_x_2091_){
_start:
{
if (lean_obj_tag(v_x_2091_) == 0)
{
uint8_t v___x_2092_; 
lean_dec_ref(v___x_2090_);
v___x_2092_ = 0;
return v___x_2092_;
}
else
{
lean_object* v_head_2093_; lean_object* v_tail_2094_; lean_object* v___x_2095_; uint8_t v___x_2096_; 
v_head_2093_ = lean_ctor_get(v_x_2091_, 0);
lean_inc(v_head_2093_);
v_tail_2094_ = lean_ctor_get(v_x_2091_, 1);
lean_inc(v_tail_2094_);
lean_dec_ref_known(v_x_2091_, 2);
lean_inc_ref(v___x_2090_);
v___x_2095_ = lean_apply_1(v___x_2090_, v_head_2093_);
v___x_2096_ = lean_unbox(v___x_2095_);
if (v___x_2096_ == 0)
{
v_x_2091_ = v_tail_2094_;
goto _start;
}
else
{
uint8_t v___x_2098_; 
lean_dec(v_tail_2094_);
lean_dec_ref(v___x_2090_);
v___x_2098_ = lean_unbox(v___x_2095_);
return v___x_2098_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg___boxed(lean_object* v___x_2099_, lean_object* v_x_2100_){
_start:
{
uint8_t v_res_2101_; lean_object* v_r_2102_; 
v_res_2101_ = l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg(v___x_2099_, v_x_2100_);
v_r_2102_ = lean_box(v_res_2101_);
return v_r_2102_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDupsBy_loop___redArg(lean_object* v_r_2103_, lean_object* v_a_2104_, lean_object* v_a_2105_){
_start:
{
if (lean_obj_tag(v_a_2104_) == 0)
{
lean_object* v___x_2106_; 
lean_dec_ref(v_r_2103_);
v___x_2106_ = l_List_reverse___redArg(v_a_2105_);
return v___x_2106_;
}
else
{
lean_object* v_head_2107_; lean_object* v_tail_2108_; lean_object* v___x_2110_; uint8_t v_isShared_2111_; uint8_t v_isSharedCheck_2119_; 
v_head_2107_ = lean_ctor_get(v_a_2104_, 0);
v_tail_2108_ = lean_ctor_get(v_a_2104_, 1);
v_isSharedCheck_2119_ = !lean_is_exclusive(v_a_2104_);
if (v_isSharedCheck_2119_ == 0)
{
v___x_2110_ = v_a_2104_;
v_isShared_2111_ = v_isSharedCheck_2119_;
goto v_resetjp_2109_;
}
else
{
lean_inc(v_tail_2108_);
lean_inc(v_head_2107_);
lean_dec(v_a_2104_);
v___x_2110_ = lean_box(0);
v_isShared_2111_ = v_isSharedCheck_2119_;
goto v_resetjp_2109_;
}
v_resetjp_2109_:
{
lean_object* v___x_2112_; uint8_t v___x_2113_; 
lean_inc_ref(v_r_2103_);
lean_inc(v_head_2107_);
v___x_2112_ = lean_apply_1(v_r_2103_, v_head_2107_);
lean_inc(v_a_2105_);
v___x_2113_ = l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg(v___x_2112_, v_a_2105_);
if (v___x_2113_ == 0)
{
lean_object* v___x_2115_; 
if (v_isShared_2111_ == 0)
{
lean_ctor_set(v___x_2110_, 1, v_a_2105_);
v___x_2115_ = v___x_2110_;
goto v_reusejp_2114_;
}
else
{
lean_object* v_reuseFailAlloc_2117_; 
v_reuseFailAlloc_2117_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2117_, 0, v_head_2107_);
lean_ctor_set(v_reuseFailAlloc_2117_, 1, v_a_2105_);
v___x_2115_ = v_reuseFailAlloc_2117_;
goto v_reusejp_2114_;
}
v_reusejp_2114_:
{
v_a_2104_ = v_tail_2108_;
v_a_2105_ = v___x_2115_;
goto _start;
}
}
else
{
lean_del_object(v___x_2110_);
lean_dec(v_head_2107_);
v_a_2104_ = v_tail_2108_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_eraseDupsBy_loop(lean_object* v_00_u03b1_2120_, lean_object* v_r_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_){
_start:
{
lean_object* v___x_2124_; 
v___x_2124_ = l_List_eraseDupsBy_loop___redArg(v_r_2121_, v_a_2122_, v_a_2123_);
return v___x_2124_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00List_eraseDupsBy_loop_spec__0(lean_object* v_00_u03b1_2125_, lean_object* v___x_2126_, lean_object* v_x_2127_){
_start:
{
uint8_t v___x_2128_; 
v___x_2128_ = l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg(v___x_2126_, v_x_2127_);
return v___x_2128_;
}
}
LEAN_EXPORT lean_object* l_List_any___at___00List_eraseDupsBy_loop_spec__0___boxed(lean_object* v_00_u03b1_2129_, lean_object* v___x_2130_, lean_object* v_x_2131_){
_start:
{
uint8_t v_res_2132_; lean_object* v_r_2133_; 
v_res_2132_ = l_List_any___at___00List_eraseDupsBy_loop_spec__0(v_00_u03b1_2129_, v___x_2130_, v_x_2131_);
v_r_2133_ = lean_box(v_res_2132_);
return v_r_2133_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDupsBy___redArg(lean_object* v_r_2134_, lean_object* v_as_2135_){
_start:
{
lean_object* v___x_2136_; lean_object* v___x_2137_; 
v___x_2136_ = lean_box(0);
v___x_2137_ = l_List_eraseDupsBy_loop___redArg(v_r_2134_, v_as_2135_, v___x_2136_);
return v___x_2137_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDupsBy(lean_object* v_00_u03b1_2138_, lean_object* v_r_2139_, lean_object* v_as_2140_){
_start:
{
lean_object* v___x_2141_; 
v___x_2141_ = l_List_eraseDupsBy___redArg(v_r_2139_, v_as_2140_);
return v___x_2141_;
}
}
LEAN_EXPORT uint8_t l_List_eraseDups___redArg___lam__0(lean_object* v_inst_2142_, lean_object* v_x1_2143_, lean_object* v_x2_2144_){
_start:
{
lean_object* v___x_2145_; uint8_t v___x_2146_; 
v___x_2145_ = lean_apply_2(v_inst_2142_, v_x1_2143_, v_x2_2144_);
v___x_2146_ = lean_unbox(v___x_2145_);
return v___x_2146_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups___redArg___lam__0___boxed(lean_object* v_inst_2147_, lean_object* v_x1_2148_, lean_object* v_x2_2149_){
_start:
{
uint8_t v_res_2150_; lean_object* v_r_2151_; 
v_res_2150_ = l_List_eraseDups___redArg___lam__0(v_inst_2147_, v_x1_2148_, v_x2_2149_);
v_r_2151_ = lean_box(v_res_2150_);
return v_r_2151_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups___redArg(lean_object* v_inst_2152_, lean_object* v_as_2153_){
_start:
{
lean_object* v___f_2154_; lean_object* v___x_2155_; 
v___f_2154_ = lean_alloc_closure((void*)(l_List_eraseDups___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2154_, 0, v_inst_2152_);
v___x_2155_ = l_List_eraseDupsBy___redArg(v___f_2154_, v_as_2153_);
return v___x_2155_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups(lean_object* v_00_u03b1_2156_, lean_object* v_inst_2157_, lean_object* v_as_2158_){
_start:
{
lean_object* v___x_2159_; 
v___x_2159_ = l_List_eraseDups___redArg(v_inst_2157_, v_as_2158_);
return v___x_2159_;
}
}
LEAN_EXPORT lean_object* l_List_eraseRepsBy_loop___redArg(lean_object* v_r_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_){
_start:
{
if (lean_obj_tag(v_a_2162_) == 0)
{
lean_object* v___x_2164_; lean_object* v___x_2165_; 
lean_dec_ref(v_r_2160_);
v___x_2164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2164_, 0, v_a_2161_);
lean_ctor_set(v___x_2164_, 1, v_a_2163_);
v___x_2165_ = l_List_reverse___redArg(v___x_2164_);
return v___x_2165_;
}
else
{
lean_object* v_head_2166_; lean_object* v_tail_2167_; lean_object* v___x_2169_; uint8_t v_isShared_2170_; uint8_t v_isSharedCheck_2178_; 
v_head_2166_ = lean_ctor_get(v_a_2162_, 0);
v_tail_2167_ = lean_ctor_get(v_a_2162_, 1);
v_isSharedCheck_2178_ = !lean_is_exclusive(v_a_2162_);
if (v_isSharedCheck_2178_ == 0)
{
v___x_2169_ = v_a_2162_;
v_isShared_2170_ = v_isSharedCheck_2178_;
goto v_resetjp_2168_;
}
else
{
lean_inc(v_tail_2167_);
lean_inc(v_head_2166_);
lean_dec(v_a_2162_);
v___x_2169_ = lean_box(0);
v_isShared_2170_ = v_isSharedCheck_2178_;
goto v_resetjp_2168_;
}
v_resetjp_2168_:
{
lean_object* v___x_2171_; uint8_t v___x_2172_; 
lean_inc_ref(v_r_2160_);
lean_inc(v_head_2166_);
lean_inc(v_a_2161_);
v___x_2171_ = lean_apply_2(v_r_2160_, v_a_2161_, v_head_2166_);
v___x_2172_ = lean_unbox(v___x_2171_);
if (v___x_2172_ == 0)
{
lean_object* v___x_2174_; 
if (v_isShared_2170_ == 0)
{
lean_ctor_set(v___x_2169_, 1, v_a_2163_);
lean_ctor_set(v___x_2169_, 0, v_a_2161_);
v___x_2174_ = v___x_2169_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v_a_2161_);
lean_ctor_set(v_reuseFailAlloc_2176_, 1, v_a_2163_);
v___x_2174_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
v_a_2161_ = v_head_2166_;
v_a_2162_ = v_tail_2167_;
v_a_2163_ = v___x_2174_;
goto _start;
}
}
else
{
lean_del_object(v___x_2169_);
lean_dec(v_head_2166_);
v_a_2162_ = v_tail_2167_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_eraseRepsBy_loop(lean_object* v_00_u03b1_2179_, lean_object* v_r_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_){
_start:
{
lean_object* v___x_2184_; 
v___x_2184_ = l_List_eraseRepsBy_loop___redArg(v_r_2180_, v_a_2181_, v_a_2182_, v_a_2183_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l_List_eraseRepsBy___redArg(lean_object* v_r_2185_, lean_object* v_x_2186_){
_start:
{
if (lean_obj_tag(v_x_2186_) == 0)
{
lean_dec_ref(v_r_2185_);
return v_x_2186_;
}
else
{
lean_object* v_head_2187_; lean_object* v_tail_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; 
v_head_2187_ = lean_ctor_get(v_x_2186_, 0);
lean_inc(v_head_2187_);
v_tail_2188_ = lean_ctor_get(v_x_2186_, 1);
lean_inc(v_tail_2188_);
lean_dec_ref_known(v_x_2186_, 2);
v___x_2189_ = lean_box(0);
v___x_2190_ = l_List_eraseRepsBy_loop___redArg(v_r_2185_, v_head_2187_, v_tail_2188_, v___x_2189_);
return v___x_2190_;
}
}
}
LEAN_EXPORT lean_object* l_List_eraseRepsBy(lean_object* v_00_u03b1_2191_, lean_object* v_r_2192_, lean_object* v_x_2193_){
_start:
{
lean_object* v___x_2194_; 
v___x_2194_ = l_List_eraseRepsBy___redArg(v_r_2192_, v_x_2193_);
return v___x_2194_;
}
}
LEAN_EXPORT lean_object* l_List_eraseReps___redArg(lean_object* v_inst_2195_, lean_object* v_as_2196_){
_start:
{
lean_object* v___f_2197_; lean_object* v___x_2198_; 
v___f_2197_ = lean_alloc_closure((void*)(l_List_eraseDups___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2197_, 0, v_inst_2195_);
v___x_2198_ = l_List_eraseRepsBy___redArg(v___f_2197_, v_as_2196_);
return v___x_2198_;
}
}
LEAN_EXPORT lean_object* l_List_eraseReps(lean_object* v_00_u03b1_2199_, lean_object* v_inst_2200_, lean_object* v_as_2201_){
_start:
{
lean_object* v___x_2202_; 
v___x_2202_ = l_List_eraseReps___redArg(v_inst_2200_, v_as_2201_);
return v___x_2202_;
}
}
LEAN_EXPORT lean_object* l_List_span_loop___redArg(lean_object* v_p_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_){
_start:
{
if (lean_obj_tag(v_a_2204_) == 0)
{
lean_object* v___x_2206_; lean_object* v___x_2207_; 
lean_dec_ref(v_p_2203_);
v___x_2206_ = l_List_reverse___redArg(v_a_2205_);
v___x_2207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2206_);
lean_ctor_set(v___x_2207_, 1, v_a_2204_);
return v___x_2207_;
}
else
{
lean_object* v_head_2208_; lean_object* v_tail_2209_; lean_object* v___x_2210_; uint8_t v___x_2211_; 
v_head_2208_ = lean_ctor_get(v_a_2204_, 0);
v_tail_2209_ = lean_ctor_get(v_a_2204_, 1);
lean_inc_ref(v_p_2203_);
lean_inc(v_head_2208_);
v___x_2210_ = lean_apply_1(v_p_2203_, v_head_2208_);
v___x_2211_ = lean_unbox(v___x_2210_);
if (v___x_2211_ == 0)
{
lean_object* v___x_2212_; lean_object* v___x_2213_; 
lean_dec_ref(v_p_2203_);
v___x_2212_ = l_List_reverse___redArg(v_a_2205_);
v___x_2213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2212_);
lean_ctor_set(v___x_2213_, 1, v_a_2204_);
return v___x_2213_;
}
else
{
lean_object* v___x_2215_; uint8_t v_isShared_2216_; uint8_t v_isSharedCheck_2221_; 
lean_inc(v_tail_2209_);
lean_inc(v_head_2208_);
v_isSharedCheck_2221_ = !lean_is_exclusive(v_a_2204_);
if (v_isSharedCheck_2221_ == 0)
{
lean_object* v_unused_2222_; lean_object* v_unused_2223_; 
v_unused_2222_ = lean_ctor_get(v_a_2204_, 1);
lean_dec(v_unused_2222_);
v_unused_2223_ = lean_ctor_get(v_a_2204_, 0);
lean_dec(v_unused_2223_);
v___x_2215_ = v_a_2204_;
v_isShared_2216_ = v_isSharedCheck_2221_;
goto v_resetjp_2214_;
}
else
{
lean_dec(v_a_2204_);
v___x_2215_ = lean_box(0);
v_isShared_2216_ = v_isSharedCheck_2221_;
goto v_resetjp_2214_;
}
v_resetjp_2214_:
{
lean_object* v___x_2218_; 
if (v_isShared_2216_ == 0)
{
lean_ctor_set(v___x_2215_, 1, v_a_2205_);
v___x_2218_ = v___x_2215_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2220_; 
v_reuseFailAlloc_2220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2220_, 0, v_head_2208_);
lean_ctor_set(v_reuseFailAlloc_2220_, 1, v_a_2205_);
v___x_2218_ = v_reuseFailAlloc_2220_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
v_a_2204_ = v_tail_2209_;
v_a_2205_ = v___x_2218_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_span_loop(lean_object* v_00_u03b1_2224_, lean_object* v_p_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_){
_start:
{
lean_object* v___x_2228_; 
v___x_2228_ = l_List_span_loop___redArg(v_p_2225_, v_a_2226_, v_a_2227_);
return v___x_2228_;
}
}
LEAN_EXPORT lean_object* l_List_span___redArg(lean_object* v_p_2229_, lean_object* v_as_2230_){
_start:
{
lean_object* v___x_2231_; lean_object* v___x_2232_; 
v___x_2231_ = lean_box(0);
v___x_2232_ = l_List_span_loop___redArg(v_p_2229_, v_as_2230_, v___x_2231_);
return v___x_2232_;
}
}
LEAN_EXPORT lean_object* l_List_span(lean_object* v_00_u03b1_2233_, lean_object* v_p_2234_, lean_object* v_as_2235_){
_start:
{
lean_object* v___x_2236_; lean_object* v___x_2237_; 
v___x_2236_ = lean_box(0);
v___x_2237_ = l_List_span_loop___redArg(v_p_2234_, v_as_2235_, v___x_2236_);
return v___x_2237_;
}
}
LEAN_EXPORT lean_object* l_List_splitBy_loop___redArg(lean_object* v_R_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_){
_start:
{
if (lean_obj_tag(v_a_2239_) == 0)
{
lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
lean_dec_ref(v_R_2238_);
v___x_2243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2243_, 0, v_a_2240_);
lean_ctor_set(v___x_2243_, 1, v_a_2241_);
v___x_2244_ = l_List_reverse___redArg(v___x_2243_);
v___x_2245_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2245_, 0, v___x_2244_);
lean_ctor_set(v___x_2245_, 1, v_a_2242_);
v___x_2246_ = l_List_reverse___redArg(v___x_2245_);
return v___x_2246_;
}
else
{
lean_object* v_head_2247_; lean_object* v_tail_2248_; lean_object* v___x_2250_; uint8_t v_isShared_2251_; uint8_t v_isSharedCheck_2265_; 
v_head_2247_ = lean_ctor_get(v_a_2239_, 0);
v_tail_2248_ = lean_ctor_get(v_a_2239_, 1);
v_isSharedCheck_2265_ = !lean_is_exclusive(v_a_2239_);
if (v_isSharedCheck_2265_ == 0)
{
v___x_2250_ = v_a_2239_;
v_isShared_2251_ = v_isSharedCheck_2265_;
goto v_resetjp_2249_;
}
else
{
lean_inc(v_tail_2248_);
lean_inc(v_head_2247_);
lean_dec(v_a_2239_);
v___x_2250_ = lean_box(0);
v_isShared_2251_ = v_isSharedCheck_2265_;
goto v_resetjp_2249_;
}
v_resetjp_2249_:
{
lean_object* v___x_2252_; uint8_t v___x_2253_; 
lean_inc_ref(v_R_2238_);
lean_inc(v_head_2247_);
lean_inc(v_a_2240_);
v___x_2252_ = lean_apply_2(v_R_2238_, v_a_2240_, v_head_2247_);
v___x_2253_ = lean_unbox(v___x_2252_);
if (v___x_2253_ == 0)
{
lean_object* v___x_2254_; lean_object* v___x_2256_; 
v___x_2254_ = lean_box(0);
if (v_isShared_2251_ == 0)
{
lean_ctor_set(v___x_2250_, 1, v_a_2241_);
lean_ctor_set(v___x_2250_, 0, v_a_2240_);
v___x_2256_ = v___x_2250_;
goto v_reusejp_2255_;
}
else
{
lean_object* v_reuseFailAlloc_2260_; 
v_reuseFailAlloc_2260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2260_, 0, v_a_2240_);
lean_ctor_set(v_reuseFailAlloc_2260_, 1, v_a_2241_);
v___x_2256_ = v_reuseFailAlloc_2260_;
goto v_reusejp_2255_;
}
v_reusejp_2255_:
{
lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2257_ = l_List_reverse___redArg(v___x_2256_);
v___x_2258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2258_, 0, v___x_2257_);
lean_ctor_set(v___x_2258_, 1, v_a_2242_);
v_a_2239_ = v_tail_2248_;
v_a_2240_ = v_head_2247_;
v_a_2241_ = v___x_2254_;
v_a_2242_ = v___x_2258_;
goto _start;
}
}
else
{
lean_object* v___x_2262_; 
if (v_isShared_2251_ == 0)
{
lean_ctor_set(v___x_2250_, 1, v_a_2241_);
lean_ctor_set(v___x_2250_, 0, v_a_2240_);
v___x_2262_ = v___x_2250_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v_a_2240_);
lean_ctor_set(v_reuseFailAlloc_2264_, 1, v_a_2241_);
v___x_2262_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
v_a_2239_ = v_tail_2248_;
v_a_2240_ = v_head_2247_;
v_a_2241_ = v___x_2262_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_splitBy_loop(lean_object* v_00_u03b1_2266_, lean_object* v_R_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_){
_start:
{
lean_object* v___x_2272_; 
v___x_2272_ = l_List_splitBy_loop___redArg(v_R_2267_, v_a_2268_, v_a_2269_, v_a_2270_, v_a_2271_);
return v___x_2272_;
}
}
LEAN_EXPORT lean_object* l_List_splitBy___redArg(lean_object* v_R_2273_, lean_object* v_x_2274_){
_start:
{
if (lean_obj_tag(v_x_2274_) == 0)
{
lean_object* v___x_2275_; 
lean_dec_ref(v_R_2273_);
v___x_2275_ = lean_box(0);
return v___x_2275_;
}
else
{
lean_object* v_head_2276_; lean_object* v_tail_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; 
v_head_2276_ = lean_ctor_get(v_x_2274_, 0);
lean_inc(v_head_2276_);
v_tail_2277_ = lean_ctor_get(v_x_2274_, 1);
lean_inc(v_tail_2277_);
lean_dec_ref_known(v_x_2274_, 2);
v___x_2278_ = lean_box(0);
v___x_2279_ = l_List_splitBy_loop___redArg(v_R_2273_, v_tail_2277_, v_head_2276_, v___x_2278_, v___x_2278_);
return v___x_2279_;
}
}
}
LEAN_EXPORT lean_object* l_List_splitBy(lean_object* v_00_u03b1_2280_, lean_object* v_R_2281_, lean_object* v_x_2282_){
_start:
{
lean_object* v___x_2283_; 
v___x_2283_ = l_List_splitBy___redArg(v_R_2281_, v_x_2282_);
return v___x_2283_;
}
}
LEAN_EXPORT uint8_t l_List_removeAll___redArg___lam__0(lean_object* v_inst_2284_, lean_object* v_ys_2285_, lean_object* v_x_2286_){
_start:
{
uint8_t v___x_2287_; 
v___x_2287_ = l_List_elem___redArg(v_inst_2284_, v_x_2286_, v_ys_2285_);
if (v___x_2287_ == 0)
{
uint8_t v___x_2288_; 
v___x_2288_ = 1;
return v___x_2288_;
}
else
{
uint8_t v___x_2289_; 
v___x_2289_ = 0;
return v___x_2289_;
}
}
}
LEAN_EXPORT lean_object* l_List_removeAll___redArg___lam__0___boxed(lean_object* v_inst_2290_, lean_object* v_ys_2291_, lean_object* v_x_2292_){
_start:
{
uint8_t v_res_2293_; lean_object* v_r_2294_; 
v_res_2293_ = l_List_removeAll___redArg___lam__0(v_inst_2290_, v_ys_2291_, v_x_2292_);
v_r_2294_ = lean_box(v_res_2293_);
return v_r_2294_;
}
}
LEAN_EXPORT lean_object* l_List_removeAll___redArg(lean_object* v_inst_2295_, lean_object* v_xs_2296_, lean_object* v_ys_2297_){
_start:
{
lean_object* v___f_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; 
v___f_2298_ = lean_alloc_closure((void*)(l_List_removeAll___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2298_, 0, v_inst_2295_);
lean_closure_set(v___f_2298_, 1, v_ys_2297_);
v___x_2299_ = lean_box(0);
v___x_2300_ = l_List_filterTR_loop___redArg(v___f_2298_, v_xs_2296_, v___x_2299_);
return v___x_2300_;
}
}
LEAN_EXPORT lean_object* l_List_removeAll(lean_object* v_00_u03b1_2301_, lean_object* v_inst_2302_, lean_object* v_xs_2303_, lean_object* v_ys_2304_){
_start:
{
lean_object* v___x_2305_; 
v___x_2305_ = l_List_removeAll___redArg(v_inst_2302_, v_xs_2303_, v_ys_2304_);
return v___x_2305_;
}
}
LEAN_EXPORT lean_object* l_List_range_x27TR_go(lean_object* v_step_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_){
_start:
{
lean_object* v_zero_2310_; uint8_t v_isZero_2311_; 
v_zero_2310_ = lean_unsigned_to_nat(0u);
v_isZero_2311_ = lean_nat_dec_eq(v_a_2307_, v_zero_2310_);
if (v_isZero_2311_ == 1)
{
lean_dec(v_a_2308_);
lean_dec(v_a_2307_);
return v_a_2309_;
}
else
{
lean_object* v_one_2312_; lean_object* v_n_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; 
v_one_2312_ = lean_unsigned_to_nat(1u);
v_n_2313_ = lean_nat_sub(v_a_2307_, v_one_2312_);
lean_dec(v_a_2307_);
v___x_2314_ = lean_nat_sub(v_a_2308_, v_step_2306_);
lean_dec(v_a_2308_);
lean_inc(v___x_2314_);
v___x_2315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2314_);
lean_ctor_set(v___x_2315_, 1, v_a_2309_);
v_a_2307_ = v_n_2313_;
v_a_2308_ = v___x_2314_;
v_a_2309_ = v___x_2315_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_range_x27TR_go___boxed(lean_object* v_step_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_){
_start:
{
lean_object* v_res_2321_; 
v_res_2321_ = l_List_range_x27TR_go(v_step_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
lean_dec(v_step_2317_);
return v_res_2321_;
}
}
LEAN_EXPORT lean_object* l_List_range_x27TR(lean_object* v_s_2322_, lean_object* v_n_2323_, lean_object* v_step_2324_){
_start:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; 
v___x_2325_ = lean_nat_mul(v_step_2324_, v_n_2323_);
v___x_2326_ = lean_nat_add(v_s_2322_, v___x_2325_);
lean_dec(v___x_2325_);
v___x_2327_ = lean_box(0);
v___x_2328_ = l_List_range_x27TR_go(v_step_2324_, v_n_2323_, v___x_2326_, v___x_2327_);
return v___x_2328_;
}
}
LEAN_EXPORT lean_object* l_List_range_x27TR___boxed(lean_object* v_s_2329_, lean_object* v_n_2330_, lean_object* v_step_2331_){
_start:
{
lean_object* v_res_2332_; 
v_res_2332_ = l_List_range_x27TR(v_s_2329_, v_n_2330_, v_step_2331_);
lean_dec(v_step_2331_);
lean_dec(v_s_2329_);
return v_res_2332_;
}
}
lean_object* runtime_initialize_Init_Data_List_Notation(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Zero(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Tactics(uint8_t builtin);
lean_object* runtime_initialize_Init_SimpLemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_List_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_List_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Zero(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_SimpLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_List_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_List_lex___auto__1 = _init_l_List_lex___auto__1();
lean_mark_persistent(l_List_lex___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_List_Notation(uint8_t builtin);
lean_object* initialize_Init_Data_Zero(uint8_t builtin);
lean_object* initialize_Init_Grind_Tactics(uint8_t builtin);
lean_object* initialize_Init_SimpLemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_List_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_List_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Zero(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_SimpLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_List_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_List_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
