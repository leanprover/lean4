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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Basic_0__List_beq_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Basic_0__List_beq_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Basic_0__List_beq_match__1_splitter___redArg(lean_object* v_x_6_, lean_object* v_x_7_, lean_object* v_h__1_8_, lean_object* v_h__2_9_, lean_object* v_h__3_10_, lean_object* v_h__4_11_){
_start:
{
if (lean_obj_tag(v_x_6_) == 0)
{
lean_dec(v_h__4_11_);
lean_dec(v_h__2_9_);
if (lean_obj_tag(v_x_7_) == 0)
{
lean_object* v___x_12_; lean_object* v___x_13_; 
lean_dec(v_h__3_10_);
v___x_12_ = lean_box(0);
v___x_13_ = lean_apply_1(v_h__1_8_, v___x_12_);
return v___x_13_;
}
else
{
lean_object* v_head_14_; lean_object* v_tail_15_; lean_object* v___x_16_; 
lean_dec(v_h__1_8_);
v_head_14_ = lean_ctor_get(v_x_7_, 0);
lean_inc(v_head_14_);
v_tail_15_ = lean_ctor_get(v_x_7_, 1);
lean_inc(v_tail_15_);
lean_dec_ref_known(v_x_7_, 2);
v___x_16_ = lean_apply_2(v_h__3_10_, v_head_14_, v_tail_15_);
return v___x_16_;
}
}
else
{
lean_dec(v_h__3_10_);
lean_dec(v_h__1_8_);
if (lean_obj_tag(v_x_7_) == 0)
{
lean_object* v_head_17_; lean_object* v_tail_18_; lean_object* v___x_19_; 
lean_dec(v_h__4_11_);
v_head_17_ = lean_ctor_get(v_x_6_, 0);
lean_inc(v_head_17_);
v_tail_18_ = lean_ctor_get(v_x_6_, 1);
lean_inc(v_tail_18_);
lean_dec_ref_known(v_x_6_, 2);
v___x_19_ = lean_apply_2(v_h__2_9_, v_head_17_, v_tail_18_);
return v___x_19_;
}
else
{
lean_object* v_head_20_; lean_object* v_tail_21_; lean_object* v_head_22_; lean_object* v_tail_23_; lean_object* v___x_24_; 
lean_dec(v_h__2_9_);
v_head_20_ = lean_ctor_get(v_x_6_, 0);
lean_inc(v_head_20_);
v_tail_21_ = lean_ctor_get(v_x_6_, 1);
lean_inc(v_tail_21_);
lean_dec_ref_known(v_x_6_, 2);
v_head_22_ = lean_ctor_get(v_x_7_, 0);
lean_inc(v_head_22_);
v_tail_23_ = lean_ctor_get(v_x_7_, 1);
lean_inc(v_tail_23_);
lean_dec_ref_known(v_x_7_, 2);
v___x_24_ = lean_apply_4(v_h__4_11_, v_head_20_, v_tail_21_, v_head_22_, v_tail_23_);
return v___x_24_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Basic_0__List_beq_match__1_splitter(lean_object* v_00_u03b1_25_, lean_object* v_motive_26_, lean_object* v_x_27_, lean_object* v_x_28_, lean_object* v_h__1_29_, lean_object* v_h__2_30_, lean_object* v_h__3_31_, lean_object* v_h__4_32_){
_start:
{
if (lean_obj_tag(v_x_27_) == 0)
{
lean_dec(v_h__4_32_);
lean_dec(v_h__2_30_);
if (lean_obj_tag(v_x_28_) == 0)
{
lean_object* v___x_33_; lean_object* v___x_34_; 
lean_dec(v_h__3_31_);
v___x_33_ = lean_box(0);
v___x_34_ = lean_apply_1(v_h__1_29_, v___x_33_);
return v___x_34_;
}
else
{
lean_object* v_head_35_; lean_object* v_tail_36_; lean_object* v___x_37_; 
lean_dec(v_h__1_29_);
v_head_35_ = lean_ctor_get(v_x_28_, 0);
lean_inc(v_head_35_);
v_tail_36_ = lean_ctor_get(v_x_28_, 1);
lean_inc(v_tail_36_);
lean_dec_ref_known(v_x_28_, 2);
v___x_37_ = lean_apply_2(v_h__3_31_, v_head_35_, v_tail_36_);
return v___x_37_;
}
}
else
{
lean_dec(v_h__3_31_);
lean_dec(v_h__1_29_);
if (lean_obj_tag(v_x_28_) == 0)
{
lean_object* v_head_38_; lean_object* v_tail_39_; lean_object* v___x_40_; 
lean_dec(v_h__4_32_);
v_head_38_ = lean_ctor_get(v_x_27_, 0);
lean_inc(v_head_38_);
v_tail_39_ = lean_ctor_get(v_x_27_, 1);
lean_inc(v_tail_39_);
lean_dec_ref_known(v_x_27_, 2);
v___x_40_ = lean_apply_2(v_h__2_30_, v_head_38_, v_tail_39_);
return v___x_40_;
}
else
{
lean_object* v_head_41_; lean_object* v_tail_42_; lean_object* v_head_43_; lean_object* v_tail_44_; lean_object* v___x_45_; 
lean_dec(v_h__2_30_);
v_head_41_ = lean_ctor_get(v_x_27_, 0);
lean_inc(v_head_41_);
v_tail_42_ = lean_ctor_get(v_x_27_, 1);
lean_inc(v_tail_42_);
lean_dec_ref_known(v_x_27_, 2);
v_head_43_ = lean_ctor_get(v_x_28_, 0);
lean_inc(v_head_43_);
v_tail_44_ = lean_ctor_get(v_x_28_, 1);
lean_inc(v_tail_44_);
lean_dec_ref_known(v_x_28_, 2);
v___x_45_ = lean_apply_4(v_h__4_32_, v_head_41_, v_tail_42_, v_head_43_, v_tail_44_);
return v___x_45_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_isEqv___redArg(lean_object* v_x_46_, lean_object* v_x_47_, lean_object* v_x_48_){
_start:
{
if (lean_obj_tag(v_x_46_) == 0)
{
lean_dec_ref(v_x_48_);
if (lean_obj_tag(v_x_47_) == 0)
{
uint8_t v___x_49_; 
v___x_49_ = 1;
return v___x_49_;
}
else
{
uint8_t v___x_50_; 
lean_dec_ref_known(v_x_47_, 2);
v___x_50_ = 0;
return v___x_50_;
}
}
else
{
if (lean_obj_tag(v_x_47_) == 0)
{
uint8_t v___x_51_; 
lean_dec_ref_known(v_x_46_, 2);
lean_dec_ref(v_x_48_);
v___x_51_ = 0;
return v___x_51_;
}
else
{
lean_object* v_head_52_; lean_object* v_tail_53_; lean_object* v_head_54_; lean_object* v_tail_55_; lean_object* v___x_56_; uint8_t v___x_57_; 
v_head_52_ = lean_ctor_get(v_x_46_, 0);
lean_inc(v_head_52_);
v_tail_53_ = lean_ctor_get(v_x_46_, 1);
lean_inc(v_tail_53_);
lean_dec_ref_known(v_x_46_, 2);
v_head_54_ = lean_ctor_get(v_x_47_, 0);
lean_inc(v_head_54_);
v_tail_55_ = lean_ctor_get(v_x_47_, 1);
lean_inc(v_tail_55_);
lean_dec_ref_known(v_x_47_, 2);
lean_inc_ref(v_x_48_);
v___x_56_ = lean_apply_2(v_x_48_, v_head_52_, v_head_54_);
v___x_57_ = lean_unbox(v___x_56_);
if (v___x_57_ == 0)
{
uint8_t v___x_58_; 
lean_dec(v_tail_55_);
lean_dec(v_tail_53_);
lean_dec_ref(v_x_48_);
v___x_58_ = lean_unbox(v___x_56_);
return v___x_58_;
}
else
{
v_x_46_ = v_tail_53_;
v_x_47_ = v_tail_55_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_isEqv___redArg___boxed(lean_object* v_x_60_, lean_object* v_x_61_, lean_object* v_x_62_){
_start:
{
uint8_t v_res_63_; lean_object* v_r_64_; 
v_res_63_ = l_List_isEqv___redArg(v_x_60_, v_x_61_, v_x_62_);
v_r_64_ = lean_box(v_res_63_);
return v_r_64_;
}
}
LEAN_EXPORT uint8_t l_List_isEqv(lean_object* v_00_u03b1_65_, lean_object* v_x_66_, lean_object* v_x_67_, lean_object* v_x_68_){
_start:
{
uint8_t v___x_69_; 
v___x_69_ = l_List_isEqv___redArg(v_x_66_, v_x_67_, v_x_68_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_List_isEqv___boxed(lean_object* v_00_u03b1_70_, lean_object* v_x_71_, lean_object* v_x_72_, lean_object* v_x_73_){
_start:
{
uint8_t v_res_74_; lean_object* v_r_75_; 
v_res_74_ = l_List_isEqv(v_00_u03b1_70_, v_x_71_, v_x_72_, v_x_73_);
v_r_75_ = lean_box(v_res_74_);
return v_r_75_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLex___redArg(lean_object* v_inst_76_, lean_object* v_h_77_, lean_object* v_x_78_, lean_object* v_x_79_){
_start:
{
if (lean_obj_tag(v_x_78_) == 0)
{
lean_dec_ref(v_h_77_);
lean_dec_ref(v_inst_76_);
if (lean_obj_tag(v_x_79_) == 0)
{
uint8_t v___x_80_; 
v___x_80_ = 0;
return v___x_80_;
}
else
{
uint8_t v___x_81_; 
lean_dec_ref_known(v_x_79_, 2);
v___x_81_ = 1;
return v___x_81_;
}
}
else
{
if (lean_obj_tag(v_x_79_) == 0)
{
uint8_t v___x_82_; 
lean_dec_ref_known(v_x_78_, 2);
lean_dec_ref(v_h_77_);
lean_dec_ref(v_inst_76_);
v___x_82_ = 0;
return v___x_82_;
}
else
{
lean_object* v_head_83_; lean_object* v_tail_84_; lean_object* v_head_85_; lean_object* v_tail_86_; lean_object* v_decide_87_; uint8_t v___x_88_; 
v_head_83_ = lean_ctor_get(v_x_78_, 0);
lean_inc_n(v_head_83_, 2);
v_tail_84_ = lean_ctor_get(v_x_78_, 1);
lean_inc(v_tail_84_);
lean_dec_ref_known(v_x_78_, 2);
v_head_85_ = lean_ctor_get(v_x_79_, 0);
lean_inc_n(v_head_85_, 2);
v_tail_86_ = lean_ctor_get(v_x_79_, 1);
lean_inc(v_tail_86_);
lean_dec_ref_known(v_x_79_, 2);
lean_inc_ref(v_h_77_);
v_decide_87_ = lean_apply_2(v_h_77_, v_head_83_, v_head_85_);
v___x_88_ = lean_unbox(v_decide_87_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; uint8_t v___x_90_; 
lean_inc_ref(v_inst_76_);
v___x_89_ = lean_apply_2(v_inst_76_, v_head_83_, v_head_85_);
v___x_90_ = lean_unbox(v___x_89_);
if (v___x_90_ == 0)
{
uint8_t v___x_91_; 
lean_dec(v_tail_86_);
lean_dec(v_tail_84_);
lean_dec_ref(v_h_77_);
lean_dec_ref(v_inst_76_);
v___x_91_ = lean_unbox(v___x_89_);
return v___x_91_;
}
else
{
uint8_t v_decide_92_; 
v_decide_92_ = l_List_decidableLex___redArg(v_inst_76_, v_h_77_, v_tail_84_, v_tail_86_);
if (v_decide_92_ == 0)
{
return v_decide_92_;
}
else
{
uint8_t v___x_93_; 
v___x_93_ = lean_unbox(v___x_89_);
return v___x_93_;
}
}
}
else
{
uint8_t v___x_94_; 
lean_dec(v_tail_86_);
lean_dec(v_head_85_);
lean_dec(v_tail_84_);
lean_dec(v_head_83_);
lean_dec_ref(v_h_77_);
lean_dec_ref(v_inst_76_);
v___x_94_ = lean_unbox(v_decide_87_);
return v___x_94_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_decidableLex___redArg___boxed(lean_object* v_inst_95_, lean_object* v_h_96_, lean_object* v_x_97_, lean_object* v_x_98_){
_start:
{
uint8_t v_res_99_; lean_object* v_r_100_; 
v_res_99_ = l_List_decidableLex___redArg(v_inst_95_, v_h_96_, v_x_97_, v_x_98_);
v_r_100_ = lean_box(v_res_99_);
return v_r_100_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLex(lean_object* v_00_u03b1_101_, lean_object* v_inst_102_, lean_object* v_r_103_, lean_object* v_h_104_, lean_object* v_x_105_, lean_object* v_x_106_){
_start:
{
uint8_t v___x_107_; 
v___x_107_ = l_List_decidableLex___redArg(v_inst_102_, v_h_104_, v_x_105_, v_x_106_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_List_decidableLex___boxed(lean_object* v_00_u03b1_108_, lean_object* v_inst_109_, lean_object* v_r_110_, lean_object* v_h_111_, lean_object* v_x_112_, lean_object* v_x_113_){
_start:
{
uint8_t v_res_114_; lean_object* v_r_115_; 
v_res_114_ = l_List_decidableLex(v_00_u03b1_108_, v_inst_109_, v_r_110_, v_h_111_, v_x_112_, v_x_113_);
v_r_115_ = lean_box(v_res_114_);
return v_r_115_;
}
}
LEAN_EXPORT lean_object* l_List_instLT___redArg(){
_start:
{
lean_object* v___x_117_; 
v___x_117_ = lean_box(0);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_List_instLT___redArg___boxed(lean_object* v___dummy_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l_List_instLT___redArg();
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l_List_instLT(lean_object* v_00_u03b1_120_, lean_object* v_inst_121_){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = lean_box(0);
return v___x_122_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLT___redArg(lean_object* v_inst_123_, lean_object* v_inst_124_, lean_object* v_l_u2081_125_, lean_object* v_l_u2082_126_){
_start:
{
uint8_t v___x_127_; 
v___x_127_ = l_List_decidableLex___redArg(v_inst_123_, v_inst_124_, v_l_u2081_125_, v_l_u2082_126_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l_List_decidableLT___redArg___boxed(lean_object* v_inst_128_, lean_object* v_inst_129_, lean_object* v_l_u2081_130_, lean_object* v_l_u2082_131_){
_start:
{
uint8_t v_res_132_; lean_object* v_r_133_; 
v_res_132_ = l_List_decidableLT___redArg(v_inst_128_, v_inst_129_, v_l_u2081_130_, v_l_u2082_131_);
v_r_133_ = lean_box(v_res_132_);
return v_r_133_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLT(lean_object* v_00_u03b1_134_, lean_object* v_inst_135_, lean_object* v_inst_136_, lean_object* v_inst_137_, lean_object* v_l_u2081_138_, lean_object* v_l_u2082_139_){
_start:
{
uint8_t v___x_140_; 
v___x_140_ = l_List_decidableLex___redArg(v_inst_135_, v_inst_137_, v_l_u2081_138_, v_l_u2082_139_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_List_decidableLT___boxed(lean_object* v_00_u03b1_141_, lean_object* v_inst_142_, lean_object* v_inst_143_, lean_object* v_inst_144_, lean_object* v_l_u2081_145_, lean_object* v_l_u2082_146_){
_start:
{
uint8_t v_res_147_; lean_object* v_r_148_; 
v_res_147_ = l_List_decidableLT(v_00_u03b1_141_, v_inst_142_, v_inst_143_, v_inst_144_, v_l_u2081_145_, v_l_u2082_146_);
v_r_148_ = lean_box(v_res_147_);
return v_r_148_;
}
}
LEAN_EXPORT lean_object* l_List_instLE___redArg(){
_start:
{
lean_object* v___x_150_; 
v___x_150_ = lean_box(0);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l_List_instLE___redArg___boxed(lean_object* v___dummy_151_){
_start:
{
lean_object* v_res_152_; 
v_res_152_ = l_List_instLE___redArg();
return v_res_152_;
}
}
LEAN_EXPORT lean_object* l_List_instLE(lean_object* v_00_u03b1_153_, lean_object* v_inst_154_){
_start:
{
lean_object* v___x_155_; 
v___x_155_ = lean_box(0);
return v___x_155_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLE___redArg(lean_object* v_inst_156_, lean_object* v_inst_157_, lean_object* v_l_u2081_158_, lean_object* v_l_u2082_159_){
_start:
{
uint8_t v___x_160_; 
v___x_160_ = l_List_decidableLex___redArg(v_inst_156_, v_inst_157_, v_l_u2082_159_, v_l_u2081_158_);
if (v___x_160_ == 0)
{
uint8_t v___x_161_; 
v___x_161_ = 1;
return v___x_161_;
}
else
{
uint8_t v___x_162_; 
v___x_162_ = 0;
return v___x_162_;
}
}
}
LEAN_EXPORT lean_object* l_List_decidableLE___redArg___boxed(lean_object* v_inst_163_, lean_object* v_inst_164_, lean_object* v_l_u2081_165_, lean_object* v_l_u2082_166_){
_start:
{
uint8_t v_res_167_; lean_object* v_r_168_; 
v_res_167_ = l_List_decidableLE___redArg(v_inst_163_, v_inst_164_, v_l_u2081_165_, v_l_u2082_166_);
v_r_168_ = lean_box(v_res_167_);
return v_r_168_;
}
}
LEAN_EXPORT uint8_t l_List_decidableLE(lean_object* v_00_u03b1_169_, lean_object* v_inst_170_, lean_object* v_inst_171_, lean_object* v_inst_172_, lean_object* v_l_u2081_173_, lean_object* v_l_u2082_174_){
_start:
{
uint8_t v___x_175_; 
v___x_175_ = l_List_decidableLE___redArg(v_inst_170_, v_inst_172_, v_l_u2081_173_, v_l_u2082_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l_List_decidableLE___boxed(lean_object* v_00_u03b1_176_, lean_object* v_inst_177_, lean_object* v_inst_178_, lean_object* v_inst_179_, lean_object* v_l_u2081_180_, lean_object* v_l_u2082_181_){
_start:
{
uint8_t v_res_182_; lean_object* v_r_183_; 
v_res_182_ = l_List_decidableLE(v_00_u03b1_176_, v_inst_177_, v_inst_178_, v_inst_179_, v_l_u2081_180_, v_l_u2082_181_);
v_r_183_ = lean_box(v_res_182_);
return v_r_183_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__12(void){
_start:
{
lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_210_ = ((lean_object*)(l_List_lex___auto__1___closed__10));
v___x_211_ = l_Lean_mkAtom(v___x_210_);
return v___x_211_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__13(void){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_212_ = lean_obj_once(&l_List_lex___auto__1___closed__12, &l_List_lex___auto__1___closed__12_once, _init_l_List_lex___auto__1___closed__12);
v___x_213_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_214_ = lean_array_push(v___x_213_, v___x_212_);
return v___x_214_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__20(void){
_start:
{
lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_229_ = ((lean_object*)(l_List_lex___auto__1___closed__19));
v___x_230_ = l_Lean_mkAtom(v___x_229_);
return v___x_230_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__21(void){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_231_ = lean_obj_once(&l_List_lex___auto__1___closed__20, &l_List_lex___auto__1___closed__20_once, _init_l_List_lex___auto__1___closed__20);
v___x_232_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_233_ = lean_array_push(v___x_232_, v___x_231_);
return v___x_233_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__27(void){
_start:
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_247_ = ((lean_object*)(l_List_lex___auto__1___closed__26));
v___x_248_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_249_ = lean_array_push(v___x_248_, v___x_247_);
return v___x_249_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__28(void){
_start:
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_250_ = lean_obj_once(&l_List_lex___auto__1___closed__27, &l_List_lex___auto__1___closed__27_once, _init_l_List_lex___auto__1___closed__27);
v___x_251_ = ((lean_object*)(l_List_lex___auto__1___closed__23));
v___x_252_ = lean_box(2);
v___x_253_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_253_, 0, v___x_252_);
lean_ctor_set(v___x_253_, 1, v___x_251_);
lean_ctor_set(v___x_253_, 2, v___x_250_);
return v___x_253_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__29(void){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_254_ = lean_obj_once(&l_List_lex___auto__1___closed__28, &l_List_lex___auto__1___closed__28_once, _init_l_List_lex___auto__1___closed__28);
v___x_255_ = lean_obj_once(&l_List_lex___auto__1___closed__21, &l_List_lex___auto__1___closed__21_once, _init_l_List_lex___auto__1___closed__21);
v___x_256_ = lean_array_push(v___x_255_, v___x_254_);
return v___x_256_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__30(void){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_257_ = lean_obj_once(&l_List_lex___auto__1___closed__29, &l_List_lex___auto__1___closed__29_once, _init_l_List_lex___auto__1___closed__29);
v___x_258_ = ((lean_object*)(l_List_lex___auto__1___closed__18));
v___x_259_ = lean_box(2);
v___x_260_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v___x_258_);
lean_ctor_set(v___x_260_, 2, v___x_257_);
return v___x_260_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__31(void){
_start:
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_261_ = lean_obj_once(&l_List_lex___auto__1___closed__30, &l_List_lex___auto__1___closed__30_once, _init_l_List_lex___auto__1___closed__30);
v___x_262_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_263_ = lean_array_push(v___x_262_, v___x_261_);
return v___x_263_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__37(void){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_274_ = ((lean_object*)(l_List_lex___auto__1___closed__36));
v___x_275_ = l_Lean_mkAtom(v___x_274_);
return v___x_275_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__38(void){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_276_ = lean_obj_once(&l_List_lex___auto__1___closed__37, &l_List_lex___auto__1___closed__37_once, _init_l_List_lex___auto__1___closed__37);
v___x_277_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_278_ = lean_array_push(v___x_277_, v___x_276_);
return v___x_278_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__39(void){
_start:
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_279_ = lean_obj_once(&l_List_lex___auto__1___closed__28, &l_List_lex___auto__1___closed__28_once, _init_l_List_lex___auto__1___closed__28);
v___x_280_ = lean_obj_once(&l_List_lex___auto__1___closed__38, &l_List_lex___auto__1___closed__38_once, _init_l_List_lex___auto__1___closed__38);
v___x_281_ = lean_array_push(v___x_280_, v___x_279_);
return v___x_281_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__40(void){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_282_ = lean_obj_once(&l_List_lex___auto__1___closed__39, &l_List_lex___auto__1___closed__39_once, _init_l_List_lex___auto__1___closed__39);
v___x_283_ = ((lean_object*)(l_List_lex___auto__1___closed__35));
v___x_284_ = lean_box(2);
v___x_285_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_285_, 0, v___x_284_);
lean_ctor_set(v___x_285_, 1, v___x_283_);
lean_ctor_set(v___x_285_, 2, v___x_282_);
return v___x_285_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__41(void){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_286_ = lean_obj_once(&l_List_lex___auto__1___closed__40, &l_List_lex___auto__1___closed__40_once, _init_l_List_lex___auto__1___closed__40);
v___x_287_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_288_ = lean_array_push(v___x_287_, v___x_286_);
return v___x_288_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__43(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = ((lean_object*)(l_List_lex___auto__1___closed__42));
v___x_291_ = l_Lean_mkAtom(v___x_290_);
return v___x_291_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__44(void){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_292_ = lean_obj_once(&l_List_lex___auto__1___closed__43, &l_List_lex___auto__1___closed__43_once, _init_l_List_lex___auto__1___closed__43);
v___x_293_ = lean_obj_once(&l_List_lex___auto__1___closed__41, &l_List_lex___auto__1___closed__41_once, _init_l_List_lex___auto__1___closed__41);
v___x_294_ = lean_array_push(v___x_293_, v___x_292_);
return v___x_294_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__45(void){
_start:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_295_ = lean_obj_once(&l_List_lex___auto__1___closed__40, &l_List_lex___auto__1___closed__40_once, _init_l_List_lex___auto__1___closed__40);
v___x_296_ = lean_obj_once(&l_List_lex___auto__1___closed__44, &l_List_lex___auto__1___closed__44_once, _init_l_List_lex___auto__1___closed__44);
v___x_297_ = lean_array_push(v___x_296_, v___x_295_);
return v___x_297_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__46(void){
_start:
{
lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; 
v___x_298_ = lean_obj_once(&l_List_lex___auto__1___closed__45, &l_List_lex___auto__1___closed__45_once, _init_l_List_lex___auto__1___closed__45);
v___x_299_ = ((lean_object*)(l_List_lex___auto__1___closed__33));
v___x_300_ = lean_box(2);
v___x_301_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_301_, 0, v___x_300_);
lean_ctor_set(v___x_301_, 1, v___x_299_);
lean_ctor_set(v___x_301_, 2, v___x_298_);
return v___x_301_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__47(void){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_302_ = lean_obj_once(&l_List_lex___auto__1___closed__46, &l_List_lex___auto__1___closed__46_once, _init_l_List_lex___auto__1___closed__46);
v___x_303_ = lean_obj_once(&l_List_lex___auto__1___closed__31, &l_List_lex___auto__1___closed__31_once, _init_l_List_lex___auto__1___closed__31);
v___x_304_ = lean_array_push(v___x_303_, v___x_302_);
return v___x_304_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__49(void){
_start:
{
lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_306_ = ((lean_object*)(l_List_lex___auto__1___closed__48));
v___x_307_ = l_Lean_mkAtom(v___x_306_);
return v___x_307_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__50(void){
_start:
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_308_ = lean_obj_once(&l_List_lex___auto__1___closed__49, &l_List_lex___auto__1___closed__49_once, _init_l_List_lex___auto__1___closed__49);
v___x_309_ = lean_obj_once(&l_List_lex___auto__1___closed__47, &l_List_lex___auto__1___closed__47_once, _init_l_List_lex___auto__1___closed__47);
v___x_310_ = lean_array_push(v___x_309_, v___x_308_);
return v___x_310_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__51(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_311_ = lean_obj_once(&l_List_lex___auto__1___closed__50, &l_List_lex___auto__1___closed__50_once, _init_l_List_lex___auto__1___closed__50);
v___x_312_ = ((lean_object*)(l_List_lex___auto__1___closed__16));
v___x_313_ = lean_box(2);
v___x_314_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_314_, 0, v___x_313_);
lean_ctor_set(v___x_314_, 1, v___x_312_);
lean_ctor_set(v___x_314_, 2, v___x_311_);
return v___x_314_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__52(void){
_start:
{
lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_315_ = lean_obj_once(&l_List_lex___auto__1___closed__51, &l_List_lex___auto__1___closed__51_once, _init_l_List_lex___auto__1___closed__51);
v___x_316_ = lean_obj_once(&l_List_lex___auto__1___closed__13, &l_List_lex___auto__1___closed__13_once, _init_l_List_lex___auto__1___closed__13);
v___x_317_ = lean_array_push(v___x_316_, v___x_315_);
return v___x_317_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__53(void){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_318_ = lean_obj_once(&l_List_lex___auto__1___closed__52, &l_List_lex___auto__1___closed__52_once, _init_l_List_lex___auto__1___closed__52);
v___x_319_ = ((lean_object*)(l_List_lex___auto__1___closed__11));
v___x_320_ = lean_box(2);
v___x_321_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_ctor_set(v___x_321_, 1, v___x_319_);
lean_ctor_set(v___x_321_, 2, v___x_318_);
return v___x_321_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__54(void){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_322_ = lean_obj_once(&l_List_lex___auto__1___closed__53, &l_List_lex___auto__1___closed__53_once, _init_l_List_lex___auto__1___closed__53);
v___x_323_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_324_ = lean_array_push(v___x_323_, v___x_322_);
return v___x_324_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__55(void){
_start:
{
lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_325_ = lean_obj_once(&l_List_lex___auto__1___closed__54, &l_List_lex___auto__1___closed__54_once, _init_l_List_lex___auto__1___closed__54);
v___x_326_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_327_ = lean_box(2);
v___x_328_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_328_, 0, v___x_327_);
lean_ctor_set(v___x_328_, 1, v___x_326_);
lean_ctor_set(v___x_328_, 2, v___x_325_);
return v___x_328_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__56(void){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_329_ = lean_obj_once(&l_List_lex___auto__1___closed__55, &l_List_lex___auto__1___closed__55_once, _init_l_List_lex___auto__1___closed__55);
v___x_330_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_331_ = lean_array_push(v___x_330_, v___x_329_);
return v___x_331_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__57(void){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_332_ = lean_obj_once(&l_List_lex___auto__1___closed__56, &l_List_lex___auto__1___closed__56_once, _init_l_List_lex___auto__1___closed__56);
v___x_333_ = ((lean_object*)(l_List_lex___auto__1___closed__7));
v___x_334_ = lean_box(2);
v___x_335_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
lean_ctor_set(v___x_335_, 1, v___x_333_);
lean_ctor_set(v___x_335_, 2, v___x_332_);
return v___x_335_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__58(void){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_336_ = lean_obj_once(&l_List_lex___auto__1___closed__57, &l_List_lex___auto__1___closed__57_once, _init_l_List_lex___auto__1___closed__57);
v___x_337_ = ((lean_object*)(l_List_lex___auto__1___closed__5));
v___x_338_ = lean_array_push(v___x_337_, v___x_336_);
return v___x_338_;
}
}
static lean_object* _init_l_List_lex___auto__1___closed__59(void){
_start:
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_339_ = lean_obj_once(&l_List_lex___auto__1___closed__58, &l_List_lex___auto__1___closed__58_once, _init_l_List_lex___auto__1___closed__58);
v___x_340_ = ((lean_object*)(l_List_lex___auto__1___closed__4));
v___x_341_ = lean_box(2);
v___x_342_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_342_, 0, v___x_341_);
lean_ctor_set(v___x_342_, 1, v___x_340_);
lean_ctor_set(v___x_342_, 2, v___x_339_);
return v___x_342_;
}
}
static lean_object* _init_l_List_lex___auto__1(void){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = lean_obj_once(&l_List_lex___auto__1___closed__59, &l_List_lex___auto__1___closed__59_once, _init_l_List_lex___auto__1___closed__59);
return v___x_343_;
}
}
LEAN_EXPORT uint8_t l_List_lex___redArg(lean_object* v_inst_344_, lean_object* v_l_u2081_345_, lean_object* v_l_u2082_346_, lean_object* v_lt_347_){
_start:
{
if (lean_obj_tag(v_l_u2081_345_) == 0)
{
lean_dec_ref(v_lt_347_);
lean_dec_ref(v_inst_344_);
if (lean_obj_tag(v_l_u2082_346_) == 0)
{
uint8_t v___x_348_; 
v___x_348_ = 0;
return v___x_348_;
}
else
{
uint8_t v___x_349_; 
lean_dec_ref_known(v_l_u2082_346_, 2);
v___x_349_ = 1;
return v___x_349_;
}
}
else
{
if (lean_obj_tag(v_l_u2082_346_) == 0)
{
uint8_t v___x_350_; 
lean_dec_ref_known(v_l_u2081_345_, 2);
lean_dec_ref(v_lt_347_);
lean_dec_ref(v_inst_344_);
v___x_350_ = 0;
return v___x_350_;
}
else
{
lean_object* v_head_351_; lean_object* v_tail_352_; lean_object* v_head_353_; lean_object* v_tail_354_; lean_object* v___x_355_; uint8_t v___x_356_; 
v_head_351_ = lean_ctor_get(v_l_u2081_345_, 0);
lean_inc_n(v_head_351_, 2);
v_tail_352_ = lean_ctor_get(v_l_u2081_345_, 1);
lean_inc(v_tail_352_);
lean_dec_ref_known(v_l_u2081_345_, 2);
v_head_353_ = lean_ctor_get(v_l_u2082_346_, 0);
lean_inc_n(v_head_353_, 2);
v_tail_354_ = lean_ctor_get(v_l_u2082_346_, 1);
lean_inc(v_tail_354_);
lean_dec_ref_known(v_l_u2082_346_, 2);
lean_inc_ref(v_lt_347_);
v___x_355_ = lean_apply_2(v_lt_347_, v_head_351_, v_head_353_);
v___x_356_ = lean_unbox(v___x_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; uint8_t v___x_358_; 
lean_inc_ref(v_inst_344_);
v___x_357_ = lean_apply_2(v_inst_344_, v_head_351_, v_head_353_);
v___x_358_ = lean_unbox(v___x_357_);
if (v___x_358_ == 0)
{
uint8_t v___x_359_; 
lean_dec(v_tail_354_);
lean_dec(v_tail_352_);
lean_dec_ref(v_lt_347_);
lean_dec_ref(v_inst_344_);
v___x_359_ = lean_unbox(v___x_357_);
return v___x_359_;
}
else
{
v_l_u2081_345_ = v_tail_352_;
v_l_u2082_346_ = v_tail_354_;
goto _start;
}
}
else
{
uint8_t v___x_361_; 
lean_dec(v_tail_354_);
lean_dec(v_head_353_);
lean_dec(v_tail_352_);
lean_dec(v_head_351_);
lean_dec_ref(v_lt_347_);
lean_dec_ref(v_inst_344_);
v___x_361_ = lean_unbox(v___x_355_);
return v___x_361_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_lex___redArg___boxed(lean_object* v_inst_362_, lean_object* v_l_u2081_363_, lean_object* v_l_u2082_364_, lean_object* v_lt_365_){
_start:
{
uint8_t v_res_366_; lean_object* v_r_367_; 
v_res_366_ = l_List_lex___redArg(v_inst_362_, v_l_u2081_363_, v_l_u2082_364_, v_lt_365_);
v_r_367_ = lean_box(v_res_366_);
return v_r_367_;
}
}
LEAN_EXPORT uint8_t l_List_lex(lean_object* v_00_u03b1_368_, lean_object* v_inst_369_, lean_object* v_l_u2081_370_, lean_object* v_l_u2082_371_, lean_object* v_lt_372_){
_start:
{
uint8_t v___x_373_; 
v___x_373_ = l_List_lex___redArg(v_inst_369_, v_l_u2081_370_, v_l_u2082_371_, v_lt_372_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_List_lex___boxed(lean_object* v_00_u03b1_374_, lean_object* v_inst_375_, lean_object* v_l_u2081_376_, lean_object* v_l_u2082_377_, lean_object* v_lt_378_){
_start:
{
uint8_t v_res_379_; lean_object* v_r_380_; 
v_res_379_ = l_List_lex(v_00_u03b1_374_, v_inst_375_, v_l_u2081_376_, v_l_u2082_377_, v_lt_378_);
v_r_380_ = lean_box(v_res_379_);
return v_r_380_;
}
}
LEAN_EXPORT lean_object* l_List_getLast___redArg(lean_object* v_x_381_){
_start:
{
lean_object* v_tail_382_; 
v_tail_382_ = lean_ctor_get(v_x_381_, 1);
if (lean_obj_tag(v_tail_382_) == 0)
{
lean_object* v_head_383_; 
v_head_383_ = lean_ctor_get(v_x_381_, 0);
lean_inc(v_head_383_);
return v_head_383_;
}
else
{
v_x_381_ = v_tail_382_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_getLast___redArg___boxed(lean_object* v_x_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_List_getLast___redArg(v_x_385_);
lean_dec(v_x_385_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_List_getLast(lean_object* v_00_u03b1_387_, lean_object* v_x_388_, lean_object* v_x_389_){
_start:
{
lean_object* v___x_390_; 
v___x_390_ = l_List_getLast___redArg(v_x_388_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_List_getLast___boxed(lean_object* v_00_u03b1_391_, lean_object* v_x_392_, lean_object* v_x_393_){
_start:
{
lean_object* v_res_394_; 
v_res_394_ = l_List_getLast(v_00_u03b1_391_, v_x_392_, v_x_393_);
lean_dec(v_x_392_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l_List_getLast_x3f___redArg(lean_object* v_x_395_){
_start:
{
if (lean_obj_tag(v_x_395_) == 0)
{
lean_object* v___x_396_; 
v___x_396_ = lean_box(0);
return v___x_396_;
}
else
{
lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_397_ = l_List_getLast___redArg(v_x_395_);
v___x_398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
return v___x_398_;
}
}
}
LEAN_EXPORT lean_object* l_List_getLast_x3f___redArg___boxed(lean_object* v_x_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l_List_getLast_x3f___redArg(v_x_399_);
lean_dec(v_x_399_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_List_getLast_x3f(lean_object* v_00_u03b1_401_, lean_object* v_x_402_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = l_List_getLast_x3f___redArg(v_x_402_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_List_getLast_x3f___boxed(lean_object* v_00_u03b1_404_, lean_object* v_x_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_List_getLast_x3f(v_00_u03b1_404_, v_x_405_);
lean_dec(v_x_405_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_List_getLastD___redArg(lean_object* v_x_407_, lean_object* v_x_408_){
_start:
{
if (lean_obj_tag(v_x_407_) == 0)
{
lean_inc(v_x_408_);
return v_x_408_;
}
else
{
lean_object* v___x_409_; 
v___x_409_ = l_List_getLast___redArg(v_x_407_);
return v___x_409_;
}
}
}
LEAN_EXPORT lean_object* l_List_getLastD___redArg___boxed(lean_object* v_x_410_, lean_object* v_x_411_){
_start:
{
lean_object* v_res_412_; 
v_res_412_ = l_List_getLastD___redArg(v_x_410_, v_x_411_);
lean_dec(v_x_411_);
lean_dec(v_x_410_);
return v_res_412_;
}
}
LEAN_EXPORT lean_object* l_List_getLastD(lean_object* v_00_u03b1_413_, lean_object* v_x_414_, lean_object* v_x_415_){
_start:
{
lean_object* v___x_416_; 
v___x_416_ = l_List_getLastD___redArg(v_x_414_, v_x_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_List_getLastD___boxed(lean_object* v_00_u03b1_417_, lean_object* v_x_418_, lean_object* v_x_419_){
_start:
{
lean_object* v_res_420_; 
v_res_420_ = l_List_getLastD(v_00_u03b1_417_, v_x_418_, v_x_419_);
lean_dec(v_x_419_);
lean_dec(v_x_418_);
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l_List_head___redArg(lean_object* v_x_421_){
_start:
{
lean_object* v_head_422_; 
v_head_422_ = lean_ctor_get(v_x_421_, 0);
lean_inc(v_head_422_);
return v_head_422_;
}
}
LEAN_EXPORT lean_object* l_List_head___redArg___boxed(lean_object* v_x_423_){
_start:
{
lean_object* v_res_424_; 
v_res_424_ = l_List_head___redArg(v_x_423_);
lean_dec(v_x_423_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l_List_head(lean_object* v_00_u03b1_425_, lean_object* v_x_426_, lean_object* v_x_427_){
_start:
{
lean_object* v_head_428_; 
v_head_428_ = lean_ctor_get(v_x_426_, 0);
lean_inc(v_head_428_);
return v_head_428_;
}
}
LEAN_EXPORT lean_object* l_List_head___boxed(lean_object* v_00_u03b1_429_, lean_object* v_x_430_, lean_object* v_x_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_List_head(v_00_u03b1_429_, v_x_430_, v_x_431_);
lean_dec(v_x_430_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_List_head_x3f___redArg(lean_object* v_x_433_){
_start:
{
if (lean_obj_tag(v_x_433_) == 0)
{
lean_object* v___x_434_; 
v___x_434_ = lean_box(0);
return v___x_434_;
}
else
{
lean_object* v_head_435_; lean_object* v___x_436_; 
v_head_435_ = lean_ctor_get(v_x_433_, 0);
lean_inc(v_head_435_);
v___x_436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_436_, 0, v_head_435_);
return v___x_436_;
}
}
}
LEAN_EXPORT lean_object* l_List_head_x3f___redArg___boxed(lean_object* v_x_437_){
_start:
{
lean_object* v_res_438_; 
v_res_438_ = l_List_head_x3f___redArg(v_x_437_);
lean_dec(v_x_437_);
return v_res_438_;
}
}
LEAN_EXPORT lean_object* l_List_head_x3f(lean_object* v_00_u03b1_439_, lean_object* v_x_440_){
_start:
{
lean_object* v___x_441_; 
v___x_441_ = l_List_head_x3f___redArg(v_x_440_);
return v___x_441_;
}
}
LEAN_EXPORT lean_object* l_List_head_x3f___boxed(lean_object* v_00_u03b1_442_, lean_object* v_x_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_List_head_x3f(v_00_u03b1_442_, v_x_443_);
lean_dec(v_x_443_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_List_headD___redArg(lean_object* v_x_445_, lean_object* v_x_446_){
_start:
{
if (lean_obj_tag(v_x_445_) == 0)
{
lean_inc(v_x_446_);
return v_x_446_;
}
else
{
lean_object* v_head_447_; 
v_head_447_ = lean_ctor_get(v_x_445_, 0);
lean_inc(v_head_447_);
return v_head_447_;
}
}
}
LEAN_EXPORT lean_object* l_List_headD___redArg___boxed(lean_object* v_x_448_, lean_object* v_x_449_){
_start:
{
lean_object* v_res_450_; 
v_res_450_ = l_List_headD___redArg(v_x_448_, v_x_449_);
lean_dec(v_x_449_);
lean_dec(v_x_448_);
return v_res_450_;
}
}
LEAN_EXPORT lean_object* l_List_headD(lean_object* v_00_u03b1_451_, lean_object* v_x_452_, lean_object* v_x_453_){
_start:
{
if (lean_obj_tag(v_x_452_) == 0)
{
lean_inc(v_x_453_);
return v_x_453_;
}
else
{
lean_object* v_head_454_; 
v_head_454_ = lean_ctor_get(v_x_452_, 0);
lean_inc(v_head_454_);
return v_head_454_;
}
}
}
LEAN_EXPORT lean_object* l_List_headD___boxed(lean_object* v_00_u03b1_455_, lean_object* v_x_456_, lean_object* v_x_457_){
_start:
{
lean_object* v_res_458_; 
v_res_458_ = l_List_headD(v_00_u03b1_455_, v_x_456_, v_x_457_);
lean_dec(v_x_457_);
lean_dec(v_x_456_);
return v_res_458_;
}
}
LEAN_EXPORT lean_object* l_List_tail___redArg(lean_object* v_x_459_){
_start:
{
if (lean_obj_tag(v_x_459_) == 0)
{
return v_x_459_;
}
else
{
lean_object* v_tail_460_; 
v_tail_460_ = lean_ctor_get(v_x_459_, 1);
lean_inc(v_tail_460_);
return v_tail_460_;
}
}
}
LEAN_EXPORT lean_object* l_List_tail___redArg___boxed(lean_object* v_x_461_){
_start:
{
lean_object* v_res_462_; 
v_res_462_ = l_List_tail___redArg(v_x_461_);
lean_dec(v_x_461_);
return v_res_462_;
}
}
LEAN_EXPORT lean_object* l_List_tail(lean_object* v_00_u03b1_463_, lean_object* v_x_464_){
_start:
{
if (lean_obj_tag(v_x_464_) == 0)
{
return v_x_464_;
}
else
{
lean_object* v_tail_465_; 
v_tail_465_ = lean_ctor_get(v_x_464_, 1);
lean_inc(v_tail_465_);
return v_tail_465_;
}
}
}
LEAN_EXPORT lean_object* l_List_tail___boxed(lean_object* v_00_u03b1_466_, lean_object* v_x_467_){
_start:
{
lean_object* v_res_468_; 
v_res_468_ = l_List_tail(v_00_u03b1_466_, v_x_467_);
lean_dec(v_x_467_);
return v_res_468_;
}
}
LEAN_EXPORT lean_object* l_List_tail_x3f___redArg(lean_object* v_x_469_){
_start:
{
if (lean_obj_tag(v_x_469_) == 0)
{
lean_object* v___x_470_; 
v___x_470_ = lean_box(0);
return v___x_470_;
}
else
{
lean_object* v_tail_471_; lean_object* v___x_472_; 
v_tail_471_ = lean_ctor_get(v_x_469_, 1);
lean_inc(v_tail_471_);
v___x_472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_472_, 0, v_tail_471_);
return v___x_472_;
}
}
}
LEAN_EXPORT lean_object* l_List_tail_x3f___redArg___boxed(lean_object* v_x_473_){
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l_List_tail_x3f___redArg(v_x_473_);
lean_dec(v_x_473_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l_List_tail_x3f(lean_object* v_00_u03b1_475_, lean_object* v_x_476_){
_start:
{
lean_object* v___x_477_; 
v___x_477_ = l_List_tail_x3f___redArg(v_x_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_List_tail_x3f___boxed(lean_object* v_00_u03b1_478_, lean_object* v_x_479_){
_start:
{
lean_object* v_res_480_; 
v_res_480_ = l_List_tail_x3f(v_00_u03b1_478_, v_x_479_);
lean_dec(v_x_479_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l_List_tailD___redArg(lean_object* v_l_481_, lean_object* v_fallback_482_){
_start:
{
if (lean_obj_tag(v_l_481_) == 0)
{
lean_inc(v_fallback_482_);
return v_fallback_482_;
}
else
{
lean_object* v_tail_483_; 
v_tail_483_ = lean_ctor_get(v_l_481_, 1);
lean_inc(v_tail_483_);
return v_tail_483_;
}
}
}
LEAN_EXPORT lean_object* l_List_tailD___redArg___boxed(lean_object* v_l_484_, lean_object* v_fallback_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = l_List_tailD___redArg(v_l_484_, v_fallback_485_);
lean_dec(v_fallback_485_);
lean_dec(v_l_484_);
return v_res_486_;
}
}
LEAN_EXPORT lean_object* l_List_tailD(lean_object* v_00_u03b1_487_, lean_object* v_l_488_, lean_object* v_fallback_489_){
_start:
{
if (lean_obj_tag(v_l_488_) == 0)
{
lean_inc(v_fallback_489_);
return v_fallback_489_;
}
else
{
lean_object* v_tail_490_; 
v_tail_490_ = lean_ctor_get(v_l_488_, 1);
lean_inc(v_tail_490_);
return v_tail_490_;
}
}
}
LEAN_EXPORT lean_object* l_List_tailD___boxed(lean_object* v_00_u03b1_491_, lean_object* v_l_492_, lean_object* v_fallback_493_){
_start:
{
lean_object* v_res_494_; 
v_res_494_ = l_List_tailD(v_00_u03b1_491_, v_l_492_, v_fallback_493_);
lean_dec(v_fallback_493_);
lean_dec(v_l_492_);
return v_res_494_;
}
}
LEAN_EXPORT lean_object* l_List_reverseAux___redArg(lean_object* v_x_495_, lean_object* v_x_496_){
_start:
{
if (lean_obj_tag(v_x_495_) == 0)
{
return v_x_496_;
}
else
{
lean_object* v_head_497_; lean_object* v_tail_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_506_; 
v_head_497_ = lean_ctor_get(v_x_495_, 0);
v_tail_498_ = lean_ctor_get(v_x_495_, 1);
v_isSharedCheck_506_ = !lean_is_exclusive(v_x_495_);
if (v_isSharedCheck_506_ == 0)
{
v___x_500_ = v_x_495_;
v_isShared_501_ = v_isSharedCheck_506_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_tail_498_);
lean_inc(v_head_497_);
lean_dec(v_x_495_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_506_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_503_; 
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 1, v_x_496_);
v___x_503_ = v___x_500_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v_head_497_);
lean_ctor_set(v_reuseFailAlloc_505_, 1, v_x_496_);
v___x_503_ = v_reuseFailAlloc_505_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
v_x_495_ = v_tail_498_;
v_x_496_ = v___x_503_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_reverseAux(lean_object* v_00_u03b1_507_, lean_object* v_x_508_, lean_object* v_x_509_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l_List_reverseAux___redArg(v_x_508_, v_x_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_List_reverse___redArg(lean_object* v_as_511_){
_start:
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = lean_box(0);
v___x_513_ = l_List_reverseAux___redArg(v_as_511_, v___x_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_List_reverse(lean_object* v_00_u03b1_514_, lean_object* v_as_515_){
_start:
{
lean_object* v___x_516_; 
v___x_516_ = l_List_reverse___redArg(v_as_515_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_List_appendTR___redArg(lean_object* v_as_517_, lean_object* v_bs_518_){
_start:
{
lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_519_ = l_List_reverse___redArg(v_as_517_);
v___x_520_ = l_List_reverseAux___redArg(v___x_519_, v_bs_518_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_List_appendTR(lean_object* v_00_u03b1_521_, lean_object* v_as_522_, lean_object* v_bs_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_List_appendTR___redArg(v_as_522_, v_bs_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_List_instAppend___redArg(){
_start:
{
lean_object* v___x_527_; 
v___x_527_ = ((lean_object*)(l_List_instAppend___redArg___closed__0));
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_List_instAppend___redArg___boxed(lean_object* v___dummy_528_){
_start:
{
lean_object* v_res_529_; 
v_res_529_ = l_List_instAppend___redArg();
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_List_instAppend(lean_object* v_00_u03b1_530_){
_start:
{
lean_object* v___x_531_; 
v___x_531_ = ((lean_object*)(l_List_instAppend___redArg___closed__0));
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l_List_singleton___redArg(lean_object* v_a_532_){
_start:
{
lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_533_ = lean_box(0);
v___x_534_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_534_, 0, v_a_532_);
lean_ctor_set(v___x_534_, 1, v___x_533_);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l_List_singleton(lean_object* v_00_u03b1_535_, lean_object* v_a_536_){
_start:
{
lean_object* v___x_537_; lean_object* v___x_538_; 
v___x_537_ = lean_box(0);
v___x_538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_538_, 0, v_a_536_);
lean_ctor_set(v___x_538_, 1, v___x_537_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___redArg(lean_object* v_f_539_, lean_object* v_a_540_, lean_object* v_a_541_){
_start:
{
if (lean_obj_tag(v_a_540_) == 0)
{
lean_object* v___x_542_; 
lean_dec(v_f_539_);
v___x_542_ = l_List_reverse___redArg(v_a_541_);
return v___x_542_;
}
else
{
lean_object* v_head_543_; lean_object* v_tail_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_553_; 
v_head_543_ = lean_ctor_get(v_a_540_, 0);
v_tail_544_ = lean_ctor_get(v_a_540_, 1);
v_isSharedCheck_553_ = !lean_is_exclusive(v_a_540_);
if (v_isSharedCheck_553_ == 0)
{
v___x_546_ = v_a_540_;
v_isShared_547_ = v_isSharedCheck_553_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_tail_544_);
lean_inc(v_head_543_);
lean_dec(v_a_540_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_553_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_548_; lean_object* v___x_550_; 
lean_inc(v_f_539_);
v___x_548_ = lean_apply_1(v_f_539_, v_head_543_);
if (v_isShared_547_ == 0)
{
lean_ctor_set(v___x_546_, 1, v_a_541_);
lean_ctor_set(v___x_546_, 0, v___x_548_);
v___x_550_ = v___x_546_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v___x_548_);
lean_ctor_set(v_reuseFailAlloc_552_, 1, v_a_541_);
v___x_550_ = v_reuseFailAlloc_552_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
v_a_540_ = v_tail_544_;
v_a_541_ = v___x_550_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop(lean_object* v_00_u03b1_554_, lean_object* v_00_u03b2_555_, lean_object* v_f_556_, lean_object* v_a_557_, lean_object* v_a_558_){
_start:
{
lean_object* v___x_559_; 
v___x_559_ = l_List_mapTR_loop___redArg(v_f_556_, v_a_557_, v_a_558_);
return v___x_559_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR___redArg(lean_object* v_f_560_, lean_object* v_as_561_){
_start:
{
lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_562_ = lean_box(0);
v___x_563_ = l_List_mapTR_loop___redArg(v_f_560_, v_as_561_, v___x_562_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR(lean_object* v_00_u03b1_564_, lean_object* v_00_u03b2_565_, lean_object* v_f_566_, lean_object* v_as_567_){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = lean_box(0);
v___x_569_ = l_List_mapTR_loop___redArg(v_f_566_, v_as_567_, v___x_568_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___redArg(lean_object* v_p_570_, lean_object* v_a_571_, lean_object* v_a_572_){
_start:
{
if (lean_obj_tag(v_a_571_) == 0)
{
lean_object* v___x_573_; 
lean_dec_ref(v_p_570_);
v___x_573_ = l_List_reverse___redArg(v_a_572_);
return v___x_573_;
}
else
{
lean_object* v_head_574_; lean_object* v_tail_575_; lean_object* v___x_577_; uint8_t v_isShared_578_; uint8_t v_isSharedCheck_586_; 
v_head_574_ = lean_ctor_get(v_a_571_, 0);
v_tail_575_ = lean_ctor_get(v_a_571_, 1);
v_isSharedCheck_586_ = !lean_is_exclusive(v_a_571_);
if (v_isSharedCheck_586_ == 0)
{
v___x_577_ = v_a_571_;
v_isShared_578_ = v_isSharedCheck_586_;
goto v_resetjp_576_;
}
else
{
lean_inc(v_tail_575_);
lean_inc(v_head_574_);
lean_dec(v_a_571_);
v___x_577_ = lean_box(0);
v_isShared_578_ = v_isSharedCheck_586_;
goto v_resetjp_576_;
}
v_resetjp_576_:
{
lean_object* v___x_579_; uint8_t v___x_580_; 
lean_inc_ref(v_p_570_);
lean_inc(v_head_574_);
v___x_579_ = lean_apply_1(v_p_570_, v_head_574_);
v___x_580_ = lean_unbox(v___x_579_);
if (v___x_580_ == 0)
{
lean_del_object(v___x_577_);
lean_dec(v_head_574_);
v_a_571_ = v_tail_575_;
goto _start;
}
else
{
lean_object* v___x_583_; 
if (v_isShared_578_ == 0)
{
lean_ctor_set(v___x_577_, 1, v_a_572_);
v___x_583_ = v___x_577_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v_head_574_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_a_572_);
v___x_583_ = v_reuseFailAlloc_585_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
v_a_571_ = v_tail_575_;
v_a_572_ = v___x_583_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop(lean_object* v_00_u03b1_587_, lean_object* v_p_588_, lean_object* v_a_589_, lean_object* v_a_590_){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = l_List_filterTR_loop___redArg(v_p_588_, v_a_589_, v_a_590_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR___redArg(lean_object* v_p_592_, lean_object* v_as_593_){
_start:
{
lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_594_ = lean_box(0);
v___x_595_ = l_List_filterTR_loop___redArg(v_p_592_, v_as_593_, v___x_594_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR(lean_object* v_00_u03b1_596_, lean_object* v_p_597_, lean_object* v_as_598_){
_start:
{
lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_599_ = lean_box(0);
v___x_600_ = l_List_filterTR_loop___redArg(v_p_597_, v_as_598_, v___x_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_List_replicateTR_loop___redArg(lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_){
_start:
{
lean_object* v_zero_604_; uint8_t v_isZero_605_; 
v_zero_604_ = lean_unsigned_to_nat(0u);
v_isZero_605_ = lean_nat_dec_eq(v_a_602_, v_zero_604_);
if (v_isZero_605_ == 1)
{
lean_dec(v_a_602_);
lean_dec(v_a_601_);
return v_a_603_;
}
else
{
lean_object* v_one_606_; lean_object* v_n_607_; lean_object* v___x_608_; 
v_one_606_ = lean_unsigned_to_nat(1u);
v_n_607_ = lean_nat_sub(v_a_602_, v_one_606_);
lean_dec(v_a_602_);
lean_inc(v_a_601_);
v___x_608_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_608_, 0, v_a_601_);
lean_ctor_set(v___x_608_, 1, v_a_603_);
v_a_602_ = v_n_607_;
v_a_603_ = v___x_608_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_replicateTR_loop(lean_object* v_00_u03b1_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_){
_start:
{
lean_object* v___x_614_; 
v___x_614_ = l_List_replicateTR_loop___redArg(v_a_611_, v_a_612_, v_a_613_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_List_replicateTR___redArg(lean_object* v_n_615_, lean_object* v_a_616_){
_start:
{
lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_617_ = lean_box(0);
v___x_618_ = l_List_replicateTR_loop___redArg(v_a_616_, v_n_615_, v___x_617_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l_List_replicateTR(lean_object* v_00_u03b1_619_, lean_object* v_n_620_, lean_object* v_a_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_List_replicateTR___redArg(v_n_620_, v_a_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_List_leftpadTR___redArg(lean_object* v_n_623_, lean_object* v_a_624_, lean_object* v_l_625_){
_start:
{
lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_626_ = l_List_lengthTR___redArg(v_l_625_);
v___x_627_ = lean_nat_sub(v_n_623_, v___x_626_);
lean_dec(v___x_626_);
v___x_628_ = l_List_replicateTR_loop___redArg(v_a_624_, v___x_627_, v_l_625_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_List_leftpadTR___redArg___boxed(lean_object* v_n_629_, lean_object* v_a_630_, lean_object* v_l_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_List_leftpadTR___redArg(v_n_629_, v_a_630_, v_l_631_);
lean_dec(v_n_629_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_List_leftpadTR(lean_object* v_00_u03b1_633_, lean_object* v_n_634_, lean_object* v_a_635_, lean_object* v_l_636_){
_start:
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; 
v___x_637_ = l_List_lengthTR___redArg(v_l_636_);
v___x_638_ = lean_nat_sub(v_n_634_, v___x_637_);
lean_dec(v___x_637_);
v___x_639_ = l_List_replicateTR_loop___redArg(v_a_635_, v___x_638_, v_l_636_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_List_leftpadTR___boxed(lean_object* v_00_u03b1_640_, lean_object* v_n_641_, lean_object* v_a_642_, lean_object* v_l_643_){
_start:
{
lean_object* v_res_644_; 
v_res_644_ = l_List_leftpadTR(v_00_u03b1_640_, v_n_641_, v_a_642_, v_l_643_);
lean_dec(v_n_641_);
return v_res_644_;
}
}
LEAN_EXPORT lean_object* l_List_rightpad___redArg(lean_object* v_n_645_, lean_object* v_a_646_, lean_object* v_l_647_){
_start:
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_648_ = l_List_lengthTR___redArg(v_l_647_);
v___x_649_ = lean_nat_sub(v_n_645_, v___x_648_);
lean_dec(v___x_648_);
v___x_650_ = l_List_replicateTR___redArg(v___x_649_, v_a_646_);
v___x_651_ = l_List_appendTR___redArg(v_l_647_, v___x_650_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l_List_rightpad___redArg___boxed(lean_object* v_n_652_, lean_object* v_a_653_, lean_object* v_l_654_){
_start:
{
lean_object* v_res_655_; 
v_res_655_ = l_List_rightpad___redArg(v_n_652_, v_a_653_, v_l_654_);
lean_dec(v_n_652_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l_List_rightpad(lean_object* v_00_u03b1_656_, lean_object* v_n_657_, lean_object* v_a_658_, lean_object* v_l_659_){
_start:
{
lean_object* v___x_660_; 
v___x_660_ = l_List_rightpad___redArg(v_n_657_, v_a_658_, v_l_659_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_List_rightpad___boxed(lean_object* v_00_u03b1_661_, lean_object* v_n_662_, lean_object* v_a_663_, lean_object* v_l_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l_List_rightpad(v_00_u03b1_661_, v_n_662_, v_a_663_, v_l_664_);
lean_dec(v_n_662_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_List_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_667_; 
v___x_667_ = lean_box(0);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_List_instEmptyCollection___redArg___boxed(lean_object* v___dummy_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l_List_instEmptyCollection___redArg();
return v_res_669_;
}
}
LEAN_EXPORT lean_object* l_List_instEmptyCollection(lean_object* v_00_u03b1_670_){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = lean_box(0);
return v___x_671_;
}
}
LEAN_EXPORT uint8_t l_List_isEmpty___redArg(lean_object* v_x_672_){
_start:
{
if (lean_obj_tag(v_x_672_) == 0)
{
uint8_t v___x_673_; 
v___x_673_ = 1;
return v___x_673_;
}
else
{
uint8_t v___x_674_; 
v___x_674_ = 0;
return v___x_674_;
}
}
}
LEAN_EXPORT lean_object* l_List_isEmpty___redArg___boxed(lean_object* v_x_675_){
_start:
{
uint8_t v_res_676_; lean_object* v_r_677_; 
v_res_676_ = l_List_isEmpty___redArg(v_x_675_);
lean_dec(v_x_675_);
v_r_677_ = lean_box(v_res_676_);
return v_r_677_;
}
}
LEAN_EXPORT uint8_t l_List_isEmpty(lean_object* v_00_u03b1_678_, lean_object* v_x_679_){
_start:
{
uint8_t v___x_680_; 
v___x_680_ = l_List_isEmpty___redArg(v_x_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_List_isEmpty___boxed(lean_object* v_00_u03b1_681_, lean_object* v_x_682_){
_start:
{
uint8_t v_res_683_; lean_object* v_r_684_; 
v_res_683_ = l_List_isEmpty(v_00_u03b1_681_, v_x_682_);
lean_dec(v_x_682_);
v_r_684_ = lean_box(v_res_683_);
return v_r_684_;
}
}
LEAN_EXPORT uint8_t l_List_elem___redArg(lean_object* v_inst_685_, lean_object* v_a_686_, lean_object* v_x_687_){
_start:
{
if (lean_obj_tag(v_x_687_) == 0)
{
uint8_t v___x_688_; 
lean_dec(v_a_686_);
lean_dec_ref(v_inst_685_);
v___x_688_ = 0;
return v___x_688_;
}
else
{
lean_object* v_head_689_; lean_object* v_tail_690_; lean_object* v___x_691_; uint8_t v___x_692_; 
v_head_689_ = lean_ctor_get(v_x_687_, 0);
lean_inc(v_head_689_);
v_tail_690_ = lean_ctor_get(v_x_687_, 1);
lean_inc(v_tail_690_);
lean_dec_ref_known(v_x_687_, 2);
lean_inc_ref(v_inst_685_);
lean_inc(v_a_686_);
v___x_691_ = lean_apply_2(v_inst_685_, v_a_686_, v_head_689_);
v___x_692_ = lean_unbox(v___x_691_);
if (v___x_692_ == 0)
{
v_x_687_ = v_tail_690_;
goto _start;
}
else
{
uint8_t v___x_694_; 
lean_dec(v_tail_690_);
lean_dec(v_a_686_);
lean_dec_ref(v_inst_685_);
v___x_694_ = lean_unbox(v___x_691_);
return v___x_694_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_elem___redArg___boxed(lean_object* v_inst_695_, lean_object* v_a_696_, lean_object* v_x_697_){
_start:
{
uint8_t v_res_698_; lean_object* v_r_699_; 
v_res_698_ = l_List_elem___redArg(v_inst_695_, v_a_696_, v_x_697_);
v_r_699_ = lean_box(v_res_698_);
return v_r_699_;
}
}
LEAN_EXPORT uint8_t l_List_elem(lean_object* v_00_u03b1_700_, lean_object* v_inst_701_, lean_object* v_a_702_, lean_object* v_x_703_){
_start:
{
uint8_t v___x_704_; 
v___x_704_ = l_List_elem___redArg(v_inst_701_, v_a_702_, v_x_703_);
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l_List_elem___boxed(lean_object* v_00_u03b1_705_, lean_object* v_inst_706_, lean_object* v_a_707_, lean_object* v_x_708_){
_start:
{
uint8_t v_res_709_; lean_object* v_r_710_; 
v_res_709_ = l_List_elem(v_00_u03b1_705_, v_inst_706_, v_a_707_, v_x_708_);
v_r_710_ = lean_box(v_res_709_);
return v_r_710_;
}
}
LEAN_EXPORT uint8_t l_List_contains___redArg(lean_object* v_inst_711_, lean_object* v_as_712_, lean_object* v_a_713_){
_start:
{
uint8_t v___x_714_; 
v___x_714_ = l_List_elem___redArg(v_inst_711_, v_a_713_, v_as_712_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_List_contains___redArg___boxed(lean_object* v_inst_715_, lean_object* v_as_716_, lean_object* v_a_717_){
_start:
{
uint8_t v_res_718_; lean_object* v_r_719_; 
v_res_718_ = l_List_contains___redArg(v_inst_715_, v_as_716_, v_a_717_);
v_r_719_ = lean_box(v_res_718_);
return v_r_719_;
}
}
LEAN_EXPORT uint8_t l_List_contains(lean_object* v_00_u03b1_720_, lean_object* v_inst_721_, lean_object* v_as_722_, lean_object* v_a_723_){
_start:
{
uint8_t v___x_724_; 
v___x_724_ = l_List_elem___redArg(v_inst_721_, v_a_723_, v_as_722_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_List_contains___boxed(lean_object* v_00_u03b1_725_, lean_object* v_inst_726_, lean_object* v_as_727_, lean_object* v_a_728_){
_start:
{
uint8_t v_res_729_; lean_object* v_r_730_; 
v_res_729_ = l_List_contains(v_00_u03b1_725_, v_inst_726_, v_as_727_, v_a_728_);
v_r_730_ = lean_box(v_res_729_);
return v_r_730_;
}
}
LEAN_EXPORT lean_object* l_List_instMembership___redArg(){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = lean_box(0);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_List_instMembership___redArg___boxed(lean_object* v___dummy_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_List_instMembership___redArg();
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_List_instMembership(lean_object* v_00_u03b1_735_){
_start:
{
lean_object* v___x_736_; 
v___x_736_ = lean_box(0);
return v___x_736_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableMemOfLawfulBEq___redArg(lean_object* v_inst_737_, lean_object* v_a_738_, lean_object* v_as_739_){
_start:
{
uint8_t v___x_740_; 
v___x_740_ = l_List_elem___redArg(v_inst_737_, v_a_738_, v_as_739_);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableMemOfLawfulBEq___redArg___boxed(lean_object* v_inst_741_, lean_object* v_a_742_, lean_object* v_as_743_){
_start:
{
uint8_t v_res_744_; lean_object* v_r_745_; 
v_res_744_ = l_List_instDecidableMemOfLawfulBEq___redArg(v_inst_741_, v_a_742_, v_as_743_);
v_r_745_ = lean_box(v_res_744_);
return v_r_745_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableMemOfLawfulBEq(lean_object* v_00_u03b1_746_, lean_object* v_inst_747_, lean_object* v_inst_748_, lean_object* v_a_749_, lean_object* v_as_750_){
_start:
{
uint8_t v___x_751_; 
v___x_751_ = l_List_elem___redArg(v_inst_747_, v_a_749_, v_as_750_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableMemOfLawfulBEq___boxed(lean_object* v_00_u03b1_752_, lean_object* v_inst_753_, lean_object* v_inst_754_, lean_object* v_a_755_, lean_object* v_as_756_){
_start:
{
uint8_t v_res_757_; lean_object* v_r_758_; 
v_res_757_ = l_List_instDecidableMemOfLawfulBEq(v_00_u03b1_752_, v_inst_753_, v_inst_754_, v_a_755_, v_as_756_);
v_r_758_ = lean_box(v_res_757_);
return v_r_758_;
}
}
LEAN_EXPORT uint8_t l_List_decidableBEx___redArg(lean_object* v_inst_759_, lean_object* v_x_760_){
_start:
{
if (lean_obj_tag(v_x_760_) == 0)
{
uint8_t v___x_761_; 
lean_dec_ref(v_inst_759_);
v___x_761_ = 0;
return v___x_761_;
}
else
{
lean_object* v_head_762_; lean_object* v_tail_763_; lean_object* v___x_764_; uint8_t v___x_765_; 
v_head_762_ = lean_ctor_get(v_x_760_, 0);
lean_inc(v_head_762_);
v_tail_763_ = lean_ctor_get(v_x_760_, 1);
lean_inc(v_tail_763_);
lean_dec_ref_known(v_x_760_, 2);
lean_inc_ref(v_inst_759_);
v___x_764_ = lean_apply_1(v_inst_759_, v_head_762_);
v___x_765_ = lean_unbox(v___x_764_);
if (v___x_765_ == 0)
{
uint8_t v_decide_766_; 
v_decide_766_ = l_List_decidableBEx___redArg(v_inst_759_, v_tail_763_);
if (v_decide_766_ == 0)
{
uint8_t v___x_767_; 
v___x_767_ = lean_unbox(v___x_764_);
return v___x_767_;
}
else
{
return v_decide_766_;
}
}
else
{
uint8_t v___x_768_; 
lean_dec(v_tail_763_);
lean_dec_ref(v_inst_759_);
v___x_768_ = lean_unbox(v___x_764_);
return v___x_768_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_decidableBEx___redArg___boxed(lean_object* v_inst_769_, lean_object* v_x_770_){
_start:
{
uint8_t v_res_771_; lean_object* v_r_772_; 
v_res_771_ = l_List_decidableBEx___redArg(v_inst_769_, v_x_770_);
v_r_772_ = lean_box(v_res_771_);
return v_r_772_;
}
}
LEAN_EXPORT uint8_t l_List_decidableBEx(lean_object* v_00_u03b1_773_, lean_object* v_p_774_, lean_object* v_inst_775_, lean_object* v_x_776_){
_start:
{
uint8_t v___x_777_; 
v___x_777_ = l_List_decidableBEx___redArg(v_inst_775_, v_x_776_);
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l_List_decidableBEx___boxed(lean_object* v_00_u03b1_778_, lean_object* v_p_779_, lean_object* v_inst_780_, lean_object* v_x_781_){
_start:
{
uint8_t v_res_782_; lean_object* v_r_783_; 
v_res_782_ = l_List_decidableBEx(v_00_u03b1_778_, v_p_779_, v_inst_780_, v_x_781_);
v_r_783_ = lean_box(v_res_782_);
return v_r_783_;
}
}
LEAN_EXPORT uint8_t l_List_decidableBAll___redArg(lean_object* v_inst_784_, lean_object* v_x_785_){
_start:
{
if (lean_obj_tag(v_x_785_) == 0)
{
uint8_t v___x_786_; 
lean_dec_ref(v_inst_784_);
v___x_786_ = 1;
return v___x_786_;
}
else
{
lean_object* v_head_787_; lean_object* v_tail_788_; lean_object* v___x_789_; uint8_t v___x_790_; 
v_head_787_ = lean_ctor_get(v_x_785_, 0);
lean_inc(v_head_787_);
v_tail_788_ = lean_ctor_get(v_x_785_, 1);
lean_inc(v_tail_788_);
lean_dec_ref_known(v_x_785_, 2);
lean_inc_ref(v_inst_784_);
v___x_789_ = lean_apply_1(v_inst_784_, v_head_787_);
v___x_790_ = lean_unbox(v___x_789_);
if (v___x_790_ == 0)
{
uint8_t v___x_791_; 
lean_dec(v_tail_788_);
lean_dec_ref(v_inst_784_);
v___x_791_ = lean_unbox(v___x_789_);
return v___x_791_;
}
else
{
uint8_t v_decide_792_; 
v_decide_792_ = l_List_decidableBAll___redArg(v_inst_784_, v_tail_788_);
if (v_decide_792_ == 0)
{
return v_decide_792_;
}
else
{
uint8_t v___x_793_; 
v___x_793_ = lean_unbox(v___x_789_);
return v___x_793_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_decidableBAll___redArg___boxed(lean_object* v_inst_794_, lean_object* v_x_795_){
_start:
{
uint8_t v_res_796_; lean_object* v_r_797_; 
v_res_796_ = l_List_decidableBAll___redArg(v_inst_794_, v_x_795_);
v_r_797_ = lean_box(v_res_796_);
return v_r_797_;
}
}
LEAN_EXPORT uint8_t l_List_decidableBAll(lean_object* v_00_u03b1_798_, lean_object* v_p_799_, lean_object* v_inst_800_, lean_object* v_x_801_){
_start:
{
uint8_t v___x_802_; 
v___x_802_ = l_List_decidableBAll___redArg(v_inst_800_, v_x_801_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l_List_decidableBAll___boxed(lean_object* v_00_u03b1_803_, lean_object* v_p_804_, lean_object* v_inst_805_, lean_object* v_x_806_){
_start:
{
uint8_t v_res_807_; lean_object* v_r_808_; 
v_res_807_ = l_List_decidableBAll(v_00_u03b1_803_, v_p_804_, v_inst_805_, v_x_806_);
v_r_808_ = lean_box(v_res_807_);
return v_r_808_;
}
}
LEAN_EXPORT lean_object* l_List_drop___redArg(lean_object* v_x_809_, lean_object* v_x_810_){
_start:
{
lean_object* v_zero_811_; uint8_t v_isZero_812_; 
v_zero_811_ = lean_unsigned_to_nat(0u);
v_isZero_812_ = lean_nat_dec_eq(v_x_809_, v_zero_811_);
if (v_isZero_812_ == 1)
{
lean_dec(v_x_809_);
lean_inc(v_x_810_);
return v_x_810_;
}
else
{
if (lean_obj_tag(v_x_810_) == 0)
{
lean_dec(v_x_809_);
return v_x_810_;
}
else
{
lean_object* v_tail_813_; lean_object* v_one_814_; lean_object* v_n_815_; 
v_tail_813_ = lean_ctor_get(v_x_810_, 1);
v_one_814_ = lean_unsigned_to_nat(1u);
v_n_815_ = lean_nat_sub(v_x_809_, v_one_814_);
lean_dec(v_x_809_);
v_x_809_ = v_n_815_;
v_x_810_ = v_tail_813_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_drop___redArg___boxed(lean_object* v_x_817_, lean_object* v_x_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_List_drop___redArg(v_x_817_, v_x_818_);
lean_dec(v_x_818_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_List_drop(lean_object* v_00_u03b1_820_, lean_object* v_x_821_, lean_object* v_x_822_){
_start:
{
lean_object* v___x_823_; 
v___x_823_ = l_List_drop___redArg(v_x_821_, v_x_822_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l_List_drop___boxed(lean_object* v_00_u03b1_824_, lean_object* v_x_825_, lean_object* v_x_826_){
_start:
{
lean_object* v_res_827_; 
v_res_827_ = l_List_drop(v_00_u03b1_824_, v_x_825_, v_x_826_);
lean_dec(v_x_826_);
return v_res_827_;
}
}
LEAN_EXPORT lean_object* l_List_dropWhile___redArg(lean_object* v_p_828_, lean_object* v_x_829_){
_start:
{
if (lean_obj_tag(v_x_829_) == 0)
{
lean_dec_ref(v_p_828_);
return v_x_829_;
}
else
{
lean_object* v_head_830_; lean_object* v_tail_831_; lean_object* v___x_832_; uint8_t v___x_833_; 
v_head_830_ = lean_ctor_get(v_x_829_, 0);
v_tail_831_ = lean_ctor_get(v_x_829_, 1);
lean_inc_ref(v_p_828_);
lean_inc(v_head_830_);
v___x_832_ = lean_apply_1(v_p_828_, v_head_830_);
v___x_833_ = lean_unbox(v___x_832_);
if (v___x_833_ == 0)
{
lean_dec_ref(v_p_828_);
return v_x_829_;
}
else
{
lean_inc(v_tail_831_);
lean_dec_ref_known(v_x_829_, 2);
v_x_829_ = v_tail_831_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_dropWhile(lean_object* v_00_u03b1_835_, lean_object* v_p_836_, lean_object* v_x_837_){
_start:
{
lean_object* v___x_838_; 
v___x_838_ = l_List_dropWhile___redArg(v_p_836_, v_x_837_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___redArg(lean_object* v_p_839_, lean_object* v_a_840_, lean_object* v_a_841_){
_start:
{
if (lean_obj_tag(v_a_840_) == 0)
{
lean_object* v_fst_842_; lean_object* v_snd_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_852_; 
lean_dec_ref(v_p_839_);
v_fst_842_ = lean_ctor_get(v_a_841_, 0);
v_snd_843_ = lean_ctor_get(v_a_841_, 1);
v_isSharedCheck_852_ = !lean_is_exclusive(v_a_841_);
if (v_isSharedCheck_852_ == 0)
{
v___x_845_ = v_a_841_;
v_isShared_846_ = v_isSharedCheck_852_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_snd_843_);
lean_inc(v_fst_842_);
lean_dec(v_a_841_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_852_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_850_; 
v___x_847_ = l_List_reverse___redArg(v_fst_842_);
v___x_848_ = l_List_reverse___redArg(v_snd_843_);
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 1, v___x_848_);
lean_ctor_set(v___x_845_, 0, v___x_847_);
v___x_850_ = v___x_845_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v___x_847_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v___x_848_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
}
else
{
lean_object* v_head_853_; lean_object* v_tail_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_880_; 
v_head_853_ = lean_ctor_get(v_a_840_, 0);
v_tail_854_ = lean_ctor_get(v_a_840_, 1);
v_isSharedCheck_880_ = !lean_is_exclusive(v_a_840_);
if (v_isSharedCheck_880_ == 0)
{
v___x_856_ = v_a_840_;
v_isShared_857_ = v_isSharedCheck_880_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_tail_854_);
lean_inc(v_head_853_);
lean_dec(v_a_840_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_880_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
lean_object* v_fst_858_; lean_object* v_snd_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_879_; 
v_fst_858_ = lean_ctor_get(v_a_841_, 0);
v_snd_859_ = lean_ctor_get(v_a_841_, 1);
v_isSharedCheck_879_ = !lean_is_exclusive(v_a_841_);
if (v_isSharedCheck_879_ == 0)
{
v___x_861_ = v_a_841_;
v_isShared_862_ = v_isSharedCheck_879_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_snd_859_);
lean_inc(v_fst_858_);
lean_dec(v_a_841_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_879_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_863_; uint8_t v___x_864_; 
lean_inc_ref(v_p_839_);
lean_inc(v_head_853_);
v___x_863_ = lean_apply_1(v_p_839_, v_head_853_);
v___x_864_ = lean_unbox(v___x_863_);
if (v___x_864_ == 0)
{
lean_object* v___x_866_; 
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 1, v_snd_859_);
v___x_866_ = v___x_856_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v_head_853_);
lean_ctor_set(v_reuseFailAlloc_871_, 1, v_snd_859_);
v___x_866_ = v_reuseFailAlloc_871_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___x_868_; 
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 1, v___x_866_);
v___x_868_ = v___x_861_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v_fst_858_);
lean_ctor_set(v_reuseFailAlloc_870_, 1, v___x_866_);
v___x_868_ = v_reuseFailAlloc_870_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
v_a_840_ = v_tail_854_;
v_a_841_ = v___x_868_;
goto _start;
}
}
}
else
{
lean_object* v___x_873_; 
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 1, v_fst_858_);
v___x_873_ = v___x_856_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v_head_853_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v_fst_858_);
v___x_873_ = v_reuseFailAlloc_878_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
lean_object* v___x_875_; 
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 0, v___x_873_);
v___x_875_ = v___x_861_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v___x_873_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v_snd_859_);
v___x_875_ = v_reuseFailAlloc_877_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
v_a_840_ = v_tail_854_;
v_a_841_ = v___x_875_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_partition_loop(lean_object* v_00_u03b1_881_, lean_object* v_p_882_, lean_object* v_a_883_, lean_object* v_a_884_){
_start:
{
lean_object* v___x_885_; 
v___x_885_ = l_List_partition_loop___redArg(v_p_882_, v_a_883_, v_a_884_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l_List_partition___redArg(lean_object* v_p_888_, lean_object* v_as_889_){
_start:
{
lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_890_ = ((lean_object*)(l_List_partition___redArg___closed__0));
v___x_891_ = l_List_partition_loop___redArg(v_p_888_, v_as_889_, v___x_890_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l_List_partition(lean_object* v_00_u03b1_892_, lean_object* v_p_893_, lean_object* v_as_894_){
_start:
{
lean_object* v___x_895_; lean_object* v___x_896_; 
v___x_895_ = ((lean_object*)(l_List_partition___redArg___closed__0));
v___x_896_ = l_List_partition_loop___redArg(v_p_893_, v_as_894_, v___x_895_);
return v___x_896_;
}
}
LEAN_EXPORT lean_object* l_List_instHasSubset___redArg(){
_start:
{
lean_object* v___x_898_; 
v___x_898_ = lean_box(0);
return v___x_898_;
}
}
LEAN_EXPORT lean_object* l_List_instHasSubset___redArg___boxed(lean_object* v___dummy_899_){
_start:
{
lean_object* v_res_900_; 
v_res_900_ = l_List_instHasSubset___redArg();
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_List_instHasSubset(lean_object* v_00_u03b1_901_){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = lean_box(0);
return v___x_902_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableRelSubsetOfDecidableEq___redArg___lam__0(lean_object* v___f_903_, lean_object* v_x_904_, lean_object* v_a_905_){
_start:
{
uint8_t v___x_906_; 
v___x_906_ = l_List_elem___redArg(v___f_903_, v_a_905_, v_x_904_);
return v___x_906_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableRelSubsetOfDecidableEq___redArg___lam__0___boxed(lean_object* v___f_907_, lean_object* v_x_908_, lean_object* v_a_909_){
_start:
{
uint8_t v_res_910_; lean_object* v_r_911_; 
v_res_910_ = l_List_instDecidableRelSubsetOfDecidableEq___redArg___lam__0(v___f_907_, v_x_908_, v_a_909_);
v_r_911_ = lean_box(v_res_910_);
return v_r_911_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableRelSubsetOfDecidableEq___redArg(lean_object* v_inst_912_, lean_object* v_x_913_, lean_object* v_x_914_){
_start:
{
lean_object* v___f_915_; lean_object* v___f_916_; uint8_t v___x_917_; 
v___f_915_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_915_, 0, v_inst_912_);
v___f_916_ = lean_alloc_closure((void*)(l_List_instDecidableRelSubsetOfDecidableEq___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_916_, 0, v___f_915_);
lean_closure_set(v___f_916_, 1, v_x_914_);
v___x_917_ = l_List_decidableBAll___redArg(v___f_916_, v_x_913_);
return v___x_917_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableRelSubsetOfDecidableEq___redArg___boxed(lean_object* v_inst_918_, lean_object* v_x_919_, lean_object* v_x_920_){
_start:
{
uint8_t v_res_921_; lean_object* v_r_922_; 
v_res_921_ = l_List_instDecidableRelSubsetOfDecidableEq___redArg(v_inst_918_, v_x_919_, v_x_920_);
v_r_922_ = lean_box(v_res_921_);
return v_r_922_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableRelSubsetOfDecidableEq(lean_object* v_00_u03b1_923_, lean_object* v_inst_924_, lean_object* v_x_925_, lean_object* v_x_926_){
_start:
{
uint8_t v___x_927_; 
v___x_927_ = l_List_instDecidableRelSubsetOfDecidableEq___redArg(v_inst_924_, v_x_925_, v_x_926_);
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableRelSubsetOfDecidableEq___boxed(lean_object* v_00_u03b1_928_, lean_object* v_inst_929_, lean_object* v_x_930_, lean_object* v_x_931_){
_start:
{
uint8_t v_res_932_; lean_object* v_r_933_; 
v_res_932_ = l_List_instDecidableRelSubsetOfDecidableEq(v_00_u03b1_928_, v_inst_929_, v_x_930_, v_x_931_);
v_r_933_ = lean_box(v_res_932_);
return v_r_933_;
}
}
static lean_object* _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__3(void){
_start:
{
lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_967_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__2));
v___x_968_ = l_String_toRawSubstring_x27(v___x_967_);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1(lean_object* v_x_988_, lean_object* v_a_989_, lean_object* v_a_990_){
_start:
{
lean_object* v___x_991_; uint8_t v___x_992_; 
v___x_991_ = ((lean_object*)(l_List_term___x3c_x2b___00__closed__2));
lean_inc(v_x_988_);
v___x_992_ = l_Lean_Syntax_isOfKind(v_x_988_, v___x_991_);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; lean_object* v___x_994_; 
lean_dec(v_x_988_);
v___x_993_ = lean_box(1);
v___x_994_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_994_, 0, v___x_993_);
lean_ctor_set(v___x_994_, 1, v_a_990_);
return v___x_994_;
}
else
{
lean_object* v_quotContext_995_; lean_object* v_currMacroScope_996_; lean_object* v_ref_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; uint8_t v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; 
v_quotContext_995_ = lean_ctor_get(v_a_989_, 1);
v_currMacroScope_996_ = lean_ctor_get(v_a_989_, 2);
v_ref_997_ = lean_ctor_get(v_a_989_, 5);
v___x_998_ = lean_unsigned_to_nat(0u);
v___x_999_ = l_Lean_Syntax_getArg(v_x_988_, v___x_998_);
v___x_1000_ = lean_unsigned_to_nat(2u);
v___x_1001_ = l_Lean_Syntax_getArg(v_x_988_, v___x_1000_);
lean_dec(v_x_988_);
v___x_1002_ = 0;
v___x_1003_ = l_Lean_SourceInfo_fromRef(v_ref_997_, v___x_1002_);
v___x_1004_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
v___x_1005_ = lean_obj_once(&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__3, &l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__3_once, _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__3);
v___x_1006_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__4));
lean_inc(v_currMacroScope_996_);
lean_inc(v_quotContext_995_);
v___x_1007_ = l_Lean_addMacroScope(v_quotContext_995_, v___x_1006_, v_currMacroScope_996_);
v___x_1008_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__10));
lean_inc_n(v___x_1003_, 2);
v___x_1009_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1003_);
lean_ctor_set(v___x_1009_, 1, v___x_1005_);
lean_ctor_set(v___x_1009_, 2, v___x_1007_);
lean_ctor_set(v___x_1009_, 3, v___x_1008_);
v___x_1010_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_1011_ = l_Lean_Syntax_node2(v___x_1003_, v___x_1010_, v___x_999_, v___x_1001_);
v___x_1012_ = l_Lean_Syntax_node2(v___x_1003_, v___x_1004_, v___x_1009_, v___x_1011_);
v___x_1013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1012_);
lean_ctor_set(v___x_1013_, 1, v_a_990_);
return v___x_1013_;
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___boxed(lean_object* v_x_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_){
_start:
{
lean_object* v_res_1017_; 
v_res_1017_ = l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1(v_x_1014_, v_a_1015_, v_a_1016_);
lean_dec_ref(v_a_1015_);
return v_res_1017_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1(lean_object* v_x_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_){
_start:
{
lean_object* v___x_1024_; uint8_t v___x_1025_; 
v___x_1024_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
lean_inc(v_x_1021_);
v___x_1025_ = l_Lean_Syntax_isOfKind(v_x_1021_, v___x_1024_);
if (v___x_1025_ == 0)
{
lean_object* v___x_1026_; lean_object* v___x_1027_; 
lean_dec(v_x_1021_);
v___x_1026_ = lean_box(0);
v___x_1027_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1026_);
lean_ctor_set(v___x_1027_, 1, v_a_1023_);
return v___x_1027_;
}
else
{
lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; uint8_t v___x_1031_; 
v___x_1028_ = lean_unsigned_to_nat(0u);
v___x_1029_ = l_Lean_Syntax_getArg(v_x_1021_, v___x_1028_);
v___x_1030_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1));
lean_inc(v___x_1029_);
v___x_1031_ = l_Lean_Syntax_isOfKind(v___x_1029_, v___x_1030_);
if (v___x_1031_ == 0)
{
lean_object* v___x_1032_; lean_object* v___x_1033_; 
lean_dec(v___x_1029_);
lean_dec(v_x_1021_);
v___x_1032_ = lean_box(0);
v___x_1033_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1032_);
lean_ctor_set(v___x_1033_, 1, v_a_1023_);
return v___x_1033_;
}
else
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; uint8_t v___x_1037_; 
v___x_1034_ = lean_unsigned_to_nat(1u);
v___x_1035_ = l_Lean_Syntax_getArg(v_x_1021_, v___x_1034_);
lean_dec(v_x_1021_);
v___x_1036_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1035_);
v___x_1037_ = l_Lean_Syntax_matchesNull(v___x_1035_, v___x_1036_);
if (v___x_1037_ == 0)
{
lean_object* v___x_1038_; lean_object* v___x_1039_; 
lean_dec(v___x_1035_);
lean_dec(v___x_1029_);
v___x_1038_ = lean_box(0);
v___x_1039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1039_, 0, v___x_1038_);
lean_ctor_set(v___x_1039_, 1, v_a_1023_);
return v___x_1039_;
}
else
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v_ref_1042_; uint8_t v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___x_1040_ = l_Lean_Syntax_getArg(v___x_1035_, v___x_1028_);
v___x_1041_ = l_Lean_Syntax_getArg(v___x_1035_, v___x_1034_);
lean_dec(v___x_1035_);
v_ref_1042_ = l_Lean_replaceRef(v___x_1029_, v_a_1022_);
lean_dec(v___x_1029_);
v___x_1043_ = 0;
v___x_1044_ = l_Lean_SourceInfo_fromRef(v_ref_1042_, v___x_1043_);
lean_dec(v_ref_1042_);
v___x_1045_ = ((lean_object*)(l_List_term___x3c_x2b___00__closed__2));
v___x_1046_ = ((lean_object*)(l_List_term___x3c_x2b___00__closed__5));
lean_inc(v___x_1044_);
v___x_1047_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1047_, 0, v___x_1044_);
lean_ctor_set(v___x_1047_, 1, v___x_1046_);
v___x_1048_ = l_Lean_Syntax_node3(v___x_1044_, v___x_1045_, v___x_1040_, v___x_1047_, v___x_1041_);
v___x_1049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1048_);
lean_ctor_set(v___x_1049_, 1, v_a_1023_);
return v___x_1049_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___boxed(lean_object* v_x_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1(v_x_1050_, v_a_1051_, v_a_1052_);
lean_dec(v_a_1051_);
return v_res_1053_;
}
}
LEAN_EXPORT uint8_t l_List_isSublist___redArg(lean_object* v_inst_1054_, lean_object* v_x_1055_, lean_object* v_x_1056_){
_start:
{
if (lean_obj_tag(v_x_1055_) == 0)
{
uint8_t v___x_1057_; 
lean_dec(v_x_1056_);
lean_dec_ref(v_inst_1054_);
v___x_1057_ = 1;
return v___x_1057_;
}
else
{
if (lean_obj_tag(v_x_1056_) == 0)
{
uint8_t v___x_1058_; 
lean_dec_ref_known(v_x_1055_, 2);
lean_dec_ref(v_inst_1054_);
v___x_1058_ = 0;
return v___x_1058_;
}
else
{
lean_object* v_head_1059_; lean_object* v_tail_1060_; lean_object* v_head_1061_; lean_object* v_tail_1062_; lean_object* v___x_1063_; uint8_t v___x_1064_; 
v_head_1059_ = lean_ctor_get(v_x_1055_, 0);
v_tail_1060_ = lean_ctor_get(v_x_1055_, 1);
v_head_1061_ = lean_ctor_get(v_x_1056_, 0);
lean_inc(v_head_1061_);
v_tail_1062_ = lean_ctor_get(v_x_1056_, 1);
lean_inc(v_tail_1062_);
lean_dec_ref_known(v_x_1056_, 2);
lean_inc_ref(v_inst_1054_);
lean_inc(v_head_1059_);
v___x_1063_ = lean_apply_2(v_inst_1054_, v_head_1059_, v_head_1061_);
v___x_1064_ = lean_unbox(v___x_1063_);
if (v___x_1064_ == 0)
{
v_x_1056_ = v_tail_1062_;
goto _start;
}
else
{
lean_inc(v_tail_1060_);
lean_dec_ref_known(v_x_1055_, 2);
v_x_1055_ = v_tail_1060_;
v_x_1056_ = v_tail_1062_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_isSublist___redArg___boxed(lean_object* v_inst_1067_, lean_object* v_x_1068_, lean_object* v_x_1069_){
_start:
{
uint8_t v_res_1070_; lean_object* v_r_1071_; 
v_res_1070_ = l_List_isSublist___redArg(v_inst_1067_, v_x_1068_, v_x_1069_);
v_r_1071_ = lean_box(v_res_1070_);
return v_r_1071_;
}
}
LEAN_EXPORT uint8_t l_List_isSublist(lean_object* v_00_u03b1_1072_, lean_object* v_inst_1073_, lean_object* v_x_1074_, lean_object* v_x_1075_){
_start:
{
uint8_t v___x_1076_; 
v___x_1076_ = l_List_isSublist___redArg(v_inst_1073_, v_x_1074_, v_x_1075_);
return v___x_1076_;
}
}
LEAN_EXPORT lean_object* l_List_isSublist___boxed(lean_object* v_00_u03b1_1077_, lean_object* v_inst_1078_, lean_object* v_x_1079_, lean_object* v_x_1080_){
_start:
{
uint8_t v_res_1081_; lean_object* v_r_1082_; 
v_res_1081_ = l_List_isSublist(v_00_u03b1_1077_, v_inst_1078_, v_x_1079_, v_x_1080_);
v_r_1082_ = lean_box(v_res_1081_);
return v_r_1082_;
}
}
static lean_object* _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__1(void){
_start:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1100_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__0));
v___x_1101_ = l_String_toRawSubstring_x27(v___x_1100_);
return v___x_1101_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1(lean_object* v_x_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_){
_start:
{
lean_object* v___x_1116_; uint8_t v___x_1117_; 
v___x_1116_ = ((lean_object*)(l_List_term___x3c_x2b_x3a___00__closed__1));
lean_inc(v_x_1113_);
v___x_1117_ = l_Lean_Syntax_isOfKind(v_x_1113_, v___x_1116_);
if (v___x_1117_ == 0)
{
lean_object* v___x_1118_; lean_object* v___x_1119_; 
lean_dec(v_x_1113_);
v___x_1118_ = lean_box(1);
v___x_1119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1118_);
lean_ctor_set(v___x_1119_, 1, v_a_1115_);
return v___x_1119_;
}
else
{
lean_object* v_quotContext_1120_; lean_object* v_currMacroScope_1121_; lean_object* v_ref_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; uint8_t v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; 
v_quotContext_1120_ = lean_ctor_get(v_a_1114_, 1);
v_currMacroScope_1121_ = lean_ctor_get(v_a_1114_, 2);
v_ref_1122_ = lean_ctor_get(v_a_1114_, 5);
v___x_1123_ = lean_unsigned_to_nat(0u);
v___x_1124_ = l_Lean_Syntax_getArg(v_x_1113_, v___x_1123_);
v___x_1125_ = lean_unsigned_to_nat(2u);
v___x_1126_ = l_Lean_Syntax_getArg(v_x_1113_, v___x_1125_);
lean_dec(v_x_1113_);
v___x_1127_ = 0;
v___x_1128_ = l_Lean_SourceInfo_fromRef(v_ref_1122_, v___x_1127_);
v___x_1129_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
v___x_1130_ = lean_obj_once(&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__1, &l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__1_once, _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__1);
v___x_1131_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__2));
lean_inc(v_currMacroScope_1121_);
lean_inc(v_quotContext_1120_);
v___x_1132_ = l_Lean_addMacroScope(v_quotContext_1120_, v___x_1131_, v_currMacroScope_1121_);
v___x_1133_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___closed__5));
lean_inc_n(v___x_1128_, 2);
v___x_1134_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1134_, 0, v___x_1128_);
lean_ctor_set(v___x_1134_, 1, v___x_1130_);
lean_ctor_set(v___x_1134_, 2, v___x_1132_);
lean_ctor_set(v___x_1134_, 3, v___x_1133_);
v___x_1135_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_1136_ = l_Lean_Syntax_node2(v___x_1128_, v___x_1135_, v___x_1124_, v___x_1126_);
v___x_1137_ = l_Lean_Syntax_node2(v___x_1128_, v___x_1129_, v___x_1134_, v___x_1136_);
v___x_1138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
lean_ctor_set(v___x_1138_, 1, v_a_1115_);
return v___x_1138_;
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1___boxed(lean_object* v_x_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_){
_start:
{
lean_object* v_res_1142_; 
v_res_1142_ = l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b_x3a____1(v_x_1139_, v_a_1140_, v_a_1141_);
lean_dec_ref(v_a_1140_);
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsPrefix__1(lean_object* v_x_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_){
_start:
{
lean_object* v___x_1146_; uint8_t v___x_1147_; 
v___x_1146_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
lean_inc(v_x_1143_);
v___x_1147_ = l_Lean_Syntax_isOfKind(v_x_1143_, v___x_1146_);
if (v___x_1147_ == 0)
{
lean_object* v___x_1148_; lean_object* v___x_1149_; 
lean_dec(v_x_1143_);
v___x_1148_ = lean_box(0);
v___x_1149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1148_);
lean_ctor_set(v___x_1149_, 1, v_a_1145_);
return v___x_1149_;
}
else
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; 
v___x_1150_ = lean_unsigned_to_nat(0u);
v___x_1151_ = l_Lean_Syntax_getArg(v_x_1143_, v___x_1150_);
v___x_1152_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1));
lean_inc(v___x_1151_);
v___x_1153_ = l_Lean_Syntax_isOfKind(v___x_1151_, v___x_1152_);
if (v___x_1153_ == 0)
{
lean_object* v___x_1154_; lean_object* v___x_1155_; 
lean_dec(v___x_1151_);
lean_dec(v_x_1143_);
v___x_1154_ = lean_box(0);
v___x_1155_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
lean_ctor_set(v___x_1155_, 1, v_a_1145_);
return v___x_1155_;
}
else
{
lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; uint8_t v___x_1159_; 
v___x_1156_ = lean_unsigned_to_nat(1u);
v___x_1157_ = l_Lean_Syntax_getArg(v_x_1143_, v___x_1156_);
lean_dec(v_x_1143_);
v___x_1158_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1157_);
v___x_1159_ = l_Lean_Syntax_matchesNull(v___x_1157_, v___x_1158_);
if (v___x_1159_ == 0)
{
lean_object* v___x_1160_; lean_object* v___x_1161_; 
lean_dec(v___x_1157_);
lean_dec(v___x_1151_);
v___x_1160_ = lean_box(0);
v___x_1161_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1160_);
lean_ctor_set(v___x_1161_, 1, v_a_1145_);
return v___x_1161_;
}
else
{
lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v_ref_1164_; uint8_t v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1162_ = l_Lean_Syntax_getArg(v___x_1157_, v___x_1150_);
v___x_1163_ = l_Lean_Syntax_getArg(v___x_1157_, v___x_1156_);
lean_dec(v___x_1157_);
v_ref_1164_ = l_Lean_replaceRef(v___x_1151_, v_a_1144_);
lean_dec(v___x_1151_);
v___x_1165_ = 0;
v___x_1166_ = l_Lean_SourceInfo_fromRef(v_ref_1164_, v___x_1165_);
lean_dec(v_ref_1164_);
v___x_1167_ = ((lean_object*)(l_List_term___x3c_x2b_x3a___00__closed__1));
v___x_1168_ = ((lean_object*)(l_List_term___x3c_x2b_x3a___00__closed__2));
lean_inc(v___x_1166_);
v___x_1169_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1169_, 0, v___x_1166_);
lean_ctor_set(v___x_1169_, 1, v___x_1168_);
v___x_1170_ = l_Lean_Syntax_node3(v___x_1166_, v___x_1167_, v___x_1162_, v___x_1169_, v___x_1163_);
v___x_1171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
lean_ctor_set(v___x_1171_, 1, v_a_1145_);
return v___x_1171_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsPrefix__1___boxed(lean_object* v_x_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_){
_start:
{
lean_object* v_res_1175_; 
v_res_1175_ = l_List___aux__Init__Data__List__Basic______unexpand__List__IsPrefix__1(v_x_1172_, v_a_1173_, v_a_1174_);
lean_dec(v_a_1173_);
return v_res_1175_;
}
}
LEAN_EXPORT uint8_t l_List_isPrefixOf___redArg(lean_object* v_inst_1176_, lean_object* v_x_1177_, lean_object* v_x_1178_){
_start:
{
if (lean_obj_tag(v_x_1177_) == 0)
{
uint8_t v___x_1179_; 
lean_dec(v_x_1178_);
lean_dec_ref(v_inst_1176_);
v___x_1179_ = 1;
return v___x_1179_;
}
else
{
if (lean_obj_tag(v_x_1178_) == 0)
{
uint8_t v___x_1180_; 
lean_dec_ref_known(v_x_1177_, 2);
lean_dec_ref(v_inst_1176_);
v___x_1180_ = 0;
return v___x_1180_;
}
else
{
lean_object* v_head_1181_; lean_object* v_tail_1182_; lean_object* v_head_1183_; lean_object* v_tail_1184_; lean_object* v___x_1185_; uint8_t v___x_1186_; 
v_head_1181_ = lean_ctor_get(v_x_1177_, 0);
lean_inc(v_head_1181_);
v_tail_1182_ = lean_ctor_get(v_x_1177_, 1);
lean_inc(v_tail_1182_);
lean_dec_ref_known(v_x_1177_, 2);
v_head_1183_ = lean_ctor_get(v_x_1178_, 0);
lean_inc(v_head_1183_);
v_tail_1184_ = lean_ctor_get(v_x_1178_, 1);
lean_inc(v_tail_1184_);
lean_dec_ref_known(v_x_1178_, 2);
lean_inc_ref(v_inst_1176_);
v___x_1185_ = lean_apply_2(v_inst_1176_, v_head_1181_, v_head_1183_);
v___x_1186_ = lean_unbox(v___x_1185_);
if (v___x_1186_ == 0)
{
uint8_t v___x_1187_; 
lean_dec(v_tail_1184_);
lean_dec(v_tail_1182_);
lean_dec_ref(v_inst_1176_);
v___x_1187_ = lean_unbox(v___x_1185_);
return v___x_1187_;
}
else
{
v_x_1177_ = v_tail_1182_;
v_x_1178_ = v_tail_1184_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf___redArg___boxed(lean_object* v_inst_1189_, lean_object* v_x_1190_, lean_object* v_x_1191_){
_start:
{
uint8_t v_res_1192_; lean_object* v_r_1193_; 
v_res_1192_ = l_List_isPrefixOf___redArg(v_inst_1189_, v_x_1190_, v_x_1191_);
v_r_1193_ = lean_box(v_res_1192_);
return v_r_1193_;
}
}
LEAN_EXPORT uint8_t l_List_isPrefixOf(lean_object* v_00_u03b1_1194_, lean_object* v_inst_1195_, lean_object* v_x_1196_, lean_object* v_x_1197_){
_start:
{
uint8_t v___x_1198_; 
v___x_1198_ = l_List_isPrefixOf___redArg(v_inst_1195_, v_x_1196_, v_x_1197_);
return v___x_1198_;
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf___boxed(lean_object* v_00_u03b1_1199_, lean_object* v_inst_1200_, lean_object* v_x_1201_, lean_object* v_x_1202_){
_start:
{
uint8_t v_res_1203_; lean_object* v_r_1204_; 
v_res_1203_ = l_List_isPrefixOf(v_00_u03b1_1199_, v_inst_1200_, v_x_1201_, v_x_1202_);
v_r_1204_ = lean_box(v_res_1203_);
return v_r_1204_;
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f___redArg(lean_object* v_inst_1205_, lean_object* v_x_1206_, lean_object* v_x_1207_){
_start:
{
if (lean_obj_tag(v_x_1206_) == 0)
{
lean_object* v___x_1208_; 
lean_dec_ref(v_inst_1205_);
v___x_1208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1208_, 0, v_x_1207_);
return v___x_1208_;
}
else
{
if (lean_obj_tag(v_x_1207_) == 0)
{
lean_object* v___x_1209_; 
lean_dec_ref_known(v_x_1206_, 2);
lean_dec_ref(v_inst_1205_);
v___x_1209_ = lean_box(0);
return v___x_1209_;
}
else
{
lean_object* v_head_1210_; lean_object* v_tail_1211_; lean_object* v_head_1212_; lean_object* v_tail_1213_; lean_object* v___x_1214_; uint8_t v___x_1215_; 
v_head_1210_ = lean_ctor_get(v_x_1206_, 0);
lean_inc(v_head_1210_);
v_tail_1211_ = lean_ctor_get(v_x_1206_, 1);
lean_inc(v_tail_1211_);
lean_dec_ref_known(v_x_1206_, 2);
v_head_1212_ = lean_ctor_get(v_x_1207_, 0);
lean_inc(v_head_1212_);
v_tail_1213_ = lean_ctor_get(v_x_1207_, 1);
lean_inc(v_tail_1213_);
lean_dec_ref_known(v_x_1207_, 2);
lean_inc_ref(v_inst_1205_);
v___x_1214_ = lean_apply_2(v_inst_1205_, v_head_1210_, v_head_1212_);
v___x_1215_ = lean_unbox(v___x_1214_);
if (v___x_1215_ == 0)
{
lean_object* v___x_1216_; 
lean_dec(v_tail_1213_);
lean_dec(v_tail_1211_);
lean_dec_ref(v_inst_1205_);
v___x_1216_ = lean_box(0);
return v___x_1216_;
}
else
{
v_x_1206_ = v_tail_1211_;
v_x_1207_ = v_tail_1213_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_isPrefixOf_x3f(lean_object* v_00_u03b1_1218_, lean_object* v_inst_1219_, lean_object* v_x_1220_, lean_object* v_x_1221_){
_start:
{
lean_object* v___x_1222_; 
v___x_1222_ = l_List_isPrefixOf_x3f___redArg(v_inst_1219_, v_x_1220_, v_x_1221_);
return v___x_1222_;
}
}
LEAN_EXPORT uint8_t l_List_isSuffixOf___redArg(lean_object* v_inst_1223_, lean_object* v_l_u2081_1224_, lean_object* v_l_u2082_1225_){
_start:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; uint8_t v___x_1228_; 
v___x_1226_ = l_List_reverse___redArg(v_l_u2081_1224_);
v___x_1227_ = l_List_reverse___redArg(v_l_u2082_1225_);
v___x_1228_ = l_List_isPrefixOf___redArg(v_inst_1223_, v___x_1226_, v___x_1227_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l_List_isSuffixOf___redArg___boxed(lean_object* v_inst_1229_, lean_object* v_l_u2081_1230_, lean_object* v_l_u2082_1231_){
_start:
{
uint8_t v_res_1232_; lean_object* v_r_1233_; 
v_res_1232_ = l_List_isSuffixOf___redArg(v_inst_1229_, v_l_u2081_1230_, v_l_u2082_1231_);
v_r_1233_ = lean_box(v_res_1232_);
return v_r_1233_;
}
}
LEAN_EXPORT uint8_t l_List_isSuffixOf(lean_object* v_00_u03b1_1234_, lean_object* v_inst_1235_, lean_object* v_l_u2081_1236_, lean_object* v_l_u2082_1237_){
_start:
{
uint8_t v___x_1238_; 
v___x_1238_ = l_List_isSuffixOf___redArg(v_inst_1235_, v_l_u2081_1236_, v_l_u2082_1237_);
return v___x_1238_;
}
}
LEAN_EXPORT lean_object* l_List_isSuffixOf___boxed(lean_object* v_00_u03b1_1239_, lean_object* v_inst_1240_, lean_object* v_l_u2081_1241_, lean_object* v_l_u2082_1242_){
_start:
{
uint8_t v_res_1243_; lean_object* v_r_1244_; 
v_res_1243_ = l_List_isSuffixOf(v_00_u03b1_1239_, v_inst_1240_, v_l_u2081_1241_, v_l_u2082_1242_);
v_r_1244_ = lean_box(v_res_1243_);
return v_r_1244_;
}
}
LEAN_EXPORT lean_object* l_List_isSuffixOf_x3f___redArg(lean_object* v_inst_1245_, lean_object* v_l_u2081_1246_, lean_object* v_l_u2082_1247_){
_start:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; 
v___x_1248_ = l_List_reverse___redArg(v_l_u2081_1246_);
v___x_1249_ = l_List_reverse___redArg(v_l_u2082_1247_);
v___x_1250_ = l_List_isPrefixOf_x3f___redArg(v_inst_1245_, v___x_1248_, v___x_1249_);
if (lean_obj_tag(v___x_1250_) == 0)
{
return v___x_1250_;
}
else
{
lean_object* v_val_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1259_; 
v_val_1251_ = lean_ctor_get(v___x_1250_, 0);
v_isSharedCheck_1259_ = !lean_is_exclusive(v___x_1250_);
if (v_isSharedCheck_1259_ == 0)
{
v___x_1253_ = v___x_1250_;
v_isShared_1254_ = v_isSharedCheck_1259_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_val_1251_);
lean_dec(v___x_1250_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1259_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v___x_1255_; lean_object* v___x_1257_; 
v___x_1255_ = l_List_reverse___redArg(v_val_1251_);
if (v_isShared_1254_ == 0)
{
lean_ctor_set(v___x_1253_, 0, v___x_1255_);
v___x_1257_ = v___x_1253_;
goto v_reusejp_1256_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v___x_1255_);
v___x_1257_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1256_;
}
v_reusejp_1256_:
{
return v___x_1257_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_isSuffixOf_x3f(lean_object* v_00_u03b1_1260_, lean_object* v_inst_1261_, lean_object* v_l_u2081_1262_, lean_object* v_l_u2082_1263_){
_start:
{
lean_object* v___x_1264_; 
v___x_1264_ = l_List_isSuffixOf_x3f___redArg(v_inst_1261_, v_l_u2081_1262_, v_l_u2082_1263_);
return v___x_1264_;
}
}
static lean_object* _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__1(void){
_start:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1282_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__0));
v___x_1283_ = l_String_toRawSubstring_x27(v___x_1282_);
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1(lean_object* v_x_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_){
_start:
{
lean_object* v___x_1298_; uint8_t v___x_1299_; 
v___x_1298_ = ((lean_object*)(l_List_term___x3c_x3a_x2b___00__closed__1));
lean_inc(v_x_1295_);
v___x_1299_ = l_Lean_Syntax_isOfKind(v_x_1295_, v___x_1298_);
if (v___x_1299_ == 0)
{
lean_object* v___x_1300_; lean_object* v___x_1301_; 
lean_dec(v_x_1295_);
v___x_1300_ = lean_box(1);
v___x_1301_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
lean_ctor_set(v___x_1301_, 1, v_a_1297_);
return v___x_1301_;
}
else
{
lean_object* v_quotContext_1302_; lean_object* v_currMacroScope_1303_; lean_object* v_ref_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; uint8_t v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; 
v_quotContext_1302_ = lean_ctor_get(v_a_1296_, 1);
v_currMacroScope_1303_ = lean_ctor_get(v_a_1296_, 2);
v_ref_1304_ = lean_ctor_get(v_a_1296_, 5);
v___x_1305_ = lean_unsigned_to_nat(0u);
v___x_1306_ = l_Lean_Syntax_getArg(v_x_1295_, v___x_1305_);
v___x_1307_ = lean_unsigned_to_nat(2u);
v___x_1308_ = l_Lean_Syntax_getArg(v_x_1295_, v___x_1307_);
lean_dec(v_x_1295_);
v___x_1309_ = 0;
v___x_1310_ = l_Lean_SourceInfo_fromRef(v_ref_1304_, v___x_1309_);
v___x_1311_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
v___x_1312_ = lean_obj_once(&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__1, &l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__1_once, _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__1);
v___x_1313_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__2));
lean_inc(v_currMacroScope_1303_);
lean_inc(v_quotContext_1302_);
v___x_1314_ = l_Lean_addMacroScope(v_quotContext_1302_, v___x_1313_, v_currMacroScope_1303_);
v___x_1315_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___closed__5));
lean_inc_n(v___x_1310_, 2);
v___x_1316_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1316_, 0, v___x_1310_);
lean_ctor_set(v___x_1316_, 1, v___x_1312_);
lean_ctor_set(v___x_1316_, 2, v___x_1314_);
lean_ctor_set(v___x_1316_, 3, v___x_1315_);
v___x_1317_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_1318_ = l_Lean_Syntax_node2(v___x_1310_, v___x_1317_, v___x_1306_, v___x_1308_);
v___x_1319_ = l_Lean_Syntax_node2(v___x_1310_, v___x_1311_, v___x_1316_, v___x_1318_);
v___x_1320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1319_);
lean_ctor_set(v___x_1320_, 1, v_a_1297_);
return v___x_1320_;
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1___boxed(lean_object* v_x_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b____1(v_x_1321_, v_a_1322_, v_a_1323_);
lean_dec_ref(v_a_1322_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsSuffix__1(lean_object* v_x_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_){
_start:
{
lean_object* v___x_1328_; uint8_t v___x_1329_; 
v___x_1328_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
lean_inc(v_x_1325_);
v___x_1329_ = l_Lean_Syntax_isOfKind(v_x_1325_, v___x_1328_);
if (v___x_1329_ == 0)
{
lean_object* v___x_1330_; lean_object* v___x_1331_; 
lean_dec(v_x_1325_);
v___x_1330_ = lean_box(0);
v___x_1331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1331_, 0, v___x_1330_);
lean_ctor_set(v___x_1331_, 1, v_a_1327_);
return v___x_1331_;
}
else
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; uint8_t v___x_1335_; 
v___x_1332_ = lean_unsigned_to_nat(0u);
v___x_1333_ = l_Lean_Syntax_getArg(v_x_1325_, v___x_1332_);
v___x_1334_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1));
lean_inc(v___x_1333_);
v___x_1335_ = l_Lean_Syntax_isOfKind(v___x_1333_, v___x_1334_);
if (v___x_1335_ == 0)
{
lean_object* v___x_1336_; lean_object* v___x_1337_; 
lean_dec(v___x_1333_);
lean_dec(v_x_1325_);
v___x_1336_ = lean_box(0);
v___x_1337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1336_);
lean_ctor_set(v___x_1337_, 1, v_a_1327_);
return v___x_1337_;
}
else
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; uint8_t v___x_1341_; 
v___x_1338_ = lean_unsigned_to_nat(1u);
v___x_1339_ = l_Lean_Syntax_getArg(v_x_1325_, v___x_1338_);
lean_dec(v_x_1325_);
v___x_1340_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1339_);
v___x_1341_ = l_Lean_Syntax_matchesNull(v___x_1339_, v___x_1340_);
if (v___x_1341_ == 0)
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
lean_dec(v___x_1339_);
lean_dec(v___x_1333_);
v___x_1342_ = lean_box(0);
v___x_1343_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1343_, 0, v___x_1342_);
lean_ctor_set(v___x_1343_, 1, v_a_1327_);
return v___x_1343_;
}
else
{
lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v_ref_1346_; uint8_t v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___x_1344_ = l_Lean_Syntax_getArg(v___x_1339_, v___x_1332_);
v___x_1345_ = l_Lean_Syntax_getArg(v___x_1339_, v___x_1338_);
lean_dec(v___x_1339_);
v_ref_1346_ = l_Lean_replaceRef(v___x_1333_, v_a_1326_);
lean_dec(v___x_1333_);
v___x_1347_ = 0;
v___x_1348_ = l_Lean_SourceInfo_fromRef(v_ref_1346_, v___x_1347_);
lean_dec(v_ref_1346_);
v___x_1349_ = ((lean_object*)(l_List_term___x3c_x3a_x2b___00__closed__1));
v___x_1350_ = ((lean_object*)(l_List_term___x3c_x3a_x2b___00__closed__2));
lean_inc(v___x_1348_);
v___x_1351_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1348_);
lean_ctor_set(v___x_1351_, 1, v___x_1350_);
v___x_1352_ = l_Lean_Syntax_node3(v___x_1348_, v___x_1349_, v___x_1344_, v___x_1351_, v___x_1345_);
v___x_1353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1352_);
lean_ctor_set(v___x_1353_, 1, v_a_1327_);
return v___x_1353_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsSuffix__1___boxed(lean_object* v_x_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l_List___aux__Init__Data__List__Basic______unexpand__List__IsSuffix__1(v_x_1354_, v_a_1355_, v_a_1356_);
lean_dec(v_a_1355_);
return v_res_1357_;
}
}
static lean_object* _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__1(void){
_start:
{
lean_object* v___x_1375_; lean_object* v___x_1376_; 
v___x_1375_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__0));
v___x_1376_ = l_String_toRawSubstring_x27(v___x_1375_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1(lean_object* v_x_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_){
_start:
{
lean_object* v___x_1391_; uint8_t v___x_1392_; 
v___x_1391_ = ((lean_object*)(l_List_term___x3c_x3a_x2b_x3a___00__closed__1));
lean_inc(v_x_1388_);
v___x_1392_ = l_Lean_Syntax_isOfKind(v_x_1388_, v___x_1391_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; lean_object* v___x_1394_; 
lean_dec(v_x_1388_);
v___x_1393_ = lean_box(1);
v___x_1394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1394_, 0, v___x_1393_);
lean_ctor_set(v___x_1394_, 1, v_a_1390_);
return v___x_1394_;
}
else
{
lean_object* v_quotContext_1395_; lean_object* v_currMacroScope_1396_; lean_object* v_ref_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; uint8_t v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; 
v_quotContext_1395_ = lean_ctor_get(v_a_1389_, 1);
v_currMacroScope_1396_ = lean_ctor_get(v_a_1389_, 2);
v_ref_1397_ = lean_ctor_get(v_a_1389_, 5);
v___x_1398_ = lean_unsigned_to_nat(0u);
v___x_1399_ = l_Lean_Syntax_getArg(v_x_1388_, v___x_1398_);
v___x_1400_ = lean_unsigned_to_nat(2u);
v___x_1401_ = l_Lean_Syntax_getArg(v_x_1388_, v___x_1400_);
lean_dec(v_x_1388_);
v___x_1402_ = 0;
v___x_1403_ = l_Lean_SourceInfo_fromRef(v_ref_1397_, v___x_1402_);
v___x_1404_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
v___x_1405_ = lean_obj_once(&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__1, &l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__1_once, _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__1);
v___x_1406_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__2));
lean_inc(v_currMacroScope_1396_);
lean_inc(v_quotContext_1395_);
v___x_1407_ = l_Lean_addMacroScope(v_quotContext_1395_, v___x_1406_, v_currMacroScope_1396_);
v___x_1408_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___closed__5));
lean_inc_n(v___x_1403_, 2);
v___x_1409_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1409_, 0, v___x_1403_);
lean_ctor_set(v___x_1409_, 1, v___x_1405_);
lean_ctor_set(v___x_1409_, 2, v___x_1407_);
lean_ctor_set(v___x_1409_, 3, v___x_1408_);
v___x_1410_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_1411_ = l_Lean_Syntax_node2(v___x_1403_, v___x_1410_, v___x_1399_, v___x_1401_);
v___x_1412_ = l_Lean_Syntax_node2(v___x_1403_, v___x_1404_, v___x_1409_, v___x_1411_);
v___x_1413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1413_, 0, v___x_1412_);
lean_ctor_set(v___x_1413_, 1, v_a_1390_);
return v___x_1413_;
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1___boxed(lean_object* v_x_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_){
_start:
{
lean_object* v_res_1417_; 
v_res_1417_ = l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x3a_x2b_x3a____1(v_x_1414_, v_a_1415_, v_a_1416_);
lean_dec_ref(v_a_1415_);
return v_res_1417_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsInfix__1(lean_object* v_x_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_){
_start:
{
lean_object* v___x_1421_; uint8_t v___x_1422_; 
v___x_1421_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
lean_inc(v_x_1418_);
v___x_1422_ = l_Lean_Syntax_isOfKind(v_x_1418_, v___x_1421_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1423_; lean_object* v___x_1424_; 
lean_dec(v_x_1418_);
v___x_1423_ = lean_box(0);
v___x_1424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
lean_ctor_set(v___x_1424_, 1, v_a_1420_);
return v___x_1424_;
}
else
{
lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; 
v___x_1425_ = lean_unsigned_to_nat(0u);
v___x_1426_ = l_Lean_Syntax_getArg(v_x_1418_, v___x_1425_);
v___x_1427_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1));
lean_inc(v___x_1426_);
v___x_1428_ = l_Lean_Syntax_isOfKind(v___x_1426_, v___x_1427_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; lean_object* v___x_1430_; 
lean_dec(v___x_1426_);
lean_dec(v_x_1418_);
v___x_1429_ = lean_box(0);
v___x_1430_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1430_, 0, v___x_1429_);
lean_ctor_set(v___x_1430_, 1, v_a_1420_);
return v___x_1430_;
}
else
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; uint8_t v___x_1434_; 
v___x_1431_ = lean_unsigned_to_nat(1u);
v___x_1432_ = l_Lean_Syntax_getArg(v_x_1418_, v___x_1431_);
lean_dec(v_x_1418_);
v___x_1433_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1432_);
v___x_1434_ = l_Lean_Syntax_matchesNull(v___x_1432_, v___x_1433_);
if (v___x_1434_ == 0)
{
lean_object* v___x_1435_; lean_object* v___x_1436_; 
lean_dec(v___x_1432_);
lean_dec(v___x_1426_);
v___x_1435_ = lean_box(0);
v___x_1436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1435_);
lean_ctor_set(v___x_1436_, 1, v_a_1420_);
return v___x_1436_;
}
else
{
lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v_ref_1439_; uint8_t v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; 
v___x_1437_ = l_Lean_Syntax_getArg(v___x_1432_, v___x_1425_);
v___x_1438_ = l_Lean_Syntax_getArg(v___x_1432_, v___x_1431_);
lean_dec(v___x_1432_);
v_ref_1439_ = l_Lean_replaceRef(v___x_1426_, v_a_1419_);
lean_dec(v___x_1426_);
v___x_1440_ = 0;
v___x_1441_ = l_Lean_SourceInfo_fromRef(v_ref_1439_, v___x_1440_);
lean_dec(v_ref_1439_);
v___x_1442_ = ((lean_object*)(l_List_term___x3c_x3a_x2b_x3a___00__closed__1));
v___x_1443_ = ((lean_object*)(l_List_term___x3c_x3a_x2b_x3a___00__closed__2));
lean_inc(v___x_1441_);
v___x_1444_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1444_, 0, v___x_1441_);
lean_ctor_set(v___x_1444_, 1, v___x_1443_);
v___x_1445_ = l_Lean_Syntax_node3(v___x_1441_, v___x_1442_, v___x_1437_, v___x_1444_, v___x_1438_);
v___x_1446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1446_, 0, v___x_1445_);
lean_ctor_set(v___x_1446_, 1, v_a_1420_);
return v___x_1446_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__IsInfix__1___boxed(lean_object* v_x_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_){
_start:
{
lean_object* v_res_1450_; 
v_res_1450_ = l_List___aux__Init__Data__List__Basic______unexpand__List__IsInfix__1(v_x_1447_, v_a_1448_, v_a_1449_);
lean_dec(v_a_1448_);
return v_res_1450_;
}
}
LEAN_EXPORT uint8_t l_List_isInfixOf__internal___redArg(lean_object* v_inst_1451_, lean_object* v_l_u2081_1452_, lean_object* v_l_u2082_1453_){
_start:
{
uint8_t v___x_1454_; 
lean_inc(v_l_u2082_1453_);
lean_inc(v_l_u2081_1452_);
lean_inc_ref(v_inst_1451_);
v___x_1454_ = l_List_isPrefixOf___redArg(v_inst_1451_, v_l_u2081_1452_, v_l_u2082_1453_);
if (v___x_1454_ == 0)
{
if (lean_obj_tag(v_l_u2082_1453_) == 0)
{
lean_dec(v_l_u2081_1452_);
lean_dec_ref(v_inst_1451_);
return v___x_1454_;
}
else
{
lean_object* v_tail_1455_; 
v_tail_1455_ = lean_ctor_get(v_l_u2082_1453_, 1);
lean_inc(v_tail_1455_);
lean_dec_ref_known(v_l_u2082_1453_, 2);
v_l_u2082_1453_ = v_tail_1455_;
goto _start;
}
}
else
{
lean_dec(v_l_u2082_1453_);
lean_dec(v_l_u2081_1452_);
lean_dec_ref(v_inst_1451_);
return v___x_1454_;
}
}
}
LEAN_EXPORT lean_object* l_List_isInfixOf__internal___redArg___boxed(lean_object* v_inst_1457_, lean_object* v_l_u2081_1458_, lean_object* v_l_u2082_1459_){
_start:
{
uint8_t v_res_1460_; lean_object* v_r_1461_; 
v_res_1460_ = l_List_isInfixOf__internal___redArg(v_inst_1457_, v_l_u2081_1458_, v_l_u2082_1459_);
v_r_1461_ = lean_box(v_res_1460_);
return v_r_1461_;
}
}
LEAN_EXPORT uint8_t l_List_isInfixOf__internal(lean_object* v_00_u03b1_1462_, lean_object* v_inst_1463_, lean_object* v_l_u2081_1464_, lean_object* v_l_u2082_1465_){
_start:
{
uint8_t v___x_1466_; 
v___x_1466_ = l_List_isInfixOf__internal___redArg(v_inst_1463_, v_l_u2081_1464_, v_l_u2082_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l_List_isInfixOf__internal___boxed(lean_object* v_00_u03b1_1467_, lean_object* v_inst_1468_, lean_object* v_l_u2081_1469_, lean_object* v_l_u2082_1470_){
_start:
{
uint8_t v_res_1471_; lean_object* v_r_1472_; 
v_res_1471_ = l_List_isInfixOf__internal(v_00_u03b1_1467_, v_inst_1468_, v_l_u2081_1469_, v_l_u2082_1470_);
v_r_1472_ = lean_box(v_res_1471_);
return v_r_1472_;
}
}
LEAN_EXPORT lean_object* l_List_splitAt_go___redArg(lean_object* v_l_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_){
_start:
{
if (lean_obj_tag(v_a_1474_) == 0)
{
lean_object* v___x_1477_; 
lean_dec(v_a_1476_);
lean_dec(v_a_1475_);
v___x_1477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1477_, 0, v_l_1473_);
lean_ctor_set(v___x_1477_, 1, v_a_1474_);
return v___x_1477_;
}
else
{
lean_object* v_head_1478_; lean_object* v_tail_1479_; lean_object* v_zero_1480_; uint8_t v_isZero_1481_; 
v_head_1478_ = lean_ctor_get(v_a_1474_, 0);
v_tail_1479_ = lean_ctor_get(v_a_1474_, 1);
v_zero_1480_ = lean_unsigned_to_nat(0u);
v_isZero_1481_ = lean_nat_dec_eq(v_a_1475_, v_zero_1480_);
if (v_isZero_1481_ == 1)
{
lean_object* v___x_1482_; lean_object* v___x_1483_; 
lean_dec(v_a_1475_);
lean_dec(v_l_1473_);
v___x_1482_ = l_List_reverse___redArg(v_a_1476_);
v___x_1483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1482_);
lean_ctor_set(v___x_1483_, 1, v_a_1474_);
return v___x_1483_;
}
else
{
lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1493_; 
lean_inc(v_tail_1479_);
lean_inc(v_head_1478_);
v_isSharedCheck_1493_ = !lean_is_exclusive(v_a_1474_);
if (v_isSharedCheck_1493_ == 0)
{
lean_object* v_unused_1494_; lean_object* v_unused_1495_; 
v_unused_1494_ = lean_ctor_get(v_a_1474_, 1);
lean_dec(v_unused_1494_);
v_unused_1495_ = lean_ctor_get(v_a_1474_, 0);
lean_dec(v_unused_1495_);
v___x_1485_ = v_a_1474_;
v_isShared_1486_ = v_isSharedCheck_1493_;
goto v_resetjp_1484_;
}
else
{
lean_dec(v_a_1474_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1493_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v_one_1487_; lean_object* v_n_1488_; lean_object* v___x_1490_; 
v_one_1487_ = lean_unsigned_to_nat(1u);
v_n_1488_ = lean_nat_sub(v_a_1475_, v_one_1487_);
lean_dec(v_a_1475_);
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 1, v_a_1476_);
v___x_1490_ = v___x_1485_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v_head_1478_);
lean_ctor_set(v_reuseFailAlloc_1492_, 1, v_a_1476_);
v___x_1490_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
v_a_1474_ = v_tail_1479_;
v_a_1475_ = v_n_1488_;
v_a_1476_ = v___x_1490_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_splitAt_go(lean_object* v_00_u03b1_1496_, lean_object* v_l_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = l_List_splitAt_go___redArg(v_l_1497_, v_a_1498_, v_a_1499_, v_a_1500_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_List_splitAt___redArg(lean_object* v_n_1502_, lean_object* v_l_1503_){
_start:
{
lean_object* v___x_1504_; lean_object* v___x_1505_; 
v___x_1504_ = lean_box(0);
lean_inc(v_l_1503_);
v___x_1505_ = l_List_splitAt_go___redArg(v_l_1503_, v_l_1503_, v_n_1502_, v___x_1504_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_List_splitAt(lean_object* v_00_u03b1_1506_, lean_object* v_n_1507_, lean_object* v_l_1508_){
_start:
{
lean_object* v___x_1509_; 
v___x_1509_ = l_List_splitAt___redArg(v_n_1507_, v_l_1508_);
return v___x_1509_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidablePairwise___redArg(lean_object* v_inst_1510_, lean_object* v_x_1511_){
_start:
{
if (lean_obj_tag(v_x_1511_) == 0)
{
uint8_t v___x_1512_; 
lean_dec_ref(v_inst_1510_);
v___x_1512_ = 1;
return v___x_1512_;
}
else
{
lean_object* v_head_1513_; lean_object* v_tail_1514_; uint8_t v_decide_1515_; 
v_head_1513_ = lean_ctor_get(v_x_1511_, 0);
lean_inc(v_head_1513_);
v_tail_1514_ = lean_ctor_get(v_x_1511_, 1);
lean_inc_n(v_tail_1514_, 2);
lean_dec_ref_known(v_x_1511_, 2);
lean_inc_ref(v_inst_1510_);
v_decide_1515_ = l_List_instDecidablePairwise___redArg(v_inst_1510_, v_tail_1514_);
if (v_decide_1515_ == 0)
{
lean_dec(v_tail_1514_);
lean_dec(v_head_1513_);
lean_dec_ref(v_inst_1510_);
return v_decide_1515_;
}
else
{
lean_object* v___x_1516_; uint8_t v_decide_1517_; 
v___x_1516_ = lean_apply_1(v_inst_1510_, v_head_1513_);
v_decide_1517_ = l_List_decidableBAll___redArg(v___x_1516_, v_tail_1514_);
return v_decide_1517_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_instDecidablePairwise___redArg___boxed(lean_object* v_inst_1518_, lean_object* v_x_1519_){
_start:
{
uint8_t v_res_1520_; lean_object* v_r_1521_; 
v_res_1520_ = l_List_instDecidablePairwise___redArg(v_inst_1518_, v_x_1519_);
v_r_1521_ = lean_box(v_res_1520_);
return v_r_1521_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidablePairwise(lean_object* v_00_u03b1_1522_, lean_object* v_R_1523_, lean_object* v_inst_1524_, lean_object* v_x_1525_){
_start:
{
uint8_t v___x_1526_; 
v___x_1526_ = l_List_instDecidablePairwise___redArg(v_inst_1524_, v_x_1525_);
return v___x_1526_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidablePairwise___boxed(lean_object* v_00_u03b1_1527_, lean_object* v_R_1528_, lean_object* v_inst_1529_, lean_object* v_x_1530_){
_start:
{
uint8_t v_res_1531_; lean_object* v_r_1532_; 
v_res_1531_ = l_List_instDecidablePairwise(v_00_u03b1_1527_, v_R_1528_, v_inst_1529_, v_x_1530_);
v_r_1532_ = lean_box(v_res_1531_);
return v_r_1532_;
}
}
LEAN_EXPORT uint8_t l_List_nodupDecidable___redArg___lam__0(lean_object* v_inst_1533_, lean_object* v_a_1534_, lean_object* v_b_1535_){
_start:
{
lean_object* v___x_1536_; uint8_t v___x_1537_; 
v___x_1536_ = lean_apply_2(v_inst_1533_, v_a_1534_, v_b_1535_);
v___x_1537_ = lean_unbox(v___x_1536_);
if (v___x_1537_ == 0)
{
uint8_t v___x_1538_; 
v___x_1538_ = 1;
return v___x_1538_;
}
else
{
uint8_t v___x_1539_; 
v___x_1539_ = 0;
return v___x_1539_;
}
}
}
LEAN_EXPORT lean_object* l_List_nodupDecidable___redArg___lam__0___boxed(lean_object* v_inst_1540_, lean_object* v_a_1541_, lean_object* v_b_1542_){
_start:
{
uint8_t v_res_1543_; lean_object* v_r_1544_; 
v_res_1543_ = l_List_nodupDecidable___redArg___lam__0(v_inst_1540_, v_a_1541_, v_b_1542_);
v_r_1544_ = lean_box(v_res_1543_);
return v_r_1544_;
}
}
LEAN_EXPORT uint8_t l_List_nodupDecidable___redArg(lean_object* v_inst_1545_, lean_object* v_l_1546_){
_start:
{
lean_object* v___f_1547_; uint8_t v___x_1548_; 
v___f_1547_ = lean_alloc_closure((void*)(l_List_nodupDecidable___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1547_, 0, v_inst_1545_);
v___x_1548_ = l_List_instDecidablePairwise___redArg(v___f_1547_, v_l_1546_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l_List_nodupDecidable___redArg___boxed(lean_object* v_inst_1549_, lean_object* v_l_1550_){
_start:
{
uint8_t v_res_1551_; lean_object* v_r_1552_; 
v_res_1551_ = l_List_nodupDecidable___redArg(v_inst_1549_, v_l_1550_);
v_r_1552_ = lean_box(v_res_1551_);
return v_r_1552_;
}
}
LEAN_EXPORT uint8_t l_List_nodupDecidable(lean_object* v_00_u03b1_1553_, lean_object* v_inst_1554_, lean_object* v_l_1555_){
_start:
{
uint8_t v___x_1556_; 
v___x_1556_ = l_List_nodupDecidable___redArg(v_inst_1554_, v_l_1555_);
return v___x_1556_;
}
}
LEAN_EXPORT lean_object* l_List_nodupDecidable___boxed(lean_object* v_00_u03b1_1557_, lean_object* v_inst_1558_, lean_object* v_l_1559_){
_start:
{
uint8_t v_res_1560_; lean_object* v_r_1561_; 
v_res_1560_ = l_List_nodupDecidable(v_00_u03b1_1557_, v_inst_1558_, v_l_1559_);
v_r_1561_ = lean_box(v_res_1560_);
return v_r_1561_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go___redArg(lean_object* v_f_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_){
_start:
{
lean_object* v_zero_1565_; uint8_t v_isZero_1566_; 
v_zero_1565_ = lean_unsigned_to_nat(0u);
v_isZero_1566_ = lean_nat_dec_eq(v_a_1563_, v_zero_1565_);
if (v_isZero_1566_ == 1)
{
lean_object* v___x_1567_; 
v___x_1567_ = lean_apply_1(v_f_1562_, v_a_1564_);
return v___x_1567_;
}
else
{
if (lean_obj_tag(v_a_1564_) == 0)
{
lean_dec_ref(v_f_1562_);
return v_a_1564_;
}
else
{
lean_object* v_head_1568_; lean_object* v_tail_1569_; lean_object* v___x_1571_; uint8_t v_isShared_1572_; uint8_t v_isSharedCheck_1579_; 
v_head_1568_ = lean_ctor_get(v_a_1564_, 0);
v_tail_1569_ = lean_ctor_get(v_a_1564_, 1);
v_isSharedCheck_1579_ = !lean_is_exclusive(v_a_1564_);
if (v_isSharedCheck_1579_ == 0)
{
v___x_1571_ = v_a_1564_;
v_isShared_1572_ = v_isSharedCheck_1579_;
goto v_resetjp_1570_;
}
else
{
lean_inc(v_tail_1569_);
lean_inc(v_head_1568_);
lean_dec(v_a_1564_);
v___x_1571_ = lean_box(0);
v_isShared_1572_ = v_isSharedCheck_1579_;
goto v_resetjp_1570_;
}
v_resetjp_1570_:
{
lean_object* v_one_1573_; lean_object* v_n_1574_; lean_object* v___x_1575_; lean_object* v___x_1577_; 
v_one_1573_ = lean_unsigned_to_nat(1u);
v_n_1574_ = lean_nat_sub(v_a_1563_, v_one_1573_);
v___x_1575_ = l_List_modifyTailIdx_go___redArg(v_f_1562_, v_n_1574_, v_tail_1569_);
lean_dec(v_n_1574_);
if (v_isShared_1572_ == 0)
{
lean_ctor_set(v___x_1571_, 1, v___x_1575_);
v___x_1577_ = v___x_1571_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v_head_1568_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v___x_1575_);
v___x_1577_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
return v___x_1577_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go___redArg___boxed(lean_object* v_f_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_){
_start:
{
lean_object* v_res_1583_; 
v_res_1583_ = l_List_modifyTailIdx_go___redArg(v_f_1580_, v_a_1581_, v_a_1582_);
lean_dec(v_a_1581_);
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go(lean_object* v_00_u03b1_1584_, lean_object* v_f_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_){
_start:
{
lean_object* v___x_1588_; 
v___x_1588_ = l_List_modifyTailIdx_go___redArg(v_f_1585_, v_a_1586_, v_a_1587_);
return v___x_1588_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx_go___boxed(lean_object* v_00_u03b1_1589_, lean_object* v_f_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_){
_start:
{
lean_object* v_res_1593_; 
v_res_1593_ = l_List_modifyTailIdx_go(v_00_u03b1_1589_, v_f_1590_, v_a_1591_, v_a_1592_);
lean_dec(v_a_1591_);
return v_res_1593_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx___redArg(lean_object* v_l_1594_, lean_object* v_i_1595_, lean_object* v_f_1596_){
_start:
{
lean_object* v___x_1597_; 
v___x_1597_ = l_List_modifyTailIdx_go___redArg(v_f_1596_, v_i_1595_, v_l_1594_);
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx___redArg___boxed(lean_object* v_l_1598_, lean_object* v_i_1599_, lean_object* v_f_1600_){
_start:
{
lean_object* v_res_1601_; 
v_res_1601_ = l_List_modifyTailIdx___redArg(v_l_1598_, v_i_1599_, v_f_1600_);
lean_dec(v_i_1599_);
return v_res_1601_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx(lean_object* v_00_u03b1_1602_, lean_object* v_l_1603_, lean_object* v_i_1604_, lean_object* v_f_1605_){
_start:
{
lean_object* v___x_1606_; 
v___x_1606_ = l_List_modifyTailIdx_go___redArg(v_f_1605_, v_i_1604_, v_l_1603_);
return v___x_1606_;
}
}
LEAN_EXPORT lean_object* l_List_modifyTailIdx___boxed(lean_object* v_00_u03b1_1607_, lean_object* v_l_1608_, lean_object* v_i_1609_, lean_object* v_f_1610_){
_start:
{
lean_object* v_res_1611_; 
v_res_1611_ = l_List_modifyTailIdx(v_00_u03b1_1607_, v_l_1608_, v_i_1609_, v_f_1610_);
lean_dec(v_i_1609_);
return v_res_1611_;
}
}
LEAN_EXPORT lean_object* l_List_modifyHead___redArg(lean_object* v_f_1612_, lean_object* v_x_1613_){
_start:
{
if (lean_obj_tag(v_x_1613_) == 0)
{
lean_dec(v_f_1612_);
return v_x_1613_;
}
else
{
lean_object* v_head_1614_; lean_object* v_tail_1615_; lean_object* v___x_1617_; uint8_t v_isShared_1618_; uint8_t v_isSharedCheck_1623_; 
v_head_1614_ = lean_ctor_get(v_x_1613_, 0);
v_tail_1615_ = lean_ctor_get(v_x_1613_, 1);
v_isSharedCheck_1623_ = !lean_is_exclusive(v_x_1613_);
if (v_isSharedCheck_1623_ == 0)
{
v___x_1617_ = v_x_1613_;
v_isShared_1618_ = v_isSharedCheck_1623_;
goto v_resetjp_1616_;
}
else
{
lean_inc(v_tail_1615_);
lean_inc(v_head_1614_);
lean_dec(v_x_1613_);
v___x_1617_ = lean_box(0);
v_isShared_1618_ = v_isSharedCheck_1623_;
goto v_resetjp_1616_;
}
v_resetjp_1616_:
{
lean_object* v___x_1619_; lean_object* v___x_1621_; 
v___x_1619_ = lean_apply_1(v_f_1612_, v_head_1614_);
if (v_isShared_1618_ == 0)
{
lean_ctor_set(v___x_1617_, 0, v___x_1619_);
v___x_1621_ = v___x_1617_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v___x_1619_);
lean_ctor_set(v_reuseFailAlloc_1622_, 1, v_tail_1615_);
v___x_1621_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
return v___x_1621_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_modifyHead(lean_object* v_00_u03b1_1624_, lean_object* v_f_1625_, lean_object* v_x_1626_){
_start:
{
if (lean_obj_tag(v_x_1626_) == 0)
{
lean_dec(v_f_1625_);
return v_x_1626_;
}
else
{
lean_object* v_head_1627_; lean_object* v_tail_1628_; lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1636_; 
v_head_1627_ = lean_ctor_get(v_x_1626_, 0);
v_tail_1628_ = lean_ctor_get(v_x_1626_, 1);
v_isSharedCheck_1636_ = !lean_is_exclusive(v_x_1626_);
if (v_isSharedCheck_1636_ == 0)
{
v___x_1630_ = v_x_1626_;
v_isShared_1631_ = v_isSharedCheck_1636_;
goto v_resetjp_1629_;
}
else
{
lean_inc(v_tail_1628_);
lean_inc(v_head_1627_);
lean_dec(v_x_1626_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1636_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
lean_object* v___x_1632_; lean_object* v___x_1634_; 
v___x_1632_ = lean_apply_1(v_f_1625_, v_head_1627_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 0, v___x_1632_);
v___x_1634_ = v___x_1630_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v___x_1632_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v_tail_1628_);
v___x_1634_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
return v___x_1634_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_insert___redArg(lean_object* v_inst_1637_, lean_object* v_a_1638_, lean_object* v_l_1639_){
_start:
{
uint8_t v___x_1640_; 
lean_inc(v_l_1639_);
lean_inc(v_a_1638_);
v___x_1640_ = l_List_elem___redArg(v_inst_1637_, v_a_1638_, v_l_1639_);
if (v___x_1640_ == 0)
{
lean_object* v___x_1641_; 
v___x_1641_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1641_, 0, v_a_1638_);
lean_ctor_set(v___x_1641_, 1, v_l_1639_);
return v___x_1641_;
}
else
{
lean_dec(v_a_1638_);
return v_l_1639_;
}
}
}
LEAN_EXPORT lean_object* l_List_insert(lean_object* v_00_u03b1_1642_, lean_object* v_inst_1643_, lean_object* v_a_1644_, lean_object* v_l_1645_){
_start:
{
uint8_t v___x_1646_; 
lean_inc(v_l_1645_);
lean_inc(v_a_1644_);
v___x_1646_ = l_List_elem___redArg(v_inst_1643_, v_a_1644_, v_l_1645_);
if (v___x_1646_ == 0)
{
lean_object* v___x_1647_; 
v___x_1647_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1647_, 0, v_a_1644_);
lean_ctor_set(v___x_1647_, 1, v_l_1645_);
return v___x_1647_;
}
else
{
lean_dec(v_a_1644_);
return v_l_1645_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___redArg(lean_object* v_p_1648_, lean_object* v_x_1649_){
_start:
{
if (lean_obj_tag(v_x_1649_) == 0)
{
lean_object* v___x_1650_; 
lean_dec_ref(v_p_1648_);
v___x_1650_ = lean_box(0);
return v___x_1650_;
}
else
{
lean_object* v_head_1651_; lean_object* v_tail_1652_; lean_object* v___x_1653_; uint8_t v___x_1654_; 
v_head_1651_ = lean_ctor_get(v_x_1649_, 0);
lean_inc_n(v_head_1651_, 2);
v_tail_1652_ = lean_ctor_get(v_x_1649_, 1);
lean_inc(v_tail_1652_);
lean_dec_ref_known(v_x_1649_, 2);
lean_inc_ref(v_p_1648_);
v___x_1653_ = lean_apply_1(v_p_1648_, v_head_1651_);
v___x_1654_ = lean_unbox(v___x_1653_);
if (v___x_1654_ == 0)
{
lean_dec(v_head_1651_);
v_x_1649_ = v_tail_1652_;
goto _start;
}
else
{
lean_object* v___x_1656_; 
lean_dec(v_tail_1652_);
lean_dec_ref(v_p_1648_);
v___x_1656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1656_, 0, v_head_1651_);
return v___x_1656_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f(lean_object* v_00_u03b1_1657_, lean_object* v_p_1658_, lean_object* v_x_1659_){
_start:
{
lean_object* v___x_1660_; 
v___x_1660_ = l_List_find_x3f___redArg(v_p_1658_, v_x_1659_);
return v___x_1660_;
}
}
LEAN_EXPORT lean_object* l_List_findSome_x3f___redArg(lean_object* v_f_1661_, lean_object* v_x_1662_){
_start:
{
if (lean_obj_tag(v_x_1662_) == 0)
{
lean_object* v___x_1663_; 
lean_dec_ref(v_f_1661_);
v___x_1663_ = lean_box(0);
return v___x_1663_;
}
else
{
lean_object* v_head_1664_; lean_object* v_tail_1665_; lean_object* v___x_1666_; 
v_head_1664_ = lean_ctor_get(v_x_1662_, 0);
lean_inc(v_head_1664_);
v_tail_1665_ = lean_ctor_get(v_x_1662_, 1);
lean_inc(v_tail_1665_);
lean_dec_ref_known(v_x_1662_, 2);
lean_inc_ref(v_f_1661_);
v___x_1666_ = lean_apply_1(v_f_1661_, v_head_1664_);
if (lean_obj_tag(v___x_1666_) == 0)
{
v_x_1662_ = v_tail_1665_;
goto _start;
}
else
{
lean_dec(v_tail_1665_);
lean_dec_ref(v_f_1661_);
return v___x_1666_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findSome_x3f(lean_object* v_00_u03b1_1668_, lean_object* v_00_u03b2_1669_, lean_object* v_f_1670_, lean_object* v_x_1671_){
_start:
{
lean_object* v___x_1672_; 
v___x_1672_ = l_List_findSome_x3f___redArg(v_f_1670_, v_x_1671_);
return v___x_1672_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx_go___redArg(lean_object* v_p_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_){
_start:
{
if (lean_obj_tag(v_a_1674_) == 0)
{
lean_dec_ref(v_p_1673_);
return v_a_1675_;
}
else
{
lean_object* v_head_1676_; lean_object* v_tail_1677_; lean_object* v___x_1678_; uint8_t v___x_1679_; 
v_head_1676_ = lean_ctor_get(v_a_1674_, 0);
lean_inc(v_head_1676_);
v_tail_1677_ = lean_ctor_get(v_a_1674_, 1);
lean_inc(v_tail_1677_);
lean_dec_ref_known(v_a_1674_, 2);
lean_inc_ref(v_p_1673_);
v___x_1678_ = lean_apply_1(v_p_1673_, v_head_1676_);
v___x_1679_ = lean_unbox(v___x_1678_);
if (v___x_1679_ == 0)
{
lean_object* v___x_1680_; lean_object* v___x_1681_; 
v___x_1680_ = lean_unsigned_to_nat(1u);
v___x_1681_ = lean_nat_add(v_a_1675_, v___x_1680_);
lean_dec(v_a_1675_);
v_a_1674_ = v_tail_1677_;
v_a_1675_ = v___x_1681_;
goto _start;
}
else
{
lean_dec(v_tail_1677_);
lean_dec_ref(v_p_1673_);
return v_a_1675_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findIdx_go(lean_object* v_00_u03b1_1683_, lean_object* v_p_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_){
_start:
{
lean_object* v___x_1687_; 
v___x_1687_ = l_List_findIdx_go___redArg(v_p_1684_, v_a_1685_, v_a_1686_);
return v___x_1687_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx___redArg(lean_object* v_p_1688_, lean_object* v_l_1689_){
_start:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; 
v___x_1690_ = lean_unsigned_to_nat(0u);
v___x_1691_ = l_List_findIdx_go___redArg(v_p_1688_, v_l_1689_, v___x_1690_);
return v___x_1691_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx(lean_object* v_00_u03b1_1692_, lean_object* v_p_1693_, lean_object* v_l_1694_){
_start:
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1695_ = lean_unsigned_to_nat(0u);
v___x_1696_ = l_List_findIdx_go___redArg(v_p_1693_, v_l_1694_, v___x_1695_);
return v___x_1696_;
}
}
LEAN_EXPORT uint8_t l_List_idxOf___redArg___lam__0(lean_object* v_inst_1697_, lean_object* v_a_1698_, lean_object* v_x_1699_){
_start:
{
lean_object* v___x_1700_; uint8_t v___x_1701_; 
v___x_1700_ = lean_apply_2(v_inst_1697_, v_x_1699_, v_a_1698_);
v___x_1701_ = lean_unbox(v___x_1700_);
return v___x_1701_;
}
}
LEAN_EXPORT lean_object* l_List_idxOf___redArg___lam__0___boxed(lean_object* v_inst_1702_, lean_object* v_a_1703_, lean_object* v_x_1704_){
_start:
{
uint8_t v_res_1705_; lean_object* v_r_1706_; 
v_res_1705_ = l_List_idxOf___redArg___lam__0(v_inst_1702_, v_a_1703_, v_x_1704_);
v_r_1706_ = lean_box(v_res_1705_);
return v_r_1706_;
}
}
LEAN_EXPORT lean_object* l_List_idxOf___redArg(lean_object* v_inst_1707_, lean_object* v_a_1708_, lean_object* v_l_1709_){
_start:
{
lean_object* v___f_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___f_1710_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1710_, 0, v_inst_1707_);
lean_closure_set(v___f_1710_, 1, v_a_1708_);
v___x_1711_ = lean_unsigned_to_nat(0u);
v___x_1712_ = l_List_findIdx_go___redArg(v___f_1710_, v_l_1709_, v___x_1711_);
return v___x_1712_;
}
}
LEAN_EXPORT lean_object* l_List_idxOf(lean_object* v_00_u03b1_1713_, lean_object* v_inst_1714_, lean_object* v_a_1715_, lean_object* v_l_1716_){
_start:
{
lean_object* v___x_1717_; 
v___x_1717_ = l_List_idxOf___redArg(v_inst_1714_, v_a_1715_, v_l_1716_);
return v___x_1717_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go___redArg(lean_object* v_p_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_){
_start:
{
if (lean_obj_tag(v_a_1719_) == 0)
{
lean_object* v___x_1721_; 
lean_dec(v_a_1720_);
lean_dec_ref(v_p_1718_);
v___x_1721_ = lean_box(0);
return v___x_1721_;
}
else
{
lean_object* v_head_1722_; lean_object* v_tail_1723_; lean_object* v___x_1724_; uint8_t v___x_1725_; 
v_head_1722_ = lean_ctor_get(v_a_1719_, 0);
lean_inc(v_head_1722_);
v_tail_1723_ = lean_ctor_get(v_a_1719_, 1);
lean_inc(v_tail_1723_);
lean_dec_ref_known(v_a_1719_, 2);
lean_inc_ref(v_p_1718_);
v___x_1724_ = lean_apply_1(v_p_1718_, v_head_1722_);
v___x_1725_ = lean_unbox(v___x_1724_);
if (v___x_1725_ == 0)
{
lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___x_1726_ = lean_unsigned_to_nat(1u);
v___x_1727_ = lean_nat_add(v_a_1720_, v___x_1726_);
lean_dec(v_a_1720_);
v_a_1719_ = v_tail_1723_;
v_a_1720_ = v___x_1727_;
goto _start;
}
else
{
lean_object* v___x_1729_; 
lean_dec(v_tail_1723_);
lean_dec_ref(v_p_1718_);
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v_a_1720_);
return v___x_1729_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go(lean_object* v_00_u03b1_1730_, lean_object* v_p_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_){
_start:
{
lean_object* v___x_1734_; 
v___x_1734_ = l_List_findIdx_x3f_go___redArg(v_p_1731_, v_a_1732_, v_a_1733_);
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f___redArg(lean_object* v_p_1735_, lean_object* v_l_1736_){
_start:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; 
v___x_1737_ = lean_unsigned_to_nat(0u);
v___x_1738_ = l_List_findIdx_x3f_go___redArg(v_p_1735_, v_l_1736_, v___x_1737_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f(lean_object* v_00_u03b1_1739_, lean_object* v_p_1740_, lean_object* v_l_1741_){
_start:
{
lean_object* v___x_1742_; lean_object* v___x_1743_; 
v___x_1742_ = lean_unsigned_to_nat(0u);
v___x_1743_ = l_List_findIdx_x3f_go___redArg(v_p_1740_, v_l_1741_, v___x_1742_);
return v___x_1743_;
}
}
LEAN_EXPORT lean_object* l_List_idxOf_x3f___redArg(lean_object* v_inst_1744_, lean_object* v_a_1745_, lean_object* v_l_1746_){
_start:
{
lean_object* v___f_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; 
v___f_1747_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1747_, 0, v_inst_1744_);
lean_closure_set(v___f_1747_, 1, v_a_1745_);
v___x_1748_ = lean_unsigned_to_nat(0u);
v___x_1749_ = l_List_findIdx_x3f_go___redArg(v___f_1747_, v_l_1746_, v___x_1748_);
return v___x_1749_;
}
}
LEAN_EXPORT lean_object* l_List_idxOf_x3f(lean_object* v_00_u03b1_1750_, lean_object* v_inst_1751_, lean_object* v_a_1752_, lean_object* v_l_1753_){
_start:
{
lean_object* v___f_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___f_1754_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1754_, 0, v_inst_1751_);
lean_closure_set(v___f_1754_, 1, v_a_1752_);
v___x_1755_ = lean_unsigned_to_nat(0u);
v___x_1756_ = l_List_findIdx_x3f_go___redArg(v___f_1754_, v_l_1753_, v___x_1755_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f_go___redArg(lean_object* v_p_1757_, lean_object* v_l_x27_1758_, lean_object* v_i_1759_){
_start:
{
if (lean_obj_tag(v_l_x27_1758_) == 0)
{
lean_object* v___x_1760_; 
lean_dec(v_i_1759_);
lean_dec_ref(v_p_1757_);
v___x_1760_ = lean_box(0);
return v___x_1760_;
}
else
{
lean_object* v_head_1761_; lean_object* v_tail_1762_; lean_object* v___x_1763_; uint8_t v___x_1764_; 
v_head_1761_ = lean_ctor_get(v_l_x27_1758_, 0);
lean_inc(v_head_1761_);
v_tail_1762_ = lean_ctor_get(v_l_x27_1758_, 1);
lean_inc(v_tail_1762_);
lean_dec_ref_known(v_l_x27_1758_, 2);
lean_inc_ref(v_p_1757_);
v___x_1763_ = lean_apply_1(v_p_1757_, v_head_1761_);
v___x_1764_ = lean_unbox(v___x_1763_);
if (v___x_1764_ == 0)
{
lean_object* v___x_1765_; lean_object* v___x_1766_; 
v___x_1765_ = lean_unsigned_to_nat(1u);
v___x_1766_ = lean_nat_add(v_i_1759_, v___x_1765_);
lean_dec(v_i_1759_);
v_l_x27_1758_ = v_tail_1762_;
v_i_1759_ = v___x_1766_;
goto _start;
}
else
{
lean_object* v___x_1768_; 
lean_dec(v_tail_1762_);
lean_dec_ref(v_p_1757_);
v___x_1768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1768_, 0, v_i_1759_);
return v___x_1768_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f_go(lean_object* v_00_u03b1_1769_, lean_object* v_p_1770_, lean_object* v_l_1771_, lean_object* v_l_x27_1772_, lean_object* v_i_1773_, lean_object* v_h_1774_){
_start:
{
lean_object* v___x_1775_; 
v___x_1775_ = l_List_findFinIdx_x3f_go___redArg(v_p_1770_, v_l_x27_1772_, v_i_1773_);
return v___x_1775_;
}
}
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f_go___boxed(lean_object* v_00_u03b1_1776_, lean_object* v_p_1777_, lean_object* v_l_1778_, lean_object* v_l_x27_1779_, lean_object* v_i_1780_, lean_object* v_h_1781_){
_start:
{
lean_object* v_res_1782_; 
v_res_1782_ = l_List_findFinIdx_x3f_go(v_00_u03b1_1776_, v_p_1777_, v_l_1778_, v_l_x27_1779_, v_i_1780_, v_h_1781_);
lean_dec(v_l_1778_);
return v_res_1782_;
}
}
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f___redArg(lean_object* v_p_1783_, lean_object* v_l_1784_){
_start:
{
lean_object* v___x_1785_; lean_object* v___x_1786_; 
v___x_1785_ = lean_unsigned_to_nat(0u);
v___x_1786_ = l_List_findFinIdx_x3f_go___redArg(v_p_1783_, v_l_1784_, v___x_1785_);
return v___x_1786_;
}
}
LEAN_EXPORT lean_object* l_List_findFinIdx_x3f(lean_object* v_00_u03b1_1787_, lean_object* v_p_1788_, lean_object* v_l_1789_){
_start:
{
lean_object* v___x_1790_; lean_object* v___x_1791_; 
v___x_1790_ = lean_unsigned_to_nat(0u);
v___x_1791_ = l_List_findFinIdx_x3f_go___redArg(v_p_1788_, v_l_1789_, v___x_1790_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l_List_finIdxOf_x3f___redArg(lean_object* v_inst_1792_, lean_object* v_a_1793_, lean_object* v_l_1794_){
_start:
{
lean_object* v___f_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; 
v___f_1795_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1795_, 0, v_inst_1792_);
lean_closure_set(v___f_1795_, 1, v_a_1793_);
v___x_1796_ = lean_unsigned_to_nat(0u);
v___x_1797_ = l_List_findFinIdx_x3f_go___redArg(v___f_1795_, v_l_1794_, v___x_1796_);
return v___x_1797_;
}
}
LEAN_EXPORT lean_object* l_List_finIdxOf_x3f(lean_object* v_00_u03b1_1798_, lean_object* v_inst_1799_, lean_object* v_a_1800_, lean_object* v_l_1801_){
_start:
{
lean_object* v___f_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___f_1802_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1802_, 0, v_inst_1799_);
lean_closure_set(v___f_1802_, 1, v_a_1800_);
v___x_1803_ = lean_unsigned_to_nat(0u);
v___x_1804_ = l_List_findFinIdx_x3f_go___redArg(v___f_1802_, v_l_1801_, v___x_1803_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l_List_countP_go___redArg(lean_object* v_p_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_){
_start:
{
if (lean_obj_tag(v_a_1806_) == 0)
{
lean_dec_ref(v_p_1805_);
return v_a_1807_;
}
else
{
lean_object* v_head_1808_; lean_object* v_tail_1809_; lean_object* v___x_1810_; uint8_t v___x_1811_; 
v_head_1808_ = lean_ctor_get(v_a_1806_, 0);
lean_inc(v_head_1808_);
v_tail_1809_ = lean_ctor_get(v_a_1806_, 1);
lean_inc(v_tail_1809_);
lean_dec_ref_known(v_a_1806_, 2);
lean_inc_ref(v_p_1805_);
v___x_1810_ = lean_apply_1(v_p_1805_, v_head_1808_);
v___x_1811_ = lean_unbox(v___x_1810_);
if (v___x_1811_ == 0)
{
v_a_1806_ = v_tail_1809_;
goto _start;
}
else
{
lean_object* v___x_1813_; lean_object* v___x_1814_; 
v___x_1813_ = lean_unsigned_to_nat(1u);
v___x_1814_ = lean_nat_add(v_a_1807_, v___x_1813_);
lean_dec(v_a_1807_);
v_a_1806_ = v_tail_1809_;
v_a_1807_ = v___x_1814_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_countP_go(lean_object* v_00_u03b1_1816_, lean_object* v_p_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_){
_start:
{
lean_object* v___x_1820_; 
v___x_1820_ = l_List_countP_go___redArg(v_p_1817_, v_a_1818_, v_a_1819_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_List_countP___redArg(lean_object* v_p_1821_, lean_object* v_l_1822_){
_start:
{
lean_object* v___x_1823_; lean_object* v___x_1824_; 
v___x_1823_ = lean_unsigned_to_nat(0u);
v___x_1824_ = l_List_countP_go___redArg(v_p_1821_, v_l_1822_, v___x_1823_);
return v___x_1824_;
}
}
LEAN_EXPORT lean_object* l_List_countP(lean_object* v_00_u03b1_1825_, lean_object* v_p_1826_, lean_object* v_l_1827_){
_start:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___x_1828_ = lean_unsigned_to_nat(0u);
v___x_1829_ = l_List_countP_go___redArg(v_p_1826_, v_l_1827_, v___x_1828_);
return v___x_1829_;
}
}
LEAN_EXPORT lean_object* l_List_count___redArg(lean_object* v_inst_1830_, lean_object* v_a_1831_, lean_object* v_l_1832_){
_start:
{
lean_object* v___f_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; 
v___f_1833_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1833_, 0, v_inst_1830_);
lean_closure_set(v___f_1833_, 1, v_a_1831_);
v___x_1834_ = lean_unsigned_to_nat(0u);
v___x_1835_ = l_List_countP_go___redArg(v___f_1833_, v_l_1832_, v___x_1834_);
return v___x_1835_;
}
}
LEAN_EXPORT lean_object* l_List_count(lean_object* v_00_u03b1_1836_, lean_object* v_inst_1837_, lean_object* v_a_1838_, lean_object* v_l_1839_){
_start:
{
lean_object* v___f_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; 
v___f_1840_ = lean_alloc_closure((void*)(l_List_idxOf___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1840_, 0, v_inst_1837_);
lean_closure_set(v___f_1840_, 1, v_a_1838_);
v___x_1841_ = lean_unsigned_to_nat(0u);
v___x_1842_ = l_List_countP_go___redArg(v___f_1840_, v_l_1839_, v___x_1841_);
return v___x_1842_;
}
}
LEAN_EXPORT lean_object* l_List_lookup___redArg(lean_object* v_inst_1843_, lean_object* v_x_1844_, lean_object* v_x_1845_){
_start:
{
if (lean_obj_tag(v_x_1845_) == 0)
{
lean_object* v___x_1846_; 
lean_dec(v_x_1844_);
lean_dec_ref(v_inst_1843_);
v___x_1846_ = lean_box(0);
return v___x_1846_;
}
else
{
lean_object* v_head_1847_; lean_object* v_tail_1848_; lean_object* v_fst_1849_; lean_object* v_snd_1850_; lean_object* v___x_1851_; uint8_t v___x_1852_; 
v_head_1847_ = lean_ctor_get(v_x_1845_, 0);
lean_inc(v_head_1847_);
v_tail_1848_ = lean_ctor_get(v_x_1845_, 1);
lean_inc(v_tail_1848_);
lean_dec_ref_known(v_x_1845_, 2);
v_fst_1849_ = lean_ctor_get(v_head_1847_, 0);
lean_inc(v_fst_1849_);
v_snd_1850_ = lean_ctor_get(v_head_1847_, 1);
lean_inc(v_snd_1850_);
lean_dec(v_head_1847_);
lean_inc_ref(v_inst_1843_);
lean_inc(v_x_1844_);
v___x_1851_ = lean_apply_2(v_inst_1843_, v_x_1844_, v_fst_1849_);
v___x_1852_ = lean_unbox(v___x_1851_);
if (v___x_1852_ == 0)
{
lean_dec(v_snd_1850_);
v_x_1845_ = v_tail_1848_;
goto _start;
}
else
{
lean_object* v___x_1854_; 
lean_dec(v_tail_1848_);
lean_dec(v_x_1844_);
lean_dec_ref(v_inst_1843_);
v___x_1854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1854_, 0, v_snd_1850_);
return v___x_1854_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_lookup(lean_object* v_00_u03b1_1855_, lean_object* v_00_u03b2_1856_, lean_object* v_inst_1857_, lean_object* v_x_1858_, lean_object* v_x_1859_){
_start:
{
lean_object* v___x_1860_; 
v___x_1860_ = l_List_lookup___redArg(v_inst_1857_, v_x_1858_, v_x_1859_);
return v___x_1860_;
}
}
static lean_object* _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__1(void){
_start:
{
lean_object* v___x_1878_; lean_object* v___x_1879_; 
v___x_1878_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__0));
v___x_1879_ = l_String_toRawSubstring_x27(v___x_1878_);
return v___x_1879_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1(lean_object* v_x_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_){
_start:
{
lean_object* v___x_1902_; uint8_t v___x_1903_; 
v___x_1902_ = ((lean_object*)(l_List_term___x7e___00__closed__1));
lean_inc(v_x_1899_);
v___x_1903_ = l_Lean_Syntax_isOfKind(v_x_1899_, v___x_1902_);
if (v___x_1903_ == 0)
{
lean_object* v___x_1904_; lean_object* v___x_1905_; 
lean_dec(v_x_1899_);
v___x_1904_ = lean_box(1);
v___x_1905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1905_, 0, v___x_1904_);
lean_ctor_set(v___x_1905_, 1, v_a_1901_);
return v___x_1905_;
}
else
{
lean_object* v_quotContext_1906_; lean_object* v_currMacroScope_1907_; lean_object* v_ref_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; uint8_t v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; 
v_quotContext_1906_ = lean_ctor_get(v_a_1900_, 1);
v_currMacroScope_1907_ = lean_ctor_get(v_a_1900_, 2);
v_ref_1908_ = lean_ctor_get(v_a_1900_, 5);
v___x_1909_ = lean_unsigned_to_nat(0u);
v___x_1910_ = l_Lean_Syntax_getArg(v_x_1899_, v___x_1909_);
v___x_1911_ = lean_unsigned_to_nat(2u);
v___x_1912_ = l_Lean_Syntax_getArg(v_x_1899_, v___x_1911_);
lean_dec(v_x_1899_);
v___x_1913_ = 0;
v___x_1914_ = l_Lean_SourceInfo_fromRef(v_ref_1908_, v___x_1913_);
v___x_1915_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
v___x_1916_ = lean_obj_once(&l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__1, &l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__1_once, _init_l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__1);
v___x_1917_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__2));
lean_inc(v_currMacroScope_1907_);
lean_inc(v_quotContext_1906_);
v___x_1918_ = l_Lean_addMacroScope(v_quotContext_1906_, v___x_1917_, v_currMacroScope_1907_);
v___x_1919_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___closed__8));
lean_inc_n(v___x_1914_, 2);
v___x_1920_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1914_);
lean_ctor_set(v___x_1920_, 1, v___x_1916_);
lean_ctor_set(v___x_1920_, 2, v___x_1918_);
lean_ctor_set(v___x_1920_, 3, v___x_1919_);
v___x_1921_ = ((lean_object*)(l_List_lex___auto__1___closed__9));
v___x_1922_ = l_Lean_Syntax_node2(v___x_1914_, v___x_1921_, v___x_1910_, v___x_1912_);
v___x_1923_ = l_Lean_Syntax_node2(v___x_1914_, v___x_1915_, v___x_1920_, v___x_1922_);
v___x_1924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1924_, 0, v___x_1923_);
lean_ctor_set(v___x_1924_, 1, v_a_1901_);
return v___x_1924_;
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1___boxed(lean_object* v_x_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_){
_start:
{
lean_object* v_res_1928_; 
v_res_1928_ = l_List___aux__Init__Data__List__Basic______macroRules__List__term___x7e____1(v_x_1925_, v_a_1926_, v_a_1927_);
lean_dec_ref(v_a_1926_);
return v_res_1928_;
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Perm__1(lean_object* v_x_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_){
_start:
{
lean_object* v___x_1932_; uint8_t v___x_1933_; 
v___x_1932_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______macroRules__List__term___x3c_x2b____1___closed__1));
lean_inc(v_x_1929_);
v___x_1933_ = l_Lean_Syntax_isOfKind(v_x_1929_, v___x_1932_);
if (v___x_1933_ == 0)
{
lean_object* v___x_1934_; lean_object* v___x_1935_; 
lean_dec(v_x_1929_);
v___x_1934_ = lean_box(0);
v___x_1935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1934_);
lean_ctor_set(v___x_1935_, 1, v_a_1931_);
return v___x_1935_;
}
else
{
lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; uint8_t v___x_1939_; 
v___x_1936_ = lean_unsigned_to_nat(0u);
v___x_1937_ = l_Lean_Syntax_getArg(v_x_1929_, v___x_1936_);
v___x_1938_ = ((lean_object*)(l_List___aux__Init__Data__List__Basic______unexpand__List__Sublist__1___closed__1));
lean_inc(v___x_1937_);
v___x_1939_ = l_Lean_Syntax_isOfKind(v___x_1937_, v___x_1938_);
if (v___x_1939_ == 0)
{
lean_object* v___x_1940_; lean_object* v___x_1941_; 
lean_dec(v___x_1937_);
lean_dec(v_x_1929_);
v___x_1940_ = lean_box(0);
v___x_1941_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1941_, 0, v___x_1940_);
lean_ctor_set(v___x_1941_, 1, v_a_1931_);
return v___x_1941_;
}
else
{
lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; uint8_t v___x_1945_; 
v___x_1942_ = lean_unsigned_to_nat(1u);
v___x_1943_ = l_Lean_Syntax_getArg(v_x_1929_, v___x_1942_);
lean_dec(v_x_1929_);
v___x_1944_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1943_);
v___x_1945_ = l_Lean_Syntax_matchesNull(v___x_1943_, v___x_1944_);
if (v___x_1945_ == 0)
{
lean_object* v___x_1946_; lean_object* v___x_1947_; 
lean_dec(v___x_1943_);
lean_dec(v___x_1937_);
v___x_1946_ = lean_box(0);
v___x_1947_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1947_, 0, v___x_1946_);
lean_ctor_set(v___x_1947_, 1, v_a_1931_);
return v___x_1947_;
}
else
{
lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v_ref_1950_; uint8_t v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; 
v___x_1948_ = l_Lean_Syntax_getArg(v___x_1943_, v___x_1936_);
v___x_1949_ = l_Lean_Syntax_getArg(v___x_1943_, v___x_1942_);
lean_dec(v___x_1943_);
v_ref_1950_ = l_Lean_replaceRef(v___x_1937_, v_a_1930_);
lean_dec(v___x_1937_);
v___x_1951_ = 0;
v___x_1952_ = l_Lean_SourceInfo_fromRef(v_ref_1950_, v___x_1951_);
lean_dec(v_ref_1950_);
v___x_1953_ = ((lean_object*)(l_List_term___x7e___00__closed__1));
v___x_1954_ = ((lean_object*)(l_List_term___x7e___00__closed__2));
lean_inc(v___x_1952_);
v___x_1955_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1955_, 0, v___x_1952_);
lean_ctor_set(v___x_1955_, 1, v___x_1954_);
v___x_1956_ = l_Lean_Syntax_node3(v___x_1952_, v___x_1953_, v___x_1948_, v___x_1955_, v___x_1949_);
v___x_1957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1957_, 0, v___x_1956_);
lean_ctor_set(v___x_1957_, 1, v_a_1931_);
return v___x_1957_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List___aux__Init__Data__List__Basic______unexpand__List__Perm__1___boxed(lean_object* v_x_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_){
_start:
{
lean_object* v_res_1961_; 
v_res_1961_ = l_List___aux__Init__Data__List__Basic______unexpand__List__Perm__1(v_x_1958_, v_a_1959_, v_a_1960_);
lean_dec(v_a_1959_);
return v_res_1961_;
}
}
LEAN_EXPORT uint8_t l_List_any___redArg(lean_object* v_x_1962_, lean_object* v_x_1963_){
_start:
{
if (lean_obj_tag(v_x_1962_) == 0)
{
uint8_t v___x_1964_; 
lean_dec_ref(v_x_1963_);
v___x_1964_ = 0;
return v___x_1964_;
}
else
{
lean_object* v_head_1965_; lean_object* v_tail_1966_; lean_object* v___x_1967_; uint8_t v___x_1968_; 
v_head_1965_ = lean_ctor_get(v_x_1962_, 0);
lean_inc(v_head_1965_);
v_tail_1966_ = lean_ctor_get(v_x_1962_, 1);
lean_inc(v_tail_1966_);
lean_dec_ref_known(v_x_1962_, 2);
lean_inc_ref(v_x_1963_);
v___x_1967_ = lean_apply_1(v_x_1963_, v_head_1965_);
v___x_1968_ = lean_unbox(v___x_1967_);
if (v___x_1968_ == 0)
{
v_x_1962_ = v_tail_1966_;
goto _start;
}
else
{
uint8_t v___x_1970_; 
lean_dec(v_tail_1966_);
lean_dec_ref(v_x_1963_);
v___x_1970_ = lean_unbox(v___x_1967_);
return v___x_1970_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___redArg___boxed(lean_object* v_x_1971_, lean_object* v_x_1972_){
_start:
{
uint8_t v_res_1973_; lean_object* v_r_1974_; 
v_res_1973_ = l_List_any___redArg(v_x_1971_, v_x_1972_);
v_r_1974_ = lean_box(v_res_1973_);
return v_r_1974_;
}
}
LEAN_EXPORT uint8_t l_List_any(lean_object* v_00_u03b1_1975_, lean_object* v_x_1976_, lean_object* v_x_1977_){
_start:
{
uint8_t v___x_1978_; 
v___x_1978_ = l_List_any___redArg(v_x_1976_, v_x_1977_);
return v___x_1978_;
}
}
LEAN_EXPORT lean_object* l_List_any___boxed(lean_object* v_00_u03b1_1979_, lean_object* v_x_1980_, lean_object* v_x_1981_){
_start:
{
uint8_t v_res_1982_; lean_object* v_r_1983_; 
v_res_1982_ = l_List_any(v_00_u03b1_1979_, v_x_1980_, v_x_1981_);
v_r_1983_ = lean_box(v_res_1982_);
return v_r_1983_;
}
}
LEAN_EXPORT uint8_t l_List_all___redArg(lean_object* v_x_1984_, lean_object* v_x_1985_){
_start:
{
if (lean_obj_tag(v_x_1984_) == 0)
{
uint8_t v___x_1986_; 
lean_dec_ref(v_x_1985_);
v___x_1986_ = 1;
return v___x_1986_;
}
else
{
lean_object* v_head_1987_; lean_object* v_tail_1988_; lean_object* v___x_1989_; uint8_t v___x_1990_; 
v_head_1987_ = lean_ctor_get(v_x_1984_, 0);
lean_inc(v_head_1987_);
v_tail_1988_ = lean_ctor_get(v_x_1984_, 1);
lean_inc(v_tail_1988_);
lean_dec_ref_known(v_x_1984_, 2);
lean_inc_ref(v_x_1985_);
v___x_1989_ = lean_apply_1(v_x_1985_, v_head_1987_);
v___x_1990_ = lean_unbox(v___x_1989_);
if (v___x_1990_ == 0)
{
uint8_t v___x_1991_; 
lean_dec(v_tail_1988_);
lean_dec_ref(v_x_1985_);
v___x_1991_ = lean_unbox(v___x_1989_);
return v___x_1991_;
}
else
{
v_x_1984_ = v_tail_1988_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___redArg___boxed(lean_object* v_x_1993_, lean_object* v_x_1994_){
_start:
{
uint8_t v_res_1995_; lean_object* v_r_1996_; 
v_res_1995_ = l_List_all___redArg(v_x_1993_, v_x_1994_);
v_r_1996_ = lean_box(v_res_1995_);
return v_r_1996_;
}
}
LEAN_EXPORT uint8_t l_List_all(lean_object* v_00_u03b1_1997_, lean_object* v_x_1998_, lean_object* v_x_1999_){
_start:
{
uint8_t v___x_2000_; 
v___x_2000_ = l_List_all___redArg(v_x_1998_, v_x_1999_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l_List_all___boxed(lean_object* v_00_u03b1_2001_, lean_object* v_x_2002_, lean_object* v_x_2003_){
_start:
{
uint8_t v_res_2004_; lean_object* v_r_2005_; 
v_res_2004_ = l_List_all(v_00_u03b1_2001_, v_x_2002_, v_x_2003_);
v_r_2005_ = lean_box(v_res_2004_);
return v_r_2005_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00List_or_spec__0(lean_object* v_x_2006_){
_start:
{
if (lean_obj_tag(v_x_2006_) == 0)
{
uint8_t v___x_2007_; 
v___x_2007_ = 0;
return v___x_2007_;
}
else
{
lean_object* v_head_2008_; uint8_t v___x_2009_; 
v_head_2008_ = lean_ctor_get(v_x_2006_, 0);
v___x_2009_ = lean_unbox(v_head_2008_);
if (v___x_2009_ == 0)
{
lean_object* v_tail_2010_; 
v_tail_2010_ = lean_ctor_get(v_x_2006_, 1);
v_x_2006_ = v_tail_2010_;
goto _start;
}
else
{
uint8_t v___x_2012_; 
v___x_2012_ = lean_unbox(v_head_2008_);
return v___x_2012_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00List_or_spec__0___boxed(lean_object* v_x_2013_){
_start:
{
uint8_t v_res_2014_; lean_object* v_r_2015_; 
v_res_2014_ = l_List_any___at___00List_or_spec__0(v_x_2013_);
lean_dec(v_x_2013_);
v_r_2015_ = lean_box(v_res_2014_);
return v_r_2015_;
}
}
LEAN_EXPORT uint8_t l_List_or(lean_object* v_bs_2016_){
_start:
{
uint8_t v___x_2017_; 
v___x_2017_ = l_List_any___at___00List_or_spec__0(v_bs_2016_);
return v___x_2017_;
}
}
LEAN_EXPORT lean_object* l_List_or___boxed(lean_object* v_bs_2018_){
_start:
{
uint8_t v_res_2019_; lean_object* v_r_2020_; 
v_res_2019_ = l_List_or(v_bs_2018_);
lean_dec(v_bs_2018_);
v_r_2020_ = lean_box(v_res_2019_);
return v_r_2020_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00List_and_spec__0(lean_object* v_x_2021_){
_start:
{
if (lean_obj_tag(v_x_2021_) == 0)
{
uint8_t v___x_2022_; 
v___x_2022_ = 1;
return v___x_2022_;
}
else
{
lean_object* v_head_2023_; uint8_t v___x_2024_; 
v_head_2023_ = lean_ctor_get(v_x_2021_, 0);
v___x_2024_ = lean_unbox(v_head_2023_);
if (v___x_2024_ == 0)
{
uint8_t v___x_2025_; 
v___x_2025_ = lean_unbox(v_head_2023_);
return v___x_2025_;
}
else
{
lean_object* v_tail_2026_; 
v_tail_2026_ = lean_ctor_get(v_x_2021_, 1);
v_x_2021_ = v_tail_2026_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00List_and_spec__0___boxed(lean_object* v_x_2028_){
_start:
{
uint8_t v_res_2029_; lean_object* v_r_2030_; 
v_res_2029_ = l_List_all___at___00List_and_spec__0(v_x_2028_);
lean_dec(v_x_2028_);
v_r_2030_ = lean_box(v_res_2029_);
return v_r_2030_;
}
}
LEAN_EXPORT uint8_t l_List_and(lean_object* v_bs_2031_){
_start:
{
uint8_t v___x_2032_; 
v___x_2032_ = l_List_all___at___00List_and_spec__0(v_bs_2031_);
return v___x_2032_;
}
}
LEAN_EXPORT lean_object* l_List_and___boxed(lean_object* v_bs_2033_){
_start:
{
uint8_t v_res_2034_; lean_object* v_r_2035_; 
v_res_2034_ = l_List_and(v_bs_2033_);
lean_dec(v_bs_2033_);
v_r_2035_ = lean_box(v_res_2034_);
return v_r_2035_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___redArg___lam__0(lean_object* v_f_2036_, lean_object* v_b_2037_){
_start:
{
lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; 
v___x_2038_ = lean_box(0);
v___x_2039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2039_, 0, v_b_2037_);
v___x_2040_ = lean_apply_2(v_f_2036_, v___x_2038_, v___x_2039_);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___redArg___lam__1(lean_object* v_f_2041_, lean_object* v_a_2042_){
_start:
{
lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; 
v___x_2043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2043_, 0, v_a_2042_);
v___x_2044_ = lean_box(0);
v___x_2045_ = lean_apply_2(v_f_2041_, v___x_2043_, v___x_2044_);
return v___x_2045_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___redArg(lean_object* v_f_2046_, lean_object* v_x_2047_, lean_object* v_x_2048_){
_start:
{
if (lean_obj_tag(v_x_2047_) == 0)
{
lean_object* v___f_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; 
v___f_2049_ = lean_alloc_closure((void*)(l_List_zipWithAll___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2049_, 0, v_f_2046_);
v___x_2050_ = lean_box(0);
v___x_2051_ = l_List_mapTR_loop___redArg(v___f_2049_, v_x_2048_, v___x_2050_);
return v___x_2051_;
}
else
{
if (lean_obj_tag(v_x_2048_) == 0)
{
lean_object* v___f_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; 
v___f_2052_ = lean_alloc_closure((void*)(l_List_zipWithAll___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2052_, 0, v_f_2046_);
v___x_2053_ = lean_box(0);
v___x_2054_ = l_List_mapTR_loop___redArg(v___f_2052_, v_x_2047_, v___x_2053_);
return v___x_2054_;
}
else
{
lean_object* v_head_2055_; lean_object* v_tail_2056_; lean_object* v_head_2057_; lean_object* v_tail_2058_; lean_object* v___x_2060_; uint8_t v_isShared_2061_; uint8_t v_isSharedCheck_2069_; 
v_head_2055_ = lean_ctor_get(v_x_2047_, 0);
lean_inc(v_head_2055_);
v_tail_2056_ = lean_ctor_get(v_x_2047_, 1);
lean_inc(v_tail_2056_);
lean_dec_ref_known(v_x_2047_, 2);
v_head_2057_ = lean_ctor_get(v_x_2048_, 0);
v_tail_2058_ = lean_ctor_get(v_x_2048_, 1);
v_isSharedCheck_2069_ = !lean_is_exclusive(v_x_2048_);
if (v_isSharedCheck_2069_ == 0)
{
v___x_2060_ = v_x_2048_;
v_isShared_2061_ = v_isSharedCheck_2069_;
goto v_resetjp_2059_;
}
else
{
lean_inc(v_tail_2058_);
lean_inc(v_head_2057_);
lean_dec(v_x_2048_);
v___x_2060_ = lean_box(0);
v_isShared_2061_ = v_isSharedCheck_2069_;
goto v_resetjp_2059_;
}
v_resetjp_2059_:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2067_; 
v___x_2062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2062_, 0, v_head_2055_);
v___x_2063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2063_, 0, v_head_2057_);
lean_inc(v_f_2046_);
v___x_2064_ = lean_apply_2(v_f_2046_, v___x_2062_, v___x_2063_);
v___x_2065_ = l_List_zipWithAll___redArg(v_f_2046_, v_tail_2056_, v_tail_2058_);
if (v_isShared_2061_ == 0)
{
lean_ctor_set(v___x_2060_, 1, v___x_2065_);
lean_ctor_set(v___x_2060_, 0, v___x_2064_);
v___x_2067_ = v___x_2060_;
goto v_reusejp_2066_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v___x_2064_);
lean_ctor_set(v_reuseFailAlloc_2068_, 1, v___x_2065_);
v___x_2067_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2066_;
}
v_reusejp_2066_:
{
return v___x_2067_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll(lean_object* v_00_u03b1_2070_, lean_object* v_00_u03b2_2071_, lean_object* v_00_u03b3_2072_, lean_object* v_f_2073_, lean_object* v_x_2074_, lean_object* v_x_2075_){
_start:
{
lean_object* v___x_2076_; 
v___x_2076_ = l_List_zipWithAll___redArg(v_f_2073_, v_x_2074_, v_x_2075_);
return v___x_2076_;
}
}
LEAN_EXPORT lean_object* l_List_range_loop(lean_object* v_a_2077_, lean_object* v_a_2078_){
_start:
{
lean_object* v_zero_2079_; uint8_t v_isZero_2080_; 
v_zero_2079_ = lean_unsigned_to_nat(0u);
v_isZero_2080_ = lean_nat_dec_eq(v_a_2077_, v_zero_2079_);
if (v_isZero_2080_ == 1)
{
lean_dec(v_a_2077_);
return v_a_2078_;
}
else
{
lean_object* v_one_2081_; lean_object* v_n_2082_; lean_object* v___x_2083_; 
v_one_2081_ = lean_unsigned_to_nat(1u);
v_n_2082_ = lean_nat_sub(v_a_2077_, v_one_2081_);
lean_dec(v_a_2077_);
lean_inc(v_n_2082_);
v___x_2083_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2083_, 0, v_n_2082_);
lean_ctor_set(v___x_2083_, 1, v_a_2078_);
v_a_2077_ = v_n_2082_;
v_a_2078_ = v___x_2083_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_range(lean_object* v_n_2085_){
_start:
{
lean_object* v___x_2086_; lean_object* v___x_2087_; 
v___x_2086_ = lean_box(0);
v___x_2087_ = l_List_range_loop(v_n_2085_, v___x_2086_);
return v___x_2087_;
}
}
LEAN_EXPORT lean_object* l_List_min_x3f___redArg(lean_object* v_inst_2088_, lean_object* v_x_2089_){
_start:
{
if (lean_obj_tag(v_x_2089_) == 0)
{
lean_object* v___x_2090_; 
lean_dec(v_inst_2088_);
v___x_2090_ = lean_box(0);
return v___x_2090_;
}
else
{
lean_object* v_head_2091_; lean_object* v_tail_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
v_head_2091_ = lean_ctor_get(v_x_2089_, 0);
lean_inc(v_head_2091_);
v_tail_2092_ = lean_ctor_get(v_x_2089_, 1);
lean_inc(v_tail_2092_);
lean_dec_ref_known(v_x_2089_, 2);
v___x_2093_ = l_List_foldl___redArg(v_inst_2088_, v_head_2091_, v_tail_2092_);
v___x_2094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2094_, 0, v___x_2093_);
return v___x_2094_;
}
}
}
LEAN_EXPORT lean_object* l_List_min_x3f(lean_object* v_00_u03b1_2095_, lean_object* v_inst_2096_, lean_object* v_x_2097_){
_start:
{
lean_object* v___x_2098_; 
v___x_2098_ = l_List_min_x3f___redArg(v_inst_2096_, v_x_2097_);
return v___x_2098_;
}
}
LEAN_EXPORT lean_object* l_List_min___redArg(lean_object* v_inst_2099_, lean_object* v_x_2100_){
_start:
{
lean_object* v_head_2101_; lean_object* v_tail_2102_; lean_object* v___x_2103_; 
v_head_2101_ = lean_ctor_get(v_x_2100_, 0);
lean_inc(v_head_2101_);
v_tail_2102_ = lean_ctor_get(v_x_2100_, 1);
lean_inc(v_tail_2102_);
lean_dec(v_x_2100_);
v___x_2103_ = l_List_foldl___redArg(v_inst_2099_, v_head_2101_, v_tail_2102_);
return v___x_2103_;
}
}
LEAN_EXPORT lean_object* l_List_min(lean_object* v_00_u03b1_2104_, lean_object* v_inst_2105_, lean_object* v_x_2106_, lean_object* v_x_2107_){
_start:
{
lean_object* v___x_2108_; 
v___x_2108_ = l_List_min___redArg(v_inst_2105_, v_x_2106_);
return v___x_2108_;
}
}
LEAN_EXPORT lean_object* l_List_max_x3f___redArg(lean_object* v_inst_2109_, lean_object* v_x_2110_){
_start:
{
if (lean_obj_tag(v_x_2110_) == 0)
{
lean_object* v___x_2111_; 
lean_dec(v_inst_2109_);
v___x_2111_ = lean_box(0);
return v___x_2111_;
}
else
{
lean_object* v_head_2112_; lean_object* v_tail_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; 
v_head_2112_ = lean_ctor_get(v_x_2110_, 0);
lean_inc(v_head_2112_);
v_tail_2113_ = lean_ctor_get(v_x_2110_, 1);
lean_inc(v_tail_2113_);
lean_dec_ref_known(v_x_2110_, 2);
v___x_2114_ = l_List_foldl___redArg(v_inst_2109_, v_head_2112_, v_tail_2113_);
v___x_2115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2115_, 0, v___x_2114_);
return v___x_2115_;
}
}
}
LEAN_EXPORT lean_object* l_List_max_x3f(lean_object* v_00_u03b1_2116_, lean_object* v_inst_2117_, lean_object* v_x_2118_){
_start:
{
lean_object* v___x_2119_; 
v___x_2119_ = l_List_max_x3f___redArg(v_inst_2117_, v_x_2118_);
return v___x_2119_;
}
}
LEAN_EXPORT lean_object* l_List_max___redArg(lean_object* v_inst_2120_, lean_object* v_x_2121_){
_start:
{
lean_object* v_head_2122_; lean_object* v_tail_2123_; lean_object* v___x_2124_; 
v_head_2122_ = lean_ctor_get(v_x_2121_, 0);
lean_inc(v_head_2122_);
v_tail_2123_ = lean_ctor_get(v_x_2121_, 1);
lean_inc(v_tail_2123_);
lean_dec(v_x_2121_);
v___x_2124_ = l_List_foldl___redArg(v_inst_2120_, v_head_2122_, v_tail_2123_);
return v___x_2124_;
}
}
LEAN_EXPORT lean_object* l_List_max(lean_object* v_00_u03b1_2125_, lean_object* v_inst_2126_, lean_object* v_x_2127_, lean_object* v_x_2128_){
_start:
{
lean_object* v___x_2129_; 
v___x_2129_ = l_List_max___redArg(v_inst_2126_, v_x_2127_);
return v___x_2129_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg(lean_object* v___x_2130_, lean_object* v_x_2131_){
_start:
{
if (lean_obj_tag(v_x_2131_) == 0)
{
uint8_t v___x_2132_; 
lean_dec_ref(v___x_2130_);
v___x_2132_ = 0;
return v___x_2132_;
}
else
{
lean_object* v_head_2133_; lean_object* v_tail_2134_; lean_object* v___x_2135_; uint8_t v___x_2136_; 
v_head_2133_ = lean_ctor_get(v_x_2131_, 0);
lean_inc(v_head_2133_);
v_tail_2134_ = lean_ctor_get(v_x_2131_, 1);
lean_inc(v_tail_2134_);
lean_dec_ref_known(v_x_2131_, 2);
lean_inc_ref(v___x_2130_);
v___x_2135_ = lean_apply_1(v___x_2130_, v_head_2133_);
v___x_2136_ = lean_unbox(v___x_2135_);
if (v___x_2136_ == 0)
{
v_x_2131_ = v_tail_2134_;
goto _start;
}
else
{
uint8_t v___x_2138_; 
lean_dec(v_tail_2134_);
lean_dec_ref(v___x_2130_);
v___x_2138_ = lean_unbox(v___x_2135_);
return v___x_2138_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg___boxed(lean_object* v___x_2139_, lean_object* v_x_2140_){
_start:
{
uint8_t v_res_2141_; lean_object* v_r_2142_; 
v_res_2141_ = l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg(v___x_2139_, v_x_2140_);
v_r_2142_ = lean_box(v_res_2141_);
return v_r_2142_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDupsBy_loop___redArg(lean_object* v_r_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_){
_start:
{
if (lean_obj_tag(v_a_2144_) == 0)
{
lean_object* v___x_2146_; 
lean_dec_ref(v_r_2143_);
v___x_2146_ = l_List_reverse___redArg(v_a_2145_);
return v___x_2146_;
}
else
{
lean_object* v_head_2147_; lean_object* v_tail_2148_; lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2159_; 
v_head_2147_ = lean_ctor_get(v_a_2144_, 0);
v_tail_2148_ = lean_ctor_get(v_a_2144_, 1);
v_isSharedCheck_2159_ = !lean_is_exclusive(v_a_2144_);
if (v_isSharedCheck_2159_ == 0)
{
v___x_2150_ = v_a_2144_;
v_isShared_2151_ = v_isSharedCheck_2159_;
goto v_resetjp_2149_;
}
else
{
lean_inc(v_tail_2148_);
lean_inc(v_head_2147_);
lean_dec(v_a_2144_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2159_;
goto v_resetjp_2149_;
}
v_resetjp_2149_:
{
lean_object* v___x_2152_; uint8_t v___x_2153_; 
lean_inc_ref(v_r_2143_);
lean_inc(v_head_2147_);
v___x_2152_ = lean_apply_1(v_r_2143_, v_head_2147_);
lean_inc(v_a_2145_);
v___x_2153_ = l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg(v___x_2152_, v_a_2145_);
if (v___x_2153_ == 0)
{
lean_object* v___x_2155_; 
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 1, v_a_2145_);
v___x_2155_ = v___x_2150_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v_head_2147_);
lean_ctor_set(v_reuseFailAlloc_2157_, 1, v_a_2145_);
v___x_2155_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
v_a_2144_ = v_tail_2148_;
v_a_2145_ = v___x_2155_;
goto _start;
}
}
else
{
lean_del_object(v___x_2150_);
lean_dec(v_head_2147_);
v_a_2144_ = v_tail_2148_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_eraseDupsBy_loop(lean_object* v_00_u03b1_2160_, lean_object* v_r_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_){
_start:
{
lean_object* v___x_2164_; 
v___x_2164_ = l_List_eraseDupsBy_loop___redArg(v_r_2161_, v_a_2162_, v_a_2163_);
return v___x_2164_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00List_eraseDupsBy_loop_spec__0(lean_object* v_00_u03b1_2165_, lean_object* v___x_2166_, lean_object* v_x_2167_){
_start:
{
uint8_t v___x_2168_; 
v___x_2168_ = l_List_any___at___00List_eraseDupsBy_loop_spec__0___redArg(v___x_2166_, v_x_2167_);
return v___x_2168_;
}
}
LEAN_EXPORT lean_object* l_List_any___at___00List_eraseDupsBy_loop_spec__0___boxed(lean_object* v_00_u03b1_2169_, lean_object* v___x_2170_, lean_object* v_x_2171_){
_start:
{
uint8_t v_res_2172_; lean_object* v_r_2173_; 
v_res_2172_ = l_List_any___at___00List_eraseDupsBy_loop_spec__0(v_00_u03b1_2169_, v___x_2170_, v_x_2171_);
v_r_2173_ = lean_box(v_res_2172_);
return v_r_2173_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDupsBy___redArg(lean_object* v_r_2174_, lean_object* v_as_2175_){
_start:
{
lean_object* v___x_2176_; lean_object* v___x_2177_; 
v___x_2176_ = lean_box(0);
v___x_2177_ = l_List_eraseDupsBy_loop___redArg(v_r_2174_, v_as_2175_, v___x_2176_);
return v___x_2177_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDupsBy(lean_object* v_00_u03b1_2178_, lean_object* v_r_2179_, lean_object* v_as_2180_){
_start:
{
lean_object* v___x_2181_; 
v___x_2181_ = l_List_eraseDupsBy___redArg(v_r_2179_, v_as_2180_);
return v___x_2181_;
}
}
LEAN_EXPORT uint8_t l_List_eraseDups___redArg___lam__0(lean_object* v_inst_2182_, lean_object* v_x1_2183_, lean_object* v_x2_2184_){
_start:
{
lean_object* v___x_2185_; uint8_t v___x_2186_; 
v___x_2185_ = lean_apply_2(v_inst_2182_, v_x1_2183_, v_x2_2184_);
v___x_2186_ = lean_unbox(v___x_2185_);
return v___x_2186_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups___redArg___lam__0___boxed(lean_object* v_inst_2187_, lean_object* v_x1_2188_, lean_object* v_x2_2189_){
_start:
{
uint8_t v_res_2190_; lean_object* v_r_2191_; 
v_res_2190_ = l_List_eraseDups___redArg___lam__0(v_inst_2187_, v_x1_2188_, v_x2_2189_);
v_r_2191_ = lean_box(v_res_2190_);
return v_r_2191_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups___redArg(lean_object* v_inst_2192_, lean_object* v_as_2193_){
_start:
{
lean_object* v___f_2194_; lean_object* v___x_2195_; 
v___f_2194_ = lean_alloc_closure((void*)(l_List_eraseDups___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2194_, 0, v_inst_2192_);
v___x_2195_ = l_List_eraseDupsBy___redArg(v___f_2194_, v_as_2193_);
return v___x_2195_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups(lean_object* v_00_u03b1_2196_, lean_object* v_inst_2197_, lean_object* v_as_2198_){
_start:
{
lean_object* v___x_2199_; 
v___x_2199_ = l_List_eraseDups___redArg(v_inst_2197_, v_as_2198_);
return v___x_2199_;
}
}
LEAN_EXPORT lean_object* l_List_eraseRepsBy_loop___redArg(lean_object* v_r_2200_, lean_object* v_a_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_){
_start:
{
if (lean_obj_tag(v_a_2202_) == 0)
{
lean_object* v___x_2204_; lean_object* v___x_2205_; 
lean_dec_ref(v_r_2200_);
v___x_2204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2204_, 0, v_a_2201_);
lean_ctor_set(v___x_2204_, 1, v_a_2203_);
v___x_2205_ = l_List_reverse___redArg(v___x_2204_);
return v___x_2205_;
}
else
{
lean_object* v_head_2206_; lean_object* v_tail_2207_; lean_object* v___x_2209_; uint8_t v_isShared_2210_; uint8_t v_isSharedCheck_2218_; 
v_head_2206_ = lean_ctor_get(v_a_2202_, 0);
v_tail_2207_ = lean_ctor_get(v_a_2202_, 1);
v_isSharedCheck_2218_ = !lean_is_exclusive(v_a_2202_);
if (v_isSharedCheck_2218_ == 0)
{
v___x_2209_ = v_a_2202_;
v_isShared_2210_ = v_isSharedCheck_2218_;
goto v_resetjp_2208_;
}
else
{
lean_inc(v_tail_2207_);
lean_inc(v_head_2206_);
lean_dec(v_a_2202_);
v___x_2209_ = lean_box(0);
v_isShared_2210_ = v_isSharedCheck_2218_;
goto v_resetjp_2208_;
}
v_resetjp_2208_:
{
lean_object* v___x_2211_; uint8_t v___x_2212_; 
lean_inc_ref(v_r_2200_);
lean_inc(v_head_2206_);
lean_inc(v_a_2201_);
v___x_2211_ = lean_apply_2(v_r_2200_, v_a_2201_, v_head_2206_);
v___x_2212_ = lean_unbox(v___x_2211_);
if (v___x_2212_ == 0)
{
lean_object* v___x_2214_; 
if (v_isShared_2210_ == 0)
{
lean_ctor_set(v___x_2209_, 1, v_a_2203_);
lean_ctor_set(v___x_2209_, 0, v_a_2201_);
v___x_2214_ = v___x_2209_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2216_; 
v_reuseFailAlloc_2216_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2216_, 0, v_a_2201_);
lean_ctor_set(v_reuseFailAlloc_2216_, 1, v_a_2203_);
v___x_2214_ = v_reuseFailAlloc_2216_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
v_a_2201_ = v_head_2206_;
v_a_2202_ = v_tail_2207_;
v_a_2203_ = v___x_2214_;
goto _start;
}
}
else
{
lean_del_object(v___x_2209_);
lean_dec(v_head_2206_);
v_a_2202_ = v_tail_2207_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_eraseRepsBy_loop(lean_object* v_00_u03b1_2219_, lean_object* v_r_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_){
_start:
{
lean_object* v___x_2224_; 
v___x_2224_ = l_List_eraseRepsBy_loop___redArg(v_r_2220_, v_a_2221_, v_a_2222_, v_a_2223_);
return v___x_2224_;
}
}
LEAN_EXPORT lean_object* l_List_eraseRepsBy___redArg(lean_object* v_r_2225_, lean_object* v_x_2226_){
_start:
{
if (lean_obj_tag(v_x_2226_) == 0)
{
lean_dec_ref(v_r_2225_);
return v_x_2226_;
}
else
{
lean_object* v_head_2227_; lean_object* v_tail_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v_head_2227_ = lean_ctor_get(v_x_2226_, 0);
lean_inc(v_head_2227_);
v_tail_2228_ = lean_ctor_get(v_x_2226_, 1);
lean_inc(v_tail_2228_);
lean_dec_ref_known(v_x_2226_, 2);
v___x_2229_ = lean_box(0);
v___x_2230_ = l_List_eraseRepsBy_loop___redArg(v_r_2225_, v_head_2227_, v_tail_2228_, v___x_2229_);
return v___x_2230_;
}
}
}
LEAN_EXPORT lean_object* l_List_eraseRepsBy(lean_object* v_00_u03b1_2231_, lean_object* v_r_2232_, lean_object* v_x_2233_){
_start:
{
lean_object* v___x_2234_; 
v___x_2234_ = l_List_eraseRepsBy___redArg(v_r_2232_, v_x_2233_);
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l_List_eraseReps___redArg(lean_object* v_inst_2235_, lean_object* v_as_2236_){
_start:
{
lean_object* v___f_2237_; lean_object* v___x_2238_; 
v___f_2237_ = lean_alloc_closure((void*)(l_List_eraseDups___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2237_, 0, v_inst_2235_);
v___x_2238_ = l_List_eraseRepsBy___redArg(v___f_2237_, v_as_2236_);
return v___x_2238_;
}
}
LEAN_EXPORT lean_object* l_List_eraseReps(lean_object* v_00_u03b1_2239_, lean_object* v_inst_2240_, lean_object* v_as_2241_){
_start:
{
lean_object* v___x_2242_; 
v___x_2242_ = l_List_eraseReps___redArg(v_inst_2240_, v_as_2241_);
return v___x_2242_;
}
}
LEAN_EXPORT lean_object* l_List_span_loop___redArg(lean_object* v_p_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_){
_start:
{
if (lean_obj_tag(v_a_2244_) == 0)
{
lean_object* v___x_2246_; lean_object* v___x_2247_; 
lean_dec_ref(v_p_2243_);
v___x_2246_ = l_List_reverse___redArg(v_a_2245_);
v___x_2247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2247_, 0, v___x_2246_);
lean_ctor_set(v___x_2247_, 1, v_a_2244_);
return v___x_2247_;
}
else
{
lean_object* v_head_2248_; lean_object* v_tail_2249_; lean_object* v___x_2250_; uint8_t v___x_2251_; 
v_head_2248_ = lean_ctor_get(v_a_2244_, 0);
v_tail_2249_ = lean_ctor_get(v_a_2244_, 1);
lean_inc_ref(v_p_2243_);
lean_inc(v_head_2248_);
v___x_2250_ = lean_apply_1(v_p_2243_, v_head_2248_);
v___x_2251_ = lean_unbox(v___x_2250_);
if (v___x_2251_ == 0)
{
lean_object* v___x_2252_; lean_object* v___x_2253_; 
lean_dec_ref(v_p_2243_);
v___x_2252_ = l_List_reverse___redArg(v_a_2245_);
v___x_2253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2253_, 0, v___x_2252_);
lean_ctor_set(v___x_2253_, 1, v_a_2244_);
return v___x_2253_;
}
else
{
lean_object* v___x_2255_; uint8_t v_isShared_2256_; uint8_t v_isSharedCheck_2261_; 
lean_inc(v_tail_2249_);
lean_inc(v_head_2248_);
v_isSharedCheck_2261_ = !lean_is_exclusive(v_a_2244_);
if (v_isSharedCheck_2261_ == 0)
{
lean_object* v_unused_2262_; lean_object* v_unused_2263_; 
v_unused_2262_ = lean_ctor_get(v_a_2244_, 1);
lean_dec(v_unused_2262_);
v_unused_2263_ = lean_ctor_get(v_a_2244_, 0);
lean_dec(v_unused_2263_);
v___x_2255_ = v_a_2244_;
v_isShared_2256_ = v_isSharedCheck_2261_;
goto v_resetjp_2254_;
}
else
{
lean_dec(v_a_2244_);
v___x_2255_ = lean_box(0);
v_isShared_2256_ = v_isSharedCheck_2261_;
goto v_resetjp_2254_;
}
v_resetjp_2254_:
{
lean_object* v___x_2258_; 
if (v_isShared_2256_ == 0)
{
lean_ctor_set(v___x_2255_, 1, v_a_2245_);
v___x_2258_ = v___x_2255_;
goto v_reusejp_2257_;
}
else
{
lean_object* v_reuseFailAlloc_2260_; 
v_reuseFailAlloc_2260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2260_, 0, v_head_2248_);
lean_ctor_set(v_reuseFailAlloc_2260_, 1, v_a_2245_);
v___x_2258_ = v_reuseFailAlloc_2260_;
goto v_reusejp_2257_;
}
v_reusejp_2257_:
{
v_a_2244_ = v_tail_2249_;
v_a_2245_ = v___x_2258_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_span_loop(lean_object* v_00_u03b1_2264_, lean_object* v_p_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_){
_start:
{
lean_object* v___x_2268_; 
v___x_2268_ = l_List_span_loop___redArg(v_p_2265_, v_a_2266_, v_a_2267_);
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_List_span___redArg(lean_object* v_p_2269_, lean_object* v_as_2270_){
_start:
{
lean_object* v___x_2271_; lean_object* v___x_2272_; 
v___x_2271_ = lean_box(0);
v___x_2272_ = l_List_span_loop___redArg(v_p_2269_, v_as_2270_, v___x_2271_);
return v___x_2272_;
}
}
LEAN_EXPORT lean_object* l_List_span(lean_object* v_00_u03b1_2273_, lean_object* v_p_2274_, lean_object* v_as_2275_){
_start:
{
lean_object* v___x_2276_; lean_object* v___x_2277_; 
v___x_2276_ = lean_box(0);
v___x_2277_ = l_List_span_loop___redArg(v_p_2274_, v_as_2275_, v___x_2276_);
return v___x_2277_;
}
}
LEAN_EXPORT lean_object* l_List_splitBy_loop___redArg(lean_object* v_R_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_){
_start:
{
if (lean_obj_tag(v_a_2279_) == 0)
{
lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; 
lean_dec_ref(v_R_2278_);
v___x_2283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2283_, 0, v_a_2280_);
lean_ctor_set(v___x_2283_, 1, v_a_2281_);
v___x_2284_ = l_List_reverse___redArg(v___x_2283_);
v___x_2285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2285_, 0, v___x_2284_);
lean_ctor_set(v___x_2285_, 1, v_a_2282_);
v___x_2286_ = l_List_reverse___redArg(v___x_2285_);
return v___x_2286_;
}
else
{
lean_object* v_head_2287_; lean_object* v_tail_2288_; lean_object* v___x_2290_; uint8_t v_isShared_2291_; uint8_t v_isSharedCheck_2305_; 
v_head_2287_ = lean_ctor_get(v_a_2279_, 0);
v_tail_2288_ = lean_ctor_get(v_a_2279_, 1);
v_isSharedCheck_2305_ = !lean_is_exclusive(v_a_2279_);
if (v_isSharedCheck_2305_ == 0)
{
v___x_2290_ = v_a_2279_;
v_isShared_2291_ = v_isSharedCheck_2305_;
goto v_resetjp_2289_;
}
else
{
lean_inc(v_tail_2288_);
lean_inc(v_head_2287_);
lean_dec(v_a_2279_);
v___x_2290_ = lean_box(0);
v_isShared_2291_ = v_isSharedCheck_2305_;
goto v_resetjp_2289_;
}
v_resetjp_2289_:
{
lean_object* v___x_2292_; uint8_t v___x_2293_; 
lean_inc_ref(v_R_2278_);
lean_inc(v_head_2287_);
lean_inc(v_a_2280_);
v___x_2292_ = lean_apply_2(v_R_2278_, v_a_2280_, v_head_2287_);
v___x_2293_ = lean_unbox(v___x_2292_);
if (v___x_2293_ == 0)
{
lean_object* v___x_2294_; lean_object* v___x_2296_; 
v___x_2294_ = lean_box(0);
if (v_isShared_2291_ == 0)
{
lean_ctor_set(v___x_2290_, 1, v_a_2281_);
lean_ctor_set(v___x_2290_, 0, v_a_2280_);
v___x_2296_ = v___x_2290_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2300_; 
v_reuseFailAlloc_2300_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2300_, 0, v_a_2280_);
lean_ctor_set(v_reuseFailAlloc_2300_, 1, v_a_2281_);
v___x_2296_ = v_reuseFailAlloc_2300_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
lean_object* v___x_2297_; lean_object* v___x_2298_; 
v___x_2297_ = l_List_reverse___redArg(v___x_2296_);
v___x_2298_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2298_, 0, v___x_2297_);
lean_ctor_set(v___x_2298_, 1, v_a_2282_);
v_a_2279_ = v_tail_2288_;
v_a_2280_ = v_head_2287_;
v_a_2281_ = v___x_2294_;
v_a_2282_ = v___x_2298_;
goto _start;
}
}
else
{
lean_object* v___x_2302_; 
if (v_isShared_2291_ == 0)
{
lean_ctor_set(v___x_2290_, 1, v_a_2281_);
lean_ctor_set(v___x_2290_, 0, v_a_2280_);
v___x_2302_ = v___x_2290_;
goto v_reusejp_2301_;
}
else
{
lean_object* v_reuseFailAlloc_2304_; 
v_reuseFailAlloc_2304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2304_, 0, v_a_2280_);
lean_ctor_set(v_reuseFailAlloc_2304_, 1, v_a_2281_);
v___x_2302_ = v_reuseFailAlloc_2304_;
goto v_reusejp_2301_;
}
v_reusejp_2301_:
{
v_a_2279_ = v_tail_2288_;
v_a_2280_ = v_head_2287_;
v_a_2281_ = v___x_2302_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_splitBy_loop(lean_object* v_00_u03b1_2306_, lean_object* v_R_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_){
_start:
{
lean_object* v___x_2312_; 
v___x_2312_ = l_List_splitBy_loop___redArg(v_R_2307_, v_a_2308_, v_a_2309_, v_a_2310_, v_a_2311_);
return v___x_2312_;
}
}
LEAN_EXPORT lean_object* l_List_splitBy___redArg(lean_object* v_R_2313_, lean_object* v_x_2314_){
_start:
{
if (lean_obj_tag(v_x_2314_) == 0)
{
lean_object* v___x_2315_; 
lean_dec_ref(v_R_2313_);
v___x_2315_ = lean_box(0);
return v___x_2315_;
}
else
{
lean_object* v_head_2316_; lean_object* v_tail_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; 
v_head_2316_ = lean_ctor_get(v_x_2314_, 0);
lean_inc(v_head_2316_);
v_tail_2317_ = lean_ctor_get(v_x_2314_, 1);
lean_inc(v_tail_2317_);
lean_dec_ref_known(v_x_2314_, 2);
v___x_2318_ = lean_box(0);
v___x_2319_ = l_List_splitBy_loop___redArg(v_R_2313_, v_tail_2317_, v_head_2316_, v___x_2318_, v___x_2318_);
return v___x_2319_;
}
}
}
LEAN_EXPORT lean_object* l_List_splitBy(lean_object* v_00_u03b1_2320_, lean_object* v_R_2321_, lean_object* v_x_2322_){
_start:
{
lean_object* v___x_2323_; 
v___x_2323_ = l_List_splitBy___redArg(v_R_2321_, v_x_2322_);
return v___x_2323_;
}
}
LEAN_EXPORT uint8_t l_List_removeAll___redArg___lam__0(lean_object* v_inst_2324_, lean_object* v_ys_2325_, lean_object* v_x_2326_){
_start:
{
uint8_t v___x_2327_; 
v___x_2327_ = l_List_elem___redArg(v_inst_2324_, v_x_2326_, v_ys_2325_);
if (v___x_2327_ == 0)
{
uint8_t v___x_2328_; 
v___x_2328_ = 1;
return v___x_2328_;
}
else
{
uint8_t v___x_2329_; 
v___x_2329_ = 0;
return v___x_2329_;
}
}
}
LEAN_EXPORT lean_object* l_List_removeAll___redArg___lam__0___boxed(lean_object* v_inst_2330_, lean_object* v_ys_2331_, lean_object* v_x_2332_){
_start:
{
uint8_t v_res_2333_; lean_object* v_r_2334_; 
v_res_2333_ = l_List_removeAll___redArg___lam__0(v_inst_2330_, v_ys_2331_, v_x_2332_);
v_r_2334_ = lean_box(v_res_2333_);
return v_r_2334_;
}
}
LEAN_EXPORT lean_object* l_List_removeAll___redArg(lean_object* v_inst_2335_, lean_object* v_xs_2336_, lean_object* v_ys_2337_){
_start:
{
lean_object* v___f_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; 
v___f_2338_ = lean_alloc_closure((void*)(l_List_removeAll___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2338_, 0, v_inst_2335_);
lean_closure_set(v___f_2338_, 1, v_ys_2337_);
v___x_2339_ = lean_box(0);
v___x_2340_ = l_List_filterTR_loop___redArg(v___f_2338_, v_xs_2336_, v___x_2339_);
return v___x_2340_;
}
}
LEAN_EXPORT lean_object* l_List_removeAll(lean_object* v_00_u03b1_2341_, lean_object* v_inst_2342_, lean_object* v_xs_2343_, lean_object* v_ys_2344_){
_start:
{
lean_object* v___x_2345_; 
v___x_2345_ = l_List_removeAll___redArg(v_inst_2342_, v_xs_2343_, v_ys_2344_);
return v___x_2345_;
}
}
LEAN_EXPORT lean_object* l_List_range_x27TR_go(lean_object* v_step_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_){
_start:
{
lean_object* v_zero_2350_; uint8_t v_isZero_2351_; 
v_zero_2350_ = lean_unsigned_to_nat(0u);
v_isZero_2351_ = lean_nat_dec_eq(v_a_2347_, v_zero_2350_);
if (v_isZero_2351_ == 1)
{
lean_dec(v_a_2348_);
lean_dec(v_a_2347_);
return v_a_2349_;
}
else
{
lean_object* v_one_2352_; lean_object* v_n_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; 
v_one_2352_ = lean_unsigned_to_nat(1u);
v_n_2353_ = lean_nat_sub(v_a_2347_, v_one_2352_);
lean_dec(v_a_2347_);
v___x_2354_ = lean_nat_sub(v_a_2348_, v_step_2346_);
lean_dec(v_a_2348_);
lean_inc(v___x_2354_);
v___x_2355_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2355_, 0, v___x_2354_);
lean_ctor_set(v___x_2355_, 1, v_a_2349_);
v_a_2347_ = v_n_2353_;
v_a_2348_ = v___x_2354_;
v_a_2349_ = v___x_2355_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_range_x27TR_go___boxed(lean_object* v_step_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_){
_start:
{
lean_object* v_res_2361_; 
v_res_2361_ = l_List_range_x27TR_go(v_step_2357_, v_a_2358_, v_a_2359_, v_a_2360_);
lean_dec(v_step_2357_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l_List_range_x27TR(lean_object* v_s_2362_, lean_object* v_n_2363_, lean_object* v_step_2364_){
_start:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; 
v___x_2365_ = lean_nat_mul(v_step_2364_, v_n_2363_);
v___x_2366_ = lean_nat_add(v_s_2362_, v___x_2365_);
lean_dec(v___x_2365_);
v___x_2367_ = lean_box(0);
v___x_2368_ = l_List_range_x27TR_go(v_step_2364_, v_n_2363_, v___x_2366_, v___x_2367_);
return v___x_2368_;
}
}
LEAN_EXPORT lean_object* l_List_range_x27TR___boxed(lean_object* v_s_2369_, lean_object* v_n_2370_, lean_object* v_step_2371_){
_start:
{
lean_object* v_res_2372_; 
v_res_2372_ = l_List_range_x27TR(v_s_2369_, v_n_2370_, v_step_2371_);
lean_dec(v_step_2371_);
lean_dec(v_s_2369_);
return v_res_2372_;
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
