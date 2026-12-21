// Lean compiler output
// Module: Init.Data.BitVec.Basic
// Imports: public import Init.Data.Int.Bitwise.Basic public import Init.Data.Bool public import Init.Data.Int.DivMod.Basic public import Init.Data.Nat.Log2 public import Init.WF import Init.ByCases import Init.Data.Nat.Bitwise.Lemmas import Init.Data.Nat.Lemmas import Init.Data.Nat.Internal.Linear import Init.Meta.Defs import Init.Omega import Init.WFTactics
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
lean_object* l_BitVec_ofNat(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_shiftl(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_Nat_testBit(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Bool_toNat(uint8_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_lor(lean_object*, lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_nat_log2(lean_object*);
lean_object* lean_nat_land(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* lean_nat_lxor(lean_object*, lean_object*);
lean_object* l_Int_shiftRight(lean_object*, lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Nat_shiftRight___boxed(lean_object*, lean_object*);
lean_object* l_Nat_toDigits(lean_object*, lean_object*);
lean_object* lean_string_mk(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_List_replicateTR___redArg(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_BitVec_add(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_sub(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_trailing_zeros(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instNatCast___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instNatCast___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instNatCast(lean_object*);
static lean_once_cell_t l_BitVec_nil___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_BitVec_nil___closed__0;
LEAN_EXPORT lean_object* l_BitVec_nil;
LEAN_EXPORT lean_object* l_BitVec_zero___redArg();
LEAN_EXPORT lean_object* l_BitVec_zero___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_zero(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_zero___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instInhabited___redArg();
LEAN_EXPORT lean_object* l_BitVec_instInhabited___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instInhabited___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_allOnes(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_allOnes___boxed(lean_object*);
LEAN_EXPORT uint8_t l_BitVec_getLsb___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_getLsb___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_getLsb(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_getLsb___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_getLsb_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_getLsb_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_getMsb(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_getMsb___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_getMsb_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_getMsb_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_getLsbD___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_getLsbD___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_getLsbD(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_getLsbD___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_getMsbD(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_getMsbD___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_msb(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_msb___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_instGetElemNatBoolLt___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instGetElemNatBoolLt___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_BitVec_instGetElemNatBoolLt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_BitVec_instGetElemNatBoolLt___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_BitVec_instGetElemNatBoolLt___redArg___closed__0 = (const lean_object*)&l_BitVec_instGetElemNatBoolLt___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_BitVec_instGetElemNatBoolLt___redArg();
LEAN_EXPORT lean_object* l_BitVec_instGetElemNatBoolLt___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instGetElemNatBoolLt(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instGetElemNatBoolLt___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00BitVec_toInt_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_toInt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_toInt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ofInt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ofInt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instIntCast(lean_object*);
static const lean_string_object l_BitVec_term_____x23_____00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l_BitVec_term_____x23_____00__closed__0 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__0_value;
static const lean_string_object l_BitVec_term_____x23_____00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term__#__"};
static const lean_object* l_BitVec_term_____x23_____00__closed__1 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__1_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_BitVec_term_____x23_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__2_value_aux_0),((lean_object*)&l_BitVec_term_____x23_____00__closed__1_value),LEAN_SCALAR_PTR_LITERAL(14, 106, 244, 245, 0, 94, 14, 228)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__2 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__2_value;
static const lean_string_object l_BitVec_term_____x23_____00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_BitVec_term_____x23_____00__closed__3 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__3_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_BitVec_term_____x23_____00__closed__3_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__4 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__4_value;
static const lean_string_object l_BitVec_term_____x23_____00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_BitVec_term_____x23_____00__closed__5 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__5_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_BitVec_term_____x23_____00__closed__5_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__6 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__6_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__6_value)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__7 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__7_value;
static const lean_string_object l_BitVec_term_____x23_____00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "noWs"};
static const lean_object* l_BitVec_term_____x23_____00__closed__8 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__8_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_BitVec_term_____x23_____00__closed__8_value),LEAN_SCALAR_PTR_LITERAL(92, 29, 204, 148, 167, 109, 242, 21)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__9 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__9_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__9_value)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__10 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__10_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__4_value),((lean_object*)&l_BitVec_term_____x23_____00__closed__7_value),((lean_object*)&l_BitVec_term_____x23_____00__closed__10_value)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__11 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__11_value;
static const lean_string_object l_BitVec_term_____x23_____00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_BitVec_term_____x23_____00__closed__12 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__12_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__12_value)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__13 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__13_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__4_value),((lean_object*)&l_BitVec_term_____x23_____00__closed__11_value),((lean_object*)&l_BitVec_term_____x23_____00__closed__13_value)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__14 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__14_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__4_value),((lean_object*)&l_BitVec_term_____x23_____00__closed__14_value),((lean_object*)&l_BitVec_term_____x23_____00__closed__10_value)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__15 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__15_value;
static const lean_string_object l_BitVec_term_____x23_____00__closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_BitVec_term_____x23_____00__closed__16 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__16_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_BitVec_term_____x23_____00__closed__16_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__17 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__17_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__17_value),((lean_object*)(((size_t)(1024) << 1) | 1))}};
static const lean_object* l_BitVec_term_____x23_____00__closed__18 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__18_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__4_value),((lean_object*)&l_BitVec_term_____x23_____00__closed__15_value),((lean_object*)&l_BitVec_term_____x23_____00__closed__18_value)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__19 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__19_value;
static const lean_ctor_object l_BitVec_term_____x23_____00__closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__2_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_BitVec_term_____x23_____00__closed__19_value)}};
static const lean_object* l_BitVec_term_____x23_____00__closed__20 = (const lean_object*)&l_BitVec_term_____x23_____00__closed__20_value;
LEAN_EXPORT const lean_object* l_BitVec_term_____x23____ = (const lean_object*)&l_BitVec_term_____x23_____00__closed__20_value;
static const lean_string_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__0 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__0_value;
static const lean_string_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__1 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__1_value;
static const lean_string_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__2 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__2_value;
static const lean_string_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__3 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__3_value;
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4_value_aux_0),((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4_value_aux_1),((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4_value_aux_2),((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4_value;
static const lean_string_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "BitVec.ofNat"};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__5 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__5_value;
static lean_once_cell_t l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__6;
static const lean_string_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__7 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__7_value;
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_BitVec_term_____x23_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__8_value_aux_0),((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(101, 105, 192, 171, 214, 131, 43, 105)}};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__8 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__8_value;
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__9 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__9_value;
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__10 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__10_value;
static const lean_string_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__11 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__11_value;
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__11_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__12 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__12_value;
LEAN_EXPORT lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_unexpandBitVecOfNat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_unexpandBitVecOfNat___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_BitVec_term_____x23_x27_____00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "term__#'__"};
static const lean_object* l_BitVec_term_____x23_x27_____00__closed__0 = (const lean_object*)&l_BitVec_term_____x23_x27_____00__closed__0_value;
static const lean_ctor_object l_BitVec_term_____x23_x27_____00__closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_BitVec_term_____x23_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_BitVec_term_____x23_x27_____00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_x27_____00__closed__1_value_aux_0),((lean_object*)&l_BitVec_term_____x23_x27_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 111, 91, 190, 189, 100, 156, 31)}};
static const lean_object* l_BitVec_term_____x23_x27_____00__closed__1 = (const lean_object*)&l_BitVec_term_____x23_x27_____00__closed__1_value;
static const lean_string_object l_BitVec_term_____x23_x27_____00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#'"};
static const lean_object* l_BitVec_term_____x23_x27_____00__closed__2 = (const lean_object*)&l_BitVec_term_____x23_x27_____00__closed__2_value;
static const lean_ctor_object l_BitVec_term_____x23_x27_____00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_x27_____00__closed__2_value)}};
static const lean_object* l_BitVec_term_____x23_x27_____00__closed__3 = (const lean_object*)&l_BitVec_term_____x23_x27_____00__closed__3_value;
static const lean_ctor_object l_BitVec_term_____x23_x27_____00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__4_value),((lean_object*)&l_BitVec_term_____x23_____00__closed__10_value),((lean_object*)&l_BitVec_term_____x23_x27_____00__closed__3_value)}};
static const lean_object* l_BitVec_term_____x23_x27_____00__closed__4 = (const lean_object*)&l_BitVec_term_____x23_x27_____00__closed__4_value;
static const lean_ctor_object l_BitVec_term_____x23_x27_____00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__4_value),((lean_object*)&l_BitVec_term_____x23_x27_____00__closed__4_value),((lean_object*)&l_BitVec_term_____x23_____00__closed__10_value)}};
static const lean_object* l_BitVec_term_____x23_x27_____00__closed__5 = (const lean_object*)&l_BitVec_term_____x23_x27_____00__closed__5_value;
static const lean_ctor_object l_BitVec_term_____x23_x27_____00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__4_value),((lean_object*)&l_BitVec_term_____x23_x27_____00__closed__5_value),((lean_object*)&l_BitVec_term_____x23_____00__closed__18_value)}};
static const lean_object* l_BitVec_term_____x23_x27_____00__closed__6 = (const lean_object*)&l_BitVec_term_____x23_x27_____00__closed__6_value;
static const lean_ctor_object l_BitVec_term_____x23_x27_____00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 4}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_x27_____00__closed__1_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_BitVec_term_____x23_x27_____00__closed__6_value)}};
static const lean_object* l_BitVec_term_____x23_x27_____00__closed__7 = (const lean_object*)&l_BitVec_term_____x23_x27_____00__closed__7_value;
LEAN_EXPORT const lean_object* l_BitVec_term_____x23_x27____ = (const lean_object*)&l_BitVec_term_____x23_x27_____00__closed__7_value;
static const lean_string_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "BitVec.ofNatLT"};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__0 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__0_value;
static lean_once_cell_t l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__1;
static const lean_string_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ofNatLT"};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__2 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__2_value;
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_BitVec_term_____x23_____00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__3_value_aux_0),((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 44, 243, 4, 118, 78, 150, 28)}};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__3 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__3_value;
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__4 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__4_value;
static const lean_ctor_object l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__5 = (const lean_object*)&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__5_value;
LEAN_EXPORT lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_unexpandBitVecOfNatLt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_unexpandBitVecOfNatLt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_toHex___boxed__const__1;
LEAN_EXPORT lean_object* l_BitVec_toHex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_toHex___boxed(lean_object*, lean_object*);
static const lean_string_object l_BitVec_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "0x"};
static const lean_object* l_BitVec_repr___closed__0 = (const lean_object*)&l_BitVec_repr___closed__0_value;
static const lean_ctor_object l_BitVec_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_BitVec_repr___closed__0_value)}};
static const lean_object* l_BitVec_repr___closed__1 = (const lean_object*)&l_BitVec_repr___closed__1_value;
static const lean_ctor_object l_BitVec_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_BitVec_term_____x23_____00__closed__12_value)}};
static const lean_object* l_BitVec_repr___closed__2 = (const lean_object*)&l_BitVec_repr___closed__2_value;
LEAN_EXPORT lean_object* l_BitVec_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_repr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instRepr___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instRepr___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instRepr(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instToString___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instToString___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instToString(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_neg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_neg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instNeg(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_abs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_abs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_mul(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_mul___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instMul(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_pow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_pow___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instPowNat___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instPowNat___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instPowNat(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_udiv___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_udiv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_udiv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_udiv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instDiv(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_umod___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_umod___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_umod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_umod___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instMod(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_smtUDiv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_smtUDiv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sdiv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sdiv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_smtSDiv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_smtSDiv___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_srem(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_srem___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_smod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_smod___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_BitVec_ofBool___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_BitVec_ofBool___closed__0;
static lean_once_cell_t l_BitVec_ofBool___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_BitVec_ofBool___closed__1;
LEAN_EXPORT lean_object* l_BitVec_ofBool(uint8_t);
LEAN_EXPORT lean_object* l_BitVec_ofBool___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_fill(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BitVec_fill___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_ult___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ult___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_ult(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ult___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_ule___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ule___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_ule(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ule___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_slt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_slt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_sle(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sle___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cast___redArg(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cast___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cast(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cast___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractLsb_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractLsb_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractLsb_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractLsb_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractLsb___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractLsb___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractLsb(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractLsb___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_setWidth_x27___redArg(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_setWidth_x27___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_setWidth_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_setWidth_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_shiftLeftZeroExtend___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_shiftLeftZeroExtend___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_shiftLeftZeroExtend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_shiftLeftZeroExtend___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_setWidth(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_setWidth___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_zeroExtend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_zeroExtend___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_truncate(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_truncate___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_signExtend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_signExtend___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_and___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_and___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_and(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_and___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instAndOp(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_or___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_or___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_or(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_or___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instOrOp(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_xor___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_xor___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_xor(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_xor___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instXorOp(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_not(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_not___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instComplement(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_shiftLeft(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_shiftLeft___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeftNat(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ushiftRight___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ushiftRight___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ushiftRight(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ushiftRight___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instHShiftRightNat(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sshiftRight(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sshiftRight___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeft___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeft___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeft___redArg(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeft(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeft___boxed(lean_object*, lean_object*);
static const lean_closure_object l_BitVec_instHShiftRight___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_shiftRight___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_BitVec_instHShiftRight___redArg___closed__0 = (const lean_object*)&l_BitVec_instHShiftRight___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_BitVec_instHShiftRight___redArg();
LEAN_EXPORT lean_object* l_BitVec_instHShiftRight___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instHShiftRight(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instHShiftRight___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sshiftRight_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sshiftRight_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sshiftRight_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sshiftRight_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_rotateLeftAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_rotateLeftAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_rotateLeft(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_rotateLeft___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_rotateRightAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_rotateRightAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_rotateRight(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_rotateRight___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_append___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_append___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_append(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_append___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instHAppendHAddNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_replicate(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_replicate___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_concat___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BitVec_concat___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_concat(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BitVec_concat___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_shiftConcat(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BitVec_shiftConcat___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cons(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cons___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_twoPow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_twoPow___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_intMin(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_intMin___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_intMax(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_intMax___boxed(lean_object*);
LEAN_EXPORT uint64_t l_BitVec_hash(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_hash___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instHashable(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ofBoolListBE(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ofBoolListBE___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ofBoolListLE(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ofBoolListLE___boxed(lean_object*);
LEAN_EXPORT uint8_t l_BitVec_uaddOverflow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_uaddOverflow___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_BitVec_saddOverflow___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_BitVec_saddOverflow___closed__0;
LEAN_EXPORT uint8_t l_BitVec_saddOverflow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_saddOverflow___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_usubOverflow___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_usubOverflow___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_usubOverflow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_usubOverflow___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_ssubOverflow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ssubOverflow___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_negOverflow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_negOverflow___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_sdivOverflow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sdivOverflow___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_reverse(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_reverse___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_umulOverflow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_umulOverflow___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_smulOverflow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_smulOverflow___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_clzAuxRec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_clzAuxRec___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_clz_log2Aux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_clz_log2Aux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Basic_0__BitVec_clz_log2Aux_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Basic_0__BitVec_clz_log2Aux_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Basic_0__BitVec_clz_log2Aux_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Basic_0__BitVec_clz_log2Aux_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_clzFast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_clzFast___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ctz(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ctz___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopNatRec___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopNatRec___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopNatRec(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopNatRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpop___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instMin___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instMin___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_BitVec_instMin___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_BitVec_instMin___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_BitVec_instMin___redArg___closed__0 = (const lean_object*)&l_BitVec_instMin___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_BitVec_instMin___redArg();
LEAN_EXPORT lean_object* l_BitVec_instMin___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instMin(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instMin___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instMax___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instMax___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_BitVec_instMax___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_BitVec_instMax___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_BitVec_instMax___redArg___closed__0 = (const lean_object*)&l_BitVec_instMax___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_BitVec_instMax___redArg();
LEAN_EXPORT lean_object* l_BitVec_instMax___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instMax(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instMax___boxed(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_instNatCast___lam__0(lean_object* v_w_1_, lean_object* v_x_2_){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = l_BitVec_ofNat(v_w_1_, v_x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instNatCast___lam__0___boxed(lean_object* v_w_4_, lean_object* v_x_5_){
_start:
{
lean_object* v_res_6_; 
v_res_6_ = l_BitVec_instNatCast___lam__0(v_w_4_, v_x_5_);
lean_dec(v_x_5_);
lean_dec(v_w_4_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instNatCast(lean_object* v_w_7_){
_start:
{
lean_object* v___f_8_; 
v___f_8_ = lean_alloc_closure((void*)(l_BitVec_instNatCast___lam__0___boxed), 2, 1);
lean_closure_set(v___f_8_, 0, v_w_7_);
return v___f_8_;
}
}
static lean_object* _init_l_BitVec_nil___closed__0(void){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_9_ = lean_unsigned_to_nat(0u);
v___x_10_ = l_BitVec_ofNat(v___x_9_, v___x_9_);
return v___x_10_;
}
}
static lean_object* _init_l_BitVec_nil(void){
_start:
{
lean_object* v___x_11_; 
v___x_11_ = lean_obj_once(&l_BitVec_nil___closed__0, &l_BitVec_nil___closed__0_once, _init_l_BitVec_nil___closed__0);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_BitVec_zero___redArg(){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = lean_unsigned_to_nat(0u);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_BitVec_zero___redArg___boxed(lean_object* v___dummy_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = l_BitVec_zero___redArg();
return v_res_15_;
}
}
LEAN_EXPORT lean_object* l_BitVec_zero(lean_object* v_n_16_){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = lean_unsigned_to_nat(0u);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_BitVec_zero___boxed(lean_object* v_n_18_){
_start:
{
lean_object* v_res_19_; 
v_res_19_ = l_BitVec_zero(v_n_18_);
lean_dec(v_n_18_);
return v_res_19_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instInhabited___redArg(){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = lean_unsigned_to_nat(0u);
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instInhabited___redArg___boxed(lean_object* v___dummy_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_BitVec_instInhabited___redArg();
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instInhabited(lean_object* v_n_24_){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = lean_unsigned_to_nat(0u);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instInhabited___boxed(lean_object* v_n_26_){
_start:
{
lean_object* v_res_27_; 
v_res_27_ = l_BitVec_instInhabited(v_n_26_);
lean_dec(v_n_26_);
return v_res_27_;
}
}
LEAN_EXPORT lean_object* l_BitVec_allOnes(lean_object* v_n_28_){
_start:
{
lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v___x_29_ = lean_unsigned_to_nat(2u);
v___x_30_ = lean_nat_pow(v___x_29_, v_n_28_);
v___x_31_ = lean_unsigned_to_nat(1u);
v___x_32_ = lean_nat_sub(v___x_30_, v___x_31_);
lean_dec(v___x_30_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_BitVec_allOnes___boxed(lean_object* v_n_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_BitVec_allOnes(v_n_33_);
lean_dec(v_n_33_);
return v_res_34_;
}
}
LEAN_EXPORT uint8_t l_BitVec_getLsb___redArg(lean_object* v_x_35_, lean_object* v_i_36_){
_start:
{
uint8_t v___x_37_; 
v___x_37_ = l_Nat_testBit(v_x_35_, v_i_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_BitVec_getLsb___redArg___boxed(lean_object* v_x_38_, lean_object* v_i_39_){
_start:
{
uint8_t v_res_40_; lean_object* v_r_41_; 
v_res_40_ = l_BitVec_getLsb___redArg(v_x_38_, v_i_39_);
lean_dec(v_i_39_);
lean_dec(v_x_38_);
v_r_41_ = lean_box(v_res_40_);
return v_r_41_;
}
}
LEAN_EXPORT uint8_t l_BitVec_getLsb(lean_object* v_w_42_, lean_object* v_x_43_, lean_object* v_i_44_){
_start:
{
uint8_t v___x_45_; 
v___x_45_ = l_Nat_testBit(v_x_43_, v_i_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l_BitVec_getLsb___boxed(lean_object* v_w_46_, lean_object* v_x_47_, lean_object* v_i_48_){
_start:
{
uint8_t v_res_49_; lean_object* v_r_50_; 
v_res_49_ = l_BitVec_getLsb(v_w_46_, v_x_47_, v_i_48_);
lean_dec(v_i_48_);
lean_dec(v_x_47_);
lean_dec(v_w_46_);
v_r_50_ = lean_box(v_res_49_);
return v_r_50_;
}
}
LEAN_EXPORT lean_object* l_BitVec_getLsb_x3f(lean_object* v_w_51_, lean_object* v_x_52_, lean_object* v_i_53_){
_start:
{
uint8_t v___x_54_; 
v___x_54_ = lean_nat_dec_lt(v_i_53_, v_w_51_);
if (v___x_54_ == 0)
{
lean_object* v___x_55_; 
v___x_55_ = lean_box(0);
return v___x_55_;
}
else
{
uint8_t v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_56_ = l_Nat_testBit(v_x_52_, v_i_53_);
v___x_57_ = lean_box(v___x_56_);
v___x_58_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_58_, 0, v___x_57_);
return v___x_58_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_getLsb_x3f___boxed(lean_object* v_w_59_, lean_object* v_x_60_, lean_object* v_i_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_BitVec_getLsb_x3f(v_w_59_, v_x_60_, v_i_61_);
lean_dec(v_i_61_);
lean_dec(v_x_60_);
lean_dec(v_w_59_);
return v_res_62_;
}
}
LEAN_EXPORT uint8_t l_BitVec_getMsb(lean_object* v_w_63_, lean_object* v_x_64_, lean_object* v_i_65_){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; uint8_t v___x_69_; 
v___x_66_ = lean_unsigned_to_nat(1u);
v___x_67_ = lean_nat_sub(v_w_63_, v___x_66_);
v___x_68_ = lean_nat_sub(v___x_67_, v_i_65_);
lean_dec(v___x_67_);
v___x_69_ = l_Nat_testBit(v_x_64_, v___x_68_);
lean_dec(v___x_68_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_BitVec_getMsb___boxed(lean_object* v_w_70_, lean_object* v_x_71_, lean_object* v_i_72_){
_start:
{
uint8_t v_res_73_; lean_object* v_r_74_; 
v_res_73_ = l_BitVec_getMsb(v_w_70_, v_x_71_, v_i_72_);
lean_dec(v_i_72_);
lean_dec(v_x_71_);
lean_dec(v_w_70_);
v_r_74_ = lean_box(v_res_73_);
return v_r_74_;
}
}
LEAN_EXPORT lean_object* l_BitVec_getMsb_x3f(lean_object* v_w_75_, lean_object* v_x_76_, lean_object* v_i_77_){
_start:
{
uint8_t v___x_78_; 
v___x_78_ = lean_nat_dec_lt(v_i_77_, v_w_75_);
if (v___x_78_ == 0)
{
lean_object* v___x_79_; 
v___x_79_ = lean_box(0);
return v___x_79_;
}
else
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; uint8_t v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_80_ = lean_unsigned_to_nat(1u);
v___x_81_ = lean_nat_sub(v_w_75_, v___x_80_);
v___x_82_ = lean_nat_sub(v___x_81_, v_i_77_);
lean_dec(v___x_81_);
v___x_83_ = l_Nat_testBit(v_x_76_, v___x_82_);
lean_dec(v___x_82_);
v___x_84_ = lean_box(v___x_83_);
v___x_85_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
return v___x_85_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_getMsb_x3f___boxed(lean_object* v_w_86_, lean_object* v_x_87_, lean_object* v_i_88_){
_start:
{
lean_object* v_res_89_; 
v_res_89_ = l_BitVec_getMsb_x3f(v_w_86_, v_x_87_, v_i_88_);
lean_dec(v_i_88_);
lean_dec(v_x_87_);
lean_dec(v_w_86_);
return v_res_89_;
}
}
LEAN_EXPORT uint8_t l_BitVec_getLsbD___redArg(lean_object* v_x_90_, lean_object* v_i_91_){
_start:
{
uint8_t v___x_92_; 
v___x_92_ = l_Nat_testBit(v_x_90_, v_i_91_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l_BitVec_getLsbD___redArg___boxed(lean_object* v_x_93_, lean_object* v_i_94_){
_start:
{
uint8_t v_res_95_; lean_object* v_r_96_; 
v_res_95_ = l_BitVec_getLsbD___redArg(v_x_93_, v_i_94_);
lean_dec(v_i_94_);
lean_dec(v_x_93_);
v_r_96_ = lean_box(v_res_95_);
return v_r_96_;
}
}
LEAN_EXPORT uint8_t l_BitVec_getLsbD(lean_object* v_w_97_, lean_object* v_x_98_, lean_object* v_i_99_){
_start:
{
uint8_t v___x_100_; 
v___x_100_ = l_Nat_testBit(v_x_98_, v_i_99_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_BitVec_getLsbD___boxed(lean_object* v_w_101_, lean_object* v_x_102_, lean_object* v_i_103_){
_start:
{
uint8_t v_res_104_; lean_object* v_r_105_; 
v_res_104_ = l_BitVec_getLsbD(v_w_101_, v_x_102_, v_i_103_);
lean_dec(v_i_103_);
lean_dec(v_x_102_);
lean_dec(v_w_101_);
v_r_105_ = lean_box(v_res_104_);
return v_r_105_;
}
}
LEAN_EXPORT uint8_t l_BitVec_getMsbD(lean_object* v_w_106_, lean_object* v_x_107_, lean_object* v_i_108_){
_start:
{
uint8_t v___x_109_; 
v___x_109_ = lean_nat_dec_lt(v_i_108_, v_w_106_);
if (v___x_109_ == 0)
{
return v___x_109_;
}
else
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; uint8_t v___x_113_; 
v___x_110_ = lean_unsigned_to_nat(1u);
v___x_111_ = lean_nat_sub(v_w_106_, v___x_110_);
v___x_112_ = lean_nat_sub(v___x_111_, v_i_108_);
lean_dec(v___x_111_);
v___x_113_ = l_Nat_testBit(v_x_107_, v___x_112_);
lean_dec(v___x_112_);
return v___x_113_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_getMsbD___boxed(lean_object* v_w_114_, lean_object* v_x_115_, lean_object* v_i_116_){
_start:
{
uint8_t v_res_117_; lean_object* v_r_118_; 
v_res_117_ = l_BitVec_getMsbD(v_w_114_, v_x_115_, v_i_116_);
lean_dec(v_i_116_);
lean_dec(v_x_115_);
lean_dec(v_w_114_);
v_r_118_ = lean_box(v_res_117_);
return v_r_118_;
}
}
LEAN_EXPORT uint8_t l_BitVec_msb(lean_object* v_n_119_, lean_object* v_x_120_){
_start:
{
lean_object* v___x_121_; uint8_t v___x_122_; 
v___x_121_ = lean_unsigned_to_nat(0u);
v___x_122_ = lean_nat_dec_lt(v___x_121_, v_n_119_);
if (v___x_122_ == 0)
{
return v___x_122_;
}
else
{
lean_object* v___x_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_123_ = lean_unsigned_to_nat(1u);
v___x_124_ = lean_nat_sub(v_n_119_, v___x_123_);
v___x_125_ = l_Nat_testBit(v_x_120_, v___x_124_);
lean_dec(v___x_124_);
return v___x_125_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_msb___boxed(lean_object* v_n_126_, lean_object* v_x_127_){
_start:
{
uint8_t v_res_128_; lean_object* v_r_129_; 
v_res_128_ = l_BitVec_msb(v_n_126_, v_x_127_);
lean_dec(v_x_127_);
lean_dec(v_n_126_);
v_r_129_ = lean_box(v_res_128_);
return v_r_129_;
}
}
LEAN_EXPORT uint8_t l_BitVec_instGetElemNatBoolLt___redArg___lam__0(lean_object* v_xs_130_, lean_object* v_i_131_, lean_object* v_h_132_){
_start:
{
uint8_t v___x_133_; 
v___x_133_ = l_Nat_testBit(v_xs_130_, v_i_131_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instGetElemNatBoolLt___redArg___lam__0___boxed(lean_object* v_xs_134_, lean_object* v_i_135_, lean_object* v_h_136_){
_start:
{
uint8_t v_res_137_; lean_object* v_r_138_; 
v_res_137_ = l_BitVec_instGetElemNatBoolLt___redArg___lam__0(v_xs_134_, v_i_135_, v_h_136_);
lean_dec(v_i_135_);
lean_dec(v_xs_134_);
v_r_138_ = lean_box(v_res_137_);
return v_r_138_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instGetElemNatBoolLt___redArg(){
_start:
{
lean_object* v___f_141_; 
v___f_141_ = ((lean_object*)(l_BitVec_instGetElemNatBoolLt___redArg___closed__0));
return v___f_141_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instGetElemNatBoolLt___redArg___boxed(lean_object* v___dummy_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_BitVec_instGetElemNatBoolLt___redArg();
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instGetElemNatBoolLt(lean_object* v_w_144_){
_start:
{
lean_object* v___f_145_; 
v___f_145_ = ((lean_object*)(l_BitVec_instGetElemNatBoolLt___redArg___closed__0));
return v___f_145_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instGetElemNatBoolLt___boxed(lean_object* v_w_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_BitVec_instGetElemNatBoolLt(v_w_146_);
lean_dec(v_w_146_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00BitVec_toInt_spec__0(lean_object* v_a_148_){
_start:
{
lean_object* v___x_149_; 
v___x_149_ = lean_nat_to_int(v_a_148_);
return v___x_149_;
}
}
LEAN_EXPORT lean_object* l_BitVec_toInt(lean_object* v_n_150_, lean_object* v_x_151_){
_start:
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; uint8_t v___x_155_; 
v___x_152_ = lean_unsigned_to_nat(2u);
v___x_153_ = lean_nat_mul(v___x_152_, v_x_151_);
v___x_154_ = lean_nat_pow(v___x_152_, v_n_150_);
v___x_155_ = lean_nat_dec_lt(v___x_153_, v___x_154_);
lean_dec(v___x_153_);
if (v___x_155_ == 0)
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_156_ = lean_nat_to_int(v_x_151_);
v___x_157_ = lean_nat_to_int(v___x_154_);
v___x_158_ = lean_int_sub(v___x_156_, v___x_157_);
lean_dec(v___x_157_);
lean_dec(v___x_156_);
return v___x_158_;
}
else
{
lean_object* v___x_159_; 
lean_dec(v___x_154_);
v___x_159_ = lean_nat_to_int(v_x_151_);
return v___x_159_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_toInt___boxed(lean_object* v_n_160_, lean_object* v_x_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l_BitVec_toInt(v_n_160_, v_x_161_);
lean_dec(v_n_160_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ofInt(lean_object* v_n_163_, lean_object* v_i_164_){
_start:
{
lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_165_ = lean_unsigned_to_nat(2u);
v___x_166_ = lean_nat_pow(v___x_165_, v_n_163_);
v___x_167_ = lean_nat_to_int(v___x_166_);
v___x_168_ = lean_int_emod(v_i_164_, v___x_167_);
lean_dec(v___x_167_);
v___x_169_ = l_Int_toNat(v___x_168_);
lean_dec(v___x_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ofInt___boxed(lean_object* v_n_170_, lean_object* v_i_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l_BitVec_ofInt(v_n_170_, v_i_171_);
lean_dec(v_i_171_);
lean_dec(v_n_170_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instIntCast(lean_object* v_w_173_){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = lean_alloc_closure((void*)(l_BitVec_ofInt___boxed), 2, 1);
lean_closure_set(v___x_174_, 0, v_w_173_);
return v___x_174_;
}
}
static lean_object* _init_l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__6(void){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_233_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__5));
v___x_234_ = l_String_toRawSubstring_x27(v___x_233_);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1(lean_object* v_x_248_, lean_object* v_a_249_, lean_object* v_a_250_){
_start:
{
lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_251_ = ((lean_object*)(l_BitVec_term_____x23_____00__closed__2));
lean_inc(v_x_248_);
v___x_252_ = l_Lean_Syntax_isOfKind(v_x_248_, v___x_251_);
if (v___x_252_ == 0)
{
lean_object* v___x_253_; lean_object* v___x_254_; 
lean_dec(v_x_248_);
v___x_253_ = lean_box(1);
v___x_254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_254_, 0, v___x_253_);
lean_ctor_set(v___x_254_, 1, v_a_250_);
return v___x_254_;
}
else
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_255_ = lean_unsigned_to_nat(0u);
v___x_256_ = l_Lean_Syntax_getArg(v_x_248_, v___x_255_);
v___x_257_ = ((lean_object*)(l_BitVec_term_____x23_____00__closed__6));
lean_inc(v___x_256_);
v___x_258_ = l_Lean_Syntax_isOfKind(v___x_256_, v___x_257_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; lean_object* v___x_260_; 
lean_dec(v___x_256_);
lean_dec(v_x_248_);
v___x_259_ = lean_box(1);
v___x_260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v_a_250_);
return v___x_260_;
}
else
{
lean_object* v_quotContext_261_; lean_object* v_currMacroScope_262_; lean_object* v_ref_263_; lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v_quotContext_261_ = lean_ctor_get(v_a_249_, 1);
v_currMacroScope_262_ = lean_ctor_get(v_a_249_, 2);
v_ref_263_ = lean_ctor_get(v_a_249_, 5);
v___x_264_ = lean_unsigned_to_nat(2u);
v___x_265_ = l_Lean_Syntax_getArg(v_x_248_, v___x_264_);
lean_dec(v_x_248_);
v___x_266_ = 0;
v___x_267_ = l_Lean_SourceInfo_fromRef(v_ref_263_, v___x_266_);
v___x_268_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4));
v___x_269_ = lean_obj_once(&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__6, &l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__6_once, _init_l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__6);
v___x_270_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__8));
lean_inc(v_currMacroScope_262_);
lean_inc(v_quotContext_261_);
v___x_271_ = l_Lean_addMacroScope(v_quotContext_261_, v___x_270_, v_currMacroScope_262_);
v___x_272_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__10));
lean_inc_n(v___x_267_, 2);
v___x_273_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_273_, 0, v___x_267_);
lean_ctor_set(v___x_273_, 1, v___x_269_);
lean_ctor_set(v___x_273_, 2, v___x_271_);
lean_ctor_set(v___x_273_, 3, v___x_272_);
v___x_274_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__12));
v___x_275_ = l_Lean_Syntax_node2(v___x_267_, v___x_274_, v___x_265_, v___x_256_);
v___x_276_ = l_Lean_Syntax_node2(v___x_267_, v___x_268_, v___x_273_, v___x_275_);
v___x_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
lean_ctor_set(v___x_277_, 1, v_a_250_);
return v___x_277_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___boxed(lean_object* v_x_278_, lean_object* v_a_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1(v_x_278_, v_a_279_, v_a_280_);
lean_dec_ref(v_a_279_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l_BitVec_unexpandBitVecOfNat(lean_object* v_x_282_, lean_object* v_a_283_, lean_object* v_a_284_){
_start:
{
lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_285_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4));
lean_inc(v_x_282_);
v___x_286_ = l_Lean_Syntax_isOfKind(v_x_282_, v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; lean_object* v___x_288_; 
lean_dec(v_x_282_);
v___x_287_ = lean_box(0);
v___x_288_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
lean_ctor_set(v___x_288_, 1, v_a_284_);
return v___x_288_;
}
else
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_289_ = lean_unsigned_to_nat(1u);
v___x_290_ = l_Lean_Syntax_getArg(v_x_282_, v___x_289_);
lean_dec(v_x_282_);
v___x_291_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_290_);
v___x_292_ = l_Lean_Syntax_matchesNull(v___x_290_, v___x_291_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; lean_object* v___x_294_; 
lean_dec(v___x_290_);
v___x_293_ = lean_box(0);
v___x_294_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
lean_ctor_set(v___x_294_, 1, v_a_284_);
return v___x_294_;
}
else
{
lean_object* v___x_295_; lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_295_ = l_Lean_Syntax_getArg(v___x_290_, v___x_289_);
v___x_296_ = ((lean_object*)(l_BitVec_term_____x23_____00__closed__6));
lean_inc(v___x_295_);
v___x_297_ = l_Lean_Syntax_isOfKind(v___x_295_, v___x_296_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; lean_object* v___x_299_; 
lean_dec(v___x_295_);
lean_dec(v___x_290_);
v___x_298_ = lean_box(0);
v___x_299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
lean_ctor_set(v___x_299_, 1, v_a_284_);
return v___x_299_;
}
else
{
lean_object* v___x_300_; lean_object* v___x_301_; uint8_t v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_300_ = lean_unsigned_to_nat(0u);
v___x_301_ = l_Lean_Syntax_getArg(v___x_290_, v___x_300_);
lean_dec(v___x_290_);
v___x_302_ = 0;
v___x_303_ = l_Lean_SourceInfo_fromRef(v_a_283_, v___x_302_);
v___x_304_ = ((lean_object*)(l_BitVec_term_____x23_____00__closed__2));
v___x_305_ = ((lean_object*)(l_BitVec_term_____x23_____00__closed__12));
lean_inc(v___x_303_);
v___x_306_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_303_);
lean_ctor_set(v___x_306_, 1, v___x_305_);
v___x_307_ = l_Lean_Syntax_node3(v___x_303_, v___x_304_, v___x_295_, v___x_306_, v___x_301_);
v___x_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_308_, 0, v___x_307_);
lean_ctor_set(v___x_308_, 1, v_a_284_);
return v___x_308_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_unexpandBitVecOfNat___boxed(lean_object* v_x_309_, lean_object* v_a_310_, lean_object* v_a_311_){
_start:
{
lean_object* v_res_312_; 
v_res_312_ = l_BitVec_unexpandBitVecOfNat(v_x_309_, v_a_310_, v_a_311_);
lean_dec(v_a_310_);
return v_res_312_;
}
}
static lean_object* _init_l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__1(void){
_start:
{
lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_338_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__0));
v___x_339_ = l_String_toRawSubstring_x27(v___x_338_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1(lean_object* v_x_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
lean_object* v___x_353_; uint8_t v___x_354_; 
v___x_353_ = ((lean_object*)(l_BitVec_term_____x23_x27_____00__closed__1));
lean_inc(v_x_350_);
v___x_354_ = l_Lean_Syntax_isOfKind(v_x_350_, v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; 
lean_dec(v_x_350_);
v___x_355_ = lean_box(1);
v___x_356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_356_, 0, v___x_355_);
lean_ctor_set(v___x_356_, 1, v_a_352_);
return v___x_356_;
}
else
{
lean_object* v_quotContext_357_; lean_object* v_currMacroScope_358_; lean_object* v_ref_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; uint8_t v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v_quotContext_357_ = lean_ctor_get(v_a_351_, 1);
v_currMacroScope_358_ = lean_ctor_get(v_a_351_, 2);
v_ref_359_ = lean_ctor_get(v_a_351_, 5);
v___x_360_ = lean_unsigned_to_nat(0u);
v___x_361_ = l_Lean_Syntax_getArg(v_x_350_, v___x_360_);
v___x_362_ = lean_unsigned_to_nat(2u);
v___x_363_ = l_Lean_Syntax_getArg(v_x_350_, v___x_362_);
lean_dec(v_x_350_);
v___x_364_ = 0;
v___x_365_ = l_Lean_SourceInfo_fromRef(v_ref_359_, v___x_364_);
v___x_366_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4));
v___x_367_ = lean_obj_once(&l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__1, &l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__1_once, _init_l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__1);
v___x_368_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__3));
lean_inc(v_currMacroScope_358_);
lean_inc(v_quotContext_357_);
v___x_369_ = l_Lean_addMacroScope(v_quotContext_357_, v___x_368_, v_currMacroScope_358_);
v___x_370_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___closed__5));
lean_inc_n(v___x_365_, 2);
v___x_371_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_371_, 0, v___x_365_);
lean_ctor_set(v___x_371_, 1, v___x_367_);
lean_ctor_set(v___x_371_, 2, v___x_369_);
lean_ctor_set(v___x_371_, 3, v___x_370_);
v___x_372_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__12));
v___x_373_ = l_Lean_Syntax_node2(v___x_365_, v___x_372_, v___x_361_, v___x_363_);
v___x_374_ = l_Lean_Syntax_node2(v___x_365_, v___x_366_, v___x_371_, v___x_373_);
v___x_375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
lean_ctor_set(v___x_375_, 1, v_a_352_);
return v___x_375_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1___boxed(lean_object* v_x_376_, lean_object* v_a_377_, lean_object* v_a_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23_x27______1(v_x_376_, v_a_377_, v_a_378_);
lean_dec_ref(v_a_377_);
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l_BitVec_unexpandBitVecOfNatLt(lean_object* v_x_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v___x_383_; uint8_t v___x_384_; 
v___x_383_ = ((lean_object*)(l_BitVec___aux__Init__Data__BitVec__Basic______macroRules__BitVec__term_____x23______1___closed__4));
lean_inc(v_x_380_);
v___x_384_ = l_Lean_Syntax_isOfKind(v_x_380_, v___x_383_);
if (v___x_384_ == 0)
{
lean_object* v___x_385_; lean_object* v___x_386_; 
lean_dec(v_x_380_);
v___x_385_ = lean_box(0);
v___x_386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_386_, 0, v___x_385_);
lean_ctor_set(v___x_386_, 1, v_a_382_);
return v___x_386_;
}
else
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_387_ = lean_unsigned_to_nat(1u);
v___x_388_ = l_Lean_Syntax_getArg(v_x_380_, v___x_387_);
lean_dec(v_x_380_);
v___x_389_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_388_);
v___x_390_ = l_Lean_Syntax_matchesNull(v___x_388_, v___x_389_);
if (v___x_390_ == 0)
{
lean_object* v___x_391_; lean_object* v___x_392_; 
lean_dec(v___x_388_);
v___x_391_ = lean_box(0);
v___x_392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_392_, 0, v___x_391_);
lean_ctor_set(v___x_392_, 1, v_a_382_);
return v___x_392_;
}
else
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; uint8_t v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_393_ = lean_unsigned_to_nat(0u);
v___x_394_ = l_Lean_Syntax_getArg(v___x_388_, v___x_393_);
v___x_395_ = l_Lean_Syntax_getArg(v___x_388_, v___x_387_);
lean_dec(v___x_388_);
v___x_396_ = 0;
v___x_397_ = l_Lean_SourceInfo_fromRef(v_a_381_, v___x_396_);
v___x_398_ = ((lean_object*)(l_BitVec_term_____x23_x27_____00__closed__1));
v___x_399_ = ((lean_object*)(l_BitVec_term_____x23_x27_____00__closed__2));
lean_inc(v___x_397_);
v___x_400_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_400_, 0, v___x_397_);
lean_ctor_set(v___x_400_, 1, v___x_399_);
v___x_401_ = l_Lean_Syntax_node3(v___x_397_, v___x_398_, v___x_394_, v___x_400_, v___x_395_);
v___x_402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_402_, 0, v___x_401_);
lean_ctor_set(v___x_402_, 1, v_a_382_);
return v___x_402_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_unexpandBitVecOfNatLt___boxed(lean_object* v_x_403_, lean_object* v_a_404_, lean_object* v_a_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_BitVec_unexpandBitVecOfNatLt(v_x_403_, v_a_404_, v_a_405_);
lean_dec(v_a_404_);
return v_res_406_;
}
}
static lean_object* _init_l_BitVec_toHex___boxed__const__1(void){
_start:
{
uint32_t v___x_407_; lean_object* v___x_408_; 
v___x_407_ = 48;
v___x_408_ = lean_box_uint32(v___x_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_BitVec_toHex(lean_object* v_n_409_, lean_object* v_x_410_){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v_s_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v_t_422_; lean_object* v___x_423_; 
v___x_411_ = lean_unsigned_to_nat(16u);
v___x_412_ = l_Nat_toDigits(v___x_411_, v_x_410_);
v_s_413_ = lean_string_mk(v___x_412_);
v___x_414_ = lean_unsigned_to_nat(3u);
v___x_415_ = lean_nat_add(v_n_409_, v___x_414_);
v___x_416_ = lean_unsigned_to_nat(2u);
v___x_417_ = lean_nat_shiftr(v___x_415_, v___x_416_);
lean_dec(v___x_415_);
v___x_418_ = lean_string_length(v_s_413_);
v___x_419_ = lean_nat_sub(v___x_417_, v___x_418_);
lean_dec(v___x_418_);
lean_dec(v___x_417_);
v___x_420_ = l_BitVec_toHex___boxed__const__1;
v___x_421_ = l_List_replicateTR___redArg(v___x_419_, v___x_420_);
v_t_422_ = lean_string_mk(v___x_421_);
v___x_423_ = lean_string_append(v_t_422_, v_s_413_);
lean_dec_ref(v_s_413_);
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l_BitVec_toHex___boxed(lean_object* v_n_424_, lean_object* v_x_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l_BitVec_toHex(v_n_424_, v_x_425_);
lean_dec(v_n_424_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_BitVec_repr(lean_object* v_n_432_, lean_object* v_a_433_){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
v___x_434_ = ((lean_object*)(l_BitVec_repr___closed__1));
v___x_435_ = l_BitVec_toHex(v_n_432_, v_a_433_);
v___x_436_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
v___x_437_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_437_, 0, v___x_434_);
lean_ctor_set(v___x_437_, 1, v___x_436_);
v___x_438_ = ((lean_object*)(l_BitVec_repr___closed__2));
v___x_439_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_437_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
v___x_440_ = l_Nat_reprFast(v_n_432_);
v___x_441_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_441_, 0, v___x_440_);
v___x_442_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_442_, 0, v___x_439_);
lean_ctor_set(v___x_442_, 1, v___x_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_BitVec_repr___boxed(lean_object* v_n_443_, lean_object* v_a_444_){
_start:
{
lean_object* v_res_445_; 
v_res_445_ = l_BitVec_repr(v_n_443_, v_a_444_);
lean_dec(v_n_443_);
return v_res_445_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instRepr___lam__0(lean_object* v_n_446_, lean_object* v_a_447_, lean_object* v_x_448_){
_start:
{
lean_object* v___x_449_; 
v___x_449_ = l_BitVec_repr(v_n_446_, v_a_447_);
return v___x_449_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instRepr___lam__0___boxed(lean_object* v_n_450_, lean_object* v_a_451_, lean_object* v_x_452_){
_start:
{
lean_object* v_res_453_; 
v_res_453_ = l_BitVec_instRepr___lam__0(v_n_450_, v_a_451_, v_x_452_);
lean_dec(v_x_452_);
lean_dec(v_n_450_);
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instRepr(lean_object* v_n_454_){
_start:
{
lean_object* v___f_455_; 
v___f_455_ = lean_alloc_closure((void*)(l_BitVec_instRepr___lam__0___boxed), 3, 1);
lean_closure_set(v___f_455_, 0, v_n_454_);
return v___f_455_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instToString___lam__0(lean_object* v_n_456_, lean_object* v_a_457_){
_start:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_458_ = l_BitVec_repr(v_n_456_, v_a_457_);
v___x_459_ = l_Std_Format_defWidth;
v___x_460_ = lean_unsigned_to_nat(0u);
v___x_461_ = l_Std_Format_pretty(v___x_458_, v___x_459_, v___x_460_, v___x_460_);
return v___x_461_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instToString___lam__0___boxed(lean_object* v_n_462_, lean_object* v_a_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l_BitVec_instToString___lam__0(v_n_462_, v_a_463_);
lean_dec(v_n_462_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instToString(lean_object* v_n_465_){
_start:
{
lean_object* v___f_466_; 
v___f_466_ = lean_alloc_closure((void*)(l_BitVec_instToString___lam__0___boxed), 2, 1);
lean_closure_set(v___f_466_, 0, v_n_465_);
return v___f_466_;
}
}
LEAN_EXPORT lean_object* l_BitVec_neg(lean_object* v_n_467_, lean_object* v_x_468_){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_469_ = lean_unsigned_to_nat(2u);
v___x_470_ = lean_nat_pow(v___x_469_, v_n_467_);
v___x_471_ = lean_nat_sub(v___x_470_, v_x_468_);
lean_dec(v___x_470_);
v___x_472_ = l_BitVec_ofNat(v_n_467_, v___x_471_);
lean_dec(v___x_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_BitVec_neg___boxed(lean_object* v_n_473_, lean_object* v_x_474_){
_start:
{
lean_object* v_res_475_; 
v_res_475_ = l_BitVec_neg(v_n_473_, v_x_474_);
lean_dec(v_x_474_);
lean_dec(v_n_473_);
return v_res_475_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instNeg(lean_object* v_n_476_){
_start:
{
lean_object* v___x_477_; 
v___x_477_ = lean_alloc_closure((void*)(l_BitVec_neg___boxed), 2, 1);
lean_closure_set(v___x_477_, 0, v_n_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_BitVec_abs(lean_object* v_n_478_, lean_object* v_x_479_){
_start:
{
lean_object* v___x_480_; uint8_t v___x_481_; 
v___x_480_ = lean_unsigned_to_nat(0u);
v___x_481_ = lean_nat_dec_lt(v___x_480_, v_n_478_);
if (v___x_481_ == 0)
{
lean_inc(v_x_479_);
return v_x_479_;
}
else
{
lean_object* v___x_482_; lean_object* v___x_483_; uint8_t v___x_484_; 
v___x_482_ = lean_unsigned_to_nat(1u);
v___x_483_ = lean_nat_sub(v_n_478_, v___x_482_);
v___x_484_ = l_Nat_testBit(v_x_479_, v___x_483_);
lean_dec(v___x_483_);
if (v___x_484_ == 0)
{
lean_inc(v_x_479_);
return v_x_479_;
}
else
{
lean_object* v___x_485_; 
v___x_485_ = l_BitVec_neg(v_n_478_, v_x_479_);
return v___x_485_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_abs___boxed(lean_object* v_n_486_, lean_object* v_x_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_BitVec_abs(v_n_486_, v_x_487_);
lean_dec(v_x_487_);
lean_dec(v_n_486_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_BitVec_mul(lean_object* v_n_489_, lean_object* v_x_490_, lean_object* v_y_491_){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_492_ = lean_nat_mul(v_x_490_, v_y_491_);
v___x_493_ = l_BitVec_ofNat(v_n_489_, v___x_492_);
lean_dec(v___x_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l_BitVec_mul___boxed(lean_object* v_n_494_, lean_object* v_x_495_, lean_object* v_y_496_){
_start:
{
lean_object* v_res_497_; 
v_res_497_ = l_BitVec_mul(v_n_494_, v_x_495_, v_y_496_);
lean_dec(v_y_496_);
lean_dec(v_x_495_);
lean_dec(v_n_494_);
return v_res_497_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMul(lean_object* v_n_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = lean_alloc_closure((void*)(l_BitVec_mul___boxed), 3, 1);
lean_closure_set(v___x_499_, 0, v_n_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_BitVec_pow(lean_object* v_n_500_, lean_object* v_x_501_, lean_object* v_y_502_){
_start:
{
lean_object* v_zero_503_; uint8_t v_isZero_504_; 
v_zero_503_ = lean_unsigned_to_nat(0u);
v_isZero_504_ = lean_nat_dec_eq(v_y_502_, v_zero_503_);
if (v_isZero_504_ == 1)
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = lean_unsigned_to_nat(1u);
v___x_506_ = l_BitVec_ofNat(v_n_500_, v___x_505_);
return v___x_506_;
}
else
{
lean_object* v_one_507_; lean_object* v_n_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v_one_507_ = lean_unsigned_to_nat(1u);
v_n_508_ = lean_nat_sub(v_y_502_, v_one_507_);
v___x_509_ = l_BitVec_pow(v_n_500_, v_x_501_, v_n_508_);
lean_dec(v_n_508_);
v___x_510_ = l_BitVec_mul(v_n_500_, v___x_509_, v_x_501_);
lean_dec(v___x_509_);
return v___x_510_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_pow___boxed(lean_object* v_n_511_, lean_object* v_x_512_, lean_object* v_y_513_){
_start:
{
lean_object* v_res_514_; 
v_res_514_ = l_BitVec_pow(v_n_511_, v_x_512_, v_y_513_);
lean_dec(v_y_513_);
lean_dec(v_x_512_);
lean_dec(v_n_511_);
return v_res_514_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instPowNat___lam__0(lean_object* v_n_515_, lean_object* v_x_516_, lean_object* v_y_517_){
_start:
{
lean_object* v___x_518_; 
v___x_518_ = l_BitVec_pow(v_n_515_, v_x_516_, v_y_517_);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instPowNat___lam__0___boxed(lean_object* v_n_519_, lean_object* v_x_520_, lean_object* v_y_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_BitVec_instPowNat___lam__0(v_n_519_, v_x_520_, v_y_521_);
lean_dec(v_y_521_);
lean_dec(v_x_520_);
lean_dec(v_n_519_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instPowNat(lean_object* v_n_523_){
_start:
{
lean_object* v___f_524_; 
v___f_524_ = lean_alloc_closure((void*)(l_BitVec_instPowNat___lam__0___boxed), 3, 1);
lean_closure_set(v___f_524_, 0, v_n_523_);
return v___f_524_;
}
}
LEAN_EXPORT lean_object* l_BitVec_udiv___redArg(lean_object* v_x_525_, lean_object* v_y_526_){
_start:
{
lean_object* v___x_527_; 
v___x_527_ = lean_nat_div(v_x_525_, v_y_526_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_BitVec_udiv___redArg___boxed(lean_object* v_x_528_, lean_object* v_y_529_){
_start:
{
lean_object* v_res_530_; 
v_res_530_ = l_BitVec_udiv___redArg(v_x_528_, v_y_529_);
lean_dec(v_y_529_);
lean_dec(v_x_528_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_BitVec_udiv(lean_object* v_n_531_, lean_object* v_x_532_, lean_object* v_y_533_){
_start:
{
lean_object* v___x_534_; 
v___x_534_ = lean_nat_div(v_x_532_, v_y_533_);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l_BitVec_udiv___boxed(lean_object* v_n_535_, lean_object* v_x_536_, lean_object* v_y_537_){
_start:
{
lean_object* v_res_538_; 
v_res_538_ = l_BitVec_udiv(v_n_535_, v_x_536_, v_y_537_);
lean_dec(v_y_537_);
lean_dec(v_x_536_);
lean_dec(v_n_535_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instDiv(lean_object* v_n_539_){
_start:
{
lean_object* v___x_540_; 
v___x_540_ = lean_alloc_closure((void*)(l_BitVec_udiv___boxed), 3, 1);
lean_closure_set(v___x_540_, 0, v_n_539_);
return v___x_540_;
}
}
LEAN_EXPORT lean_object* l_BitVec_umod___redArg(lean_object* v_x_541_, lean_object* v_y_542_){
_start:
{
lean_object* v___x_543_; 
v___x_543_ = lean_nat_mod(v_x_541_, v_y_542_);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_BitVec_umod___redArg___boxed(lean_object* v_x_544_, lean_object* v_y_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l_BitVec_umod___redArg(v_x_544_, v_y_545_);
lean_dec(v_y_545_);
lean_dec(v_x_544_);
return v_res_546_;
}
}
LEAN_EXPORT lean_object* l_BitVec_umod(lean_object* v_n_547_, lean_object* v_x_548_, lean_object* v_y_549_){
_start:
{
lean_object* v___x_550_; 
v___x_550_ = lean_nat_mod(v_x_548_, v_y_549_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_BitVec_umod___boxed(lean_object* v_n_551_, lean_object* v_x_552_, lean_object* v_y_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = l_BitVec_umod(v_n_551_, v_x_552_, v_y_553_);
lean_dec(v_y_553_);
lean_dec(v_x_552_);
lean_dec(v_n_551_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMod(lean_object* v_n_555_){
_start:
{
lean_object* v___x_556_; 
v___x_556_ = lean_alloc_closure((void*)(l_BitVec_umod___boxed), 3, 1);
lean_closure_set(v___x_556_, 0, v_n_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l_BitVec_smtUDiv(lean_object* v_n_557_, lean_object* v_x_558_, lean_object* v_y_559_){
_start:
{
lean_object* v___x_560_; lean_object* v___x_561_; uint8_t v___x_562_; 
v___x_560_ = lean_unsigned_to_nat(0u);
v___x_561_ = l_BitVec_ofNat(v_n_557_, v___x_560_);
v___x_562_ = lean_nat_dec_eq(v_y_559_, v___x_561_);
lean_dec(v___x_561_);
if (v___x_562_ == 0)
{
lean_object* v___x_563_; 
v___x_563_ = lean_nat_div(v_x_558_, v_y_559_);
return v___x_563_;
}
else
{
lean_object* v___x_564_; 
v___x_564_ = l_BitVec_allOnes(v_n_557_);
return v___x_564_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_smtUDiv___boxed(lean_object* v_n_565_, lean_object* v_x_566_, lean_object* v_y_567_){
_start:
{
lean_object* v_res_568_; 
v_res_568_ = l_BitVec_smtUDiv(v_n_565_, v_x_566_, v_y_567_);
lean_dec(v_y_567_);
lean_dec(v_x_566_);
lean_dec(v_n_565_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sdiv(lean_object* v_n_569_, lean_object* v_x_570_, lean_object* v_y_571_){
_start:
{
lean_object* v___x_583_; uint8_t v___x_584_; 
v___x_583_ = lean_unsigned_to_nat(0u);
v___x_584_ = lean_nat_dec_lt(v___x_583_, v_n_569_);
if (v___x_584_ == 0)
{
goto v___jp_572_;
}
else
{
lean_object* v___x_585_; lean_object* v___x_586_; uint8_t v___x_587_; 
v___x_585_ = lean_unsigned_to_nat(1u);
v___x_586_ = lean_nat_sub(v_n_569_, v___x_585_);
v___x_587_ = l_Nat_testBit(v_x_570_, v___x_586_);
if (v___x_587_ == 0)
{
lean_dec(v___x_586_);
goto v___jp_572_;
}
else
{
uint8_t v___x_588_; 
v___x_588_ = l_Nat_testBit(v_y_571_, v___x_586_);
lean_dec(v___x_586_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_589_ = l_BitVec_neg(v_n_569_, v_x_570_);
v___x_590_ = lean_nat_div(v___x_589_, v_y_571_);
lean_dec(v___x_589_);
v___x_591_ = l_BitVec_neg(v_n_569_, v___x_590_);
lean_dec(v___x_590_);
return v___x_591_;
}
else
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_592_ = l_BitVec_neg(v_n_569_, v_x_570_);
v___x_593_ = l_BitVec_neg(v_n_569_, v_y_571_);
v___x_594_ = lean_nat_div(v___x_592_, v___x_593_);
lean_dec(v___x_593_);
lean_dec(v___x_592_);
return v___x_594_;
}
}
}
v___jp_572_:
{
lean_object* v___x_573_; uint8_t v___x_574_; 
v___x_573_ = lean_unsigned_to_nat(0u);
v___x_574_ = lean_nat_dec_lt(v___x_573_, v_n_569_);
if (v___x_574_ == 0)
{
lean_object* v___x_575_; 
v___x_575_ = lean_nat_div(v_x_570_, v_y_571_);
return v___x_575_;
}
else
{
lean_object* v___x_576_; lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_576_ = lean_unsigned_to_nat(1u);
v___x_577_ = lean_nat_sub(v_n_569_, v___x_576_);
v___x_578_ = l_Nat_testBit(v_y_571_, v___x_577_);
lean_dec(v___x_577_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; 
v___x_579_ = lean_nat_div(v_x_570_, v_y_571_);
return v___x_579_;
}
else
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_580_ = l_BitVec_neg(v_n_569_, v_y_571_);
v___x_581_ = lean_nat_div(v_x_570_, v___x_580_);
lean_dec(v___x_580_);
v___x_582_ = l_BitVec_neg(v_n_569_, v___x_581_);
lean_dec(v___x_581_);
return v___x_582_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_sdiv___boxed(lean_object* v_n_595_, lean_object* v_x_596_, lean_object* v_y_597_){
_start:
{
lean_object* v_res_598_; 
v_res_598_ = l_BitVec_sdiv(v_n_595_, v_x_596_, v_y_597_);
lean_dec(v_y_597_);
lean_dec(v_x_596_);
lean_dec(v_n_595_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l_BitVec_smtSDiv(lean_object* v_n_599_, lean_object* v_x_600_, lean_object* v_y_601_){
_start:
{
lean_object* v___x_613_; uint8_t v___x_614_; 
v___x_613_ = lean_unsigned_to_nat(0u);
v___x_614_ = lean_nat_dec_lt(v___x_613_, v_n_599_);
if (v___x_614_ == 0)
{
goto v___jp_602_;
}
else
{
lean_object* v___x_615_; lean_object* v___x_616_; uint8_t v___x_617_; 
v___x_615_ = lean_unsigned_to_nat(1u);
v___x_616_ = lean_nat_sub(v_n_599_, v___x_615_);
v___x_617_ = l_Nat_testBit(v_x_600_, v___x_616_);
if (v___x_617_ == 0)
{
lean_dec(v___x_616_);
goto v___jp_602_;
}
else
{
uint8_t v___x_618_; 
v___x_618_ = l_Nat_testBit(v_y_601_, v___x_616_);
lean_dec(v___x_616_);
if (v___x_618_ == 0)
{
lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_619_ = l_BitVec_neg(v_n_599_, v_x_600_);
v___x_620_ = l_BitVec_smtUDiv(v_n_599_, v___x_619_, v_y_601_);
lean_dec(v___x_619_);
v___x_621_ = l_BitVec_neg(v_n_599_, v___x_620_);
lean_dec(v___x_620_);
return v___x_621_;
}
else
{
lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; 
v___x_622_ = l_BitVec_neg(v_n_599_, v_x_600_);
v___x_623_ = l_BitVec_neg(v_n_599_, v_y_601_);
v___x_624_ = l_BitVec_smtUDiv(v_n_599_, v___x_622_, v___x_623_);
lean_dec(v___x_623_);
lean_dec(v___x_622_);
return v___x_624_;
}
}
}
v___jp_602_:
{
lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_603_ = lean_unsigned_to_nat(0u);
v___x_604_ = lean_nat_dec_lt(v___x_603_, v_n_599_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; 
v___x_605_ = l_BitVec_smtUDiv(v_n_599_, v_x_600_, v_y_601_);
return v___x_605_;
}
else
{
lean_object* v___x_606_; lean_object* v___x_607_; uint8_t v___x_608_; 
v___x_606_ = lean_unsigned_to_nat(1u);
v___x_607_ = lean_nat_sub(v_n_599_, v___x_606_);
v___x_608_ = l_Nat_testBit(v_y_601_, v___x_607_);
lean_dec(v___x_607_);
if (v___x_608_ == 0)
{
lean_object* v___x_609_; 
v___x_609_ = l_BitVec_smtUDiv(v_n_599_, v_x_600_, v_y_601_);
return v___x_609_;
}
else
{
lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_610_ = l_BitVec_neg(v_n_599_, v_y_601_);
v___x_611_ = l_BitVec_smtUDiv(v_n_599_, v_x_600_, v___x_610_);
lean_dec(v___x_610_);
v___x_612_ = l_BitVec_neg(v_n_599_, v___x_611_);
lean_dec(v___x_611_);
return v___x_612_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_smtSDiv___boxed(lean_object* v_n_625_, lean_object* v_x_626_, lean_object* v_y_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_BitVec_smtSDiv(v_n_625_, v_x_626_, v_y_627_);
lean_dec(v_y_627_);
lean_dec(v_x_626_);
lean_dec(v_n_625_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l_BitVec_srem(lean_object* v_n_629_, lean_object* v_x_630_, lean_object* v_y_631_){
_start:
{
lean_object* v___x_642_; uint8_t v___x_643_; 
v___x_642_ = lean_unsigned_to_nat(0u);
v___x_643_ = lean_nat_dec_lt(v___x_642_, v_n_629_);
if (v___x_643_ == 0)
{
goto v___jp_632_;
}
else
{
lean_object* v___x_644_; lean_object* v___x_645_; uint8_t v___x_646_; 
v___x_644_ = lean_unsigned_to_nat(1u);
v___x_645_ = lean_nat_sub(v_n_629_, v___x_644_);
v___x_646_ = l_Nat_testBit(v_x_630_, v___x_645_);
if (v___x_646_ == 0)
{
lean_dec(v___x_645_);
goto v___jp_632_;
}
else
{
uint8_t v___x_647_; 
v___x_647_ = l_Nat_testBit(v_y_631_, v___x_645_);
lean_dec(v___x_645_);
if (v___x_647_ == 0)
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_648_ = l_BitVec_neg(v_n_629_, v_x_630_);
v___x_649_ = lean_nat_mod(v___x_648_, v_y_631_);
lean_dec(v___x_648_);
v___x_650_ = l_BitVec_neg(v_n_629_, v___x_649_);
lean_dec(v___x_649_);
return v___x_650_;
}
else
{
lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_651_ = l_BitVec_neg(v_n_629_, v_x_630_);
v___x_652_ = l_BitVec_neg(v_n_629_, v_y_631_);
v___x_653_ = lean_nat_mod(v___x_651_, v___x_652_);
lean_dec(v___x_652_);
lean_dec(v___x_651_);
v___x_654_ = l_BitVec_neg(v_n_629_, v___x_653_);
lean_dec(v___x_653_);
return v___x_654_;
}
}
}
v___jp_632_:
{
lean_object* v___x_633_; uint8_t v___x_634_; 
v___x_633_ = lean_unsigned_to_nat(0u);
v___x_634_ = lean_nat_dec_lt(v___x_633_, v_n_629_);
if (v___x_634_ == 0)
{
lean_object* v___x_635_; 
v___x_635_ = lean_nat_mod(v_x_630_, v_y_631_);
return v___x_635_;
}
else
{
lean_object* v___x_636_; lean_object* v___x_637_; uint8_t v___x_638_; 
v___x_636_ = lean_unsigned_to_nat(1u);
v___x_637_ = lean_nat_sub(v_n_629_, v___x_636_);
v___x_638_ = l_Nat_testBit(v_y_631_, v___x_637_);
lean_dec(v___x_637_);
if (v___x_638_ == 0)
{
lean_object* v___x_639_; 
v___x_639_ = lean_nat_mod(v_x_630_, v_y_631_);
return v___x_639_;
}
else
{
lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_640_ = l_BitVec_neg(v_n_629_, v_y_631_);
v___x_641_ = lean_nat_mod(v_x_630_, v___x_640_);
lean_dec(v___x_640_);
return v___x_641_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_srem___boxed(lean_object* v_n_655_, lean_object* v_x_656_, lean_object* v_y_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l_BitVec_srem(v_n_655_, v_x_656_, v_y_657_);
lean_dec(v_y_657_);
lean_dec(v_x_656_);
lean_dec(v_n_655_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_BitVec_smod(lean_object* v_m_659_, lean_object* v_x_660_, lean_object* v_y_661_){
_start:
{
lean_object* v___x_674_; uint8_t v___x_675_; 
v___x_674_ = lean_unsigned_to_nat(0u);
v___x_675_ = lean_nat_dec_lt(v___x_674_, v_m_659_);
if (v___x_675_ == 0)
{
goto v___jp_662_;
}
else
{
lean_object* v___x_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v___x_676_ = lean_unsigned_to_nat(1u);
v___x_677_ = lean_nat_sub(v_m_659_, v___x_676_);
v___x_678_ = l_Nat_testBit(v_x_660_, v___x_677_);
if (v___x_678_ == 0)
{
lean_dec(v___x_677_);
goto v___jp_662_;
}
else
{
uint8_t v___x_679_; 
v___x_679_ = l_Nat_testBit(v_y_661_, v___x_677_);
lean_dec(v___x_677_);
if (v___x_679_ == 0)
{
lean_object* v___x_680_; lean_object* v_u_681_; uint8_t v___x_682_; 
v___x_680_ = l_BitVec_neg(v_m_659_, v_x_660_);
v_u_681_ = lean_nat_mod(v___x_680_, v_y_661_);
lean_dec(v___x_680_);
v___x_682_ = lean_nat_dec_eq(v_u_681_, v___x_674_);
if (v___x_682_ == 0)
{
lean_object* v___x_683_; 
v___x_683_ = l_BitVec_sub(v_m_659_, v_y_661_, v_u_681_);
lean_dec(v_u_681_);
return v___x_683_;
}
else
{
return v_u_681_;
}
}
else
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_684_ = l_BitVec_neg(v_m_659_, v_x_660_);
v___x_685_ = l_BitVec_neg(v_m_659_, v_y_661_);
v___x_686_ = lean_nat_mod(v___x_684_, v___x_685_);
lean_dec(v___x_685_);
lean_dec(v___x_684_);
v___x_687_ = l_BitVec_neg(v_m_659_, v___x_686_);
lean_dec(v___x_686_);
return v___x_687_;
}
}
}
v___jp_662_:
{
lean_object* v___x_663_; uint8_t v___x_664_; 
v___x_663_ = lean_unsigned_to_nat(0u);
v___x_664_ = lean_nat_dec_lt(v___x_663_, v_m_659_);
if (v___x_664_ == 0)
{
lean_object* v___x_665_; 
v___x_665_ = lean_nat_mod(v_x_660_, v_y_661_);
return v___x_665_;
}
else
{
lean_object* v___x_666_; lean_object* v___x_667_; uint8_t v___x_668_; 
v___x_666_ = lean_unsigned_to_nat(1u);
v___x_667_ = lean_nat_sub(v_m_659_, v___x_666_);
v___x_668_ = l_Nat_testBit(v_y_661_, v___x_667_);
lean_dec(v___x_667_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; 
v___x_669_ = lean_nat_mod(v_x_660_, v_y_661_);
return v___x_669_;
}
else
{
lean_object* v___x_670_; lean_object* v_u_671_; uint8_t v___x_672_; 
v___x_670_ = l_BitVec_neg(v_m_659_, v_y_661_);
v_u_671_ = lean_nat_mod(v_x_660_, v___x_670_);
lean_dec(v___x_670_);
v___x_672_ = lean_nat_dec_eq(v_u_671_, v___x_663_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; 
v___x_673_ = l_BitVec_add(v_m_659_, v_u_671_, v_y_661_);
lean_dec(v_u_671_);
return v___x_673_;
}
else
{
return v_u_671_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_smod___boxed(lean_object* v_m_688_, lean_object* v_x_689_, lean_object* v_y_690_){
_start:
{
lean_object* v_res_691_; 
v_res_691_ = l_BitVec_smod(v_m_688_, v_x_689_, v_y_690_);
lean_dec(v_y_690_);
lean_dec(v_x_689_);
lean_dec(v_m_688_);
return v_res_691_;
}
}
static lean_object* _init_l_BitVec_ofBool___closed__0(void){
_start:
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_692_ = lean_unsigned_to_nat(0u);
v___x_693_ = lean_unsigned_to_nat(1u);
v___x_694_ = l_BitVec_ofNat(v___x_693_, v___x_692_);
return v___x_694_;
}
}
static lean_object* _init_l_BitVec_ofBool___closed__1(void){
_start:
{
lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_695_ = lean_unsigned_to_nat(1u);
v___x_696_ = l_BitVec_ofNat(v___x_695_, v___x_695_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ofBool(uint8_t v_b_697_){
_start:
{
if (v_b_697_ == 0)
{
lean_object* v___x_698_; 
v___x_698_ = lean_obj_once(&l_BitVec_ofBool___closed__0, &l_BitVec_ofBool___closed__0_once, _init_l_BitVec_ofBool___closed__0);
return v___x_698_;
}
else
{
lean_object* v___x_699_; 
v___x_699_ = lean_obj_once(&l_BitVec_ofBool___closed__1, &l_BitVec_ofBool___closed__1_once, _init_l_BitVec_ofBool___closed__1);
return v___x_699_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_ofBool___boxed(lean_object* v_b_700_){
_start:
{
uint8_t v_b_boxed_701_; lean_object* v_res_702_; 
v_b_boxed_701_ = lean_unbox(v_b_700_);
v_res_702_ = l_BitVec_ofBool(v_b_boxed_701_);
return v_res_702_;
}
}
LEAN_EXPORT lean_object* l_BitVec_fill(lean_object* v_w_703_, uint8_t v_b_704_){
_start:
{
if (v_b_704_ == 0)
{
lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_705_ = lean_unsigned_to_nat(0u);
v___x_706_ = l_BitVec_ofNat(v_w_703_, v___x_705_);
return v___x_706_;
}
else
{
lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; 
v___x_707_ = lean_unsigned_to_nat(1u);
v___x_708_ = l_BitVec_ofNat(v_w_703_, v___x_707_);
v___x_709_ = l_BitVec_neg(v_w_703_, v___x_708_);
lean_dec(v___x_708_);
return v___x_709_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_fill___boxed(lean_object* v_w_710_, lean_object* v_b_711_){
_start:
{
uint8_t v_b_boxed_712_; lean_object* v_res_713_; 
v_b_boxed_712_ = lean_unbox(v_b_711_);
v_res_713_ = l_BitVec_fill(v_w_710_, v_b_boxed_712_);
lean_dec(v_w_710_);
return v_res_713_;
}
}
LEAN_EXPORT uint8_t l_BitVec_ult___redArg(lean_object* v_x_714_, lean_object* v_y_715_){
_start:
{
uint8_t v___x_716_; 
v___x_716_ = lean_nat_dec_lt(v_x_714_, v_y_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ult___redArg___boxed(lean_object* v_x_717_, lean_object* v_y_718_){
_start:
{
uint8_t v_res_719_; lean_object* v_r_720_; 
v_res_719_ = l_BitVec_ult___redArg(v_x_717_, v_y_718_);
lean_dec(v_y_718_);
lean_dec(v_x_717_);
v_r_720_ = lean_box(v_res_719_);
return v_r_720_;
}
}
LEAN_EXPORT uint8_t l_BitVec_ult(lean_object* v_n_721_, lean_object* v_x_722_, lean_object* v_y_723_){
_start:
{
uint8_t v___x_724_; 
v___x_724_ = lean_nat_dec_lt(v_x_722_, v_y_723_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ult___boxed(lean_object* v_n_725_, lean_object* v_x_726_, lean_object* v_y_727_){
_start:
{
uint8_t v_res_728_; lean_object* v_r_729_; 
v_res_728_ = l_BitVec_ult(v_n_725_, v_x_726_, v_y_727_);
lean_dec(v_y_727_);
lean_dec(v_x_726_);
lean_dec(v_n_725_);
v_r_729_ = lean_box(v_res_728_);
return v_r_729_;
}
}
LEAN_EXPORT uint8_t l_BitVec_ule___redArg(lean_object* v_x_730_, lean_object* v_y_731_){
_start:
{
uint8_t v___x_732_; 
v___x_732_ = lean_nat_dec_le(v_x_730_, v_y_731_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ule___redArg___boxed(lean_object* v_x_733_, lean_object* v_y_734_){
_start:
{
uint8_t v_res_735_; lean_object* v_r_736_; 
v_res_735_ = l_BitVec_ule___redArg(v_x_733_, v_y_734_);
lean_dec(v_y_734_);
lean_dec(v_x_733_);
v_r_736_ = lean_box(v_res_735_);
return v_r_736_;
}
}
LEAN_EXPORT uint8_t l_BitVec_ule(lean_object* v_n_737_, lean_object* v_x_738_, lean_object* v_y_739_){
_start:
{
uint8_t v___x_740_; 
v___x_740_ = lean_nat_dec_le(v_x_738_, v_y_739_);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ule___boxed(lean_object* v_n_741_, lean_object* v_x_742_, lean_object* v_y_743_){
_start:
{
uint8_t v_res_744_; lean_object* v_r_745_; 
v_res_744_ = l_BitVec_ule(v_n_741_, v_x_742_, v_y_743_);
lean_dec(v_y_743_);
lean_dec(v_x_742_);
lean_dec(v_n_741_);
v_r_745_ = lean_box(v_res_744_);
return v_r_745_;
}
}
LEAN_EXPORT uint8_t l_BitVec_slt(lean_object* v_n_746_, lean_object* v_x_747_, lean_object* v_y_748_){
_start:
{
lean_object* v___x_749_; lean_object* v___x_750_; uint8_t v___x_751_; 
v___x_749_ = l_BitVec_toInt(v_n_746_, v_x_747_);
v___x_750_ = l_BitVec_toInt(v_n_746_, v_y_748_);
v___x_751_ = lean_int_dec_lt(v___x_749_, v___x_750_);
lean_dec(v___x_750_);
lean_dec(v___x_749_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_BitVec_slt___boxed(lean_object* v_n_752_, lean_object* v_x_753_, lean_object* v_y_754_){
_start:
{
uint8_t v_res_755_; lean_object* v_r_756_; 
v_res_755_ = l_BitVec_slt(v_n_752_, v_x_753_, v_y_754_);
lean_dec(v_n_752_);
v_r_756_ = lean_box(v_res_755_);
return v_r_756_;
}
}
LEAN_EXPORT uint8_t l_BitVec_sle(lean_object* v_n_757_, lean_object* v_x_758_, lean_object* v_y_759_){
_start:
{
lean_object* v___x_760_; lean_object* v___x_761_; uint8_t v___x_762_; 
v___x_760_ = l_BitVec_toInt(v_n_757_, v_x_758_);
v___x_761_ = l_BitVec_toInt(v_n_757_, v_y_759_);
v___x_762_ = lean_int_dec_le(v___x_760_, v___x_761_);
lean_dec(v___x_761_);
lean_dec(v___x_760_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sle___boxed(lean_object* v_n_763_, lean_object* v_x_764_, lean_object* v_y_765_){
_start:
{
uint8_t v_res_766_; lean_object* v_r_767_; 
v_res_766_ = l_BitVec_sle(v_n_763_, v_x_764_, v_y_765_);
lean_dec(v_n_763_);
v_r_767_ = lean_box(v_res_766_);
return v_r_767_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cast___redArg(lean_object* v_x_768_){
_start:
{
lean_inc(v_x_768_);
return v_x_768_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cast___redArg___boxed(lean_object* v_x_769_){
_start:
{
lean_object* v_res_770_; 
v_res_770_ = l_BitVec_cast___redArg(v_x_769_);
lean_dec(v_x_769_);
return v_res_770_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cast(lean_object* v_n_771_, lean_object* v_m_772_, lean_object* v_eq_773_, lean_object* v_x_774_){
_start:
{
lean_inc(v_x_774_);
return v_x_774_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cast___boxed(lean_object* v_n_775_, lean_object* v_m_776_, lean_object* v_eq_777_, lean_object* v_x_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l_BitVec_cast(v_n_775_, v_m_776_, v_eq_777_, v_x_778_);
lean_dec(v_x_778_);
lean_dec(v_m_776_);
lean_dec(v_n_775_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractLsb_x27___redArg(lean_object* v_start_780_, lean_object* v_len_781_, lean_object* v_x_782_){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_783_ = lean_nat_shiftr(v_x_782_, v_start_780_);
v___x_784_ = l_BitVec_ofNat(v_len_781_, v___x_783_);
lean_dec(v___x_783_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractLsb_x27___redArg___boxed(lean_object* v_start_785_, lean_object* v_len_786_, lean_object* v_x_787_){
_start:
{
lean_object* v_res_788_; 
v_res_788_ = l_BitVec_extractLsb_x27___redArg(v_start_785_, v_len_786_, v_x_787_);
lean_dec(v_x_787_);
lean_dec(v_len_786_);
lean_dec(v_start_785_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractLsb_x27(lean_object* v_n_789_, lean_object* v_start_790_, lean_object* v_len_791_, lean_object* v_x_792_){
_start:
{
lean_object* v___x_793_; 
v___x_793_ = l_BitVec_extractLsb_x27___redArg(v_start_790_, v_len_791_, v_x_792_);
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractLsb_x27___boxed(lean_object* v_n_794_, lean_object* v_start_795_, lean_object* v_len_796_, lean_object* v_x_797_){
_start:
{
lean_object* v_res_798_; 
v_res_798_ = l_BitVec_extractLsb_x27(v_n_794_, v_start_795_, v_len_796_, v_x_797_);
lean_dec(v_x_797_);
lean_dec(v_len_796_);
lean_dec(v_start_795_);
lean_dec(v_n_794_);
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractLsb___redArg(lean_object* v_hi_799_, lean_object* v_lo_800_, lean_object* v_x_801_){
_start:
{
lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_802_ = lean_nat_sub(v_hi_799_, v_lo_800_);
v___x_803_ = lean_unsigned_to_nat(1u);
v___x_804_ = lean_nat_add(v___x_802_, v___x_803_);
lean_dec(v___x_802_);
v___x_805_ = l_BitVec_extractLsb_x27___redArg(v_lo_800_, v___x_804_, v_x_801_);
lean_dec(v___x_804_);
return v___x_805_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractLsb___redArg___boxed(lean_object* v_hi_806_, lean_object* v_lo_807_, lean_object* v_x_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l_BitVec_extractLsb___redArg(v_hi_806_, v_lo_807_, v_x_808_);
lean_dec(v_x_808_);
lean_dec(v_lo_807_);
lean_dec(v_hi_806_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractLsb(lean_object* v_n_810_, lean_object* v_hi_811_, lean_object* v_lo_812_, lean_object* v_x_813_){
_start:
{
lean_object* v___x_814_; 
v___x_814_ = l_BitVec_extractLsb___redArg(v_hi_811_, v_lo_812_, v_x_813_);
return v___x_814_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractLsb___boxed(lean_object* v_n_815_, lean_object* v_hi_816_, lean_object* v_lo_817_, lean_object* v_x_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_BitVec_extractLsb(v_n_815_, v_hi_816_, v_lo_817_, v_x_818_);
lean_dec(v_x_818_);
lean_dec(v_lo_817_);
lean_dec(v_hi_816_);
lean_dec(v_n_815_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_BitVec_setWidth_x27___redArg(lean_object* v_x_820_){
_start:
{
lean_inc(v_x_820_);
return v_x_820_;
}
}
LEAN_EXPORT lean_object* l_BitVec_setWidth_x27___redArg___boxed(lean_object* v_x_821_){
_start:
{
lean_object* v_res_822_; 
v_res_822_ = l_BitVec_setWidth_x27___redArg(v_x_821_);
lean_dec(v_x_821_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l_BitVec_setWidth_x27(lean_object* v_n_823_, lean_object* v_w_824_, lean_object* v_le_825_, lean_object* v_x_826_){
_start:
{
lean_inc(v_x_826_);
return v_x_826_;
}
}
LEAN_EXPORT lean_object* l_BitVec_setWidth_x27___boxed(lean_object* v_n_827_, lean_object* v_w_828_, lean_object* v_le_829_, lean_object* v_x_830_){
_start:
{
lean_object* v_res_831_; 
v_res_831_ = l_BitVec_setWidth_x27(v_n_827_, v_w_828_, v_le_829_, v_x_830_);
lean_dec(v_x_830_);
lean_dec(v_w_828_);
lean_dec(v_n_827_);
return v_res_831_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeftZeroExtend___redArg(lean_object* v_msbs_832_, lean_object* v_m_833_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = lean_nat_shiftl(v_msbs_832_, v_m_833_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeftZeroExtend___redArg___boxed(lean_object* v_msbs_835_, lean_object* v_m_836_){
_start:
{
lean_object* v_res_837_; 
v_res_837_ = l_BitVec_shiftLeftZeroExtend___redArg(v_msbs_835_, v_m_836_);
lean_dec(v_m_836_);
lean_dec(v_msbs_835_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeftZeroExtend(lean_object* v_w_838_, lean_object* v_msbs_839_, lean_object* v_m_840_){
_start:
{
lean_object* v___x_841_; 
v___x_841_ = lean_nat_shiftl(v_msbs_839_, v_m_840_);
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeftZeroExtend___boxed(lean_object* v_w_842_, lean_object* v_msbs_843_, lean_object* v_m_844_){
_start:
{
lean_object* v_res_845_; 
v_res_845_ = l_BitVec_shiftLeftZeroExtend(v_w_842_, v_msbs_843_, v_m_844_);
lean_dec(v_m_844_);
lean_dec(v_msbs_843_);
lean_dec(v_w_842_);
return v_res_845_;
}
}
LEAN_EXPORT lean_object* l_BitVec_setWidth(lean_object* v_w_846_, lean_object* v_v_847_, lean_object* v_x_848_){
_start:
{
uint8_t v___x_849_; 
v___x_849_ = lean_nat_dec_le(v_w_846_, v_v_847_);
if (v___x_849_ == 0)
{
lean_object* v___x_850_; 
v___x_850_ = l_BitVec_ofNat(v_v_847_, v_x_848_);
return v___x_850_;
}
else
{
lean_inc(v_x_848_);
return v_x_848_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_setWidth___boxed(lean_object* v_w_851_, lean_object* v_v_852_, lean_object* v_x_853_){
_start:
{
lean_object* v_res_854_; 
v_res_854_ = l_BitVec_setWidth(v_w_851_, v_v_852_, v_x_853_);
lean_dec(v_x_853_);
lean_dec(v_v_852_);
lean_dec(v_w_851_);
return v_res_854_;
}
}
LEAN_EXPORT lean_object* l_BitVec_zeroExtend(lean_object* v_w_855_, lean_object* v_v_856_, lean_object* v_x_857_){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = l_BitVec_setWidth(v_w_855_, v_v_856_, v_x_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_BitVec_zeroExtend___boxed(lean_object* v_w_859_, lean_object* v_v_860_, lean_object* v_x_861_){
_start:
{
lean_object* v_res_862_; 
v_res_862_ = l_BitVec_zeroExtend(v_w_859_, v_v_860_, v_x_861_);
lean_dec(v_x_861_);
lean_dec(v_v_860_);
lean_dec(v_w_859_);
return v_res_862_;
}
}
LEAN_EXPORT lean_object* l_BitVec_truncate(lean_object* v_w_863_, lean_object* v_v_864_, lean_object* v_x_865_){
_start:
{
lean_object* v___x_866_; 
v___x_866_ = l_BitVec_setWidth(v_w_863_, v_v_864_, v_x_865_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_BitVec_truncate___boxed(lean_object* v_w_867_, lean_object* v_v_868_, lean_object* v_x_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_BitVec_truncate(v_w_867_, v_v_868_, v_x_869_);
lean_dec(v_x_869_);
lean_dec(v_v_868_);
lean_dec(v_w_867_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l_BitVec_signExtend(lean_object* v_w_871_, lean_object* v_v_872_, lean_object* v_x_873_){
_start:
{
lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_874_ = l_BitVec_toInt(v_w_871_, v_x_873_);
v___x_875_ = l_BitVec_ofInt(v_v_872_, v___x_874_);
lean_dec(v___x_874_);
return v___x_875_;
}
}
LEAN_EXPORT lean_object* l_BitVec_signExtend___boxed(lean_object* v_w_876_, lean_object* v_v_877_, lean_object* v_x_878_){
_start:
{
lean_object* v_res_879_; 
v_res_879_ = l_BitVec_signExtend(v_w_876_, v_v_877_, v_x_878_);
lean_dec(v_v_877_);
lean_dec(v_w_876_);
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l_BitVec_and___redArg(lean_object* v_x_880_, lean_object* v_y_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = lean_nat_land(v_x_880_, v_y_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_BitVec_and___redArg___boxed(lean_object* v_x_883_, lean_object* v_y_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l_BitVec_and___redArg(v_x_883_, v_y_884_);
lean_dec(v_y_884_);
lean_dec(v_x_883_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l_BitVec_and(lean_object* v_n_886_, lean_object* v_x_887_, lean_object* v_y_888_){
_start:
{
lean_object* v___x_889_; 
v___x_889_ = lean_nat_land(v_x_887_, v_y_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l_BitVec_and___boxed(lean_object* v_n_890_, lean_object* v_x_891_, lean_object* v_y_892_){
_start:
{
lean_object* v_res_893_; 
v_res_893_ = l_BitVec_and(v_n_890_, v_x_891_, v_y_892_);
lean_dec(v_y_892_);
lean_dec(v_x_891_);
lean_dec(v_n_890_);
return v_res_893_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instAndOp(lean_object* v_w_894_){
_start:
{
lean_object* v___x_895_; 
v___x_895_ = lean_alloc_closure((void*)(l_BitVec_and___boxed), 3, 1);
lean_closure_set(v___x_895_, 0, v_w_894_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_BitVec_or___redArg(lean_object* v_x_896_, lean_object* v_y_897_){
_start:
{
lean_object* v___x_898_; 
v___x_898_ = lean_nat_lor(v_x_896_, v_y_897_);
return v___x_898_;
}
}
LEAN_EXPORT lean_object* l_BitVec_or___redArg___boxed(lean_object* v_x_899_, lean_object* v_y_900_){
_start:
{
lean_object* v_res_901_; 
v_res_901_ = l_BitVec_or___redArg(v_x_899_, v_y_900_);
lean_dec(v_y_900_);
lean_dec(v_x_899_);
return v_res_901_;
}
}
LEAN_EXPORT lean_object* l_BitVec_or(lean_object* v_n_902_, lean_object* v_x_903_, lean_object* v_y_904_){
_start:
{
lean_object* v___x_905_; 
v___x_905_ = lean_nat_lor(v_x_903_, v_y_904_);
return v___x_905_;
}
}
LEAN_EXPORT lean_object* l_BitVec_or___boxed(lean_object* v_n_906_, lean_object* v_x_907_, lean_object* v_y_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l_BitVec_or(v_n_906_, v_x_907_, v_y_908_);
lean_dec(v_y_908_);
lean_dec(v_x_907_);
lean_dec(v_n_906_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instOrOp(lean_object* v_w_910_){
_start:
{
lean_object* v___x_911_; 
v___x_911_ = lean_alloc_closure((void*)(l_BitVec_or___boxed), 3, 1);
lean_closure_set(v___x_911_, 0, v_w_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_BitVec_xor___redArg(lean_object* v_x_912_, lean_object* v_y_913_){
_start:
{
lean_object* v___x_914_; 
v___x_914_ = lean_nat_lxor(v_x_912_, v_y_913_);
return v___x_914_;
}
}
LEAN_EXPORT lean_object* l_BitVec_xor___redArg___boxed(lean_object* v_x_915_, lean_object* v_y_916_){
_start:
{
lean_object* v_res_917_; 
v_res_917_ = l_BitVec_xor___redArg(v_x_915_, v_y_916_);
lean_dec(v_y_916_);
lean_dec(v_x_915_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l_BitVec_xor(lean_object* v_n_918_, lean_object* v_x_919_, lean_object* v_y_920_){
_start:
{
lean_object* v___x_921_; 
v___x_921_ = lean_nat_lxor(v_x_919_, v_y_920_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_BitVec_xor___boxed(lean_object* v_n_922_, lean_object* v_x_923_, lean_object* v_y_924_){
_start:
{
lean_object* v_res_925_; 
v_res_925_ = l_BitVec_xor(v_n_922_, v_x_923_, v_y_924_);
lean_dec(v_y_924_);
lean_dec(v_x_923_);
lean_dec(v_n_922_);
return v_res_925_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instXorOp(lean_object* v_w_926_){
_start:
{
lean_object* v___x_927_; 
v___x_927_ = lean_alloc_closure((void*)(l_BitVec_xor___boxed), 3, 1);
lean_closure_set(v___x_927_, 0, v_w_926_);
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l_BitVec_not(lean_object* v_n_928_, lean_object* v_x_929_){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; 
v___x_930_ = l_BitVec_allOnes(v_n_928_);
v___x_931_ = lean_nat_lxor(v___x_930_, v_x_929_);
lean_dec(v___x_930_);
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l_BitVec_not___boxed(lean_object* v_n_932_, lean_object* v_x_933_){
_start:
{
lean_object* v_res_934_; 
v_res_934_ = l_BitVec_not(v_n_932_, v_x_933_);
lean_dec(v_x_933_);
lean_dec(v_n_932_);
return v_res_934_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instComplement(lean_object* v_w_935_){
_start:
{
lean_object* v___x_936_; 
v___x_936_ = lean_alloc_closure((void*)(l_BitVec_not___boxed), 2, 1);
lean_closure_set(v___x_936_, 0, v_w_935_);
return v___x_936_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeft(lean_object* v_n_937_, lean_object* v_x_938_, lean_object* v_s_939_){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; 
v___x_940_ = lean_nat_shiftl(v_x_938_, v_s_939_);
v___x_941_ = l_BitVec_ofNat(v_n_937_, v___x_940_);
lean_dec(v___x_940_);
return v___x_941_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeft___boxed(lean_object* v_n_942_, lean_object* v_x_943_, lean_object* v_s_944_){
_start:
{
lean_object* v_res_945_; 
v_res_945_ = l_BitVec_shiftLeft(v_n_942_, v_x_943_, v_s_944_);
lean_dec(v_s_944_);
lean_dec(v_x_943_);
lean_dec(v_n_942_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeftNat(lean_object* v_w_946_){
_start:
{
lean_object* v___x_947_; 
v___x_947_ = lean_alloc_closure((void*)(l_BitVec_shiftLeft___boxed), 3, 1);
lean_closure_set(v___x_947_, 0, v_w_946_);
return v___x_947_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRight___redArg(lean_object* v_x_948_, lean_object* v_s_949_){
_start:
{
lean_object* v___x_950_; 
v___x_950_ = lean_nat_shiftr(v_x_948_, v_s_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRight___redArg___boxed(lean_object* v_x_951_, lean_object* v_s_952_){
_start:
{
lean_object* v_res_953_; 
v_res_953_ = l_BitVec_ushiftRight___redArg(v_x_951_, v_s_952_);
lean_dec(v_s_952_);
lean_dec(v_x_951_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRight(lean_object* v_n_954_, lean_object* v_x_955_, lean_object* v_s_956_){
_start:
{
lean_object* v___x_957_; 
v___x_957_ = lean_nat_shiftr(v_x_955_, v_s_956_);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRight___boxed(lean_object* v_n_958_, lean_object* v_x_959_, lean_object* v_s_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l_BitVec_ushiftRight(v_n_958_, v_x_959_, v_s_960_);
lean_dec(v_s_960_);
lean_dec(v_x_959_);
lean_dec(v_n_958_);
return v_res_961_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHShiftRightNat(lean_object* v_w_962_){
_start:
{
lean_object* v___x_963_; 
v___x_963_ = lean_alloc_closure((void*)(l_BitVec_ushiftRight___boxed), 3, 1);
lean_closure_set(v___x_963_, 0, v_w_962_);
return v___x_963_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRight(lean_object* v_n_964_, lean_object* v_x_965_, lean_object* v_s_966_){
_start:
{
lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_967_ = l_BitVec_toInt(v_n_964_, v_x_965_);
v___x_968_ = l_Int_shiftRight(v___x_967_, v_s_966_);
lean_dec(v___x_967_);
v___x_969_ = l_BitVec_ofInt(v_n_964_, v___x_968_);
lean_dec(v___x_968_);
return v___x_969_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRight___boxed(lean_object* v_n_970_, lean_object* v_x_971_, lean_object* v_s_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l_BitVec_sshiftRight(v_n_970_, v_x_971_, v_s_972_);
lean_dec(v_s_972_);
lean_dec(v_n_970_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeft___redArg___lam__0(lean_object* v_m_974_, lean_object* v_x_975_, lean_object* v_y_976_){
_start:
{
lean_object* v___x_977_; 
v___x_977_ = l_BitVec_shiftLeft(v_m_974_, v_x_975_, v_y_976_);
return v___x_977_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeft___redArg___lam__0___boxed(lean_object* v_m_978_, lean_object* v_x_979_, lean_object* v_y_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l_BitVec_instHShiftLeft___redArg___lam__0(v_m_978_, v_x_979_, v_y_980_);
lean_dec(v_y_980_);
lean_dec(v_x_979_);
lean_dec(v_m_978_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeft___redArg(lean_object* v_m_982_){
_start:
{
lean_object* v___f_983_; 
v___f_983_ = lean_alloc_closure((void*)(l_BitVec_instHShiftLeft___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_983_, 0, v_m_982_);
return v___f_983_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeft(lean_object* v_m_984_, lean_object* v_n_985_){
_start:
{
lean_object* v___f_986_; 
v___f_986_ = lean_alloc_closure((void*)(l_BitVec_instHShiftLeft___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_986_, 0, v_m_984_);
return v___f_986_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHShiftLeft___boxed(lean_object* v_m_987_, lean_object* v_n_988_){
_start:
{
lean_object* v_res_989_; 
v_res_989_ = l_BitVec_instHShiftLeft(v_m_987_, v_n_988_);
lean_dec(v_n_988_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHShiftRight___redArg(){
_start:
{
lean_object* v___f_992_; 
v___f_992_ = ((lean_object*)(l_BitVec_instHShiftRight___redArg___closed__0));
return v___f_992_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHShiftRight___redArg___boxed(lean_object* v___dummy_993_){
_start:
{
lean_object* v_res_994_; 
v_res_994_ = l_BitVec_instHShiftRight___redArg();
return v_res_994_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHShiftRight(lean_object* v_m_995_, lean_object* v_n_996_){
_start:
{
lean_object* v___f_997_; 
v___f_997_ = ((lean_object*)(l_BitVec_instHShiftRight___redArg___closed__0));
return v___f_997_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHShiftRight___boxed(lean_object* v_m_998_, lean_object* v_n_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l_BitVec_instHShiftRight(v_m_998_, v_n_999_);
lean_dec(v_n_999_);
lean_dec(v_m_998_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRight_x27___redArg(lean_object* v_n_1001_, lean_object* v_a_1002_, lean_object* v_s_1003_){
_start:
{
lean_object* v___x_1004_; 
v___x_1004_ = l_BitVec_sshiftRight(v_n_1001_, v_a_1002_, v_s_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRight_x27___redArg___boxed(lean_object* v_n_1005_, lean_object* v_a_1006_, lean_object* v_s_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_BitVec_sshiftRight_x27___redArg(v_n_1005_, v_a_1006_, v_s_1007_);
lean_dec(v_s_1007_);
lean_dec(v_n_1005_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRight_x27(lean_object* v_n_1009_, lean_object* v_m_1010_, lean_object* v_a_1011_, lean_object* v_s_1012_){
_start:
{
lean_object* v___x_1013_; 
v___x_1013_ = l_BitVec_sshiftRight(v_n_1009_, v_a_1011_, v_s_1012_);
return v___x_1013_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRight_x27___boxed(lean_object* v_n_1014_, lean_object* v_m_1015_, lean_object* v_a_1016_, lean_object* v_s_1017_){
_start:
{
lean_object* v_res_1018_; 
v_res_1018_ = l_BitVec_sshiftRight_x27(v_n_1014_, v_m_1015_, v_a_1016_, v_s_1017_);
lean_dec(v_s_1017_);
lean_dec(v_m_1015_);
lean_dec(v_n_1014_);
return v_res_1018_;
}
}
LEAN_EXPORT lean_object* l_BitVec_rotateLeftAux(lean_object* v_w_1019_, lean_object* v_x_1020_, lean_object* v_n_1021_){
_start:
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1022_ = l_BitVec_shiftLeft(v_w_1019_, v_x_1020_, v_n_1021_);
v___x_1023_ = lean_nat_sub(v_w_1019_, v_n_1021_);
v___x_1024_ = lean_nat_shiftr(v_x_1020_, v___x_1023_);
lean_dec(v___x_1023_);
v___x_1025_ = lean_nat_lor(v___x_1022_, v___x_1024_);
lean_dec(v___x_1024_);
lean_dec(v___x_1022_);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l_BitVec_rotateLeftAux___boxed(lean_object* v_w_1026_, lean_object* v_x_1027_, lean_object* v_n_1028_){
_start:
{
lean_object* v_res_1029_; 
v_res_1029_ = l_BitVec_rotateLeftAux(v_w_1026_, v_x_1027_, v_n_1028_);
lean_dec(v_n_1028_);
lean_dec(v_x_1027_);
lean_dec(v_w_1026_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_BitVec_rotateLeft(lean_object* v_w_1030_, lean_object* v_x_1031_, lean_object* v_n_1032_){
_start:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1033_ = lean_nat_mod(v_n_1032_, v_w_1030_);
v___x_1034_ = l_BitVec_rotateLeftAux(v_w_1030_, v_x_1031_, v___x_1033_);
lean_dec(v___x_1033_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_BitVec_rotateLeft___boxed(lean_object* v_w_1035_, lean_object* v_x_1036_, lean_object* v_n_1037_){
_start:
{
lean_object* v_res_1038_; 
v_res_1038_ = l_BitVec_rotateLeft(v_w_1035_, v_x_1036_, v_n_1037_);
lean_dec(v_n_1037_);
lean_dec(v_x_1036_);
lean_dec(v_w_1035_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l_BitVec_rotateRightAux(lean_object* v_w_1039_, lean_object* v_x_1040_, lean_object* v_n_1041_){
_start:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1042_ = lean_nat_shiftr(v_x_1040_, v_n_1041_);
v___x_1043_ = lean_nat_sub(v_w_1039_, v_n_1041_);
v___x_1044_ = l_BitVec_shiftLeft(v_w_1039_, v_x_1040_, v___x_1043_);
lean_dec(v___x_1043_);
v___x_1045_ = lean_nat_lor(v___x_1042_, v___x_1044_);
lean_dec(v___x_1044_);
lean_dec(v___x_1042_);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l_BitVec_rotateRightAux___boxed(lean_object* v_w_1046_, lean_object* v_x_1047_, lean_object* v_n_1048_){
_start:
{
lean_object* v_res_1049_; 
v_res_1049_ = l_BitVec_rotateRightAux(v_w_1046_, v_x_1047_, v_n_1048_);
lean_dec(v_n_1048_);
lean_dec(v_x_1047_);
lean_dec(v_w_1046_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l_BitVec_rotateRight(lean_object* v_w_1050_, lean_object* v_x_1051_, lean_object* v_n_1052_){
_start:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; 
v___x_1053_ = lean_nat_mod(v_n_1052_, v_w_1050_);
v___x_1054_ = l_BitVec_rotateRightAux(v_w_1050_, v_x_1051_, v___x_1053_);
lean_dec(v___x_1053_);
return v___x_1054_;
}
}
LEAN_EXPORT lean_object* l_BitVec_rotateRight___boxed(lean_object* v_w_1055_, lean_object* v_x_1056_, lean_object* v_n_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l_BitVec_rotateRight(v_w_1055_, v_x_1056_, v_n_1057_);
lean_dec(v_n_1057_);
lean_dec(v_x_1056_);
lean_dec(v_w_1055_);
return v_res_1058_;
}
}
LEAN_EXPORT lean_object* l_BitVec_append___redArg(lean_object* v_m_1059_, lean_object* v_msbs_1060_, lean_object* v_lsbs_1061_){
_start:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1062_ = lean_nat_shiftl(v_msbs_1060_, v_m_1059_);
v___x_1063_ = lean_nat_lor(v___x_1062_, v_lsbs_1061_);
lean_dec(v___x_1062_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l_BitVec_append___redArg___boxed(lean_object* v_m_1064_, lean_object* v_msbs_1065_, lean_object* v_lsbs_1066_){
_start:
{
lean_object* v_res_1067_; 
v_res_1067_ = l_BitVec_append___redArg(v_m_1064_, v_msbs_1065_, v_lsbs_1066_);
lean_dec(v_lsbs_1066_);
lean_dec(v_msbs_1065_);
lean_dec(v_m_1064_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_BitVec_append(lean_object* v_n_1068_, lean_object* v_m_1069_, lean_object* v_msbs_1070_, lean_object* v_lsbs_1071_){
_start:
{
lean_object* v___x_1072_; 
v___x_1072_ = l_BitVec_append___redArg(v_m_1069_, v_msbs_1070_, v_lsbs_1071_);
return v___x_1072_;
}
}
LEAN_EXPORT lean_object* l_BitVec_append___boxed(lean_object* v_n_1073_, lean_object* v_m_1074_, lean_object* v_msbs_1075_, lean_object* v_lsbs_1076_){
_start:
{
lean_object* v_res_1077_; 
v_res_1077_ = l_BitVec_append(v_n_1073_, v_m_1074_, v_msbs_1075_, v_lsbs_1076_);
lean_dec(v_lsbs_1076_);
lean_dec(v_msbs_1075_);
lean_dec(v_m_1074_);
lean_dec(v_n_1073_);
return v_res_1077_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHAppendHAddNat(lean_object* v_w_1078_, lean_object* v_v_1079_){
_start:
{
lean_object* v___x_1080_; 
v___x_1080_ = lean_alloc_closure((void*)(l_BitVec_append___boxed), 4, 2);
lean_closure_set(v___x_1080_, 0, v_w_1078_);
lean_closure_set(v___x_1080_, 1, v_v_1079_);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_BitVec_replicate(lean_object* v_w_1081_, lean_object* v_x_1082_, lean_object* v_x_1083_){
_start:
{
lean_object* v_zero_1084_; uint8_t v_isZero_1085_; 
v_zero_1084_ = lean_unsigned_to_nat(0u);
v_isZero_1085_ = lean_nat_dec_eq(v_x_1082_, v_zero_1084_);
if (v_isZero_1085_ == 1)
{
lean_object* v___x_1086_; 
v___x_1086_ = lean_obj_once(&l_BitVec_nil___closed__0, &l_BitVec_nil___closed__0_once, _init_l_BitVec_nil___closed__0);
return v___x_1086_;
}
else
{
lean_object* v_one_1087_; lean_object* v_n_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
v_one_1087_ = lean_unsigned_to_nat(1u);
v_n_1088_ = lean_nat_sub(v_x_1082_, v_one_1087_);
v___x_1089_ = lean_nat_mul(v_w_1081_, v_n_1088_);
v___x_1090_ = l_BitVec_replicate(v_w_1081_, v_n_1088_, v_x_1083_);
lean_dec(v_n_1088_);
v___x_1091_ = l_BitVec_append___redArg(v___x_1089_, v_x_1083_, v___x_1090_);
lean_dec(v___x_1090_);
lean_dec(v___x_1089_);
return v___x_1091_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_replicate___boxed(lean_object* v_w_1092_, lean_object* v_x_1093_, lean_object* v_x_1094_){
_start:
{
lean_object* v_res_1095_; 
v_res_1095_ = l_BitVec_replicate(v_w_1092_, v_x_1093_, v_x_1094_);
lean_dec(v_x_1094_);
lean_dec(v_x_1093_);
lean_dec(v_w_1092_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_BitVec_concat___redArg(lean_object* v_msbs_1096_, uint8_t v_lsb_1097_){
_start:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1098_ = lean_unsigned_to_nat(1u);
v___x_1099_ = l_BitVec_ofBool(v_lsb_1097_);
v___x_1100_ = l_BitVec_append___redArg(v___x_1098_, v_msbs_1096_, v___x_1099_);
lean_dec(v___x_1099_);
return v___x_1100_;
}
}
LEAN_EXPORT lean_object* l_BitVec_concat___redArg___boxed(lean_object* v_msbs_1101_, lean_object* v_lsb_1102_){
_start:
{
uint8_t v_lsb_boxed_1103_; lean_object* v_res_1104_; 
v_lsb_boxed_1103_ = lean_unbox(v_lsb_1102_);
v_res_1104_ = l_BitVec_concat___redArg(v_msbs_1101_, v_lsb_boxed_1103_);
lean_dec(v_msbs_1101_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l_BitVec_concat(lean_object* v_n_1105_, lean_object* v_msbs_1106_, uint8_t v_lsb_1107_){
_start:
{
lean_object* v___x_1108_; 
v___x_1108_ = l_BitVec_concat___redArg(v_msbs_1106_, v_lsb_1107_);
return v___x_1108_;
}
}
LEAN_EXPORT lean_object* l_BitVec_concat___boxed(lean_object* v_n_1109_, lean_object* v_msbs_1110_, lean_object* v_lsb_1111_){
_start:
{
uint8_t v_lsb_boxed_1112_; lean_object* v_res_1113_; 
v_lsb_boxed_1112_ = lean_unbox(v_lsb_1111_);
v_res_1113_ = l_BitVec_concat(v_n_1109_, v_msbs_1110_, v_lsb_boxed_1112_);
lean_dec(v_msbs_1110_);
lean_dec(v_n_1109_);
return v_res_1113_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftConcat(lean_object* v_n_1114_, lean_object* v_x_1115_, uint8_t v_b_1116_){
_start:
{
lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1117_ = lean_unsigned_to_nat(1u);
v___x_1118_ = lean_nat_add(v_n_1114_, v___x_1117_);
v___x_1119_ = l_BitVec_concat___redArg(v_x_1115_, v_b_1116_);
v___x_1120_ = l_BitVec_setWidth(v___x_1118_, v_n_1114_, v___x_1119_);
lean_dec(v___x_1119_);
lean_dec(v___x_1118_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftConcat___boxed(lean_object* v_n_1121_, lean_object* v_x_1122_, lean_object* v_b_1123_){
_start:
{
uint8_t v_b_boxed_1124_; lean_object* v_res_1125_; 
v_b_boxed_1124_ = lean_unbox(v_b_1123_);
v_res_1125_ = l_BitVec_shiftConcat(v_n_1121_, v_x_1122_, v_b_boxed_1124_);
lean_dec(v_x_1122_);
lean_dec(v_n_1121_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cons(lean_object* v_n_1126_, uint8_t v_msb_1127_, lean_object* v_lsbs_1128_){
_start:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1129_ = l_BitVec_ofBool(v_msb_1127_);
v___x_1130_ = l_BitVec_append___redArg(v_n_1126_, v___x_1129_, v_lsbs_1128_);
lean_dec(v___x_1129_);
return v___x_1130_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cons___boxed(lean_object* v_n_1131_, lean_object* v_msb_1132_, lean_object* v_lsbs_1133_){
_start:
{
uint8_t v_msb_boxed_1134_; lean_object* v_res_1135_; 
v_msb_boxed_1134_ = lean_unbox(v_msb_1132_);
v_res_1135_ = l_BitVec_cons(v_n_1131_, v_msb_boxed_1134_, v_lsbs_1133_);
lean_dec(v_lsbs_1133_);
lean_dec(v_n_1131_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_BitVec_twoPow(lean_object* v_w_1136_, lean_object* v_i_1137_){
_start:
{
lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; 
v___x_1138_ = lean_unsigned_to_nat(1u);
v___x_1139_ = l_BitVec_ofNat(v_w_1136_, v___x_1138_);
v___x_1140_ = l_BitVec_shiftLeft(v_w_1136_, v___x_1139_, v_i_1137_);
lean_dec(v___x_1139_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_BitVec_twoPow___boxed(lean_object* v_w_1141_, lean_object* v_i_1142_){
_start:
{
lean_object* v_res_1143_; 
v_res_1143_ = l_BitVec_twoPow(v_w_1141_, v_i_1142_);
lean_dec(v_i_1142_);
lean_dec(v_w_1141_);
return v_res_1143_;
}
}
LEAN_EXPORT lean_object* l_BitVec_intMin(lean_object* v_w_1144_){
_start:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; 
v___x_1145_ = lean_unsigned_to_nat(1u);
v___x_1146_ = lean_nat_sub(v_w_1144_, v___x_1145_);
v___x_1147_ = l_BitVec_twoPow(v_w_1144_, v___x_1146_);
lean_dec(v___x_1146_);
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l_BitVec_intMin___boxed(lean_object* v_w_1148_){
_start:
{
lean_object* v_res_1149_; 
v_res_1149_ = l_BitVec_intMin(v_w_1148_);
lean_dec(v_w_1148_);
return v_res_1149_;
}
}
LEAN_EXPORT lean_object* l_BitVec_intMax(lean_object* v_w_1150_){
_start:
{
lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1151_ = lean_unsigned_to_nat(1u);
v___x_1152_ = lean_nat_sub(v_w_1150_, v___x_1151_);
v___x_1153_ = l_BitVec_twoPow(v_w_1150_, v___x_1152_);
lean_dec(v___x_1152_);
v___x_1154_ = l_BitVec_ofNat(v_w_1150_, v___x_1151_);
v___x_1155_ = l_BitVec_sub(v_w_1150_, v___x_1153_, v___x_1154_);
lean_dec(v___x_1154_);
lean_dec(v___x_1153_);
return v___x_1155_;
}
}
LEAN_EXPORT lean_object* l_BitVec_intMax___boxed(lean_object* v_w_1156_){
_start:
{
lean_object* v_res_1157_; 
v_res_1157_ = l_BitVec_intMax(v_w_1156_);
lean_dec(v_w_1156_);
return v_res_1157_;
}
}
LEAN_EXPORT uint64_t l_BitVec_hash(lean_object* v_n_1158_, lean_object* v_bv_1159_){
_start:
{
lean_object* v___x_1160_; uint8_t v___x_1161_; 
v___x_1160_ = lean_unsigned_to_nat(64u);
v___x_1161_ = lean_nat_dec_le(v_n_1158_, v___x_1160_);
if (v___x_1161_ == 0)
{
uint64_t v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; uint64_t v___x_1166_; uint64_t v___x_1167_; 
v___x_1162_ = lean_uint64_of_nat(v_bv_1159_);
v___x_1163_ = lean_nat_sub(v_n_1158_, v___x_1160_);
v___x_1164_ = lean_nat_shiftr(v_bv_1159_, v___x_1160_);
v___x_1165_ = l_BitVec_setWidth(v_n_1158_, v___x_1163_, v___x_1164_);
lean_dec(v___x_1164_);
v___x_1166_ = l_BitVec_hash(v___x_1163_, v___x_1165_);
lean_dec(v___x_1165_);
lean_dec(v___x_1163_);
v___x_1167_ = lean_uint64_mix_hash(v___x_1162_, v___x_1166_);
return v___x_1167_;
}
else
{
uint64_t v___x_1168_; 
v___x_1168_ = lean_uint64_of_nat(v_bv_1159_);
return v___x_1168_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_hash___boxed(lean_object* v_n_1169_, lean_object* v_bv_1170_){
_start:
{
uint64_t v_res_1171_; lean_object* v_r_1172_; 
v_res_1171_ = l_BitVec_hash(v_n_1169_, v_bv_1170_);
lean_dec(v_bv_1170_);
lean_dec(v_n_1169_);
v_r_1172_ = lean_box_uint64(v_res_1171_);
return v_r_1172_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instHashable(lean_object* v_n_1173_){
_start:
{
lean_object* v___x_1174_; 
v___x_1174_ = lean_alloc_closure((void*)(l_BitVec_hash___boxed), 2, 1);
lean_closure_set(v___x_1174_, 0, v_n_1173_);
return v___x_1174_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ofBoolListBE(lean_object* v_x_1175_){
_start:
{
if (lean_obj_tag(v_x_1175_) == 0)
{
lean_object* v___x_1176_; 
v___x_1176_ = lean_obj_once(&l_BitVec_nil___closed__0, &l_BitVec_nil___closed__0_once, _init_l_BitVec_nil___closed__0);
return v___x_1176_;
}
else
{
lean_object* v_head_1177_; lean_object* v_tail_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; uint8_t v___x_1181_; lean_object* v___x_1182_; 
v_head_1177_ = lean_ctor_get(v_x_1175_, 0);
v_tail_1178_ = lean_ctor_get(v_x_1175_, 1);
v___x_1179_ = l_List_lengthTR___redArg(v_tail_1178_);
v___x_1180_ = l_BitVec_ofBoolListBE(v_tail_1178_);
v___x_1181_ = lean_unbox(v_head_1177_);
v___x_1182_ = l_BitVec_cons(v___x_1179_, v___x_1181_, v___x_1180_);
lean_dec(v___x_1180_);
lean_dec(v___x_1179_);
return v___x_1182_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_ofBoolListBE___boxed(lean_object* v_x_1183_){
_start:
{
lean_object* v_res_1184_; 
v_res_1184_ = l_BitVec_ofBoolListBE(v_x_1183_);
lean_dec(v_x_1183_);
return v_res_1184_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ofBoolListLE(lean_object* v_x_1185_){
_start:
{
if (lean_obj_tag(v_x_1185_) == 0)
{
lean_object* v___x_1186_; 
v___x_1186_ = lean_obj_once(&l_BitVec_nil___closed__0, &l_BitVec_nil___closed__0_once, _init_l_BitVec_nil___closed__0);
return v___x_1186_;
}
else
{
lean_object* v_head_1187_; lean_object* v_tail_1188_; lean_object* v___x_1189_; uint8_t v___x_1190_; lean_object* v___x_1191_; 
v_head_1187_ = lean_ctor_get(v_x_1185_, 0);
v_tail_1188_ = lean_ctor_get(v_x_1185_, 1);
v___x_1189_ = l_BitVec_ofBoolListLE(v_tail_1188_);
v___x_1190_ = lean_unbox(v_head_1187_);
v___x_1191_ = l_BitVec_concat___redArg(v___x_1189_, v___x_1190_);
lean_dec(v___x_1189_);
return v___x_1191_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_ofBoolListLE___boxed(lean_object* v_x_1192_){
_start:
{
lean_object* v_res_1193_; 
v_res_1193_ = l_BitVec_ofBoolListLE(v_x_1192_);
lean_dec(v_x_1192_);
return v_res_1193_;
}
}
LEAN_EXPORT uint8_t l_BitVec_uaddOverflow(lean_object* v_w_1194_, lean_object* v_x_1195_, lean_object* v_y_1196_){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; uint8_t v___x_1200_; 
v___x_1197_ = lean_unsigned_to_nat(2u);
v___x_1198_ = lean_nat_pow(v___x_1197_, v_w_1194_);
v___x_1199_ = lean_nat_add(v_x_1195_, v_y_1196_);
v___x_1200_ = lean_nat_dec_le(v___x_1198_, v___x_1199_);
lean_dec(v___x_1199_);
lean_dec(v___x_1198_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_BitVec_uaddOverflow___boxed(lean_object* v_w_1201_, lean_object* v_x_1202_, lean_object* v_y_1203_){
_start:
{
uint8_t v_res_1204_; lean_object* v_r_1205_; 
v_res_1204_ = l_BitVec_uaddOverflow(v_w_1201_, v_x_1202_, v_y_1203_);
lean_dec(v_y_1203_);
lean_dec(v_x_1202_);
lean_dec(v_w_1201_);
v_r_1205_ = lean_box(v_res_1204_);
return v_r_1205_;
}
}
static lean_object* _init_l_BitVec_saddOverflow___closed__0(void){
_start:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; 
v___x_1206_ = lean_unsigned_to_nat(2u);
v___x_1207_ = lean_nat_to_int(v___x_1206_);
return v___x_1207_;
}
}
LEAN_EXPORT uint8_t l_BitVec_saddOverflow(lean_object* v_w_1208_, lean_object* v_x_1209_, lean_object* v_y_1210_){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; uint8_t v___x_1218_; 
v___x_1211_ = lean_obj_once(&l_BitVec_saddOverflow___closed__0, &l_BitVec_saddOverflow___closed__0_once, _init_l_BitVec_saddOverflow___closed__0);
v___x_1212_ = lean_unsigned_to_nat(1u);
v___x_1213_ = lean_nat_sub(v_w_1208_, v___x_1212_);
v___x_1214_ = l_Int_pow(v___x_1211_, v___x_1213_);
lean_dec(v___x_1213_);
v___x_1215_ = l_BitVec_toInt(v_w_1208_, v_x_1209_);
v___x_1216_ = l_BitVec_toInt(v_w_1208_, v_y_1210_);
v___x_1217_ = lean_int_add(v___x_1215_, v___x_1216_);
lean_dec(v___x_1216_);
lean_dec(v___x_1215_);
v___x_1218_ = lean_int_dec_le(v___x_1214_, v___x_1217_);
if (v___x_1218_ == 0)
{
lean_object* v___x_1219_; uint8_t v___x_1220_; 
v___x_1219_ = lean_int_neg(v___x_1214_);
lean_dec(v___x_1214_);
v___x_1220_ = lean_int_dec_lt(v___x_1217_, v___x_1219_);
lean_dec(v___x_1219_);
lean_dec(v___x_1217_);
return v___x_1220_;
}
else
{
lean_dec(v___x_1217_);
lean_dec(v___x_1214_);
return v___x_1218_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_saddOverflow___boxed(lean_object* v_w_1221_, lean_object* v_x_1222_, lean_object* v_y_1223_){
_start:
{
uint8_t v_res_1224_; lean_object* v_r_1225_; 
v_res_1224_ = l_BitVec_saddOverflow(v_w_1221_, v_x_1222_, v_y_1223_);
lean_dec(v_w_1221_);
v_r_1225_ = lean_box(v_res_1224_);
return v_r_1225_;
}
}
LEAN_EXPORT uint8_t l_BitVec_usubOverflow___redArg(lean_object* v_x_1226_, lean_object* v_y_1227_){
_start:
{
uint8_t v___x_1228_; 
v___x_1228_ = lean_nat_dec_lt(v_x_1226_, v_y_1227_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l_BitVec_usubOverflow___redArg___boxed(lean_object* v_x_1229_, lean_object* v_y_1230_){
_start:
{
uint8_t v_res_1231_; lean_object* v_r_1232_; 
v_res_1231_ = l_BitVec_usubOverflow___redArg(v_x_1229_, v_y_1230_);
lean_dec(v_y_1230_);
lean_dec(v_x_1229_);
v_r_1232_ = lean_box(v_res_1231_);
return v_r_1232_;
}
}
LEAN_EXPORT uint8_t l_BitVec_usubOverflow(lean_object* v_w_1233_, lean_object* v_x_1234_, lean_object* v_y_1235_){
_start:
{
uint8_t v___x_1236_; 
v___x_1236_ = lean_nat_dec_lt(v_x_1234_, v_y_1235_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l_BitVec_usubOverflow___boxed(lean_object* v_w_1237_, lean_object* v_x_1238_, lean_object* v_y_1239_){
_start:
{
uint8_t v_res_1240_; lean_object* v_r_1241_; 
v_res_1240_ = l_BitVec_usubOverflow(v_w_1237_, v_x_1238_, v_y_1239_);
lean_dec(v_y_1239_);
lean_dec(v_x_1238_);
lean_dec(v_w_1237_);
v_r_1241_ = lean_box(v_res_1240_);
return v_r_1241_;
}
}
LEAN_EXPORT uint8_t l_BitVec_ssubOverflow(lean_object* v_w_1242_, lean_object* v_x_1243_, lean_object* v_y_1244_){
_start:
{
lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; 
v___x_1245_ = lean_obj_once(&l_BitVec_saddOverflow___closed__0, &l_BitVec_saddOverflow___closed__0_once, _init_l_BitVec_saddOverflow___closed__0);
v___x_1246_ = lean_unsigned_to_nat(1u);
v___x_1247_ = lean_nat_sub(v_w_1242_, v___x_1246_);
v___x_1248_ = l_Int_pow(v___x_1245_, v___x_1247_);
lean_dec(v___x_1247_);
v___x_1249_ = l_BitVec_toInt(v_w_1242_, v_x_1243_);
v___x_1250_ = l_BitVec_toInt(v_w_1242_, v_y_1244_);
v___x_1251_ = lean_int_sub(v___x_1249_, v___x_1250_);
lean_dec(v___x_1250_);
lean_dec(v___x_1249_);
v___x_1252_ = lean_int_dec_le(v___x_1248_, v___x_1251_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1253_; uint8_t v___x_1254_; 
v___x_1253_ = lean_int_neg(v___x_1248_);
lean_dec(v___x_1248_);
v___x_1254_ = lean_int_dec_lt(v___x_1251_, v___x_1253_);
lean_dec(v___x_1253_);
lean_dec(v___x_1251_);
return v___x_1254_;
}
else
{
lean_dec(v___x_1251_);
lean_dec(v___x_1248_);
return v___x_1252_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_ssubOverflow___boxed(lean_object* v_w_1255_, lean_object* v_x_1256_, lean_object* v_y_1257_){
_start:
{
uint8_t v_res_1258_; lean_object* v_r_1259_; 
v_res_1258_ = l_BitVec_ssubOverflow(v_w_1255_, v_x_1256_, v_y_1257_);
lean_dec(v_w_1255_);
v_r_1259_ = lean_box(v_res_1258_);
return v_r_1259_;
}
}
LEAN_EXPORT uint8_t l_BitVec_negOverflow(lean_object* v_w_1260_, lean_object* v_x_1261_){
_start:
{
lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; uint8_t v___x_1268_; 
v___x_1262_ = l_BitVec_toInt(v_w_1260_, v_x_1261_);
v___x_1263_ = lean_obj_once(&l_BitVec_saddOverflow___closed__0, &l_BitVec_saddOverflow___closed__0_once, _init_l_BitVec_saddOverflow___closed__0);
v___x_1264_ = lean_unsigned_to_nat(1u);
v___x_1265_ = lean_nat_sub(v_w_1260_, v___x_1264_);
v___x_1266_ = l_Int_pow(v___x_1263_, v___x_1265_);
lean_dec(v___x_1265_);
v___x_1267_ = lean_int_neg(v___x_1266_);
lean_dec(v___x_1266_);
v___x_1268_ = lean_int_dec_eq(v___x_1262_, v___x_1267_);
lean_dec(v___x_1267_);
lean_dec(v___x_1262_);
return v___x_1268_;
}
}
LEAN_EXPORT lean_object* l_BitVec_negOverflow___boxed(lean_object* v_w_1269_, lean_object* v_x_1270_){
_start:
{
uint8_t v_res_1271_; lean_object* v_r_1272_; 
v_res_1271_ = l_BitVec_negOverflow(v_w_1269_, v_x_1270_);
lean_dec(v_w_1269_);
v_r_1272_ = lean_box(v_res_1271_);
return v_r_1272_;
}
}
LEAN_EXPORT uint8_t l_BitVec_sdivOverflow(lean_object* v_w_1273_, lean_object* v_x_1274_, lean_object* v_y_1275_){
_start:
{
lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; uint8_t v___x_1283_; 
v___x_1276_ = lean_obj_once(&l_BitVec_saddOverflow___closed__0, &l_BitVec_saddOverflow___closed__0_once, _init_l_BitVec_saddOverflow___closed__0);
v___x_1277_ = lean_unsigned_to_nat(1u);
v___x_1278_ = lean_nat_sub(v_w_1273_, v___x_1277_);
v___x_1279_ = l_Int_pow(v___x_1276_, v___x_1278_);
lean_dec(v___x_1278_);
v___x_1280_ = l_BitVec_toInt(v_w_1273_, v_x_1274_);
v___x_1281_ = l_BitVec_toInt(v_w_1273_, v_y_1275_);
v___x_1282_ = lean_int_ediv(v___x_1280_, v___x_1281_);
lean_dec(v___x_1281_);
lean_dec(v___x_1280_);
v___x_1283_ = lean_int_dec_le(v___x_1279_, v___x_1282_);
if (v___x_1283_ == 0)
{
lean_object* v___x_1284_; uint8_t v___x_1285_; 
v___x_1284_ = lean_int_neg(v___x_1279_);
lean_dec(v___x_1279_);
v___x_1285_ = lean_int_dec_lt(v___x_1282_, v___x_1284_);
lean_dec(v___x_1284_);
lean_dec(v___x_1282_);
return v___x_1285_;
}
else
{
lean_dec(v___x_1282_);
lean_dec(v___x_1279_);
return v___x_1283_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_sdivOverflow___boxed(lean_object* v_w_1286_, lean_object* v_x_1287_, lean_object* v_y_1288_){
_start:
{
uint8_t v_res_1289_; lean_object* v_r_1290_; 
v_res_1289_ = l_BitVec_sdivOverflow(v_w_1286_, v_x_1287_, v_y_1288_);
lean_dec(v_w_1286_);
v_r_1290_ = lean_box(v_res_1289_);
return v_r_1290_;
}
}
LEAN_EXPORT lean_object* l_BitVec_reverse(lean_object* v_x_1291_, lean_object* v_x_1292_){
_start:
{
lean_object* v_zero_1293_; uint8_t v_isZero_1294_; 
v_zero_1293_ = lean_unsigned_to_nat(0u);
v_isZero_1294_ = lean_nat_dec_eq(v_x_1291_, v_zero_1293_);
if (v_isZero_1294_ == 1)
{
lean_inc(v_x_1292_);
return v_x_1292_;
}
else
{
lean_object* v_one_1295_; lean_object* v_n_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; uint8_t v___x_1300_; 
v_one_1295_ = lean_unsigned_to_nat(1u);
v_n_1296_ = lean_nat_sub(v_x_1291_, v_one_1295_);
v___x_1297_ = lean_nat_add(v_n_1296_, v_one_1295_);
v___x_1298_ = l_BitVec_setWidth(v___x_1297_, v_n_1296_, v_x_1292_);
v___x_1299_ = l_BitVec_reverse(v_n_1296_, v___x_1298_);
lean_dec(v___x_1298_);
lean_dec(v_n_1296_);
v___x_1300_ = lean_nat_dec_lt(v_zero_1293_, v___x_1297_);
if (v___x_1300_ == 0)
{
lean_object* v___x_1301_; 
lean_dec(v___x_1297_);
v___x_1301_ = l_BitVec_concat___redArg(v___x_1299_, v___x_1300_);
lean_dec(v___x_1299_);
return v___x_1301_;
}
else
{
lean_object* v___x_1302_; uint8_t v___x_1303_; lean_object* v___x_1304_; 
v___x_1302_ = lean_nat_sub(v___x_1297_, v_one_1295_);
lean_dec(v___x_1297_);
v___x_1303_ = l_Nat_testBit(v_x_1292_, v___x_1302_);
lean_dec(v___x_1302_);
v___x_1304_ = l_BitVec_concat___redArg(v___x_1299_, v___x_1303_);
lean_dec(v___x_1299_);
return v___x_1304_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_reverse___boxed(lean_object* v_x_1305_, lean_object* v_x_1306_){
_start:
{
lean_object* v_res_1307_; 
v_res_1307_ = l_BitVec_reverse(v_x_1305_, v_x_1306_);
lean_dec(v_x_1306_);
lean_dec(v_x_1305_);
return v_res_1307_;
}
}
LEAN_EXPORT uint8_t l_BitVec_umulOverflow(lean_object* v_w_1308_, lean_object* v_x_1309_, lean_object* v_y_1310_){
_start:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; uint8_t v___x_1314_; 
v___x_1311_ = lean_unsigned_to_nat(2u);
v___x_1312_ = lean_nat_pow(v___x_1311_, v_w_1308_);
v___x_1313_ = lean_nat_mul(v_x_1309_, v_y_1310_);
v___x_1314_ = lean_nat_dec_le(v___x_1312_, v___x_1313_);
lean_dec(v___x_1313_);
lean_dec(v___x_1312_);
return v___x_1314_;
}
}
LEAN_EXPORT lean_object* l_BitVec_umulOverflow___boxed(lean_object* v_w_1315_, lean_object* v_x_1316_, lean_object* v_y_1317_){
_start:
{
uint8_t v_res_1318_; lean_object* v_r_1319_; 
v_res_1318_ = l_BitVec_umulOverflow(v_w_1315_, v_x_1316_, v_y_1317_);
lean_dec(v_y_1317_);
lean_dec(v_x_1316_);
lean_dec(v_w_1315_);
v_r_1319_ = lean_box(v_res_1318_);
return v_r_1319_;
}
}
LEAN_EXPORT uint8_t l_BitVec_smulOverflow(lean_object* v_w_1320_, lean_object* v_x_1321_, lean_object* v_y_1322_){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; uint8_t v___x_1330_; 
v___x_1323_ = lean_obj_once(&l_BitVec_saddOverflow___closed__0, &l_BitVec_saddOverflow___closed__0_once, _init_l_BitVec_saddOverflow___closed__0);
v___x_1324_ = lean_unsigned_to_nat(1u);
v___x_1325_ = lean_nat_sub(v_w_1320_, v___x_1324_);
v___x_1326_ = l_Int_pow(v___x_1323_, v___x_1325_);
lean_dec(v___x_1325_);
v___x_1327_ = l_BitVec_toInt(v_w_1320_, v_x_1321_);
v___x_1328_ = l_BitVec_toInt(v_w_1320_, v_y_1322_);
v___x_1329_ = lean_int_mul(v___x_1327_, v___x_1328_);
lean_dec(v___x_1328_);
lean_dec(v___x_1327_);
v___x_1330_ = lean_int_dec_le(v___x_1326_, v___x_1329_);
if (v___x_1330_ == 0)
{
lean_object* v___x_1331_; uint8_t v___x_1332_; 
v___x_1331_ = lean_int_neg(v___x_1326_);
lean_dec(v___x_1326_);
v___x_1332_ = lean_int_dec_lt(v___x_1329_, v___x_1331_);
lean_dec(v___x_1331_);
lean_dec(v___x_1329_);
return v___x_1332_;
}
else
{
lean_dec(v___x_1329_);
lean_dec(v___x_1326_);
return v___x_1330_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_smulOverflow___boxed(lean_object* v_w_1333_, lean_object* v_x_1334_, lean_object* v_y_1335_){
_start:
{
uint8_t v_res_1336_; lean_object* v_r_1337_; 
v_res_1336_ = l_BitVec_smulOverflow(v_w_1333_, v_x_1334_, v_y_1335_);
lean_dec(v_w_1333_);
v_r_1337_ = lean_box(v_res_1336_);
return v_r_1337_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_clzAuxRec(lean_object* v_w_1338_, lean_object* v_x_1339_, lean_object* v_n_1340_){
_start:
{
lean_object* v_zero_1341_; uint8_t v_isZero_1342_; 
v_zero_1341_ = lean_unsigned_to_nat(0u);
v_isZero_1342_ = lean_nat_dec_eq(v_n_1340_, v_zero_1341_);
if (v_isZero_1342_ == 1)
{
uint8_t v___x_1343_; 
lean_dec(v_n_1340_);
v___x_1343_ = l_Nat_testBit(v_x_1339_, v_zero_1341_);
if (v___x_1343_ == 0)
{
lean_object* v___x_1344_; 
v___x_1344_ = l_BitVec_ofNat(v_w_1338_, v_w_1338_);
return v___x_1344_;
}
else
{
lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; 
v___x_1345_ = lean_unsigned_to_nat(1u);
v___x_1346_ = lean_nat_sub(v_w_1338_, v___x_1345_);
v___x_1347_ = l_BitVec_ofNat(v_w_1338_, v___x_1346_);
lean_dec(v___x_1346_);
return v___x_1347_;
}
}
else
{
uint8_t v___x_1348_; 
v___x_1348_ = l_Nat_testBit(v_x_1339_, v_n_1340_);
if (v___x_1348_ == 0)
{
lean_object* v_one_1349_; lean_object* v_n_1350_; 
v_one_1349_ = lean_unsigned_to_nat(1u);
v_n_1350_ = lean_nat_sub(v_n_1340_, v_one_1349_);
lean_dec(v_n_1340_);
v_n_1340_ = v_n_1350_;
goto _start;
}
else
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; 
v___x_1352_ = lean_unsigned_to_nat(1u);
v___x_1353_ = lean_nat_sub(v_w_1338_, v___x_1352_);
v___x_1354_ = lean_nat_sub(v___x_1353_, v_n_1340_);
lean_dec(v_n_1340_);
lean_dec(v___x_1353_);
v___x_1355_ = l_BitVec_ofNat(v_w_1338_, v___x_1354_);
lean_dec(v___x_1354_);
return v___x_1355_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_clzAuxRec___boxed(lean_object* v_w_1356_, lean_object* v_x_1357_, lean_object* v_n_1358_){
_start:
{
lean_object* v_res_1359_; 
v_res_1359_ = l_BitVec_Bitblast_clzAuxRec(v_w_1356_, v_x_1357_, v_n_1358_);
lean_dec(v_x_1357_);
lean_dec(v_w_1356_);
return v_res_1359_;
}
}
LEAN_EXPORT lean_object* l_BitVec_clz_log2Aux(lean_object* v_x_1360_, lean_object* v_x_1361_, lean_object* v_x_1362_, lean_object* v_x_1363_){
_start:
{
lean_object* v_zero_1364_; uint8_t v_isZero_1365_; 
v_zero_1364_ = lean_unsigned_to_nat(0u);
v_isZero_1365_ = lean_nat_dec_eq(v_x_1360_, v_zero_1364_);
if (v_isZero_1365_ == 1)
{
lean_dec(v_x_1362_);
lean_dec(v_x_1360_);
return v_x_1361_;
}
else
{
lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; 
v___x_1366_ = lean_unsigned_to_nat(1u);
v___x_1367_ = lean_nat_add(v_x_1361_, v___x_1366_);
v___x_1368_ = lean_nat_dec_le(v_x_1362_, v___x_1367_);
lean_dec(v___x_1367_);
if (v___x_1368_ == 0)
{
lean_object* v_n_1369_; lean_object* v___x_1370_; lean_object* v_mid_1371_; lean_object* v___x_1372_; uint8_t v___x_1373_; 
v_n_1369_ = lean_nat_sub(v_x_1360_, v___x_1366_);
lean_dec(v_x_1360_);
v___x_1370_ = lean_nat_add(v_x_1361_, v_x_1362_);
v_mid_1371_ = lean_nat_shiftr(v___x_1370_, v___x_1366_);
lean_dec(v___x_1370_);
v___x_1372_ = lean_nat_shiftr(v_x_1363_, v_mid_1371_);
v___x_1373_ = lean_nat_dec_eq(v___x_1372_, v_zero_1364_);
lean_dec(v___x_1372_);
if (v___x_1373_ == 0)
{
lean_dec(v_x_1361_);
v_x_1360_ = v_n_1369_;
v_x_1361_ = v_mid_1371_;
goto _start;
}
else
{
lean_dec(v_x_1362_);
v_x_1360_ = v_n_1369_;
v_x_1362_ = v_mid_1371_;
goto _start;
}
}
else
{
lean_dec(v_x_1362_);
lean_dec(v_x_1360_);
return v_x_1361_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_clz_log2Aux___boxed(lean_object* v_x_1376_, lean_object* v_x_1377_, lean_object* v_x_1378_, lean_object* v_x_1379_){
_start:
{
lean_object* v_res_1380_; 
v_res_1380_ = l_BitVec_clz_log2Aux(v_x_1376_, v_x_1377_, v_x_1378_, v_x_1379_);
lean_dec(v_x_1379_);
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Basic_0__BitVec_clz_log2Aux_match__1_splitter___redArg(lean_object* v_x_1381_, lean_object* v_x_1382_, lean_object* v_x_1383_, lean_object* v_x_1384_, lean_object* v_h__1_1385_, lean_object* v_h__2_1386_){
_start:
{
lean_object* v_zero_1387_; uint8_t v_isZero_1388_; 
v_zero_1387_ = lean_unsigned_to_nat(0u);
v_isZero_1388_ = lean_nat_dec_eq(v_x_1381_, v_zero_1387_);
if (v_isZero_1388_ == 1)
{
lean_object* v___x_1389_; 
lean_dec(v_h__2_1386_);
v___x_1389_ = lean_apply_3(v_h__1_1385_, v_x_1382_, v_x_1383_, v_x_1384_);
return v___x_1389_;
}
else
{
lean_object* v_one_1390_; lean_object* v_n_1391_; lean_object* v___x_1392_; 
lean_dec(v_h__1_1385_);
v_one_1390_ = lean_unsigned_to_nat(1u);
v_n_1391_ = lean_nat_sub(v_x_1381_, v_one_1390_);
v___x_1392_ = lean_apply_4(v_h__2_1386_, v_n_1391_, v_x_1382_, v_x_1383_, v_x_1384_);
return v___x_1392_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Basic_0__BitVec_clz_log2Aux_match__1_splitter___redArg___boxed(lean_object* v_x_1393_, lean_object* v_x_1394_, lean_object* v_x_1395_, lean_object* v_x_1396_, lean_object* v_h__1_1397_, lean_object* v_h__2_1398_){
_start:
{
lean_object* v_res_1399_; 
v_res_1399_ = l___private_Init_Data_BitVec_Basic_0__BitVec_clz_log2Aux_match__1_splitter___redArg(v_x_1393_, v_x_1394_, v_x_1395_, v_x_1396_, v_h__1_1397_, v_h__2_1398_);
lean_dec(v_x_1393_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Basic_0__BitVec_clz_log2Aux_match__1_splitter(lean_object* v_motive_1400_, lean_object* v_x_1401_, lean_object* v_x_1402_, lean_object* v_x_1403_, lean_object* v_x_1404_, lean_object* v_h__1_1405_, lean_object* v_h__2_1406_){
_start:
{
lean_object* v_zero_1407_; uint8_t v_isZero_1408_; 
v_zero_1407_ = lean_unsigned_to_nat(0u);
v_isZero_1408_ = lean_nat_dec_eq(v_x_1401_, v_zero_1407_);
if (v_isZero_1408_ == 1)
{
lean_object* v___x_1409_; 
lean_dec(v_h__2_1406_);
v___x_1409_ = lean_apply_3(v_h__1_1405_, v_x_1402_, v_x_1403_, v_x_1404_);
return v___x_1409_;
}
else
{
lean_object* v_one_1410_; lean_object* v_n_1411_; lean_object* v___x_1412_; 
lean_dec(v_h__1_1405_);
v_one_1410_ = lean_unsigned_to_nat(1u);
v_n_1411_ = lean_nat_sub(v_x_1401_, v_one_1410_);
v___x_1412_ = lean_apply_4(v_h__2_1406_, v_n_1411_, v_x_1402_, v_x_1403_, v_x_1404_);
return v___x_1412_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Basic_0__BitVec_clz_log2Aux_match__1_splitter___boxed(lean_object* v_motive_1413_, lean_object* v_x_1414_, lean_object* v_x_1415_, lean_object* v_x_1416_, lean_object* v_x_1417_, lean_object* v_h__1_1418_, lean_object* v_h__2_1419_){
_start:
{
lean_object* v_res_1420_; 
v_res_1420_ = l___private_Init_Data_BitVec_Basic_0__BitVec_clz_log2Aux_match__1_splitter(v_motive_1413_, v_x_1414_, v_x_1415_, v_x_1416_, v_x_1417_, v_h__1_1418_, v_h__2_1419_);
lean_dec(v_x_1414_);
return v_res_1420_;
}
}
LEAN_EXPORT lean_object* l_BitVec_clzFast(lean_object* v_w_1421_, lean_object* v_x_1422_){
_start:
{
lean_object* v___x_1423_; uint8_t v___x_1424_; 
v___x_1423_ = lean_unsigned_to_nat(0u);
v___x_1424_ = lean_nat_dec_eq(v_x_1422_, v___x_1423_);
if (v___x_1424_ == 0)
{
lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1425_ = lean_nat_log2(v_x_1422_);
v___x_1426_ = lean_unsigned_to_nat(1u);
v___x_1427_ = lean_nat_add(v___x_1425_, v___x_1426_);
lean_dec(v___x_1425_);
v___x_1428_ = lean_nat_sub(v_w_1421_, v___x_1427_);
lean_dec(v___x_1427_);
return v___x_1428_;
}
else
{
lean_inc(v_w_1421_);
return v_w_1421_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_clzFast___boxed(lean_object* v_w_1429_, lean_object* v_x_1430_){
_start:
{
lean_object* v_res_1431_; 
v_res_1431_ = l_BitVec_clzFast(v_w_1429_, v_x_1430_);
lean_dec(v_x_1430_);
lean_dec(v_w_1429_);
return v_res_1431_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ctz(lean_object* v_w_1432_, lean_object* v_x_1433_){
_start:
{
lean_object* v___x_1434_; uint8_t v___x_1435_; 
v___x_1434_ = lean_unsigned_to_nat(0u);
v___x_1435_ = lean_nat_dec_eq(v_x_1433_, v___x_1434_);
if (v___x_1435_ == 0)
{
lean_object* v___x_1436_; 
v___x_1436_ = lean_nat_trailing_zeros(v_x_1433_);
return v___x_1436_;
}
else
{
lean_inc(v_w_1432_);
return v_w_1432_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_ctz___boxed(lean_object* v_w_1437_, lean_object* v_x_1438_){
_start:
{
lean_object* v_res_1439_; 
v_res_1439_ = l_BitVec_ctz(v_w_1437_, v_x_1438_);
lean_dec(v_x_1438_);
lean_dec(v_w_1437_);
return v_res_1439_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopNatRec___redArg(lean_object* v_x_1440_, lean_object* v_pos_1441_, lean_object* v_acc_1442_){
_start:
{
lean_object* v_zero_1443_; uint8_t v_isZero_1444_; 
v_zero_1443_ = lean_unsigned_to_nat(0u);
v_isZero_1444_ = lean_nat_dec_eq(v_pos_1441_, v_zero_1443_);
if (v_isZero_1444_ == 1)
{
lean_dec(v_pos_1441_);
return v_acc_1442_;
}
else
{
lean_object* v_one_1445_; lean_object* v_n_1446_; uint8_t v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; 
v_one_1445_ = lean_unsigned_to_nat(1u);
v_n_1446_ = lean_nat_sub(v_pos_1441_, v_one_1445_);
lean_dec(v_pos_1441_);
v___x_1447_ = l_Nat_testBit(v_x_1440_, v_n_1446_);
v___x_1448_ = l_Bool_toNat(v___x_1447_);
v___x_1449_ = lean_nat_add(v_acc_1442_, v___x_1448_);
lean_dec(v___x_1448_);
lean_dec(v_acc_1442_);
v_pos_1441_ = v_n_1446_;
v_acc_1442_ = v___x_1449_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopNatRec___redArg___boxed(lean_object* v_x_1451_, lean_object* v_pos_1452_, lean_object* v_acc_1453_){
_start:
{
lean_object* v_res_1454_; 
v_res_1454_ = l_BitVec_cpopNatRec___redArg(v_x_1451_, v_pos_1452_, v_acc_1453_);
lean_dec(v_x_1451_);
return v_res_1454_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopNatRec(lean_object* v_w_1455_, lean_object* v_x_1456_, lean_object* v_pos_1457_, lean_object* v_acc_1458_){
_start:
{
lean_object* v___x_1459_; 
v___x_1459_ = l_BitVec_cpopNatRec___redArg(v_x_1456_, v_pos_1457_, v_acc_1458_);
return v___x_1459_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopNatRec___boxed(lean_object* v_w_1460_, lean_object* v_x_1461_, lean_object* v_pos_1462_, lean_object* v_acc_1463_){
_start:
{
lean_object* v_res_1464_; 
v_res_1464_ = l_BitVec_cpopNatRec(v_w_1460_, v_x_1461_, v_pos_1462_, v_acc_1463_);
lean_dec(v_x_1461_);
lean_dec(v_w_1460_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpop(lean_object* v_w_1465_, lean_object* v_x_1466_){
_start:
{
lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; 
v___x_1467_ = lean_unsigned_to_nat(0u);
lean_inc(v_w_1465_);
v___x_1468_ = l_BitVec_cpopNatRec___redArg(v_x_1466_, v_w_1465_, v___x_1467_);
v___x_1469_ = l_BitVec_ofNat(v_w_1465_, v___x_1468_);
lean_dec(v___x_1468_);
lean_dec(v_w_1465_);
return v___x_1469_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpop___boxed(lean_object* v_w_1470_, lean_object* v_x_1471_){
_start:
{
lean_object* v_res_1472_; 
v_res_1472_ = l_BitVec_cpop(v_w_1470_, v_x_1471_);
lean_dec(v_x_1471_);
return v_res_1472_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMin___redArg___lam__0(lean_object* v_x_1473_, lean_object* v_y_1474_){
_start:
{
uint8_t v___x_1475_; 
v___x_1475_ = lean_nat_dec_le(v_x_1473_, v_y_1474_);
if (v___x_1475_ == 0)
{
lean_inc(v_y_1474_);
return v_y_1474_;
}
else
{
lean_inc(v_x_1473_);
return v_x_1473_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_instMin___redArg___lam__0___boxed(lean_object* v_x_1476_, lean_object* v_y_1477_){
_start:
{
lean_object* v_res_1478_; 
v_res_1478_ = l_BitVec_instMin___redArg___lam__0(v_x_1476_, v_y_1477_);
lean_dec(v_y_1477_);
lean_dec(v_x_1476_);
return v_res_1478_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMin___redArg(){
_start:
{
lean_object* v___f_1481_; 
v___f_1481_ = ((lean_object*)(l_BitVec_instMin___redArg___closed__0));
return v___f_1481_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMin___redArg___boxed(lean_object* v___dummy_1482_){
_start:
{
lean_object* v_res_1483_; 
v_res_1483_ = l_BitVec_instMin___redArg();
return v_res_1483_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMin(lean_object* v_w_1484_){
_start:
{
lean_object* v___f_1485_; 
v___f_1485_ = ((lean_object*)(l_BitVec_instMin___redArg___closed__0));
return v___f_1485_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMin___boxed(lean_object* v_w_1486_){
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l_BitVec_instMin(v_w_1486_);
lean_dec(v_w_1486_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMax___redArg___lam__0(lean_object* v_x_1488_, lean_object* v_y_1489_){
_start:
{
uint8_t v___x_1490_; 
v___x_1490_ = lean_nat_dec_le(v_x_1488_, v_y_1489_);
if (v___x_1490_ == 0)
{
lean_inc(v_x_1488_);
return v_x_1488_;
}
else
{
lean_inc(v_y_1489_);
return v_y_1489_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_instMax___redArg___lam__0___boxed(lean_object* v_x_1491_, lean_object* v_y_1492_){
_start:
{
lean_object* v_res_1493_; 
v_res_1493_ = l_BitVec_instMax___redArg___lam__0(v_x_1491_, v_y_1492_);
lean_dec(v_y_1492_);
lean_dec(v_x_1491_);
return v_res_1493_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMax___redArg(){
_start:
{
lean_object* v___f_1496_; 
v___f_1496_ = ((lean_object*)(l_BitVec_instMax___redArg___closed__0));
return v___f_1496_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMax___redArg___boxed(lean_object* v___dummy_1497_){
_start:
{
lean_object* v_res_1498_; 
v_res_1498_ = l_BitVec_instMax___redArg();
return v_res_1498_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMax(lean_object* v_w_1499_){
_start:
{
lean_object* v___f_1500_; 
v___f_1500_ = ((lean_object*)(l_BitVec_instMax___redArg___closed__0));
return v___f_1500_;
}
}
LEAN_EXPORT lean_object* l_BitVec_instMax___boxed(lean_object* v_w_1501_){
_start:
{
lean_object* v_res_1502_; 
v_res_1502_ = l_BitVec_instMax(v_w_1501_);
lean_dec(v_w_1501_);
return v_res_1502_;
}
}
lean_object* runtime_initialize_Init_Data_Int_Bitwise_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_DivMod_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Log2(uint8_t builtin);
lean_object* runtime_initialize_Init_WF(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Bitwise_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_Meta_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_WFTactics(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_BitVec_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Int_Bitwise_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_DivMod_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Log2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Bitwise_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Meta_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_BitVec_nil = _init_l_BitVec_nil();
lean_mark_persistent(l_BitVec_nil);
l_BitVec_toHex___boxed__const__1 = _init_l_BitVec_toHex___boxed__const__1();
lean_mark_persistent(l_BitVec_toHex___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_BitVec_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Int_Bitwise_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_Int_DivMod_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Log2(uint8_t builtin);
lean_object* initialize_Init_WF(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Bitwise_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* initialize_Init_Meta_Defs(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_WFTactics(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_BitVec_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Int_Bitwise_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_DivMod_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Log2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Bitwise_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Meta_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_BitVec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_BitVec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_BitVec_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
