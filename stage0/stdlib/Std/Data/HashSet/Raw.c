// Lean compiler output
// Module: Std.Data.HashSet.Raw
// Imports: public import Std.Data.HashMap.Raw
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
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_repr___redArg(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Std_DHashMap_Internal_AssocList_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_inter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Raw_instForInSigmaOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(lean_object*, lean_object*);
uint8_t l_Std_DHashMap_Raw_instDecidableMem___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instDecidableEqPUnit___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_Std_DHashMap_Raw_Const_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instForInOfForIn_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mark_linear(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Raw_Internal_numBuckets___redArg(lean_object*);
lean_object* l_Nat_nextPowerOfTwo(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_emptyWithCapacity___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_emptyWithCapacity___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_emptyWithCapacity(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_emptyWithCapacity___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__0;
static lean_once_cell_t l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instEmptyCollection___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_HashSet_Raw_instEmptyCollection___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_Raw_instEmptyCollection___closed__0;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instEmptyCollection(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_HashSet_Raw_instInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_Raw_instInhabited___closed__0;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_markLinear___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_markLinear(lean_object*, lean_object*);
static const lean_string_object l_Std_HashSet_Raw_term___x7em___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__0 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__0_value;
static const lean_string_object l_Std_HashSet_Raw_term___x7em___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "HashSet"};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__1 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__1_value;
static const lean_string_object l_Std_HashSet_Raw_term___x7em___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Raw"};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__2 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__2_value;
static const lean_string_object l_Std_HashSet_Raw_term___x7em___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_~m_"};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__3 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__3_value;
static const lean_ctor_object l_Std_HashSet_Raw_term___x7em___00__closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_HashSet_Raw_term___x7em___00__closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__4_value_aux_0),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__1_value),LEAN_SCALAR_PTR_LITERAL(93, 195, 212, 176, 236, 184, 63, 58)}};
static const lean_ctor_object l_Std_HashSet_Raw_term___x7em___00__closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__4_value_aux_1),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(186, 185, 85, 79, 168, 190, 254, 250)}};
static const lean_ctor_object l_Std_HashSet_Raw_term___x7em___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__4_value_aux_2),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__3_value),LEAN_SCALAR_PTR_LITERAL(84, 53, 251, 222, 148, 252, 181, 241)}};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__4 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__4_value;
static const lean_string_object l_Std_HashSet_Raw_term___x7em___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__5 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__5_value;
static const lean_ctor_object l_Std_HashSet_Raw_term___x7em___00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__5_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__6 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__6_value;
static const lean_string_object l_Std_HashSet_Raw_term___x7em___00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " ~m "};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__7 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__7_value;
static const lean_ctor_object l_Std_HashSet_Raw_term___x7em___00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__7_value)}};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__8 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__8_value;
static const lean_string_object l_Std_HashSet_Raw_term___x7em___00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__9 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__9_value;
static const lean_ctor_object l_Std_HashSet_Raw_term___x7em___00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__9_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__10 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__10_value;
static const lean_ctor_object l_Std_HashSet_Raw_term___x7em___00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__10_value),((lean_object*)(((size_t)(51) << 1) | 1))}};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__11 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__11_value;
static const lean_ctor_object l_Std_HashSet_Raw_term___x7em___00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__6_value),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__8_value),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__11_value)}};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__12 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__12_value;
static const lean_ctor_object l_Std_HashSet_Raw_term___x7em___00__closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 4}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__4_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__12_value)}};
static const lean_object* l_Std_HashSet_Raw_term___x7em___00__closed__13 = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__13_value;
LEAN_EXPORT const lean_object* l_Std_HashSet_Raw_term___x7em__ = (const lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__13_value;
static const lean_string_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__0 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__0_value;
static const lean_string_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__1 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__1_value;
static const lean_string_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__2 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__2_value;
static const lean_string_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__3 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__3_value;
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__4_value_aux_0),((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__4_value_aux_1),((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__4_value_aux_2),((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__4 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__4_value;
static const lean_string_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Equiv"};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__5 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__5_value;
static lean_once_cell_t l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__6;
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(0, 253, 123, 237, 128, 91, 245, 83)}};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__7 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__7_value;
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__8_value_aux_0),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__1_value),LEAN_SCALAR_PTR_LITERAL(93, 195, 212, 176, 236, 184, 63, 58)}};
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__8_value_aux_1),((lean_object*)&l_Std_HashSet_Raw_term___x7em___00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(186, 185, 85, 79, 168, 190, 254, 250)}};
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__8_value_aux_2),((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(149, 151, 195, 206, 178, 68, 5, 119)}};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__8 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__8_value;
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__9 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__9_value;
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__8_value)}};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__10 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__10_value;
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__11 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__11_value;
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__9_value),((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__11_value)}};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__12 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__12_value;
static const lean_string_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__13 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__13_value;
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__13_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__14 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__14_value;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1___closed__0 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1___closed__0_value;
static const lean_ctor_object l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1___closed__1 = (const lean_object*)&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__0;
static lean_once_cell_t l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instSingletonOfBEqOfHashable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInsertOfBEqOfHashable___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInsertOfBEqOfHashable___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInsertOfBEqOfHashable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_containsThenInsert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_containsThenInsert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_contains___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instMembershipOfBEqOfHashable___redArg();
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instMembershipOfBEqOfHashable___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instMembershipOfBEqOfHashable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instMembershipOfBEqOfHashable___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_instDecidableMem___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instDecidableMem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_instDecidableMem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instDecidableMem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_erase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_size___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_size(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_size___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_getD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_getD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_getD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_isEmpty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_isEmpty___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toList___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toList___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_HashSet_Raw_toList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__0_value;
static const lean_closure_object l_Std_HashSet_Raw_toList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__1 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__1_value;
static const lean_closure_object l_Std_HashSet_Raw_toList___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__2 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__2_value;
static const lean_closure_object l_Std_HashSet_Raw_toList___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__3 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__3_value;
static const lean_closure_object l_Std_HashSet_Raw_toList___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__4 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__4_value;
static const lean_closure_object l_Std_HashSet_Raw_toList___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__5 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__5_value;
static const lean_closure_object l_Std_HashSet_Raw_toList___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__6 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__6_value;
static const lean_ctor_object l_Std_HashSet_Raw_toList___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__0_value),((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__1_value)}};
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__7 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__7_value;
static const lean_ctor_object l_Std_HashSet_Raw_toList___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__7_value),((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__2_value),((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__3_value),((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__4_value),((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__5_value)}};
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__8 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__8_value;
static const lean_ctor_object l_Std_HashSet_Raw_toList___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__8_value),((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__6_value)}};
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__9 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__9_value;
static const lean_closure_object l_Std_HashSet_Raw_toList___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_HashSet_Raw_toList___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__10 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__10_value;
static const lean_closure_object l_Std_HashSet_Raw_toList___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_HashSet_Raw_toList___redArg___lam__1, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__9_value),((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__10_value)} };
static const lean_object* l_Std_HashSet_Raw_toList___redArg___closed__11 = (const lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__11_value;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toList(lean_object*, lean_object*);
static const lean_closure_object l_Std_HashSet_Raw_ofList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_List_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__9_value)} };
static const lean_object* l_Std_HashSet_Raw_ofList___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_Raw_ofList___redArg___closed__0_value;
static const lean_closure_object l_Std_HashSet_Raw_ofList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instForInOfForIn_x27___redArg___lam__1, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_ofList___redArg___closed__0_value)} };
static const lean_object* l_Std_HashSet_Raw_ofList___redArg___closed__1 = (const lean_object*)&l_Std_HashSet_Raw_ofList___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_ofList___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_ofList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_foldM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_foldM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_fold___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_fold___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_fold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forIn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forIn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForMOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForMOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForMOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForInOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForInOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForInOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_filter___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_filter___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_filter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_filter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_filter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toArray___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_HashSet_Raw_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_HashSet_Raw_toArray___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_Raw_toArray___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_Raw_toArray___redArg___closed__0_value;
static const lean_closure_object l_Std_HashSet_Raw_toArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_HashSet_Raw_toArray___redArg___lam__1, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__9_value),((lean_object*)&l_Std_HashSet_Raw_toArray___redArg___closed__0_value)} };
static const lean_object* l_Std_HashSet_Raw_toArray___redArg___closed__1 = (const lean_object*)&l_Std_HashSet_Raw_toArray___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_union___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_union___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_HashSet_Raw_union___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DHashMap_Raw_instForInSigmaOfMonad___redArg___lam__2, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__9_value)} };
static const lean_object* l_Std_HashSet_Raw_union___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_Raw_union___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_union___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_union(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instUnionOfBEqOfHashable___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instUnionOfBEqOfHashable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_inter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_inter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInterOfBEqOfHashable___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInterOfBEqOfHashable(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_HashSet_Raw_beq___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_Raw_beq___redArg___closed__0;
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_beq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_beq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instBEqOfHashable___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instBEqOfHashable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_diff___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_diff___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_diff___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_diff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instSDiffOfBEqOfHashable___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instSDiffOfBEqOfHashable(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_all___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_all___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_all___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_HashSet_Raw_all___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_HashSet_Raw_all___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_Raw_all___redArg___closed__0_value;
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_all(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_all___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_any___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_any___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_any___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_any___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_any(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_any___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_insertMany___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_insertMany(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_HashSet_Raw_ofArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_toList___redArg___closed__9_value)} };
static const lean_object* l_Std_HashSet_Raw_ofArray___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_Raw_ofArray___redArg___closed__0_value;
static const lean_closure_object l_Std_HashSet_Raw_ofArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instForInOfForIn_x27___redArg___lam__1, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_ofArray___redArg___closed__0_value)} };
static const lean_object* l_Std_HashSet_Raw_ofArray___redArg___closed__1 = (const lean_object*)&l_Std_HashSet_Raw_ofArray___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_ofArray___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_ofArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_Internal_numBuckets___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_Internal_numBuckets___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_Internal_numBuckets(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_Internal_numBuckets___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_HashSet_Raw_instRepr___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Std.HashSet.Raw.ofList "};
static const lean_object* l_Std_HashSet_Raw_instRepr___redArg___lam__2___closed__0 = (const lean_object*)&l_Std_HashSet_Raw_instRepr___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Std_HashSet_Raw_instRepr___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_HashSet_Raw_instRepr___redArg___lam__2___closed__0_value)}};
static const lean_object* l_Std_HashSet_Raw_instRepr___redArg___lam__2___closed__1 = (const lean_object*)&l_Std_HashSet_Raw_instRepr___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instRepr___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instRepr___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instRepr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instRepr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_emptyWithCapacity___redArg(lean_object* v_capacity_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_2_ = lean_unsigned_to_nat(0u);
v___x_3_ = lean_unsigned_to_nat(4u);
v___x_4_ = lean_nat_mul(v_capacity_1_, v___x_3_);
v___x_5_ = lean_unsigned_to_nat(3u);
v___x_6_ = lean_nat_div(v___x_4_, v___x_5_);
lean_dec(v___x_4_);
v___x_7_ = l_Nat_nextPowerOfTwo(v___x_6_);
lean_dec(v___x_6_);
v___x_8_ = lean_box(0);
v___x_9_ = lean_mk_array(v___x_7_, v___x_8_);
v___x_10_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_10_, 0, v___x_2_);
lean_ctor_set(v___x_10_, 1, v___x_9_);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_emptyWithCapacity___redArg___boxed(lean_object* v_capacity_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Std_HashSet_Raw_emptyWithCapacity___redArg(v_capacity_11_);
lean_dec(v_capacity_11_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_emptyWithCapacity(lean_object* v_00_u03b1_13_, lean_object* v_capacity_14_){
_start:
{
lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_15_ = lean_unsigned_to_nat(0u);
v___x_16_ = lean_unsigned_to_nat(4u);
v___x_17_ = lean_nat_mul(v_capacity_14_, v___x_16_);
v___x_18_ = lean_unsigned_to_nat(3u);
v___x_19_ = lean_nat_div(v___x_17_, v___x_18_);
lean_dec(v___x_17_);
v___x_20_ = l_Nat_nextPowerOfTwo(v___x_19_);
lean_dec(v___x_19_);
v___x_21_ = lean_box(0);
v___x_22_ = lean_mk_array(v___x_20_, v___x_21_);
v___x_23_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_23_, 0, v___x_15_);
lean_ctor_set(v___x_23_, 1, v___x_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_emptyWithCapacity___boxed(lean_object* v_00_u03b1_24_, lean_object* v_capacity_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l_Std_HashSet_Raw_emptyWithCapacity(v_00_u03b1_24_, v_capacity_25_);
lean_dec(v_capacity_25_);
return v_res_26_;
}
}
static lean_object* _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__0(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = lean_box(0);
v___x_28_ = lean_unsigned_to_nat(16u);
v___x_29_ = lean_mk_array(v___x_28_, v___x_27_);
return v___x_29_;
}
}
static lean_object* _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1(void){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v___x_30_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__0, &l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__0_once, _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__0);
v___x_31_ = lean_unsigned_to_nat(0u);
v___x_32_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_32_, 0, v___x_31_);
lean_ctor_set(v___x_32_, 1, v___x_30_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instEmptyCollection___redArg___boxed(lean_object* v___dummy_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l_Std_HashSet_Raw_instEmptyCollection___redArg();
return v_res_36_;
}
}
static lean_object* _init_l_Std_HashSet_Raw_instEmptyCollection___closed__0(void){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Std_HashSet_Raw_instEmptyCollection___redArg();
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instEmptyCollection(lean_object* v_00_u03b1_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___closed__0, &l_Std_HashSet_Raw_instEmptyCollection___closed__0_once, _init_l_Std_HashSet_Raw_instEmptyCollection___closed__0);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInhabited___redArg(){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInhabited___redArg___boxed(lean_object* v___dummy_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_Std_HashSet_Raw_instInhabited___redArg();
return v_res_43_;
}
}
static lean_object* _init_l_Std_HashSet_Raw_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Std_HashSet_Raw_instInhabited___redArg();
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInhabited(lean_object* v_00_u03b1_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = lean_obj_once(&l_Std_HashSet_Raw_instInhabited___closed__0, &l_Std_HashSet_Raw_instInhabited___closed__0_once, _init_l_Std_HashSet_Raw_instInhabited___closed__0);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_markLinear___redArg(lean_object* v_m_47_){
_start:
{
lean_object* v_size_48_; lean_object* v_buckets_49_; lean_object* v___x_51_; uint8_t v_isShared_52_; uint8_t v_isSharedCheck_57_; 
v_size_48_ = lean_ctor_get(v_m_47_, 0);
v_buckets_49_ = lean_ctor_get(v_m_47_, 1);
v_isSharedCheck_57_ = !lean_is_exclusive(v_m_47_);
if (v_isSharedCheck_57_ == 0)
{
v___x_51_ = v_m_47_;
v_isShared_52_ = v_isSharedCheck_57_;
goto v_resetjp_50_;
}
else
{
lean_inc(v_buckets_49_);
lean_inc(v_size_48_);
lean_dec(v_m_47_);
v___x_51_ = lean_box(0);
v_isShared_52_ = v_isSharedCheck_57_;
goto v_resetjp_50_;
}
v_resetjp_50_:
{
lean_object* v___x_53_; lean_object* v___x_55_; 
v___x_53_ = lean_array_mark_linear(v_buckets_49_);
if (v_isShared_52_ == 0)
{
lean_ctor_set(v___x_51_, 1, v___x_53_);
v___x_55_ = v___x_51_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_56_; 
v_reuseFailAlloc_56_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_56_, 0, v_size_48_);
lean_ctor_set(v_reuseFailAlloc_56_, 1, v___x_53_);
v___x_55_ = v_reuseFailAlloc_56_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
return v___x_55_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_markLinear(lean_object* v_00_u03b1_58_, lean_object* v_m_59_){
_start:
{
lean_object* v_size_60_; lean_object* v_buckets_61_; lean_object* v___x_63_; uint8_t v_isShared_64_; uint8_t v_isSharedCheck_69_; 
v_size_60_ = lean_ctor_get(v_m_59_, 0);
v_buckets_61_ = lean_ctor_get(v_m_59_, 1);
v_isSharedCheck_69_ = !lean_is_exclusive(v_m_59_);
if (v_isSharedCheck_69_ == 0)
{
v___x_63_ = v_m_59_;
v_isShared_64_ = v_isSharedCheck_69_;
goto v_resetjp_62_;
}
else
{
lean_inc(v_buckets_61_);
lean_inc(v_size_60_);
lean_dec(v_m_59_);
v___x_63_ = lean_box(0);
v_isShared_64_ = v_isSharedCheck_69_;
goto v_resetjp_62_;
}
v_resetjp_62_:
{
lean_object* v___x_65_; lean_object* v___x_67_; 
v___x_65_ = lean_array_mark_linear(v_buckets_61_);
if (v_isShared_64_ == 0)
{
lean_ctor_set(v___x_63_, 1, v___x_65_);
v___x_67_ = v___x_63_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v_size_60_);
lean_ctor_set(v_reuseFailAlloc_68_, 1, v___x_65_);
v___x_67_ = v_reuseFailAlloc_68_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
return v___x_67_;
}
}
}
}
static lean_object* _init_l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__6(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = ((lean_object*)(l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__5));
v___x_111_ = l_String_toRawSubstring_x27(v___x_110_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1(lean_object* v_x_133_, lean_object* v_a_134_, lean_object* v_a_135_){
_start:
{
lean_object* v___x_136_; uint8_t v___x_137_; 
v___x_136_ = ((lean_object*)(l_Std_HashSet_Raw_term___x7em___00__closed__4));
lean_inc(v_x_133_);
v___x_137_ = l_Lean_Syntax_isOfKind(v_x_133_, v___x_136_);
if (v___x_137_ == 0)
{
lean_object* v___x_138_; lean_object* v___x_139_; 
lean_dec(v_x_133_);
v___x_138_ = lean_box(1);
v___x_139_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_139_, 0, v___x_138_);
lean_ctor_set(v___x_139_, 1, v_a_135_);
return v___x_139_;
}
else
{
lean_object* v_quotContext_140_; lean_object* v_currMacroScope_141_; lean_object* v_ref_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v_quotContext_140_ = lean_ctor_get(v_a_134_, 1);
v_currMacroScope_141_ = lean_ctor_get(v_a_134_, 2);
v_ref_142_ = lean_ctor_get(v_a_134_, 5);
v___x_143_ = lean_unsigned_to_nat(0u);
v___x_144_ = l_Lean_Syntax_getArg(v_x_133_, v___x_143_);
v___x_145_ = lean_unsigned_to_nat(2u);
v___x_146_ = l_Lean_Syntax_getArg(v_x_133_, v___x_145_);
lean_dec(v_x_133_);
v___x_147_ = 0;
v___x_148_ = l_Lean_SourceInfo_fromRef(v_ref_142_, v___x_147_);
v___x_149_ = ((lean_object*)(l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__4));
v___x_150_ = lean_obj_once(&l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__6, &l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__6_once, _init_l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__6);
v___x_151_ = ((lean_object*)(l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__7));
lean_inc(v_currMacroScope_141_);
lean_inc(v_quotContext_140_);
v___x_152_ = l_Lean_addMacroScope(v_quotContext_140_, v___x_151_, v_currMacroScope_141_);
v___x_153_ = ((lean_object*)(l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__12));
lean_inc_n(v___x_148_, 2);
v___x_154_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_154_, 0, v___x_148_);
lean_ctor_set(v___x_154_, 1, v___x_150_);
lean_ctor_set(v___x_154_, 2, v___x_152_);
lean_ctor_set(v___x_154_, 3, v___x_153_);
v___x_155_ = ((lean_object*)(l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__14));
v___x_156_ = l_Lean_Syntax_node2(v___x_148_, v___x_155_, v___x_144_, v___x_146_);
v___x_157_ = l_Lean_Syntax_node2(v___x_148_, v___x_149_, v___x_154_, v___x_156_);
v___x_158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_158_, 0, v___x_157_);
lean_ctor_set(v___x_158_, 1, v_a_135_);
return v___x_158_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___boxed(lean_object* v_x_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1(v_x_159_, v_a_160_, v_a_161_);
lean_dec_ref(v_a_160_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1(lean_object* v_x_166_, lean_object* v_a_167_, lean_object* v_a_168_){
_start:
{
lean_object* v___x_169_; uint8_t v___x_170_; 
v___x_169_ = ((lean_object*)(l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______macroRules__Std__HashSet__Raw__term___x7em____1___closed__4));
lean_inc(v_x_166_);
v___x_170_ = l_Lean_Syntax_isOfKind(v_x_166_, v___x_169_);
if (v___x_170_ == 0)
{
lean_object* v___x_171_; lean_object* v___x_172_; 
lean_dec(v_x_166_);
v___x_171_ = lean_box(0);
v___x_172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_172_, 0, v___x_171_);
lean_ctor_set(v___x_172_, 1, v_a_168_);
return v___x_172_;
}
else
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; uint8_t v___x_176_; 
v___x_173_ = lean_unsigned_to_nat(0u);
v___x_174_ = l_Lean_Syntax_getArg(v_x_166_, v___x_173_);
v___x_175_ = ((lean_object*)(l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1___closed__1));
lean_inc(v___x_174_);
v___x_176_ = l_Lean_Syntax_isOfKind(v___x_174_, v___x_175_);
if (v___x_176_ == 0)
{
lean_object* v___x_177_; lean_object* v___x_178_; 
lean_dec(v___x_174_);
lean_dec(v_x_166_);
v___x_177_ = lean_box(0);
v___x_178_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_178_, 0, v___x_177_);
lean_ctor_set(v___x_178_, 1, v_a_168_);
return v___x_178_;
}
else
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; uint8_t v___x_182_; 
v___x_179_ = lean_unsigned_to_nat(1u);
v___x_180_ = l_Lean_Syntax_getArg(v_x_166_, v___x_179_);
lean_dec(v_x_166_);
v___x_181_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_180_);
v___x_182_ = l_Lean_Syntax_matchesNull(v___x_180_, v___x_181_);
if (v___x_182_ == 0)
{
lean_object* v___x_183_; lean_object* v___x_184_; 
lean_dec(v___x_180_);
lean_dec(v___x_174_);
v___x_183_ = lean_box(0);
v___x_184_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_184_, 0, v___x_183_);
lean_ctor_set(v___x_184_, 1, v_a_168_);
return v___x_184_;
}
else
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v_ref_187_; uint8_t v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_185_ = l_Lean_Syntax_getArg(v___x_180_, v___x_173_);
v___x_186_ = l_Lean_Syntax_getArg(v___x_180_, v___x_179_);
lean_dec(v___x_180_);
v_ref_187_ = l_Lean_replaceRef(v___x_174_, v_a_167_);
lean_dec(v___x_174_);
v___x_188_ = 0;
v___x_189_ = l_Lean_SourceInfo_fromRef(v_ref_187_, v___x_188_);
lean_dec(v_ref_187_);
v___x_190_ = ((lean_object*)(l_Std_HashSet_Raw_term___x7em___00__closed__4));
v___x_191_ = ((lean_object*)(l_Std_HashSet_Raw_term___x7em___00__closed__7));
lean_inc(v___x_189_);
v___x_192_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_192_, 0, v___x_189_);
lean_ctor_set(v___x_192_, 1, v___x_191_);
v___x_193_ = l_Lean_Syntax_node3(v___x_189_, v___x_190_, v___x_185_, v___x_192_, v___x_186_);
v___x_194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_193_);
lean_ctor_set(v___x_194_, 1, v_a_168_);
return v___x_194_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1___boxed(lean_object* v_x_195_, lean_object* v_a_196_, lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l_Std_HashSet_Raw___aux__Std__Data__HashSet__Raw______unexpand__Std__HashSet__Raw__Equiv__1(v_x_195_, v_a_196_, v_a_197_);
lean_dec(v_a_196_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_insert___redArg(lean_object* v_inst_199_, lean_object* v_inst_200_, lean_object* v_m_201_, lean_object* v_a_202_){
_start:
{
lean_object* v_buckets_203_; lean_object* v___x_204_; lean_object* v___x_205_; uint8_t v___x_206_; 
v_buckets_203_ = lean_ctor_get(v_m_201_, 1);
v___x_204_ = lean_unsigned_to_nat(0u);
v___x_205_ = lean_array_get_size(v_buckets_203_);
v___x_206_ = lean_nat_dec_lt(v___x_204_, v___x_205_);
if (v___x_206_ == 0)
{
lean_dec(v_a_202_);
lean_dec_ref(v_inst_200_);
lean_dec_ref(v_inst_199_);
return v_m_201_;
}
else
{
lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_207_ = lean_box(0);
v___x_208_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_inst_199_, v_inst_200_, v_m_201_, v_a_202_, v___x_207_);
return v___x_208_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_insert(lean_object* v_00_u03b1_209_, lean_object* v_inst_210_, lean_object* v_inst_211_, lean_object* v_m_212_, lean_object* v_a_213_){
_start:
{
lean_object* v_buckets_214_; lean_object* v___x_215_; lean_object* v___x_216_; uint8_t v___x_217_; 
v_buckets_214_ = lean_ctor_get(v_m_212_, 1);
v___x_215_ = lean_unsigned_to_nat(0u);
v___x_216_ = lean_array_get_size(v_buckets_214_);
v___x_217_ = lean_nat_dec_lt(v___x_215_, v___x_216_);
if (v___x_217_ == 0)
{
lean_dec(v_a_213_);
lean_dec_ref(v_inst_211_);
lean_dec_ref(v_inst_210_);
return v_m_212_;
}
else
{
lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_218_ = lean_box(0);
v___x_219_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_inst_210_, v_inst_211_, v_m_212_, v_a_213_, v___x_218_);
return v___x_219_;
}
}
}
static lean_object* _init_l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_220_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__0, &l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__0_once, _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__0);
v___x_221_ = lean_array_get_size(v___x_220_);
return v___x_221_;
}
}
static uint8_t _init_l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
v___x_222_ = lean_obj_once(&l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__0, &l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__0_once, _init_l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__0);
v___x_223_ = lean_unsigned_to_nat(0u);
v___x_224_ = lean_nat_dec_lt(v___x_223_, v___x_222_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0(lean_object* v_inst_225_, lean_object* v_inst_226_, lean_object* v_a_227_){
_start:
{
lean_object* v___x_228_; uint8_t v___x_229_; 
v___x_228_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1);
v___x_229_ = lean_uint8_once(&l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1, &l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1_once, _init_l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1);
if (v___x_229_ == 0)
{
lean_dec(v_a_227_);
lean_dec_ref(v_inst_226_);
lean_dec_ref(v_inst_225_);
return v___x_228_;
}
else
{
lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_230_ = lean_box(0);
v___x_231_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_inst_225_, v_inst_226_, v___x_228_, v_a_227_, v___x_230_);
return v___x_231_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg(lean_object* v_inst_232_, lean_object* v_inst_233_){
_start:
{
lean_object* v___f_234_; 
v___f_234_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0), 3, 2);
lean_closure_set(v___f_234_, 0, v_inst_232_);
lean_closure_set(v___f_234_, 1, v_inst_233_);
return v___f_234_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instSingletonOfBEqOfHashable(lean_object* v_00_u03b1_235_, lean_object* v_inst_236_, lean_object* v_inst_237_){
_start:
{
lean_object* v___f_238_; 
v___f_238_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0), 3, 2);
lean_closure_set(v___f_238_, 0, v_inst_236_);
lean_closure_set(v___f_238_, 1, v_inst_237_);
return v___f_238_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInsertOfBEqOfHashable___redArg___lam__0(lean_object* v_inst_239_, lean_object* v_inst_240_, lean_object* v_a_241_, lean_object* v_s_242_){
_start:
{
lean_object* v_buckets_243_; lean_object* v___x_244_; lean_object* v___x_245_; uint8_t v___x_246_; 
v_buckets_243_ = lean_ctor_get(v_s_242_, 1);
v___x_244_ = lean_unsigned_to_nat(0u);
v___x_245_ = lean_array_get_size(v_buckets_243_);
v___x_246_ = lean_nat_dec_lt(v___x_244_, v___x_245_);
if (v___x_246_ == 0)
{
lean_dec(v_a_241_);
lean_dec_ref(v_inst_240_);
lean_dec_ref(v_inst_239_);
return v_s_242_;
}
else
{
lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_247_ = lean_box(0);
v___x_248_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_inst_239_, v_inst_240_, v_s_242_, v_a_241_, v___x_247_);
return v___x_248_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInsertOfBEqOfHashable___redArg(lean_object* v_inst_249_, lean_object* v_inst_250_){
_start:
{
lean_object* v___f_251_; 
v___f_251_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_instInsertOfBEqOfHashable___redArg___lam__0), 4, 2);
lean_closure_set(v___f_251_, 0, v_inst_249_);
lean_closure_set(v___f_251_, 1, v_inst_250_);
return v___f_251_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInsertOfBEqOfHashable(lean_object* v_00_u03b1_252_, lean_object* v_inst_253_, lean_object* v_inst_254_){
_start:
{
lean_object* v___f_255_; 
v___f_255_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_instInsertOfBEqOfHashable___redArg___lam__0), 4, 2);
lean_closure_set(v___f_255_, 0, v_inst_253_);
lean_closure_set(v___f_255_, 1, v_inst_254_);
return v___f_255_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_containsThenInsert___redArg(lean_object* v_inst_256_, lean_object* v_inst_257_, lean_object* v_m_258_, lean_object* v_a_259_){
_start:
{
lean_object* v_size_260_; lean_object* v_buckets_261_; lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v_size_260_ = lean_ctor_get(v_m_258_, 0);
v_buckets_261_ = lean_ctor_get(v_m_258_, 1);
v___x_262_ = lean_unsigned_to_nat(0u);
v___x_263_ = lean_array_get_size(v_buckets_261_);
v___x_264_ = lean_nat_dec_lt(v___x_262_, v___x_263_);
if (v___x_264_ == 0)
{
lean_object* v___x_265_; lean_object* v___x_266_; 
lean_dec(v_a_259_);
lean_dec_ref(v_inst_257_);
lean_dec_ref(v_inst_256_);
v___x_265_ = lean_box(v___x_264_);
v___x_266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_266_, 0, v___x_265_);
lean_ctor_set(v___x_266_, 1, v_m_258_);
return v___x_266_;
}
else
{
lean_object* v___x_267_; uint64_t v___x_268_; uint64_t v___x_269_; uint64_t v___x_270_; uint64_t v___x_271_; uint64_t v_fold_272_; uint64_t v___x_273_; uint64_t v___x_274_; uint64_t v___x_275_; size_t v___x_276_; size_t v___x_277_; size_t v___x_278_; size_t v___x_279_; size_t v___x_280_; lean_object* v_bkt_281_; uint8_t v___x_282_; 
lean_inc_ref(v_inst_257_);
lean_inc_n(v_a_259_, 2);
v___x_267_ = lean_apply_1(v_inst_257_, v_a_259_);
v___x_268_ = 32ULL;
v___x_269_ = lean_unbox_uint64(v___x_267_);
v___x_270_ = lean_uint64_shift_right(v___x_269_, v___x_268_);
v___x_271_ = lean_unbox_uint64(v___x_267_);
lean_dec_ref(v___x_267_);
v_fold_272_ = lean_uint64_xor(v___x_271_, v___x_270_);
v___x_273_ = 16ULL;
v___x_274_ = lean_uint64_shift_right(v_fold_272_, v___x_273_);
v___x_275_ = lean_uint64_xor(v_fold_272_, v___x_274_);
v___x_276_ = lean_uint64_to_usize(v___x_275_);
v___x_277_ = lean_usize_of_nat(v___x_263_);
v___x_278_ = ((size_t)1ULL);
v___x_279_ = lean_usize_sub(v___x_277_, v___x_278_);
v___x_280_ = lean_usize_land(v___x_276_, v___x_279_);
v_bkt_281_ = lean_array_uget_borrowed(v_buckets_261_, v___x_280_);
lean_inc(v_bkt_281_);
v___x_282_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_256_, v_a_259_, v_bkt_281_);
if (v___x_282_ == 0)
{
lean_object* v___x_284_; uint8_t v_isShared_285_; uint8_t v_isSharedCheck_308_; 
lean_inc_ref(v_buckets_261_);
lean_inc(v_size_260_);
v_isSharedCheck_308_ = !lean_is_exclusive(v_m_258_);
if (v_isSharedCheck_308_ == 0)
{
lean_object* v_unused_309_; lean_object* v_unused_310_; 
v_unused_309_ = lean_ctor_get(v_m_258_, 1);
lean_dec(v_unused_309_);
v_unused_310_ = lean_ctor_get(v_m_258_, 0);
lean_dec(v_unused_310_);
v___x_284_ = v_m_258_;
v_isShared_285_ = v_isSharedCheck_308_;
goto v_resetjp_283_;
}
else
{
lean_dec(v_m_258_);
v___x_284_ = lean_box(0);
v_isShared_285_ = v_isSharedCheck_308_;
goto v_resetjp_283_;
}
v_resetjp_283_:
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v_size_x27_288_; lean_object* v___x_289_; lean_object* v_buckets_x27_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_286_ = lean_box(0);
v___x_287_ = lean_unsigned_to_nat(1u);
v_size_x27_288_ = lean_nat_add(v_size_260_, v___x_287_);
lean_dec(v_size_260_);
lean_inc(v_bkt_281_);
v___x_289_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_289_, 0, v_a_259_);
lean_ctor_set(v___x_289_, 1, v___x_286_);
lean_ctor_set(v___x_289_, 2, v_bkt_281_);
v_buckets_x27_290_ = lean_array_uset(v_buckets_261_, v___x_280_, v___x_289_);
v___x_291_ = lean_unsigned_to_nat(4u);
v___x_292_ = lean_nat_mul(v_size_x27_288_, v___x_291_);
v___x_293_ = lean_unsigned_to_nat(3u);
v___x_294_ = lean_nat_div(v___x_292_, v___x_293_);
lean_dec(v___x_292_);
v___x_295_ = lean_array_get_size(v_buckets_x27_290_);
v___x_296_ = lean_nat_dec_le(v___x_294_, v___x_295_);
lean_dec(v___x_294_);
if (v___x_296_ == 0)
{
lean_object* v_val_297_; lean_object* v___x_299_; 
v_val_297_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_257_, v_buckets_x27_290_);
if (v_isShared_285_ == 0)
{
lean_ctor_set(v___x_284_, 1, v_val_297_);
lean_ctor_set(v___x_284_, 0, v_size_x27_288_);
v___x_299_ = v___x_284_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v_size_x27_288_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_val_297_);
v___x_299_ = v_reuseFailAlloc_302_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
lean_object* v___x_300_; lean_object* v___x_301_; 
v___x_300_ = lean_box(v___x_282_);
v___x_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_301_, 0, v___x_300_);
lean_ctor_set(v___x_301_, 1, v___x_299_);
return v___x_301_;
}
}
else
{
lean_object* v___x_304_; 
lean_dec_ref(v_inst_257_);
if (v_isShared_285_ == 0)
{
lean_ctor_set(v___x_284_, 1, v_buckets_x27_290_);
lean_ctor_set(v___x_284_, 0, v_size_x27_288_);
v___x_304_ = v___x_284_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v_size_x27_288_);
lean_ctor_set(v_reuseFailAlloc_307_, 1, v_buckets_x27_290_);
v___x_304_ = v_reuseFailAlloc_307_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_305_ = lean_box(v___x_282_);
v___x_306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_305_);
lean_ctor_set(v___x_306_, 1, v___x_304_);
return v___x_306_;
}
}
}
}
else
{
lean_object* v___x_311_; lean_object* v___x_312_; 
lean_dec(v_a_259_);
lean_dec_ref(v_inst_257_);
v___x_311_ = lean_box(v___x_282_);
v___x_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_312_, 0, v___x_311_);
lean_ctor_set(v___x_312_, 1, v_m_258_);
return v___x_312_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_containsThenInsert(lean_object* v_00_u03b1_313_, lean_object* v_inst_314_, lean_object* v_inst_315_, lean_object* v_m_316_, lean_object* v_a_317_){
_start:
{
lean_object* v_size_318_; lean_object* v_buckets_319_; lean_object* v___x_320_; lean_object* v___x_321_; uint8_t v___x_322_; 
v_size_318_ = lean_ctor_get(v_m_316_, 0);
v_buckets_319_ = lean_ctor_get(v_m_316_, 1);
v___x_320_ = lean_unsigned_to_nat(0u);
v___x_321_ = lean_array_get_size(v_buckets_319_);
v___x_322_ = lean_nat_dec_lt(v___x_320_, v___x_321_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; lean_object* v___x_324_; 
lean_dec(v_a_317_);
lean_dec_ref(v_inst_315_);
lean_dec_ref(v_inst_314_);
v___x_323_ = lean_box(v___x_322_);
v___x_324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_324_, 0, v___x_323_);
lean_ctor_set(v___x_324_, 1, v_m_316_);
return v___x_324_;
}
else
{
lean_object* v___x_325_; uint64_t v___x_326_; uint64_t v___x_327_; uint64_t v___x_328_; uint64_t v___x_329_; uint64_t v_fold_330_; uint64_t v___x_331_; uint64_t v___x_332_; uint64_t v___x_333_; size_t v___x_334_; size_t v___x_335_; size_t v___x_336_; size_t v___x_337_; size_t v___x_338_; lean_object* v_bkt_339_; uint8_t v___x_340_; 
lean_inc_ref(v_inst_315_);
lean_inc_n(v_a_317_, 2);
v___x_325_ = lean_apply_1(v_inst_315_, v_a_317_);
v___x_326_ = 32ULL;
v___x_327_ = lean_unbox_uint64(v___x_325_);
v___x_328_ = lean_uint64_shift_right(v___x_327_, v___x_326_);
v___x_329_ = lean_unbox_uint64(v___x_325_);
lean_dec_ref(v___x_325_);
v_fold_330_ = lean_uint64_xor(v___x_329_, v___x_328_);
v___x_331_ = 16ULL;
v___x_332_ = lean_uint64_shift_right(v_fold_330_, v___x_331_);
v___x_333_ = lean_uint64_xor(v_fold_330_, v___x_332_);
v___x_334_ = lean_uint64_to_usize(v___x_333_);
v___x_335_ = lean_usize_of_nat(v___x_321_);
v___x_336_ = ((size_t)1ULL);
v___x_337_ = lean_usize_sub(v___x_335_, v___x_336_);
v___x_338_ = lean_usize_land(v___x_334_, v___x_337_);
v_bkt_339_ = lean_array_uget_borrowed(v_buckets_319_, v___x_338_);
lean_inc(v_bkt_339_);
v___x_340_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_314_, v_a_317_, v_bkt_339_);
if (v___x_340_ == 0)
{
lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_366_; 
lean_inc_ref(v_buckets_319_);
lean_inc(v_size_318_);
v_isSharedCheck_366_ = !lean_is_exclusive(v_m_316_);
if (v_isSharedCheck_366_ == 0)
{
lean_object* v_unused_367_; lean_object* v_unused_368_; 
v_unused_367_ = lean_ctor_get(v_m_316_, 1);
lean_dec(v_unused_367_);
v_unused_368_ = lean_ctor_get(v_m_316_, 0);
lean_dec(v_unused_368_);
v___x_342_ = v_m_316_;
v_isShared_343_ = v_isSharedCheck_366_;
goto v_resetjp_341_;
}
else
{
lean_dec(v_m_316_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_366_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v_size_x27_346_; lean_object* v___x_347_; lean_object* v_buckets_x27_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; uint8_t v___x_354_; 
v___x_344_ = lean_box(0);
v___x_345_ = lean_unsigned_to_nat(1u);
v_size_x27_346_ = lean_nat_add(v_size_318_, v___x_345_);
lean_dec(v_size_318_);
lean_inc(v_bkt_339_);
v___x_347_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_347_, 0, v_a_317_);
lean_ctor_set(v___x_347_, 1, v___x_344_);
lean_ctor_set(v___x_347_, 2, v_bkt_339_);
v_buckets_x27_348_ = lean_array_uset(v_buckets_319_, v___x_338_, v___x_347_);
v___x_349_ = lean_unsigned_to_nat(4u);
v___x_350_ = lean_nat_mul(v_size_x27_346_, v___x_349_);
v___x_351_ = lean_unsigned_to_nat(3u);
v___x_352_ = lean_nat_div(v___x_350_, v___x_351_);
lean_dec(v___x_350_);
v___x_353_ = lean_array_get_size(v_buckets_x27_348_);
v___x_354_ = lean_nat_dec_le(v___x_352_, v___x_353_);
lean_dec(v___x_352_);
if (v___x_354_ == 0)
{
lean_object* v_val_355_; lean_object* v___x_357_; 
v_val_355_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_315_, v_buckets_x27_348_);
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 1, v_val_355_);
lean_ctor_set(v___x_342_, 0, v_size_x27_346_);
v___x_357_ = v___x_342_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v_size_x27_346_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v_val_355_);
v___x_357_ = v_reuseFailAlloc_360_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_358_ = lean_box(v___x_340_);
v___x_359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
lean_ctor_set(v___x_359_, 1, v___x_357_);
return v___x_359_;
}
}
else
{
lean_object* v___x_362_; 
lean_dec_ref(v_inst_315_);
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 1, v_buckets_x27_348_);
lean_ctor_set(v___x_342_, 0, v_size_x27_346_);
v___x_362_ = v___x_342_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v_size_x27_346_);
lean_ctor_set(v_reuseFailAlloc_365_, 1, v_buckets_x27_348_);
v___x_362_ = v_reuseFailAlloc_365_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = lean_box(v___x_340_);
v___x_364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_364_, 0, v___x_363_);
lean_ctor_set(v___x_364_, 1, v___x_362_);
return v___x_364_;
}
}
}
}
else
{
lean_object* v___x_369_; lean_object* v___x_370_; 
lean_dec(v_a_317_);
lean_dec_ref(v_inst_315_);
v___x_369_ = lean_box(v___x_340_);
v___x_370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
lean_ctor_set(v___x_370_, 1, v_m_316_);
return v___x_370_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_contains___redArg(lean_object* v_inst_371_, lean_object* v_inst_372_, lean_object* v_m_373_, lean_object* v_a_374_){
_start:
{
lean_object* v_buckets_375_; lean_object* v___x_376_; lean_object* v___x_377_; uint8_t v___x_378_; 
v_buckets_375_ = lean_ctor_get(v_m_373_, 1);
v___x_376_ = lean_unsigned_to_nat(0u);
v___x_377_ = lean_array_get_size(v_buckets_375_);
v___x_378_ = lean_nat_dec_lt(v___x_376_, v___x_377_);
if (v___x_378_ == 0)
{
lean_dec(v_a_374_);
lean_dec_ref(v_inst_372_);
lean_dec_ref(v_inst_371_);
return v___x_378_;
}
else
{
uint8_t v___x_379_; 
v___x_379_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_inst_371_, v_inst_372_, v_m_373_, v_a_374_);
return v___x_379_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_contains___redArg___boxed(lean_object* v_inst_380_, lean_object* v_inst_381_, lean_object* v_m_382_, lean_object* v_a_383_){
_start:
{
uint8_t v_res_384_; lean_object* v_r_385_; 
v_res_384_ = l_Std_HashSet_Raw_contains___redArg(v_inst_380_, v_inst_381_, v_m_382_, v_a_383_);
lean_dec_ref(v_m_382_);
v_r_385_ = lean_box(v_res_384_);
return v_r_385_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_contains(lean_object* v_00_u03b1_386_, lean_object* v_inst_387_, lean_object* v_inst_388_, lean_object* v_m_389_, lean_object* v_a_390_){
_start:
{
lean_object* v_buckets_391_; lean_object* v___x_392_; lean_object* v___x_393_; uint8_t v___x_394_; 
v_buckets_391_ = lean_ctor_get(v_m_389_, 1);
v___x_392_ = lean_unsigned_to_nat(0u);
v___x_393_ = lean_array_get_size(v_buckets_391_);
v___x_394_ = lean_nat_dec_lt(v___x_392_, v___x_393_);
if (v___x_394_ == 0)
{
lean_dec(v_a_390_);
lean_dec_ref(v_inst_388_);
lean_dec_ref(v_inst_387_);
return v___x_394_;
}
else
{
uint8_t v___x_395_; 
v___x_395_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_inst_387_, v_inst_388_, v_m_389_, v_a_390_);
return v___x_395_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_contains___boxed(lean_object* v_00_u03b1_396_, lean_object* v_inst_397_, lean_object* v_inst_398_, lean_object* v_m_399_, lean_object* v_a_400_){
_start:
{
uint8_t v_res_401_; lean_object* v_r_402_; 
v_res_401_ = l_Std_HashSet_Raw_contains(v_00_u03b1_396_, v_inst_397_, v_inst_398_, v_m_399_, v_a_400_);
lean_dec_ref(v_m_399_);
v_r_402_ = lean_box(v_res_401_);
return v_r_402_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instMembershipOfBEqOfHashable___redArg(){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = lean_box(0);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instMembershipOfBEqOfHashable___redArg___boxed(lean_object* v___dummy_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_Std_HashSet_Raw_instMembershipOfBEqOfHashable___redArg();
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instMembershipOfBEqOfHashable(lean_object* v_00_u03b1_407_, lean_object* v_inst_408_, lean_object* v_inst_409_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = lean_box(0);
return v___x_410_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instMembershipOfBEqOfHashable___boxed(lean_object* v_00_u03b1_411_, lean_object* v_inst_412_, lean_object* v_inst_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l_Std_HashSet_Raw_instMembershipOfBEqOfHashable(v_00_u03b1_411_, v_inst_412_, v_inst_413_);
lean_dec_ref(v_inst_413_);
lean_dec_ref(v_inst_412_);
return v_res_414_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_instDecidableMem___redArg(lean_object* v_inst_415_, lean_object* v_inst_416_, lean_object* v_m_417_, lean_object* v_a_418_){
_start:
{
uint8_t v___x_419_; 
v___x_419_ = l_Std_DHashMap_Raw_instDecidableMem___redArg(v_inst_415_, v_inst_416_, v_m_417_, v_a_418_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instDecidableMem___redArg___boxed(lean_object* v_inst_420_, lean_object* v_inst_421_, lean_object* v_m_422_, lean_object* v_a_423_){
_start:
{
uint8_t v_res_424_; lean_object* v_r_425_; 
v_res_424_ = l_Std_HashSet_Raw_instDecidableMem___redArg(v_inst_420_, v_inst_421_, v_m_422_, v_a_423_);
lean_dec_ref(v_m_422_);
v_r_425_ = lean_box(v_res_424_);
return v_r_425_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_instDecidableMem(lean_object* v_00_u03b1_426_, lean_object* v_inst_427_, lean_object* v_inst_428_, lean_object* v_m_429_, lean_object* v_a_430_){
_start:
{
uint8_t v___x_431_; 
v___x_431_ = l_Std_DHashMap_Raw_instDecidableMem___redArg(v_inst_427_, v_inst_428_, v_m_429_, v_a_430_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instDecidableMem___boxed(lean_object* v_00_u03b1_432_, lean_object* v_inst_433_, lean_object* v_inst_434_, lean_object* v_m_435_, lean_object* v_a_436_){
_start:
{
uint8_t v_res_437_; lean_object* v_r_438_; 
v_res_437_ = l_Std_HashSet_Raw_instDecidableMem(v_00_u03b1_432_, v_inst_433_, v_inst_434_, v_m_435_, v_a_436_);
lean_dec_ref(v_m_435_);
v_r_438_ = lean_box(v_res_437_);
return v_r_438_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_erase___redArg(lean_object* v_inst_439_, lean_object* v_inst_440_, lean_object* v_m_441_, lean_object* v_a_442_){
_start:
{
lean_object* v_buckets_443_; lean_object* v___x_444_; lean_object* v___x_445_; uint8_t v___x_446_; 
v_buckets_443_ = lean_ctor_get(v_m_441_, 1);
v___x_444_ = lean_unsigned_to_nat(0u);
v___x_445_ = lean_array_get_size(v_buckets_443_);
v___x_446_ = lean_nat_dec_lt(v___x_444_, v___x_445_);
if (v___x_446_ == 0)
{
lean_dec(v_a_442_);
lean_dec_ref(v_inst_440_);
lean_dec_ref(v_inst_439_);
return v_m_441_;
}
else
{
lean_object* v___x_447_; 
v___x_447_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v_inst_439_, v_inst_440_, v_m_441_, v_a_442_);
return v___x_447_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_erase(lean_object* v_00_u03b1_448_, lean_object* v_inst_449_, lean_object* v_inst_450_, lean_object* v_m_451_, lean_object* v_a_452_){
_start:
{
lean_object* v_buckets_453_; lean_object* v___x_454_; lean_object* v___x_455_; uint8_t v___x_456_; 
v_buckets_453_ = lean_ctor_get(v_m_451_, 1);
v___x_454_ = lean_unsigned_to_nat(0u);
v___x_455_ = lean_array_get_size(v_buckets_453_);
v___x_456_ = lean_nat_dec_lt(v___x_454_, v___x_455_);
if (v___x_456_ == 0)
{
lean_dec(v_a_452_);
lean_dec_ref(v_inst_450_);
lean_dec_ref(v_inst_449_);
return v_m_451_;
}
else
{
lean_object* v___x_457_; 
v___x_457_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v_inst_449_, v_inst_450_, v_m_451_, v_a_452_);
return v___x_457_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_size___redArg(lean_object* v_m_458_){
_start:
{
lean_object* v_size_459_; 
v_size_459_ = lean_ctor_get(v_m_458_, 0);
lean_inc(v_size_459_);
return v_size_459_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_size___redArg___boxed(lean_object* v_m_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l_Std_HashSet_Raw_size___redArg(v_m_460_);
lean_dec_ref(v_m_460_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_size(lean_object* v_00_u03b1_462_, lean_object* v_m_463_){
_start:
{
lean_object* v_size_464_; 
v_size_464_ = lean_ctor_get(v_m_463_, 0);
lean_inc(v_size_464_);
return v_size_464_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_size___boxed(lean_object* v_00_u03b1_465_, lean_object* v_m_466_){
_start:
{
lean_object* v_res_467_; 
v_res_467_ = l_Std_HashSet_Raw_size(v_00_u03b1_465_, v_m_466_);
lean_dec_ref(v_m_466_);
return v_res_467_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x3f___redArg(lean_object* v_inst_468_, lean_object* v_inst_469_, lean_object* v_m_470_, lean_object* v_a_471_){
_start:
{
lean_object* v_buckets_472_; lean_object* v___x_473_; lean_object* v___x_474_; uint8_t v___x_475_; 
v_buckets_472_ = lean_ctor_get(v_m_470_, 1);
v___x_473_ = lean_unsigned_to_nat(0u);
v___x_474_ = lean_array_get_size(v_buckets_472_);
v___x_475_ = lean_nat_dec_lt(v___x_473_, v___x_474_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; 
lean_dec(v_a_471_);
lean_dec_ref(v_inst_469_);
lean_dec_ref(v_inst_468_);
v___x_476_ = lean_box(0);
return v___x_476_;
}
else
{
lean_object* v___x_477_; 
v___x_477_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(v_inst_468_, v_inst_469_, v_m_470_, v_a_471_);
return v___x_477_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x3f___redArg___boxed(lean_object* v_inst_478_, lean_object* v_inst_479_, lean_object* v_m_480_, lean_object* v_a_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l_Std_HashSet_Raw_get_x3f___redArg(v_inst_478_, v_inst_479_, v_m_480_, v_a_481_);
lean_dec_ref(v_m_480_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x3f(lean_object* v_00_u03b1_483_, lean_object* v_inst_484_, lean_object* v_inst_485_, lean_object* v_m_486_, lean_object* v_a_487_){
_start:
{
lean_object* v_buckets_488_; lean_object* v___x_489_; lean_object* v___x_490_; uint8_t v___x_491_; 
v_buckets_488_ = lean_ctor_get(v_m_486_, 1);
v___x_489_ = lean_unsigned_to_nat(0u);
v___x_490_ = lean_array_get_size(v_buckets_488_);
v___x_491_ = lean_nat_dec_lt(v___x_489_, v___x_490_);
if (v___x_491_ == 0)
{
lean_object* v___x_492_; 
lean_dec(v_a_487_);
lean_dec_ref(v_inst_485_);
lean_dec_ref(v_inst_484_);
v___x_492_ = lean_box(0);
return v___x_492_;
}
else
{
lean_object* v___x_493_; 
v___x_493_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(v_inst_484_, v_inst_485_, v_m_486_, v_a_487_);
return v___x_493_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x3f___boxed(lean_object* v_00_u03b1_494_, lean_object* v_inst_495_, lean_object* v_inst_496_, lean_object* v_m_497_, lean_object* v_a_498_){
_start:
{
lean_object* v_res_499_; 
v_res_499_ = l_Std_HashSet_Raw_get_x3f(v_00_u03b1_494_, v_inst_495_, v_inst_496_, v_m_497_, v_a_498_);
lean_dec_ref(v_m_497_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get___redArg(lean_object* v_inst_500_, lean_object* v_inst_501_, lean_object* v_m_502_, lean_object* v_a_503_){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg(v_inst_500_, v_inst_501_, v_m_502_, v_a_503_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get___redArg___boxed(lean_object* v_inst_505_, lean_object* v_inst_506_, lean_object* v_m_507_, lean_object* v_a_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_Std_HashSet_Raw_get___redArg(v_inst_505_, v_inst_506_, v_m_507_, v_a_508_);
lean_dec_ref(v_m_507_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get(lean_object* v_00_u03b1_510_, lean_object* v_inst_511_, lean_object* v_inst_512_, lean_object* v_m_513_, lean_object* v_a_514_, lean_object* v_h_515_){
_start:
{
lean_object* v___x_516_; 
v___x_516_ = l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg(v_inst_511_, v_inst_512_, v_m_513_, v_a_514_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get___boxed(lean_object* v_00_u03b1_517_, lean_object* v_inst_518_, lean_object* v_inst_519_, lean_object* v_m_520_, lean_object* v_a_521_, lean_object* v_h_522_){
_start:
{
lean_object* v_res_523_; 
v_res_523_ = l_Std_HashSet_Raw_get(v_00_u03b1_517_, v_inst_518_, v_inst_519_, v_m_520_, v_a_521_, v_h_522_);
lean_dec_ref(v_m_520_);
return v_res_523_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_getD___redArg(lean_object* v_inst_524_, lean_object* v_inst_525_, lean_object* v_m_526_, lean_object* v_a_527_, lean_object* v_fallback_528_){
_start:
{
lean_object* v_buckets_529_; lean_object* v___x_530_; lean_object* v___x_531_; uint8_t v___x_532_; 
v_buckets_529_ = lean_ctor_get(v_m_526_, 1);
v___x_530_ = lean_unsigned_to_nat(0u);
v___x_531_ = lean_array_get_size(v_buckets_529_);
v___x_532_ = lean_nat_dec_lt(v___x_530_, v___x_531_);
if (v___x_532_ == 0)
{
lean_dec(v_a_527_);
lean_dec_ref(v_inst_525_);
lean_dec_ref(v_inst_524_);
lean_inc(v_fallback_528_);
return v_fallback_528_;
}
else
{
lean_object* v___x_533_; 
v___x_533_ = l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg(v_inst_524_, v_inst_525_, v_m_526_, v_a_527_, v_fallback_528_);
return v___x_533_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_getD___redArg___boxed(lean_object* v_inst_534_, lean_object* v_inst_535_, lean_object* v_m_536_, lean_object* v_a_537_, lean_object* v_fallback_538_){
_start:
{
lean_object* v_res_539_; 
v_res_539_ = l_Std_HashSet_Raw_getD___redArg(v_inst_534_, v_inst_535_, v_m_536_, v_a_537_, v_fallback_538_);
lean_dec(v_fallback_538_);
lean_dec_ref(v_m_536_);
return v_res_539_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_getD(lean_object* v_00_u03b1_540_, lean_object* v_inst_541_, lean_object* v_inst_542_, lean_object* v_m_543_, lean_object* v_a_544_, lean_object* v_fallback_545_){
_start:
{
lean_object* v_buckets_546_; lean_object* v___x_547_; lean_object* v___x_548_; uint8_t v___x_549_; 
v_buckets_546_ = lean_ctor_get(v_m_543_, 1);
v___x_547_ = lean_unsigned_to_nat(0u);
v___x_548_ = lean_array_get_size(v_buckets_546_);
v___x_549_ = lean_nat_dec_lt(v___x_547_, v___x_548_);
if (v___x_549_ == 0)
{
lean_dec(v_a_544_);
lean_dec_ref(v_inst_542_);
lean_dec_ref(v_inst_541_);
lean_inc(v_fallback_545_);
return v_fallback_545_;
}
else
{
lean_object* v___x_550_; 
v___x_550_ = l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg(v_inst_541_, v_inst_542_, v_m_543_, v_a_544_, v_fallback_545_);
return v___x_550_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_getD___boxed(lean_object* v_00_u03b1_551_, lean_object* v_inst_552_, lean_object* v_inst_553_, lean_object* v_m_554_, lean_object* v_a_555_, lean_object* v_fallback_556_){
_start:
{
lean_object* v_res_557_; 
v_res_557_ = l_Std_HashSet_Raw_getD(v_00_u03b1_551_, v_inst_552_, v_inst_553_, v_m_554_, v_a_555_, v_fallback_556_);
lean_dec(v_fallback_556_);
lean_dec_ref(v_m_554_);
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x21___redArg(lean_object* v_inst_558_, lean_object* v_inst_559_, lean_object* v_inst_560_, lean_object* v_m_561_, lean_object* v_a_562_){
_start:
{
lean_object* v_buckets_563_; lean_object* v___x_564_; lean_object* v___x_565_; uint8_t v___x_566_; 
v_buckets_563_ = lean_ctor_get(v_m_561_, 1);
v___x_564_ = lean_unsigned_to_nat(0u);
v___x_565_ = lean_array_get_size(v_buckets_563_);
v___x_566_ = lean_nat_dec_lt(v___x_564_, v___x_565_);
if (v___x_566_ == 0)
{
lean_dec(v_a_562_);
lean_dec_ref(v_inst_559_);
lean_dec_ref(v_inst_558_);
lean_inc(v_inst_560_);
return v_inst_560_;
}
else
{
lean_object* v___x_567_; 
v___x_567_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg(v_inst_558_, v_inst_559_, v_inst_560_, v_m_561_, v_a_562_);
return v___x_567_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x21___redArg___boxed(lean_object* v_inst_568_, lean_object* v_inst_569_, lean_object* v_inst_570_, lean_object* v_m_571_, lean_object* v_a_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l_Std_HashSet_Raw_get_x21___redArg(v_inst_568_, v_inst_569_, v_inst_570_, v_m_571_, v_a_572_);
lean_dec_ref(v_m_571_);
lean_dec(v_inst_570_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x21(lean_object* v_00_u03b1_574_, lean_object* v_inst_575_, lean_object* v_inst_576_, lean_object* v_inst_577_, lean_object* v_m_578_, lean_object* v_a_579_){
_start:
{
lean_object* v_buckets_580_; lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v___x_583_; 
v_buckets_580_ = lean_ctor_get(v_m_578_, 1);
v___x_581_ = lean_unsigned_to_nat(0u);
v___x_582_ = lean_array_get_size(v_buckets_580_);
v___x_583_ = lean_nat_dec_lt(v___x_581_, v___x_582_);
if (v___x_583_ == 0)
{
lean_dec(v_a_579_);
lean_dec_ref(v_inst_576_);
lean_dec_ref(v_inst_575_);
lean_inc(v_inst_577_);
return v_inst_577_;
}
else
{
lean_object* v___x_584_; 
v___x_584_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg(v_inst_575_, v_inst_576_, v_inst_577_, v_m_578_, v_a_579_);
return v___x_584_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_get_x21___boxed(lean_object* v_00_u03b1_585_, lean_object* v_inst_586_, lean_object* v_inst_587_, lean_object* v_inst_588_, lean_object* v_m_589_, lean_object* v_a_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Std_HashSet_Raw_get_x21(v_00_u03b1_585_, v_inst_586_, v_inst_587_, v_inst_588_, v_m_589_, v_a_590_);
lean_dec_ref(v_m_589_);
lean_dec(v_inst_588_);
return v_res_591_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_isEmpty___redArg(lean_object* v_m_592_){
_start:
{
lean_object* v_size_593_; lean_object* v___x_594_; uint8_t v___x_595_; 
v_size_593_ = lean_ctor_get(v_m_592_, 0);
v___x_594_ = lean_unsigned_to_nat(0u);
v___x_595_ = lean_nat_dec_eq(v_size_593_, v___x_594_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_isEmpty___redArg___boxed(lean_object* v_m_596_){
_start:
{
uint8_t v_res_597_; lean_object* v_r_598_; 
v_res_597_ = l_Std_HashSet_Raw_isEmpty___redArg(v_m_596_);
lean_dec_ref(v_m_596_);
v_r_598_ = lean_box(v_res_597_);
return v_r_598_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_isEmpty(lean_object* v_00_u03b1_599_, lean_object* v_m_600_){
_start:
{
lean_object* v_size_601_; lean_object* v___x_602_; uint8_t v___x_603_; 
v_size_601_ = lean_ctor_get(v_m_600_, 0);
v___x_602_ = lean_unsigned_to_nat(0u);
v___x_603_ = lean_nat_dec_eq(v_size_601_, v___x_602_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_isEmpty___boxed(lean_object* v_00_u03b1_604_, lean_object* v_m_605_){
_start:
{
uint8_t v_res_606_; lean_object* v_r_607_; 
v_res_606_ = l_Std_HashSet_Raw_isEmpty(v_00_u03b1_604_, v_m_605_);
lean_dec_ref(v_m_605_);
v_r_607_ = lean_box(v_res_606_);
return v_r_607_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toList___redArg___lam__0(lean_object* v_a_608_, lean_object* v_b_609_, lean_object* v_d_610_){
_start:
{
lean_object* v___x_611_; 
v___x_611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_611_, 0, v_a_608_);
lean_ctor_set(v___x_611_, 1, v_d_610_);
return v___x_611_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toList___redArg___lam__1(lean_object* v___x_612_, lean_object* v___f_613_, lean_object* v_l_614_, lean_object* v_acc_615_){
_start:
{
lean_object* v___x_616_; 
v___x_616_ = l_Std_DHashMap_Internal_AssocList_foldrM___redArg(v___x_612_, v___f_613_, v_acc_615_, v_l_614_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toList___redArg(lean_object* v_m_640_){
_start:
{
lean_object* v___x_641_; lean_object* v_buckets_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; uint8_t v___x_646_; 
v___x_641_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v_buckets_642_ = lean_ctor_get(v_m_640_, 1);
lean_inc_ref(v_buckets_642_);
lean_dec_ref(v_m_640_);
v___x_643_ = lean_box(0);
v___x_644_ = lean_array_get_size(v_buckets_642_);
v___x_645_ = lean_unsigned_to_nat(0u);
v___x_646_ = lean_nat_dec_lt(v___x_645_, v___x_644_);
if (v___x_646_ == 0)
{
lean_dec_ref(v_buckets_642_);
return v___x_643_;
}
else
{
lean_object* v___f_647_; size_t v___x_648_; size_t v___x_649_; lean_object* v___x_650_; 
v___f_647_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__11));
v___x_648_ = lean_usize_of_nat(v___x_644_);
v___x_649_ = ((size_t)0ULL);
v___x_650_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_641_, v___f_647_, v_buckets_642_, v___x_648_, v___x_649_, v___x_643_);
return v___x_650_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toList(lean_object* v_00_u03b1_651_, lean_object* v_m_652_){
_start:
{
lean_object* v___x_653_; lean_object* v_buckets_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; uint8_t v___x_658_; 
v___x_653_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v_buckets_654_ = lean_ctor_get(v_m_652_, 1);
lean_inc_ref(v_buckets_654_);
lean_dec_ref(v_m_652_);
v___x_655_ = lean_box(0);
v___x_656_ = lean_array_get_size(v_buckets_654_);
v___x_657_ = lean_unsigned_to_nat(0u);
v___x_658_ = lean_nat_dec_lt(v___x_657_, v___x_656_);
if (v___x_658_ == 0)
{
lean_dec_ref(v_buckets_654_);
return v___x_655_;
}
else
{
lean_object* v___f_659_; size_t v___x_660_; size_t v___x_661_; lean_object* v___x_662_; 
v___f_659_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__11));
v___x_660_ = lean_usize_of_nat(v___x_656_);
v___x_661_ = ((size_t)0ULL);
v___x_662_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_653_, v___f_659_, v_buckets_654_, v___x_660_, v___x_661_, v___x_655_);
return v___x_662_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_ofList___redArg(lean_object* v_inst_667_, lean_object* v_inst_668_, lean_object* v_l_669_){
_start:
{
lean_object* v___x_670_; uint8_t v___x_671_; 
v___x_670_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1);
v___x_671_ = lean_uint8_once(&l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1, &l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1_once, _init_l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1);
if (v___x_671_ == 0)
{
lean_dec(v_l_669_);
lean_dec_ref(v_inst_668_);
lean_dec_ref(v_inst_667_);
return v___x_670_;
}
else
{
lean_object* v___f_672_; lean_object* v___x_673_; 
v___f_672_ = ((lean_object*)(l_Std_HashSet_Raw_ofList___redArg___closed__1));
v___x_673_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v___f_672_, v_inst_667_, v_inst_668_, v___x_670_, v_l_669_);
return v___x_673_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_ofList(lean_object* v_00_u03b1_674_, lean_object* v_inst_675_, lean_object* v_inst_676_, lean_object* v_l_677_){
_start:
{
lean_object* v___x_678_; uint8_t v___x_679_; 
v___x_678_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1);
v___x_679_ = lean_uint8_once(&l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1, &l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1_once, _init_l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1);
if (v___x_679_ == 0)
{
lean_dec(v_l_677_);
lean_dec_ref(v_inst_676_);
lean_dec_ref(v_inst_675_);
return v___x_678_;
}
else
{
lean_object* v___f_680_; lean_object* v___x_681_; 
v___f_680_ = ((lean_object*)(l_Std_HashSet_Raw_ofList___redArg___closed__1));
v___x_681_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v___f_680_, v_inst_675_, v_inst_676_, v___x_678_, v_l_677_);
return v___x_681_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_foldM___redArg___lam__0(lean_object* v_f_682_, lean_object* v_b_683_, lean_object* v_a_684_, lean_object* v_x_685_){
_start:
{
lean_object* v___x_686_; 
v___x_686_ = lean_apply_2(v_f_682_, v_b_683_, v_a_684_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_foldM___redArg___lam__1(lean_object* v_inst_687_, lean_object* v___f_688_, lean_object* v_acc_689_, lean_object* v_l_690_){
_start:
{
lean_object* v___x_691_; 
v___x_691_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v_inst_687_, v___f_688_, v_acc_689_, v_l_690_);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_foldM___redArg(lean_object* v_inst_692_, lean_object* v_f_693_, lean_object* v_init_694_, lean_object* v_b_695_){
_start:
{
lean_object* v_toApplicative_696_; lean_object* v_buckets_697_; lean_object* v_toPure_698_; lean_object* v___x_699_; lean_object* v___x_700_; uint8_t v___x_701_; 
v_toApplicative_696_ = lean_ctor_get(v_inst_692_, 0);
v_buckets_697_ = lean_ctor_get(v_b_695_, 1);
lean_inc_ref(v_buckets_697_);
lean_dec_ref(v_b_695_);
v_toPure_698_ = lean_ctor_get(v_toApplicative_696_, 1);
v___x_699_ = lean_unsigned_to_nat(0u);
v___x_700_ = lean_array_get_size(v_buckets_697_);
v___x_701_ = lean_nat_dec_lt(v___x_699_, v___x_700_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; 
lean_inc(v_toPure_698_);
lean_dec_ref(v_buckets_697_);
lean_dec(v_f_693_);
lean_dec_ref(v_inst_692_);
v___x_702_ = lean_apply_2(v_toPure_698_, lean_box(0), v_init_694_);
return v___x_702_;
}
else
{
lean_object* v___f_703_; lean_object* v___f_704_; size_t v___x_705_; size_t v___x_706_; lean_object* v___x_707_; 
v___f_703_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_foldM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_703_, 0, v_f_693_);
lean_inc_ref(v_inst_692_);
v___f_704_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_foldM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_704_, 0, v_inst_692_);
lean_closure_set(v___f_704_, 1, v___f_703_);
v___x_705_ = ((size_t)0ULL);
v___x_706_ = lean_usize_of_nat(v___x_700_);
v___x_707_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_692_, v___f_704_, v_buckets_697_, v___x_705_, v___x_706_, v_init_694_);
return v___x_707_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_foldM(lean_object* v_00_u03b1_708_, lean_object* v_m_709_, lean_object* v_inst_710_, lean_object* v_00_u03b2_711_, lean_object* v_f_712_, lean_object* v_init_713_, lean_object* v_b_714_){
_start:
{
lean_object* v_toApplicative_715_; lean_object* v_buckets_716_; lean_object* v_toPure_717_; lean_object* v___x_718_; lean_object* v___x_719_; uint8_t v___x_720_; 
v_toApplicative_715_ = lean_ctor_get(v_inst_710_, 0);
v_buckets_716_ = lean_ctor_get(v_b_714_, 1);
lean_inc_ref(v_buckets_716_);
lean_dec_ref(v_b_714_);
v_toPure_717_ = lean_ctor_get(v_toApplicative_715_, 1);
v___x_718_ = lean_unsigned_to_nat(0u);
v___x_719_ = lean_array_get_size(v_buckets_716_);
v___x_720_ = lean_nat_dec_lt(v___x_718_, v___x_719_);
if (v___x_720_ == 0)
{
lean_object* v___x_721_; 
lean_inc(v_toPure_717_);
lean_dec_ref(v_buckets_716_);
lean_dec(v_f_712_);
lean_dec_ref(v_inst_710_);
v___x_721_ = lean_apply_2(v_toPure_717_, lean_box(0), v_init_713_);
return v___x_721_;
}
else
{
lean_object* v___f_722_; lean_object* v___f_723_; size_t v___x_724_; size_t v___x_725_; lean_object* v___x_726_; 
v___f_722_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_foldM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_722_, 0, v_f_712_);
lean_inc_ref(v_inst_710_);
v___f_723_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_foldM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_723_, 0, v_inst_710_);
lean_closure_set(v___f_723_, 1, v___f_722_);
v___x_724_ = ((size_t)0ULL);
v___x_725_ = lean_usize_of_nat(v___x_719_);
v___x_726_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_710_, v___f_723_, v_buckets_716_, v___x_724_, v___x_725_, v_init_713_);
return v___x_726_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_fold___redArg___lam__0(lean_object* v_f_727_, lean_object* v_x1_728_, lean_object* v_x2_729_, lean_object* v_x3_730_){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = lean_apply_2(v_f_727_, v_x1_728_, v_x2_729_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_fold___redArg___lam__1(lean_object* v___x_732_, lean_object* v___f_733_, lean_object* v_acc_734_, lean_object* v_l_735_){
_start:
{
lean_object* v___x_736_; 
v___x_736_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_732_, v___f_733_, v_acc_734_, v_l_735_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_fold___redArg(lean_object* v_f_737_, lean_object* v_init_738_, lean_object* v_m_739_){
_start:
{
lean_object* v___x_740_; lean_object* v_buckets_741_; lean_object* v___x_742_; lean_object* v___x_743_; uint8_t v___x_744_; 
v___x_740_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v_buckets_741_ = lean_ctor_get(v_m_739_, 1);
lean_inc_ref(v_buckets_741_);
lean_dec_ref(v_m_739_);
v___x_742_ = lean_unsigned_to_nat(0u);
v___x_743_ = lean_array_get_size(v_buckets_741_);
v___x_744_ = lean_nat_dec_lt(v___x_742_, v___x_743_);
if (v___x_744_ == 0)
{
lean_dec_ref(v_buckets_741_);
lean_dec(v_f_737_);
return v_init_738_;
}
else
{
lean_object* v___f_745_; lean_object* v___f_746_; size_t v___x_747_; size_t v___x_748_; lean_object* v___x_749_; 
v___f_745_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_745_, 0, v_f_737_);
v___f_746_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_fold___redArg___lam__1), 4, 2);
lean_closure_set(v___f_746_, 0, v___x_740_);
lean_closure_set(v___f_746_, 1, v___f_745_);
v___x_747_ = ((size_t)0ULL);
v___x_748_ = lean_usize_of_nat(v___x_743_);
v___x_749_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_740_, v___f_746_, v_buckets_741_, v___x_747_, v___x_748_, v_init_738_);
return v___x_749_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_fold(lean_object* v_00_u03b1_750_, lean_object* v_00_u03b2_751_, lean_object* v_f_752_, lean_object* v_init_753_, lean_object* v_m_754_){
_start:
{
lean_object* v___x_755_; lean_object* v_buckets_756_; lean_object* v___x_757_; lean_object* v___x_758_; uint8_t v___x_759_; 
v___x_755_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v_buckets_756_ = lean_ctor_get(v_m_754_, 1);
lean_inc_ref(v_buckets_756_);
lean_dec_ref(v_m_754_);
v___x_757_ = lean_unsigned_to_nat(0u);
v___x_758_ = lean_array_get_size(v_buckets_756_);
v___x_759_ = lean_nat_dec_lt(v___x_757_, v___x_758_);
if (v___x_759_ == 0)
{
lean_dec_ref(v_buckets_756_);
lean_dec(v_f_752_);
return v_init_753_;
}
else
{
lean_object* v___f_760_; lean_object* v___f_761_; size_t v___x_762_; size_t v___x_763_; lean_object* v___x_764_; 
v___f_760_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_760_, 0, v_f_752_);
v___f_761_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_fold___redArg___lam__1), 4, 2);
lean_closure_set(v___f_761_, 0, v___x_755_);
lean_closure_set(v___f_761_, 1, v___f_760_);
v___x_762_ = ((size_t)0ULL);
v___x_763_ = lean_usize_of_nat(v___x_758_);
v___x_764_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_755_, v___f_761_, v_buckets_756_, v___x_762_, v___x_763_, v_init_753_);
return v___x_764_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forM___redArg___lam__0(lean_object* v_f_765_, lean_object* v_x_766_, lean_object* v___y_767_, lean_object* v___y_768_){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = lean_apply_1(v_f_765_, v___y_767_);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forM___redArg___lam__1(lean_object* v_inst_770_, lean_object* v___f_771_, lean_object* v_x_772_, lean_object* v___y_773_){
_start:
{
lean_object* v___x_774_; lean_object* v___x_775_; 
v___x_774_ = lean_box(0);
v___x_775_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v_inst_770_, v___f_771_, v___x_774_, v___y_773_);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forM___redArg(lean_object* v_inst_776_, lean_object* v_f_777_, lean_object* v_b_778_){
_start:
{
lean_object* v_toApplicative_779_; lean_object* v_buckets_780_; lean_object* v_toPure_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; uint8_t v___x_785_; 
v_toApplicative_779_ = lean_ctor_get(v_inst_776_, 0);
v_buckets_780_ = lean_ctor_get(v_b_778_, 1);
lean_inc_ref(v_buckets_780_);
lean_dec_ref(v_b_778_);
v_toPure_781_ = lean_ctor_get(v_toApplicative_779_, 1);
v___x_782_ = lean_unsigned_to_nat(0u);
v___x_783_ = lean_array_get_size(v_buckets_780_);
v___x_784_ = lean_box(0);
v___x_785_ = lean_nat_dec_lt(v___x_782_, v___x_783_);
if (v___x_785_ == 0)
{
lean_object* v___x_786_; 
lean_inc(v_toPure_781_);
lean_dec_ref(v_buckets_780_);
lean_dec(v_f_777_);
lean_dec_ref(v_inst_776_);
v___x_786_ = lean_apply_2(v_toPure_781_, lean_box(0), v___x_784_);
return v___x_786_;
}
else
{
lean_object* v___f_787_; lean_object* v___f_788_; size_t v___x_789_; size_t v___x_790_; lean_object* v___x_791_; 
v___f_787_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_787_, 0, v_f_777_);
lean_inc_ref(v_inst_776_);
v___f_788_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_788_, 0, v_inst_776_);
lean_closure_set(v___f_788_, 1, v___f_787_);
v___x_789_ = ((size_t)0ULL);
v___x_790_ = lean_usize_of_nat(v___x_783_);
v___x_791_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_776_, v___f_788_, v_buckets_780_, v___x_789_, v___x_790_, v___x_784_);
return v___x_791_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forM(lean_object* v_00_u03b1_792_, lean_object* v_m_793_, lean_object* v_inst_794_, lean_object* v_f_795_, lean_object* v_b_796_){
_start:
{
lean_object* v_toApplicative_797_; lean_object* v_buckets_798_; lean_object* v_toPure_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; uint8_t v___x_803_; 
v_toApplicative_797_ = lean_ctor_get(v_inst_794_, 0);
v_buckets_798_ = lean_ctor_get(v_b_796_, 1);
lean_inc_ref(v_buckets_798_);
lean_dec_ref(v_b_796_);
v_toPure_799_ = lean_ctor_get(v_toApplicative_797_, 1);
v___x_800_ = lean_unsigned_to_nat(0u);
v___x_801_ = lean_array_get_size(v_buckets_798_);
v___x_802_ = lean_box(0);
v___x_803_ = lean_nat_dec_lt(v___x_800_, v___x_801_);
if (v___x_803_ == 0)
{
lean_object* v___x_804_; 
lean_inc(v_toPure_799_);
lean_dec_ref(v_buckets_798_);
lean_dec(v_f_795_);
lean_dec_ref(v_inst_794_);
v___x_804_ = lean_apply_2(v_toPure_799_, lean_box(0), v___x_802_);
return v___x_804_;
}
else
{
lean_object* v___f_805_; lean_object* v___f_806_; size_t v___x_807_; size_t v___x_808_; lean_object* v___x_809_; 
v___f_805_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_805_, 0, v_f_795_);
lean_inc_ref(v_inst_794_);
v___f_806_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_806_, 0, v_inst_794_);
lean_closure_set(v___f_806_, 1, v___f_805_);
v___x_807_ = ((size_t)0ULL);
v___x_808_ = lean_usize_of_nat(v___x_801_);
v___x_809_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_794_, v___f_806_, v_buckets_798_, v___x_807_, v___x_808_, v___x_802_);
return v___x_809_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forIn___redArg___lam__0(lean_object* v_f_810_, lean_object* v_a_811_, lean_object* v_x_812_, lean_object* v_acc_813_){
_start:
{
lean_object* v___x_814_; 
v___x_814_ = lean_apply_2(v_f_810_, v_a_811_, v_acc_813_);
return v___x_814_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forIn___redArg___lam__1(lean_object* v_inst_815_, lean_object* v___f_816_, lean_object* v_a_817_, lean_object* v_x_818_, lean_object* v___y_819_){
_start:
{
lean_object* v___x_820_; 
v___x_820_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_815_, v___f_816_, v_a_817_, v___y_819_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forIn___redArg(lean_object* v_inst_821_, lean_object* v_f_822_, lean_object* v_init_823_, lean_object* v_b_824_){
_start:
{
lean_object* v_buckets_825_; lean_object* v___f_826_; lean_object* v___f_827_; size_t v_sz_828_; size_t v___x_829_; lean_object* v___x_830_; 
v_buckets_825_ = lean_ctor_get(v_b_824_, 1);
lean_inc_ref(v_buckets_825_);
lean_dec_ref(v_b_824_);
v___f_826_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_826_, 0, v_f_822_);
lean_inc_ref(v_inst_821_);
v___f_827_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forIn___redArg___lam__1), 5, 2);
lean_closure_set(v___f_827_, 0, v_inst_821_);
lean_closure_set(v___f_827_, 1, v___f_826_);
v_sz_828_ = lean_array_size(v_buckets_825_);
v___x_829_ = ((size_t)0ULL);
v___x_830_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_821_, v_buckets_825_, v___f_827_, v_sz_828_, v___x_829_, v_init_823_);
return v___x_830_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_forIn(lean_object* v_00_u03b1_831_, lean_object* v_m_832_, lean_object* v_inst_833_, lean_object* v_00_u03b2_834_, lean_object* v_f_835_, lean_object* v_init_836_, lean_object* v_b_837_){
_start:
{
lean_object* v_buckets_838_; lean_object* v___f_839_; lean_object* v___f_840_; size_t v_sz_841_; size_t v___x_842_; lean_object* v___x_843_; 
v_buckets_838_ = lean_ctor_get(v_b_837_, 1);
lean_inc_ref(v_buckets_838_);
lean_dec_ref(v_b_837_);
v___f_839_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_839_, 0, v_f_835_);
lean_inc_ref(v_inst_833_);
v___f_840_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forIn___redArg___lam__1), 5, 2);
lean_closure_set(v___f_840_, 0, v_inst_833_);
lean_closure_set(v___f_840_, 1, v___f_839_);
v_sz_841_ = lean_array_size(v_buckets_838_);
v___x_842_ = ((size_t)0ULL);
v___x_843_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_833_, v_buckets_838_, v___f_840_, v_sz_841_, v___x_842_, v_init_836_);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForMOfMonad___redArg___lam__2(lean_object* v_inst_844_, lean_object* v_m_845_, lean_object* v_f_846_){
_start:
{
lean_object* v_toApplicative_847_; lean_object* v_buckets_848_; lean_object* v_toPure_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; uint8_t v___x_853_; 
v_toApplicative_847_ = lean_ctor_get(v_inst_844_, 0);
v_buckets_848_ = lean_ctor_get(v_m_845_, 1);
lean_inc_ref(v_buckets_848_);
lean_dec_ref(v_m_845_);
v_toPure_849_ = lean_ctor_get(v_toApplicative_847_, 1);
v___x_850_ = lean_unsigned_to_nat(0u);
v___x_851_ = lean_array_get_size(v_buckets_848_);
v___x_852_ = lean_box(0);
v___x_853_ = lean_nat_dec_lt(v___x_850_, v___x_851_);
if (v___x_853_ == 0)
{
lean_object* v___x_854_; 
lean_inc(v_toPure_849_);
lean_dec_ref(v_buckets_848_);
lean_dec(v_f_846_);
lean_dec_ref(v_inst_844_);
v___x_854_ = lean_apply_2(v_toPure_849_, lean_box(0), v___x_852_);
return v___x_854_;
}
else
{
lean_object* v___f_855_; lean_object* v___f_856_; size_t v___x_857_; size_t v___x_858_; lean_object* v___x_859_; 
v___f_855_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_855_, 0, v_f_846_);
lean_inc_ref(v_inst_844_);
v___f_856_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_856_, 0, v_inst_844_);
lean_closure_set(v___f_856_, 1, v___f_855_);
v___x_857_ = ((size_t)0ULL);
v___x_858_ = lean_usize_of_nat(v___x_851_);
v___x_859_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_844_, v___f_856_, v_buckets_848_, v___x_857_, v___x_858_, v___x_852_);
return v___x_859_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForMOfMonad___redArg(lean_object* v_inst_860_){
_start:
{
lean_object* v___f_861_; 
v___f_861_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_instForMOfMonad___redArg___lam__2), 3, 1);
lean_closure_set(v___f_861_, 0, v_inst_860_);
return v___f_861_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForMOfMonad(lean_object* v_00_u03b1_862_, lean_object* v_m_863_, lean_object* v_inst_864_){
_start:
{
lean_object* v___f_865_; 
v___f_865_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_instForMOfMonad___redArg___lam__2), 3, 1);
lean_closure_set(v___f_865_, 0, v_inst_864_);
return v___f_865_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForInOfMonad___redArg___lam__2(lean_object* v_inst_866_, lean_object* v_00_u03b2_867_, lean_object* v_m_868_, lean_object* v_init_869_, lean_object* v_f_870_){
_start:
{
lean_object* v_buckets_871_; lean_object* v___f_872_; lean_object* v___f_873_; size_t v_sz_874_; size_t v___x_875_; lean_object* v___x_876_; 
v_buckets_871_ = lean_ctor_get(v_m_868_, 1);
lean_inc_ref(v_buckets_871_);
lean_dec_ref(v_m_868_);
v___f_872_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_872_, 0, v_f_870_);
lean_inc_ref(v_inst_866_);
v___f_873_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_forIn___redArg___lam__1), 5, 2);
lean_closure_set(v___f_873_, 0, v_inst_866_);
lean_closure_set(v___f_873_, 1, v___f_872_);
v_sz_874_ = lean_array_size(v_buckets_871_);
v___x_875_ = ((size_t)0ULL);
v___x_876_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_866_, v_buckets_871_, v___f_873_, v_sz_874_, v___x_875_, v_init_869_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForInOfMonad___redArg(lean_object* v_inst_877_){
_start:
{
lean_object* v___f_878_; 
v___f_878_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_instForInOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_878_, 0, v_inst_877_);
return v___f_878_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instForInOfMonad(lean_object* v_00_u03b1_879_, lean_object* v_m_880_, lean_object* v_inst_881_){
_start:
{
lean_object* v___f_882_; 
v___f_882_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_instForInOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_882_, 0, v_inst_881_);
return v___f_882_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_filter___redArg___lam__0(lean_object* v_f_883_, lean_object* v_a_884_, lean_object* v_x_885_){
_start:
{
lean_object* v___x_886_; uint8_t v___x_887_; 
v___x_886_ = lean_apply_1(v_f_883_, v_a_884_);
v___x_887_ = lean_unbox(v___x_886_);
return v___x_887_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_filter___redArg___lam__0___boxed(lean_object* v_f_888_, lean_object* v_a_889_, lean_object* v_x_890_){
_start:
{
uint8_t v_res_891_; lean_object* v_r_892_; 
v_res_891_ = l_Std_HashSet_Raw_filter___redArg___lam__0(v_f_888_, v_a_889_, v_x_890_);
v_r_892_ = lean_box(v_res_891_);
return v_r_892_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_filter___redArg(lean_object* v_f_893_, lean_object* v_m_894_){
_start:
{
lean_object* v_buckets_895_; lean_object* v___x_896_; lean_object* v___x_897_; uint8_t v___x_898_; 
v_buckets_895_ = lean_ctor_get(v_m_894_, 1);
v___x_896_ = lean_unsigned_to_nat(0u);
v___x_897_ = lean_array_get_size(v_buckets_895_);
v___x_898_ = lean_nat_dec_lt(v___x_896_, v___x_897_);
if (v___x_898_ == 0)
{
lean_object* v___x_899_; 
lean_dec_ref(v_m_894_);
lean_dec_ref(v_f_893_);
v___x_899_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1);
return v___x_899_;
}
else
{
lean_object* v___f_900_; lean_object* v___x_901_; 
v___f_900_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_filter___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_900_, 0, v_f_893_);
v___x_901_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v___f_900_, v_m_894_);
return v___x_901_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_filter(lean_object* v_00_u03b1_902_, lean_object* v_inst_903_, lean_object* v_inst_904_, lean_object* v_f_905_, lean_object* v_m_906_){
_start:
{
lean_object* v_buckets_907_; lean_object* v___x_908_; lean_object* v___x_909_; uint8_t v___x_910_; 
v_buckets_907_ = lean_ctor_get(v_m_906_, 1);
v___x_908_ = lean_unsigned_to_nat(0u);
v___x_909_ = lean_array_get_size(v_buckets_907_);
v___x_910_ = lean_nat_dec_lt(v___x_908_, v___x_909_);
if (v___x_910_ == 0)
{
lean_object* v___x_911_; 
lean_dec_ref(v_m_906_);
lean_dec_ref(v_f_905_);
v___x_911_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1);
return v___x_911_;
}
else
{
lean_object* v___f_912_; lean_object* v___x_913_; 
v___f_912_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_filter___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_912_, 0, v_f_905_);
v___x_913_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v___f_912_, v_m_906_);
return v___x_913_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_filter___boxed(lean_object* v_00_u03b1_914_, lean_object* v_inst_915_, lean_object* v_inst_916_, lean_object* v_f_917_, lean_object* v_m_918_){
_start:
{
lean_object* v_res_919_; 
v_res_919_ = l_Std_HashSet_Raw_filter(v_00_u03b1_914_, v_inst_915_, v_inst_916_, v_f_917_, v_m_918_);
lean_dec_ref(v_inst_916_);
lean_dec_ref(v_inst_915_);
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toArray___redArg___lam__0(lean_object* v_x1_920_, lean_object* v_x2_921_, lean_object* v_x3_922_){
_start:
{
lean_object* v___x_923_; 
v___x_923_ = lean_array_push(v_x1_920_, v_x2_921_);
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toArray___redArg___lam__1(lean_object* v___x_924_, lean_object* v___f_925_, lean_object* v_acc_926_, lean_object* v_l_927_){
_start:
{
lean_object* v___x_928_; 
v___x_928_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_924_, v___f_925_, v_acc_926_, v_l_927_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toArray___redArg(lean_object* v_m_933_){
_start:
{
lean_object* v_size_934_; lean_object* v_buckets_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; uint8_t v___x_940_; 
v_size_934_ = lean_ctor_get(v_m_933_, 0);
lean_inc(v_size_934_);
v_buckets_935_ = lean_ctor_get(v_m_933_, 1);
lean_inc_ref(v_buckets_935_);
lean_dec_ref(v_m_933_);
v___x_936_ = lean_mk_empty_array_with_capacity(v_size_934_);
lean_dec(v_size_934_);
v___x_937_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v___x_938_ = lean_unsigned_to_nat(0u);
v___x_939_ = lean_array_get_size(v_buckets_935_);
v___x_940_ = lean_nat_dec_lt(v___x_938_, v___x_939_);
if (v___x_940_ == 0)
{
lean_dec_ref(v_buckets_935_);
return v___x_936_;
}
else
{
lean_object* v___f_941_; size_t v___x_942_; size_t v___x_943_; lean_object* v___x_944_; 
v___f_941_ = ((lean_object*)(l_Std_HashSet_Raw_toArray___redArg___closed__1));
v___x_942_ = ((size_t)0ULL);
v___x_943_ = lean_usize_of_nat(v___x_939_);
v___x_944_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_937_, v___f_941_, v_buckets_935_, v___x_942_, v___x_943_, v___x_936_);
return v___x_944_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_toArray(lean_object* v_00_u03b1_945_, lean_object* v_m_946_){
_start:
{
lean_object* v_size_947_; lean_object* v_buckets_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; uint8_t v___x_953_; 
v_size_947_ = lean_ctor_get(v_m_946_, 0);
lean_inc(v_size_947_);
v_buckets_948_ = lean_ctor_get(v_m_946_, 1);
lean_inc_ref(v_buckets_948_);
lean_dec_ref(v_m_946_);
v___x_949_ = lean_mk_empty_array_with_capacity(v_size_947_);
lean_dec(v_size_947_);
v___x_950_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v___x_951_ = lean_unsigned_to_nat(0u);
v___x_952_ = lean_array_get_size(v_buckets_948_);
v___x_953_ = lean_nat_dec_lt(v___x_951_, v___x_952_);
if (v___x_953_ == 0)
{
lean_dec_ref(v_buckets_948_);
return v___x_949_;
}
else
{
lean_object* v___f_954_; size_t v___x_955_; size_t v___x_956_; lean_object* v___x_957_; 
v___f_954_ = ((lean_object*)(l_Std_HashSet_Raw_toArray___redArg___closed__1));
v___x_955_ = ((size_t)0ULL);
v___x_956_ = lean_usize_of_nat(v___x_952_);
v___x_957_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_950_, v___f_954_, v_buckets_948_, v___x_955_, v___x_956_, v___x_949_);
return v___x_957_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_union___redArg___lam__0(lean_object* v_inst_958_, lean_object* v_inst_959_, lean_object* v_a_960_, lean_object* v_b_961_, lean_object* v_acc_962_){
_start:
{
lean_object* v_r_963_; lean_object* v___x_964_; 
v_r_963_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_inst_958_, v_inst_959_, v_acc_962_, v_a_960_, v_b_961_);
v___x_964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_964_, 0, v_r_963_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_union___redArg___lam__1(lean_object* v___x_965_, lean_object* v___f_966_, lean_object* v_a_967_, lean_object* v_x_968_, lean_object* v___y_969_){
_start:
{
lean_object* v___x_970_; 
v___x_970_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v___x_965_, v___f_966_, v_a_967_, v___y_969_);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_union___redArg(lean_object* v_inst_973_, lean_object* v_inst_974_, lean_object* v_m_u2081_975_, lean_object* v_m_u2082_976_){
_start:
{
lean_object* v_size_977_; lean_object* v_buckets_978_; lean_object* v___x_979_; lean_object* v___x_980_; uint8_t v___x_981_; 
v_size_977_ = lean_ctor_get(v_m_u2081_975_, 0);
v_buckets_978_ = lean_ctor_get(v_m_u2081_975_, 1);
v___x_979_ = lean_unsigned_to_nat(0u);
v___x_980_ = lean_array_get_size(v_buckets_978_);
v___x_981_ = lean_nat_dec_lt(v___x_979_, v___x_980_);
if (v___x_981_ == 0)
{
lean_dec_ref(v_m_u2081_975_);
lean_dec_ref(v_inst_974_);
lean_dec_ref(v_inst_973_);
return v_m_u2082_976_;
}
else
{
lean_object* v_size_982_; lean_object* v_buckets_983_; lean_object* v___x_984_; uint8_t v___x_985_; 
v_size_982_ = lean_ctor_get(v_m_u2082_976_, 0);
v_buckets_983_ = lean_ctor_get(v_m_u2082_976_, 1);
v___x_984_ = lean_array_get_size(v_buckets_983_);
v___x_985_ = lean_nat_dec_lt(v___x_979_, v___x_984_);
if (v___x_985_ == 0)
{
lean_dec_ref(v_m_u2082_976_);
lean_dec_ref(v_inst_974_);
lean_dec_ref(v_inst_973_);
return v_m_u2081_975_;
}
else
{
lean_object* v___x_986_; uint8_t v___x_987_; 
v___x_986_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v___x_987_ = lean_nat_dec_le(v_size_977_, v_size_982_);
if (v___x_987_ == 0)
{
uint8_t v___x_988_; 
v___x_988_ = lean_nat_dec_eq(v_size_982_, v___x_979_);
if (v___x_988_ == 0)
{
lean_object* v___f_989_; lean_object* v___x_990_; 
v___f_989_ = ((lean_object*)(l_Std_HashSet_Raw_union___redArg___closed__0));
v___x_990_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_989_, v_inst_973_, v_inst_974_, v_m_u2081_975_, v_m_u2082_976_);
return v___x_990_;
}
else
{
lean_dec_ref(v_m_u2082_976_);
lean_dec_ref(v_inst_974_);
lean_dec_ref(v_inst_973_);
return v_m_u2081_975_;
}
}
else
{
uint8_t v___x_991_; 
lean_inc_ref(v_buckets_978_);
lean_inc(v_size_977_);
lean_dec_ref(v_m_u2081_975_);
v___x_991_ = lean_nat_dec_eq(v_size_977_, v___x_979_);
lean_dec(v_size_977_);
if (v___x_991_ == 0)
{
lean_object* v___f_992_; lean_object* v___f_993_; size_t v_sz_994_; size_t v___x_995_; lean_object* v___x_996_; 
v___f_992_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_union___redArg___lam__0), 5, 2);
lean_closure_set(v___f_992_, 0, v_inst_973_);
lean_closure_set(v___f_992_, 1, v_inst_974_);
v___f_993_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_union___redArg___lam__1), 5, 2);
lean_closure_set(v___f_993_, 0, v___x_986_);
lean_closure_set(v___f_993_, 1, v___f_992_);
v_sz_994_ = lean_array_size(v_buckets_978_);
v___x_995_ = ((size_t)0ULL);
v___x_996_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_986_, v_buckets_978_, v___f_993_, v_sz_994_, v___x_995_, v_m_u2082_976_);
return v___x_996_;
}
else
{
lean_dec_ref(v_buckets_978_);
lean_dec_ref(v_inst_974_);
lean_dec_ref(v_inst_973_);
return v_m_u2082_976_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_union(lean_object* v_00_u03b1_997_, lean_object* v_inst_998_, lean_object* v_inst_999_, lean_object* v_m_u2081_1000_, lean_object* v_m_u2082_1001_){
_start:
{
lean_object* v_size_1002_; lean_object* v_buckets_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; uint8_t v___x_1006_; 
v_size_1002_ = lean_ctor_get(v_m_u2081_1000_, 0);
v_buckets_1003_ = lean_ctor_get(v_m_u2081_1000_, 1);
v___x_1004_ = lean_unsigned_to_nat(0u);
v___x_1005_ = lean_array_get_size(v_buckets_1003_);
v___x_1006_ = lean_nat_dec_lt(v___x_1004_, v___x_1005_);
if (v___x_1006_ == 0)
{
lean_dec_ref(v_m_u2081_1000_);
lean_dec_ref(v_inst_999_);
lean_dec_ref(v_inst_998_);
return v_m_u2082_1001_;
}
else
{
lean_object* v_size_1007_; lean_object* v_buckets_1008_; lean_object* v___x_1009_; uint8_t v___x_1010_; 
v_size_1007_ = lean_ctor_get(v_m_u2082_1001_, 0);
v_buckets_1008_ = lean_ctor_get(v_m_u2082_1001_, 1);
v___x_1009_ = lean_array_get_size(v_buckets_1008_);
v___x_1010_ = lean_nat_dec_lt(v___x_1004_, v___x_1009_);
if (v___x_1010_ == 0)
{
lean_dec_ref(v_m_u2082_1001_);
lean_dec_ref(v_inst_999_);
lean_dec_ref(v_inst_998_);
return v_m_u2081_1000_;
}
else
{
lean_object* v___x_1011_; uint8_t v___x_1012_; 
v___x_1011_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v___x_1012_ = lean_nat_dec_le(v_size_1002_, v_size_1007_);
if (v___x_1012_ == 0)
{
uint8_t v___x_1013_; 
v___x_1013_ = lean_nat_dec_eq(v_size_1007_, v___x_1004_);
if (v___x_1013_ == 0)
{
lean_object* v___f_1014_; lean_object* v___x_1015_; 
v___f_1014_ = ((lean_object*)(l_Std_HashSet_Raw_union___redArg___closed__0));
v___x_1015_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_1014_, v_inst_998_, v_inst_999_, v_m_u2081_1000_, v_m_u2082_1001_);
return v___x_1015_;
}
else
{
lean_dec_ref(v_m_u2082_1001_);
lean_dec_ref(v_inst_999_);
lean_dec_ref(v_inst_998_);
return v_m_u2081_1000_;
}
}
else
{
uint8_t v___x_1016_; 
lean_inc_ref(v_buckets_1003_);
lean_inc(v_size_1002_);
lean_dec_ref(v_m_u2081_1000_);
v___x_1016_ = lean_nat_dec_eq(v_size_1002_, v___x_1004_);
lean_dec(v_size_1002_);
if (v___x_1016_ == 0)
{
lean_object* v___f_1017_; lean_object* v___f_1018_; size_t v_sz_1019_; size_t v___x_1020_; lean_object* v___x_1021_; 
v___f_1017_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_union___redArg___lam__0), 5, 2);
lean_closure_set(v___f_1017_, 0, v_inst_998_);
lean_closure_set(v___f_1017_, 1, v_inst_999_);
v___f_1018_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_union___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1018_, 0, v___x_1011_);
lean_closure_set(v___f_1018_, 1, v___f_1017_);
v_sz_1019_ = lean_array_size(v_buckets_1003_);
v___x_1020_ = ((size_t)0ULL);
v___x_1021_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1011_, v_buckets_1003_, v___f_1018_, v_sz_1019_, v___x_1020_, v_m_u2082_1001_);
return v___x_1021_;
}
else
{
lean_dec_ref(v_buckets_1003_);
lean_dec_ref(v_inst_999_);
lean_dec_ref(v_inst_998_);
return v_m_u2082_1001_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instUnionOfBEqOfHashable___redArg(lean_object* v_inst_1022_, lean_object* v_inst_1023_){
_start:
{
lean_object* v___x_1024_; 
v___x_1024_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_union), 5, 3);
lean_closure_set(v___x_1024_, 0, lean_box(0));
lean_closure_set(v___x_1024_, 1, v_inst_1022_);
lean_closure_set(v___x_1024_, 2, v_inst_1023_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instUnionOfBEqOfHashable(lean_object* v_00_u03b1_1025_, lean_object* v_inst_1026_, lean_object* v_inst_1027_){
_start:
{
lean_object* v___x_1028_; 
v___x_1028_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_union), 5, 3);
lean_closure_set(v___x_1028_, 0, lean_box(0));
lean_closure_set(v___x_1028_, 1, v_inst_1026_);
lean_closure_set(v___x_1028_, 2, v_inst_1027_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_inter___redArg(lean_object* v_inst_1029_, lean_object* v_inst_1030_, lean_object* v_m_u2081_1031_, lean_object* v_m_u2082_1032_){
_start:
{
lean_object* v_buckets_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; uint8_t v___x_1036_; 
v_buckets_1033_ = lean_ctor_get(v_m_u2081_1031_, 1);
v___x_1034_ = lean_unsigned_to_nat(0u);
v___x_1035_ = lean_array_get_size(v_buckets_1033_);
v___x_1036_ = lean_nat_dec_lt(v___x_1034_, v___x_1035_);
if (v___x_1036_ == 0)
{
lean_dec_ref(v_m_u2081_1031_);
lean_dec_ref(v_inst_1030_);
lean_dec_ref(v_inst_1029_);
return v_m_u2082_1032_;
}
else
{
lean_object* v_buckets_1037_; lean_object* v___x_1038_; uint8_t v___x_1039_; 
v_buckets_1037_ = lean_ctor_get(v_m_u2082_1032_, 1);
v___x_1038_ = lean_array_get_size(v_buckets_1037_);
v___x_1039_ = lean_nat_dec_lt(v___x_1034_, v___x_1038_);
if (v___x_1039_ == 0)
{
lean_dec_ref(v_m_u2082_1032_);
lean_dec_ref(v_inst_1030_);
lean_dec_ref(v_inst_1029_);
return v_m_u2081_1031_;
}
else
{
lean_object* v___x_1040_; 
v___x_1040_ = l_Std_DHashMap_Internal_Raw_u2080_inter___redArg(v_inst_1029_, v_inst_1030_, v_m_u2081_1031_, v_m_u2082_1032_);
return v___x_1040_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_inter(lean_object* v_00_u03b1_1041_, lean_object* v_inst_1042_, lean_object* v_inst_1043_, lean_object* v_m_u2081_1044_, lean_object* v_m_u2082_1045_){
_start:
{
lean_object* v_buckets_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; uint8_t v___x_1049_; 
v_buckets_1046_ = lean_ctor_get(v_m_u2081_1044_, 1);
v___x_1047_ = lean_unsigned_to_nat(0u);
v___x_1048_ = lean_array_get_size(v_buckets_1046_);
v___x_1049_ = lean_nat_dec_lt(v___x_1047_, v___x_1048_);
if (v___x_1049_ == 0)
{
lean_dec_ref(v_m_u2081_1044_);
lean_dec_ref(v_inst_1043_);
lean_dec_ref(v_inst_1042_);
return v_m_u2082_1045_;
}
else
{
lean_object* v_buckets_1050_; lean_object* v___x_1051_; uint8_t v___x_1052_; 
v_buckets_1050_ = lean_ctor_get(v_m_u2082_1045_, 1);
v___x_1051_ = lean_array_get_size(v_buckets_1050_);
v___x_1052_ = lean_nat_dec_lt(v___x_1047_, v___x_1051_);
if (v___x_1052_ == 0)
{
lean_dec_ref(v_m_u2082_1045_);
lean_dec_ref(v_inst_1043_);
lean_dec_ref(v_inst_1042_);
return v_m_u2081_1044_;
}
else
{
lean_object* v___x_1053_; 
v___x_1053_ = l_Std_DHashMap_Internal_Raw_u2080_inter___redArg(v_inst_1042_, v_inst_1043_, v_m_u2081_1044_, v_m_u2082_1045_);
return v___x_1053_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInterOfBEqOfHashable___redArg(lean_object* v_inst_1054_, lean_object* v_inst_1055_){
_start:
{
lean_object* v___x_1056_; 
v___x_1056_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_inter), 5, 3);
lean_closure_set(v___x_1056_, 0, lean_box(0));
lean_closure_set(v___x_1056_, 1, v_inst_1054_);
lean_closure_set(v___x_1056_, 2, v_inst_1055_);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instInterOfBEqOfHashable(lean_object* v_00_u03b1_1057_, lean_object* v_inst_1058_, lean_object* v_inst_1059_){
_start:
{
lean_object* v___x_1060_; 
v___x_1060_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_inter), 5, 3);
lean_closure_set(v___x_1060_, 0, lean_box(0));
lean_closure_set(v___x_1060_, 1, v_inst_1058_);
lean_closure_set(v___x_1060_, 2, v_inst_1059_);
return v___x_1060_;
}
}
static lean_object* _init_l_Std_HashSet_Raw_beq___redArg___closed__0(void){
_start:
{
lean_object* v___x_1061_; lean_object* v___f_1062_; 
v___x_1061_ = lean_alloc_closure((void*)(l_instDecidableEqPUnit___boxed), 2, 0);
v___f_1062_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1062_, 0, v___x_1061_);
return v___f_1062_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_beq___redArg(lean_object* v_inst_1063_, lean_object* v_inst_1064_, lean_object* v_m_u2081_1065_, lean_object* v_m_u2082_1066_){
_start:
{
lean_object* v___f_1067_; uint8_t v___x_1068_; 
v___f_1067_ = lean_obj_once(&l_Std_HashSet_Raw_beq___redArg___closed__0, &l_Std_HashSet_Raw_beq___redArg___closed__0_once, _init_l_Std_HashSet_Raw_beq___redArg___closed__0);
v___x_1068_ = l_Std_DHashMap_Raw_Const_beq___redArg(v_inst_1063_, v_inst_1064_, v___f_1067_, v_m_u2081_1065_, v_m_u2082_1066_);
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_beq___redArg___boxed(lean_object* v_inst_1069_, lean_object* v_inst_1070_, lean_object* v_m_u2081_1071_, lean_object* v_m_u2082_1072_){
_start:
{
uint8_t v_res_1073_; lean_object* v_r_1074_; 
v_res_1073_ = l_Std_HashSet_Raw_beq___redArg(v_inst_1069_, v_inst_1070_, v_m_u2081_1071_, v_m_u2082_1072_);
v_r_1074_ = lean_box(v_res_1073_);
return v_r_1074_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_beq(lean_object* v_00_u03b1_1075_, lean_object* v_inst_1076_, lean_object* v_inst_1077_, lean_object* v_m_u2081_1078_, lean_object* v_m_u2082_1079_){
_start:
{
uint8_t v___x_1080_; 
v___x_1080_ = l_Std_HashSet_Raw_beq___redArg(v_inst_1076_, v_inst_1077_, v_m_u2081_1078_, v_m_u2082_1079_);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_beq___boxed(lean_object* v_00_u03b1_1081_, lean_object* v_inst_1082_, lean_object* v_inst_1083_, lean_object* v_m_u2081_1084_, lean_object* v_m_u2082_1085_){
_start:
{
uint8_t v_res_1086_; lean_object* v_r_1087_; 
v_res_1086_ = l_Std_HashSet_Raw_beq(v_00_u03b1_1081_, v_inst_1082_, v_inst_1083_, v_m_u2081_1084_, v_m_u2082_1085_);
v_r_1087_ = lean_box(v_res_1086_);
return v_r_1087_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instBEqOfHashable___redArg(lean_object* v_inst_1088_, lean_object* v_inst_1089_){
_start:
{
lean_object* v___x_1090_; 
v___x_1090_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_beq___boxed), 5, 3);
lean_closure_set(v___x_1090_, 0, lean_box(0));
lean_closure_set(v___x_1090_, 1, v_inst_1088_);
lean_closure_set(v___x_1090_, 2, v_inst_1089_);
return v___x_1090_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instBEqOfHashable(lean_object* v_00_u03b1_1091_, lean_object* v_inst_1092_, lean_object* v_inst_1093_){
_start:
{
lean_object* v___x_1094_; 
v___x_1094_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_beq___boxed), 5, 3);
lean_closure_set(v___x_1094_, 0, lean_box(0));
lean_closure_set(v___x_1094_, 1, v_inst_1092_);
lean_closure_set(v___x_1094_, 2, v_inst_1093_);
return v___x_1094_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_diff___redArg___lam__0(lean_object* v_inst_1095_, lean_object* v_inst_1096_, lean_object* v_m_u2082_1097_, uint8_t v___x_1098_, lean_object* v_k_1099_, lean_object* v_x_1100_){
_start:
{
uint8_t v___x_1101_; 
v___x_1101_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_inst_1095_, v_inst_1096_, v_m_u2082_1097_, v_k_1099_);
if (v___x_1101_ == 0)
{
return v___x_1098_;
}
else
{
uint8_t v___x_1102_; 
v___x_1102_ = 0;
return v___x_1102_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_diff___redArg___lam__0___boxed(lean_object* v_inst_1103_, lean_object* v_inst_1104_, lean_object* v_m_u2082_1105_, lean_object* v___x_1106_, lean_object* v_k_1107_, lean_object* v_x_1108_){
_start:
{
uint8_t v___x_100__boxed_1109_; uint8_t v_res_1110_; lean_object* v_r_1111_; 
v___x_100__boxed_1109_ = lean_unbox(v___x_1106_);
v_res_1110_ = l_Std_HashSet_Raw_diff___redArg___lam__0(v_inst_1103_, v_inst_1104_, v_m_u2082_1105_, v___x_100__boxed_1109_, v_k_1107_, v_x_1108_);
lean_dec_ref(v_m_u2082_1105_);
v_r_1111_ = lean_box(v_res_1110_);
return v_r_1111_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_diff___redArg(lean_object* v_inst_1112_, lean_object* v_inst_1113_, lean_object* v_m_u2081_1114_, lean_object* v_m_u2082_1115_){
_start:
{
lean_object* v_size_1116_; lean_object* v_buckets_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; uint8_t v___x_1120_; 
v_size_1116_ = lean_ctor_get(v_m_u2081_1114_, 0);
v_buckets_1117_ = lean_ctor_get(v_m_u2081_1114_, 1);
v___x_1118_ = lean_unsigned_to_nat(0u);
v___x_1119_ = lean_array_get_size(v_buckets_1117_);
v___x_1120_ = lean_nat_dec_lt(v___x_1118_, v___x_1119_);
if (v___x_1120_ == 0)
{
lean_dec_ref(v_m_u2081_1114_);
lean_dec_ref(v_inst_1113_);
lean_dec_ref(v_inst_1112_);
return v_m_u2082_1115_;
}
else
{
lean_object* v_size_1121_; lean_object* v_buckets_1122_; lean_object* v___x_1123_; uint8_t v___x_1124_; 
v_size_1121_ = lean_ctor_get(v_m_u2082_1115_, 0);
v_buckets_1122_ = lean_ctor_get(v_m_u2082_1115_, 1);
v___x_1123_ = lean_array_get_size(v_buckets_1122_);
v___x_1124_ = lean_nat_dec_lt(v___x_1118_, v___x_1123_);
if (v___x_1124_ == 0)
{
lean_dec_ref(v_m_u2082_1115_);
lean_dec_ref(v_inst_1113_);
lean_dec_ref(v_inst_1112_);
return v_m_u2081_1114_;
}
else
{
uint8_t v___x_1125_; 
v___x_1125_ = lean_nat_dec_le(v_size_1116_, v_size_1121_);
if (v___x_1125_ == 0)
{
lean_object* v___f_1126_; lean_object* v___x_1127_; 
v___f_1126_ = ((lean_object*)(l_Std_HashSet_Raw_union___redArg___closed__0));
v___x_1127_ = l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg(v___f_1126_, v_inst_1112_, v_inst_1113_, v_m_u2081_1114_, v_m_u2082_1115_);
return v___x_1127_;
}
else
{
lean_object* v___x_1128_; lean_object* v___f_1129_; lean_object* v___x_1130_; 
v___x_1128_ = lean_box(v___x_1125_);
v___f_1129_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_diff___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1129_, 0, v_inst_1112_);
lean_closure_set(v___f_1129_, 1, v_inst_1113_);
lean_closure_set(v___f_1129_, 2, v_m_u2082_1115_);
lean_closure_set(v___f_1129_, 3, v___x_1128_);
v___x_1130_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v___f_1129_, v_m_u2081_1114_);
return v___x_1130_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_diff(lean_object* v_00_u03b1_1131_, lean_object* v_inst_1132_, lean_object* v_inst_1133_, lean_object* v_m_u2081_1134_, lean_object* v_m_u2082_1135_){
_start:
{
lean_object* v_size_1136_; lean_object* v_buckets_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; uint8_t v___x_1140_; 
v_size_1136_ = lean_ctor_get(v_m_u2081_1134_, 0);
v_buckets_1137_ = lean_ctor_get(v_m_u2081_1134_, 1);
v___x_1138_ = lean_unsigned_to_nat(0u);
v___x_1139_ = lean_array_get_size(v_buckets_1137_);
v___x_1140_ = lean_nat_dec_lt(v___x_1138_, v___x_1139_);
if (v___x_1140_ == 0)
{
lean_dec_ref(v_m_u2081_1134_);
lean_dec_ref(v_inst_1133_);
lean_dec_ref(v_inst_1132_);
return v_m_u2082_1135_;
}
else
{
lean_object* v_size_1141_; lean_object* v_buckets_1142_; lean_object* v___x_1143_; uint8_t v___x_1144_; 
v_size_1141_ = lean_ctor_get(v_m_u2082_1135_, 0);
v_buckets_1142_ = lean_ctor_get(v_m_u2082_1135_, 1);
v___x_1143_ = lean_array_get_size(v_buckets_1142_);
v___x_1144_ = lean_nat_dec_lt(v___x_1138_, v___x_1143_);
if (v___x_1144_ == 0)
{
lean_dec_ref(v_m_u2082_1135_);
lean_dec_ref(v_inst_1133_);
lean_dec_ref(v_inst_1132_);
return v_m_u2081_1134_;
}
else
{
uint8_t v___x_1145_; 
v___x_1145_ = lean_nat_dec_le(v_size_1136_, v_size_1141_);
if (v___x_1145_ == 0)
{
lean_object* v___f_1146_; lean_object* v___x_1147_; 
v___f_1146_ = ((lean_object*)(l_Std_HashSet_Raw_union___redArg___closed__0));
v___x_1147_ = l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg(v___f_1146_, v_inst_1132_, v_inst_1133_, v_m_u2081_1134_, v_m_u2082_1135_);
return v___x_1147_;
}
else
{
lean_object* v___x_1148_; lean_object* v___f_1149_; lean_object* v___x_1150_; 
v___x_1148_ = lean_box(v___x_1145_);
v___f_1149_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_diff___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1149_, 0, v_inst_1132_);
lean_closure_set(v___f_1149_, 1, v_inst_1133_);
lean_closure_set(v___f_1149_, 2, v_m_u2082_1135_);
lean_closure_set(v___f_1149_, 3, v___x_1148_);
v___x_1150_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v___f_1149_, v_m_u2081_1134_);
return v___x_1150_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instSDiffOfBEqOfHashable___redArg(lean_object* v_inst_1151_, lean_object* v_inst_1152_){
_start:
{
lean_object* v___x_1153_; 
v___x_1153_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_diff), 5, 3);
lean_closure_set(v___x_1153_, 0, lean_box(0));
lean_closure_set(v___x_1153_, 1, v_inst_1151_);
lean_closure_set(v___x_1153_, 2, v_inst_1152_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instSDiffOfBEqOfHashable(lean_object* v_00_u03b1_1154_, lean_object* v_inst_1155_, lean_object* v_inst_1156_){
_start:
{
lean_object* v___x_1157_; 
v___x_1157_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_diff), 5, 3);
lean_closure_set(v___x_1157_, 0, lean_box(0));
lean_closure_set(v___x_1157_, 1, v_inst_1155_);
lean_closure_set(v___x_1157_, 2, v_inst_1156_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_all___redArg___lam__0(lean_object* v_p_1158_, lean_object* v___x_1159_, lean_object* v___x_1160_, lean_object* v_a_1161_, lean_object* v_b_1162_, lean_object* v_acc_1163_){
_start:
{
lean_object* v___x_1164_; uint8_t v___x_1165_; 
v___x_1164_ = lean_apply_1(v_p_1158_, v_a_1161_);
v___x_1165_ = lean_unbox(v___x_1164_);
if (v___x_1165_ == 0)
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
lean_dec_ref(v___x_1160_);
v___x_1166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1166_, 0, v___x_1164_);
v___x_1167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
lean_ctor_set(v___x_1167_, 1, v___x_1159_);
v___x_1168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1167_);
return v___x_1168_;
}
else
{
lean_object* v___x_1169_; 
v___x_1169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1169_, 0, v___x_1160_);
return v___x_1169_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_all___redArg___lam__0___boxed(lean_object* v_p_1170_, lean_object* v___x_1171_, lean_object* v___x_1172_, lean_object* v_a_1173_, lean_object* v_b_1174_, lean_object* v_acc_1175_){
_start:
{
lean_object* v_res_1176_; 
v_res_1176_ = l_Std_HashSet_Raw_all___redArg___lam__0(v_p_1170_, v___x_1171_, v___x_1172_, v_a_1173_, v_b_1174_, v_acc_1175_);
lean_dec_ref(v_acc_1175_);
return v_res_1176_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_all___redArg___lam__1(lean_object* v___x_1177_, lean_object* v___f_1178_, lean_object* v_a_1179_, lean_object* v_x_1180_, lean_object* v___y_1181_){
_start:
{
lean_object* v___x_1182_; 
v___x_1182_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v___x_1177_, v___f_1178_, v_a_1179_, v___y_1181_);
return v___x_1182_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_all___redArg(lean_object* v_m_1186_, lean_object* v_p_1187_){
_start:
{
lean_object* v___x_1188_; lean_object* v_buckets_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___f_1192_; lean_object* v___f_1193_; size_t v_sz_1194_; size_t v___x_1195_; lean_object* v___x_1196_; lean_object* v_fst_1197_; 
v___x_1188_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v_buckets_1189_ = lean_ctor_get(v_m_1186_, 1);
lean_inc_ref(v_buckets_1189_);
lean_dec_ref(v_m_1186_);
v___x_1190_ = lean_box(0);
v___x_1191_ = ((lean_object*)(l_Std_HashSet_Raw_all___redArg___closed__0));
v___f_1192_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_all___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1192_, 0, v_p_1187_);
lean_closure_set(v___f_1192_, 1, v___x_1190_);
lean_closure_set(v___f_1192_, 2, v___x_1191_);
v___f_1193_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_all___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1193_, 0, v___x_1188_);
lean_closure_set(v___f_1193_, 1, v___f_1192_);
v_sz_1194_ = lean_array_size(v_buckets_1189_);
v___x_1195_ = ((size_t)0ULL);
v___x_1196_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1188_, v_buckets_1189_, v___f_1193_, v_sz_1194_, v___x_1195_, v___x_1191_);
v_fst_1197_ = lean_ctor_get(v___x_1196_, 0);
lean_inc(v_fst_1197_);
lean_dec(v___x_1196_);
if (lean_obj_tag(v_fst_1197_) == 0)
{
uint8_t v___x_1198_; 
v___x_1198_ = 1;
return v___x_1198_;
}
else
{
lean_object* v_val_1199_; uint8_t v___x_1200_; 
v_val_1199_ = lean_ctor_get(v_fst_1197_, 0);
lean_inc(v_val_1199_);
lean_dec_ref_known(v_fst_1197_, 1);
v___x_1200_ = lean_unbox(v_val_1199_);
lean_dec(v_val_1199_);
return v___x_1200_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_all___redArg___boxed(lean_object* v_m_1201_, lean_object* v_p_1202_){
_start:
{
uint8_t v_res_1203_; lean_object* v_r_1204_; 
v_res_1203_ = l_Std_HashSet_Raw_all___redArg(v_m_1201_, v_p_1202_);
v_r_1204_ = lean_box(v_res_1203_);
return v_r_1204_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_all(lean_object* v_00_u03b1_1205_, lean_object* v_m_1206_, lean_object* v_p_1207_){
_start:
{
lean_object* v___x_1208_; lean_object* v_buckets_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___f_1212_; lean_object* v___f_1213_; size_t v_sz_1214_; size_t v___x_1215_; lean_object* v___x_1216_; lean_object* v_fst_1217_; 
v___x_1208_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v_buckets_1209_ = lean_ctor_get(v_m_1206_, 1);
lean_inc_ref(v_buckets_1209_);
lean_dec_ref(v_m_1206_);
v___x_1210_ = lean_box(0);
v___x_1211_ = ((lean_object*)(l_Std_HashSet_Raw_all___redArg___closed__0));
v___f_1212_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_all___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1212_, 0, v_p_1207_);
lean_closure_set(v___f_1212_, 1, v___x_1210_);
lean_closure_set(v___f_1212_, 2, v___x_1211_);
v___f_1213_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_all___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1213_, 0, v___x_1208_);
lean_closure_set(v___f_1213_, 1, v___f_1212_);
v_sz_1214_ = lean_array_size(v_buckets_1209_);
v___x_1215_ = ((size_t)0ULL);
v___x_1216_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1208_, v_buckets_1209_, v___f_1213_, v_sz_1214_, v___x_1215_, v___x_1211_);
v_fst_1217_ = lean_ctor_get(v___x_1216_, 0);
lean_inc(v_fst_1217_);
lean_dec(v___x_1216_);
if (lean_obj_tag(v_fst_1217_) == 0)
{
uint8_t v___x_1218_; 
v___x_1218_ = 1;
return v___x_1218_;
}
else
{
lean_object* v_val_1219_; uint8_t v___x_1220_; 
v_val_1219_ = lean_ctor_get(v_fst_1217_, 0);
lean_inc(v_val_1219_);
lean_dec_ref_known(v_fst_1217_, 1);
v___x_1220_ = lean_unbox(v_val_1219_);
lean_dec(v_val_1219_);
return v___x_1220_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_all___boxed(lean_object* v_00_u03b1_1221_, lean_object* v_m_1222_, lean_object* v_p_1223_){
_start:
{
uint8_t v_res_1224_; lean_object* v_r_1225_; 
v_res_1224_ = l_Std_HashSet_Raw_all(v_00_u03b1_1221_, v_m_1222_, v_p_1223_);
v_r_1225_ = lean_box(v_res_1224_);
return v_r_1225_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_any___redArg___lam__0(lean_object* v_p_1226_, lean_object* v___x_1227_, lean_object* v___x_1228_, lean_object* v_a_1229_, lean_object* v_b_1230_, lean_object* v_acc_1231_){
_start:
{
lean_object* v___x_1232_; uint8_t v___x_1233_; 
v___x_1232_ = lean_apply_1(v_p_1226_, v_a_1229_);
v___x_1233_ = lean_unbox(v___x_1232_);
if (v___x_1233_ == 0)
{
lean_object* v___x_1234_; 
v___x_1234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1227_);
return v___x_1234_;
}
else
{
lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; 
lean_dec_ref(v___x_1227_);
v___x_1235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1235_, 0, v___x_1232_);
v___x_1236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1235_);
lean_ctor_set(v___x_1236_, 1, v___x_1228_);
v___x_1237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1237_, 0, v___x_1236_);
return v___x_1237_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_any___redArg___lam__0___boxed(lean_object* v_p_1238_, lean_object* v___x_1239_, lean_object* v___x_1240_, lean_object* v_a_1241_, lean_object* v_b_1242_, lean_object* v_acc_1243_){
_start:
{
lean_object* v_res_1244_; 
v_res_1244_ = l_Std_HashSet_Raw_any___redArg___lam__0(v_p_1238_, v___x_1239_, v___x_1240_, v_a_1241_, v_b_1242_, v_acc_1243_);
lean_dec_ref(v_acc_1243_);
return v_res_1244_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_any___redArg(lean_object* v_m_1245_, lean_object* v_p_1246_){
_start:
{
lean_object* v___x_1247_; lean_object* v_buckets_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___f_1251_; lean_object* v___f_1252_; size_t v_sz_1253_; size_t v___x_1254_; lean_object* v___x_1255_; lean_object* v_fst_1256_; 
v___x_1247_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v_buckets_1248_ = lean_ctor_get(v_m_1245_, 1);
lean_inc_ref(v_buckets_1248_);
lean_dec_ref(v_m_1245_);
v___x_1249_ = lean_box(0);
v___x_1250_ = ((lean_object*)(l_Std_HashSet_Raw_all___redArg___closed__0));
v___f_1251_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_any___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1251_, 0, v_p_1246_);
lean_closure_set(v___f_1251_, 1, v___x_1250_);
lean_closure_set(v___f_1251_, 2, v___x_1249_);
v___f_1252_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_all___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1252_, 0, v___x_1247_);
lean_closure_set(v___f_1252_, 1, v___f_1251_);
v_sz_1253_ = lean_array_size(v_buckets_1248_);
v___x_1254_ = ((size_t)0ULL);
v___x_1255_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1247_, v_buckets_1248_, v___f_1252_, v_sz_1253_, v___x_1254_, v___x_1250_);
v_fst_1256_ = lean_ctor_get(v___x_1255_, 0);
lean_inc(v_fst_1256_);
lean_dec(v___x_1255_);
if (lean_obj_tag(v_fst_1256_) == 0)
{
uint8_t v___x_1257_; 
v___x_1257_ = 0;
return v___x_1257_;
}
else
{
lean_object* v_val_1258_; uint8_t v___x_1259_; 
v_val_1258_ = lean_ctor_get(v_fst_1256_, 0);
lean_inc(v_val_1258_);
lean_dec_ref_known(v_fst_1256_, 1);
v___x_1259_ = lean_unbox(v_val_1258_);
lean_dec(v_val_1258_);
return v___x_1259_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_any___redArg___boxed(lean_object* v_m_1260_, lean_object* v_p_1261_){
_start:
{
uint8_t v_res_1262_; lean_object* v_r_1263_; 
v_res_1262_ = l_Std_HashSet_Raw_any___redArg(v_m_1260_, v_p_1261_);
v_r_1263_ = lean_box(v_res_1262_);
return v_r_1263_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_Raw_any(lean_object* v_00_u03b1_1264_, lean_object* v_m_1265_, lean_object* v_p_1266_){
_start:
{
lean_object* v___x_1267_; lean_object* v_buckets_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___f_1271_; lean_object* v___f_1272_; size_t v_sz_1273_; size_t v___x_1274_; lean_object* v___x_1275_; lean_object* v_fst_1276_; 
v___x_1267_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v_buckets_1268_ = lean_ctor_get(v_m_1265_, 1);
lean_inc_ref(v_buckets_1268_);
lean_dec_ref(v_m_1265_);
v___x_1269_ = lean_box(0);
v___x_1270_ = ((lean_object*)(l_Std_HashSet_Raw_all___redArg___closed__0));
v___f_1271_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_any___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1271_, 0, v_p_1266_);
lean_closure_set(v___f_1271_, 1, v___x_1270_);
lean_closure_set(v___f_1271_, 2, v___x_1269_);
v___f_1272_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_all___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1272_, 0, v___x_1267_);
lean_closure_set(v___f_1272_, 1, v___f_1271_);
v_sz_1273_ = lean_array_size(v_buckets_1268_);
v___x_1274_ = ((size_t)0ULL);
v___x_1275_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1267_, v_buckets_1268_, v___f_1272_, v_sz_1273_, v___x_1274_, v___x_1270_);
v_fst_1276_ = lean_ctor_get(v___x_1275_, 0);
lean_inc(v_fst_1276_);
lean_dec(v___x_1275_);
if (lean_obj_tag(v_fst_1276_) == 0)
{
uint8_t v___x_1277_; 
v___x_1277_ = 0;
return v___x_1277_;
}
else
{
lean_object* v_val_1278_; uint8_t v___x_1279_; 
v_val_1278_ = lean_ctor_get(v_fst_1276_, 0);
lean_inc(v_val_1278_);
lean_dec_ref_known(v_fst_1276_, 1);
v___x_1279_ = lean_unbox(v_val_1278_);
lean_dec(v_val_1278_);
return v___x_1279_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_any___boxed(lean_object* v_00_u03b1_1280_, lean_object* v_m_1281_, lean_object* v_p_1282_){
_start:
{
uint8_t v_res_1283_; lean_object* v_r_1284_; 
v_res_1283_ = l_Std_HashSet_Raw_any(v_00_u03b1_1280_, v_m_1281_, v_p_1282_);
v_r_1284_ = lean_box(v_res_1283_);
return v_r_1284_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_insertMany___redArg(lean_object* v_inst_1285_, lean_object* v_inst_1286_, lean_object* v_inst_1287_, lean_object* v_m_1288_, lean_object* v_l_1289_){
_start:
{
lean_object* v_buckets_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; uint8_t v___x_1293_; 
v_buckets_1290_ = lean_ctor_get(v_m_1288_, 1);
v___x_1291_ = lean_unsigned_to_nat(0u);
v___x_1292_ = lean_array_get_size(v_buckets_1290_);
v___x_1293_ = lean_nat_dec_lt(v___x_1291_, v___x_1292_);
if (v___x_1293_ == 0)
{
lean_dec(v_l_1289_);
lean_dec(v_inst_1287_);
lean_dec_ref(v_inst_1286_);
lean_dec_ref(v_inst_1285_);
return v_m_1288_;
}
else
{
lean_object* v___x_1294_; 
v___x_1294_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v_inst_1287_, v_inst_1285_, v_inst_1286_, v_m_1288_, v_l_1289_);
return v___x_1294_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_insertMany(lean_object* v_00_u03b1_1295_, lean_object* v_inst_1296_, lean_object* v_inst_1297_, lean_object* v_00_u03c1_1298_, lean_object* v_inst_1299_, lean_object* v_m_1300_, lean_object* v_l_1301_){
_start:
{
lean_object* v_buckets_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; uint8_t v___x_1305_; 
v_buckets_1302_ = lean_ctor_get(v_m_1300_, 1);
v___x_1303_ = lean_unsigned_to_nat(0u);
v___x_1304_ = lean_array_get_size(v_buckets_1302_);
v___x_1305_ = lean_nat_dec_lt(v___x_1303_, v___x_1304_);
if (v___x_1305_ == 0)
{
lean_dec(v_l_1301_);
lean_dec(v_inst_1299_);
lean_dec_ref(v_inst_1297_);
lean_dec_ref(v_inst_1296_);
return v_m_1300_;
}
else
{
lean_object* v___x_1306_; 
v___x_1306_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v_inst_1299_, v_inst_1296_, v_inst_1297_, v_m_1300_, v_l_1301_);
return v___x_1306_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_ofArray___redArg(lean_object* v_inst_1311_, lean_object* v_inst_1312_, lean_object* v_l_1313_){
_start:
{
lean_object* v___x_1314_; uint8_t v___x_1315_; 
v___x_1314_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1);
v___x_1315_ = lean_uint8_once(&l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1, &l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1_once, _init_l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1);
if (v___x_1315_ == 0)
{
lean_dec_ref(v_l_1313_);
lean_dec_ref(v_inst_1312_);
lean_dec_ref(v_inst_1311_);
return v___x_1314_;
}
else
{
lean_object* v___f_1316_; lean_object* v___x_1317_; 
v___f_1316_ = ((lean_object*)(l_Std_HashSet_Raw_ofArray___redArg___closed__1));
v___x_1317_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v___f_1316_, v_inst_1311_, v_inst_1312_, v___x_1314_, v_l_1313_);
return v___x_1317_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_ofArray(lean_object* v_00_u03b1_1318_, lean_object* v_inst_1319_, lean_object* v_inst_1320_, lean_object* v_l_1321_){
_start:
{
lean_object* v___x_1322_; uint8_t v___x_1323_; 
v___x_1322_ = lean_obj_once(&l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_Raw_instEmptyCollection___redArg___closed__1);
v___x_1323_ = lean_uint8_once(&l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1, &l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1_once, _init_l_Std_HashSet_Raw_instSingletonOfBEqOfHashable___redArg___lam__0___closed__1);
if (v___x_1323_ == 0)
{
lean_dec_ref(v_l_1321_);
lean_dec_ref(v_inst_1320_);
lean_dec_ref(v_inst_1319_);
return v___x_1322_;
}
else
{
lean_object* v___f_1324_; lean_object* v___x_1325_; 
v___f_1324_ = ((lean_object*)(l_Std_HashSet_Raw_ofArray___redArg___closed__1));
v___x_1325_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v___f_1324_, v_inst_1319_, v_inst_1320_, v___x_1322_, v_l_1321_);
return v___x_1325_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_Internal_numBuckets___redArg(lean_object* v_m_1326_){
_start:
{
lean_object* v___x_1327_; 
v___x_1327_ = l_Std_DHashMap_Raw_Internal_numBuckets___redArg(v_m_1326_);
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_Internal_numBuckets___redArg___boxed(lean_object* v_m_1328_){
_start:
{
lean_object* v_res_1329_; 
v_res_1329_ = l_Std_HashSet_Raw_Internal_numBuckets___redArg(v_m_1328_);
lean_dec_ref(v_m_1328_);
return v_res_1329_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_Internal_numBuckets(lean_object* v_00_u03b1_1330_, lean_object* v_m_1331_){
_start:
{
lean_object* v___x_1332_; 
v___x_1332_ = l_Std_DHashMap_Raw_Internal_numBuckets___redArg(v_m_1331_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_Internal_numBuckets___boxed(lean_object* v_00_u03b1_1333_, lean_object* v_m_1334_){
_start:
{
lean_object* v_res_1335_; 
v_res_1335_ = l_Std_HashSet_Raw_Internal_numBuckets(v_00_u03b1_1333_, v_m_1334_);
lean_dec_ref(v_m_1334_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instRepr___redArg___lam__2(lean_object* v_inst_1339_, lean_object* v___f_1340_, lean_object* v_m_1341_, lean_object* v_prec_1342_){
_start:
{
lean_object* v___x_1343_; lean_object* v_buckets_1344_; lean_object* v___x_1346_; uint8_t v_isShared_1347_; uint8_t v_isSharedCheck_1364_; 
v___x_1343_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__9));
v_buckets_1344_ = lean_ctor_get(v_m_1341_, 1);
v_isSharedCheck_1364_ = !lean_is_exclusive(v_m_1341_);
if (v_isSharedCheck_1364_ == 0)
{
lean_object* v_unused_1365_; 
v_unused_1365_ = lean_ctor_get(v_m_1341_, 0);
lean_dec(v_unused_1365_);
v___x_1346_ = v_m_1341_;
v_isShared_1347_ = v_isSharedCheck_1364_;
goto v_resetjp_1345_;
}
else
{
lean_inc(v_buckets_1344_);
lean_dec(v_m_1341_);
v___x_1346_ = lean_box(0);
v_isShared_1347_ = v_isSharedCheck_1364_;
goto v_resetjp_1345_;
}
v_resetjp_1345_:
{
lean_object* v___x_1348_; lean_object* v___y_1350_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; uint8_t v___x_1359_; 
v___x_1348_ = ((lean_object*)(l_Std_HashSet_Raw_instRepr___redArg___lam__2___closed__1));
v___x_1356_ = lean_box(0);
v___x_1357_ = lean_array_get_size(v_buckets_1344_);
v___x_1358_ = lean_unsigned_to_nat(0u);
v___x_1359_ = lean_nat_dec_lt(v___x_1358_, v___x_1357_);
if (v___x_1359_ == 0)
{
lean_dec_ref(v_buckets_1344_);
lean_dec_ref(v___f_1340_);
v___y_1350_ = v___x_1356_;
goto v___jp_1349_;
}
else
{
lean_object* v___f_1360_; size_t v___x_1361_; size_t v___x_1362_; lean_object* v___x_1363_; 
v___f_1360_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_toList___redArg___lam__1), 4, 2);
lean_closure_set(v___f_1360_, 0, v___x_1343_);
lean_closure_set(v___f_1360_, 1, v___f_1340_);
v___x_1361_ = lean_usize_of_nat(v___x_1357_);
v___x_1362_ = ((size_t)0ULL);
v___x_1363_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1343_, v___f_1360_, v_buckets_1344_, v___x_1361_, v___x_1362_, v___x_1356_);
v___y_1350_ = v___x_1363_;
goto v___jp_1349_;
}
v___jp_1349_:
{
lean_object* v___x_1351_; lean_object* v___x_1353_; 
v___x_1351_ = l_List_repr___redArg(v_inst_1339_, v___y_1350_);
if (v_isShared_1347_ == 0)
{
lean_ctor_set_tag(v___x_1346_, 5);
lean_ctor_set(v___x_1346_, 1, v___x_1351_);
lean_ctor_set(v___x_1346_, 0, v___x_1348_);
v___x_1353_ = v___x_1346_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v___x_1348_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v___x_1351_);
v___x_1353_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
lean_object* v___x_1354_; 
v___x_1354_ = l_Repr_addAppParen(v___x_1353_, v_prec_1342_);
return v___x_1354_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instRepr___redArg___lam__2___boxed(lean_object* v_inst_1366_, lean_object* v___f_1367_, lean_object* v_m_1368_, lean_object* v_prec_1369_){
_start:
{
lean_object* v_res_1370_; 
v_res_1370_ = l_Std_HashSet_Raw_instRepr___redArg___lam__2(v_inst_1366_, v___f_1367_, v_m_1368_, v_prec_1369_);
lean_dec(v_prec_1369_);
return v_res_1370_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instRepr___redArg(lean_object* v_inst_1371_){
_start:
{
lean_object* v___f_1372_; lean_object* v___f_1373_; 
v___f_1372_ = ((lean_object*)(l_Std_HashSet_Raw_toList___redArg___closed__10));
v___f_1373_ = lean_alloc_closure((void*)(l_Std_HashSet_Raw_instRepr___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1373_, 0, v_inst_1371_);
lean_closure_set(v___f_1373_, 1, v___f_1372_);
return v___f_1373_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Raw_instRepr(lean_object* v_00_u03b1_1374_, lean_object* v_inst_1375_){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l_Std_HashSet_Raw_instRepr___redArg(v_inst_1375_);
return v___x_1376_;
}
}
lean_object* runtime_initialize_Std_Data_HashMap_Raw(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_HashSet_Raw(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_HashMap_Raw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_HashSet_Raw(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_HashMap_Raw(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_HashSet_Raw(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_HashMap_Raw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashSet_Raw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_HashSet_Raw(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_HashSet_Raw(builtin);
}
#ifdef __cplusplus
}
#endif
