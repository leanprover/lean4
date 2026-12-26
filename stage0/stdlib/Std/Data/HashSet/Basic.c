// Lean compiler output
// Module: Std.Data.HashSet.Basic
// Imports: public import Std.Data.HashMap.Basic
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
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instForInOfForIn_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* l_Nat_nextPowerOfTwo(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Raw_Internal_numBuckets___redArg(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Std_DHashMap_Internal_AssocList_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(lean_object*, lean_object*);
lean_object* l_instDecidableEqPUnit___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mark_linear(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_inter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Raw_instForInSigmaOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_repr___redArg(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_emptyWithCapacity___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_emptyWithCapacity___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_emptyWithCapacity(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_emptyWithCapacity___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_HashSet_instEmptyCollection___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_instEmptyCollection___redArg___closed__0;
static lean_once_cell_t l_Std_HashSet_instEmptyCollection___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_instEmptyCollection___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_HashSet_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l_Std_HashSet_instEmptyCollection___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_HashSet_instEmptyCollection___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_instEmptyCollection___closed__0;
LEAN_EXPORT lean_object* l_Std_HashSet_instEmptyCollection(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instEmptyCollection___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Std_HashSet_instInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_HashSet_instInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_instInhabited___closed__0;
LEAN_EXPORT lean_object* l_Std_HashSet_instInhabited(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instInhabited___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_markLinear___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_markLinear(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_markLinear___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_HashSet_term___x7em___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__0 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__0_value;
static const lean_string_object l_Std_HashSet_term___x7em___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "HashSet"};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__1 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__1_value;
static const lean_string_object l_Std_HashSet_term___x7em___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_~m_"};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__2 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__2_value;
static const lean_ctor_object l_Std_HashSet_term___x7em___00__closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_term___x7em___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_HashSet_term___x7em___00__closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_term___x7em___00__closed__3_value_aux_0),((lean_object*)&l_Std_HashSet_term___x7em___00__closed__1_value),LEAN_SCALAR_PTR_LITERAL(93, 195, 212, 176, 236, 184, 63, 58)}};
static const lean_ctor_object l_Std_HashSet_term___x7em___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet_term___x7em___00__closed__3_value_aux_1),((lean_object*)&l_Std_HashSet_term___x7em___00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(31, 188, 56, 164, 219, 178, 234, 183)}};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__3 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__3_value;
static const lean_string_object l_Std_HashSet_term___x7em___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__4 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__4_value;
static const lean_ctor_object l_Std_HashSet_term___x7em___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_term___x7em___00__closed__4_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__5 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__5_value;
static const lean_string_object l_Std_HashSet_term___x7em___00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " ~m "};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__6 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__6_value;
static const lean_ctor_object l_Std_HashSet_term___x7em___00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_HashSet_term___x7em___00__closed__6_value)}};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__7 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__7_value;
static const lean_string_object l_Std_HashSet_term___x7em___00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__8 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__8_value;
static const lean_ctor_object l_Std_HashSet_term___x7em___00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_term___x7em___00__closed__8_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__9 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__9_value;
static const lean_ctor_object l_Std_HashSet_term___x7em___00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Std_HashSet_term___x7em___00__closed__9_value),((lean_object*)(((size_t)(51) << 1) | 1))}};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__10 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__10_value;
static const lean_ctor_object l_Std_HashSet_term___x7em___00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Std_HashSet_term___x7em___00__closed__5_value),((lean_object*)&l_Std_HashSet_term___x7em___00__closed__7_value),((lean_object*)&l_Std_HashSet_term___x7em___00__closed__10_value)}};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__11 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__11_value;
static const lean_ctor_object l_Std_HashSet_term___x7em___00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 4}, .m_objs = {((lean_object*)&l_Std_HashSet_term___x7em___00__closed__3_value),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l_Std_HashSet_term___x7em___00__closed__11_value)}};
static const lean_object* l_Std_HashSet_term___x7em___00__closed__12 = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__12_value;
LEAN_EXPORT const lean_object* l_Std_HashSet_term___x7em__ = (const lean_object*)&l_Std_HashSet_term___x7em___00__closed__12_value;
static const lean_string_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__0 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__0_value;
static const lean_string_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__1 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__1_value;
static const lean_string_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__2 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__2_value;
static const lean_string_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__3 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__3_value;
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__4_value_aux_0),((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__4_value_aux_1),((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__4_value_aux_2),((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__4 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__4_value;
static const lean_string_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Equiv"};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__5 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__5_value;
static lean_once_cell_t l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__6;
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(0, 253, 123, 237, 128, 91, 245, 83)}};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__7 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__7_value;
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet_term___x7em___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__8_value_aux_0),((lean_object*)&l_Std_HashSet_term___x7em___00__closed__1_value),LEAN_SCALAR_PTR_LITERAL(93, 195, 212, 176, 236, 184, 63, 58)}};
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__8_value_aux_1),((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(222, 215, 188, 50, 207, 199, 108, 184)}};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__8 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__8_value;
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__9 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__9_value;
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__8_value)}};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__10 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__10_value;
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__11 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__11_value;
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__9_value),((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__11_value)}};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__12 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__12_value;
static const lean_string_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__13 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__13_value;
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__13_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__14 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__14_value;
LEAN_EXPORT lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1___closed__0 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1___closed__0_value;
static const lean_ctor_object l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1___closed__1 = (const lean_object*)&l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1___closed__1_value;
LEAN_EXPORT lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instSingleton___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instSingleton___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instSingleton(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instInsert___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instInsert___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instInsert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_containsThenInsert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_containsThenInsert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_contains___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instMembership___redArg();
LEAN_EXPORT lean_object* l_Std_HashSet_instMembership___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instMembership(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instMembership___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_instDecidableMem___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instDecidableMem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_instDecidableMem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instDecidableMem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_erase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_size___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_size(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_size___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_getD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_getD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_getD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_get_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_isEmpty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_isEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_toList___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_toList___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_HashSet_toList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_toList___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__0_value;
static const lean_closure_object l_Std_HashSet_toList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_toList___redArg___closed__1 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__1_value;
static const lean_closure_object l_Std_HashSet_toList___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_toList___redArg___closed__2 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__2_value;
static const lean_closure_object l_Std_HashSet_toList___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_toList___redArg___closed__3 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__3_value;
static const lean_closure_object l_Std_HashSet_toList___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_toList___redArg___closed__4 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__4_value;
static const lean_closure_object l_Std_HashSet_toList___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_toList___redArg___closed__5 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__5_value;
static const lean_closure_object l_Std_HashSet_toList___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_toList___redArg___closed__6 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__6_value;
static const lean_ctor_object l_Std_HashSet_toList___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_HashSet_toList___redArg___closed__0_value),((lean_object*)&l_Std_HashSet_toList___redArg___closed__1_value)}};
static const lean_object* l_Std_HashSet_toList___redArg___closed__7 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__7_value;
static const lean_ctor_object l_Std_HashSet_toList___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_HashSet_toList___redArg___closed__7_value),((lean_object*)&l_Std_HashSet_toList___redArg___closed__2_value),((lean_object*)&l_Std_HashSet_toList___redArg___closed__3_value),((lean_object*)&l_Std_HashSet_toList___redArg___closed__4_value),((lean_object*)&l_Std_HashSet_toList___redArg___closed__5_value)}};
static const lean_object* l_Std_HashSet_toList___redArg___closed__8 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__8_value;
static const lean_ctor_object l_Std_HashSet_toList___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_HashSet_toList___redArg___closed__8_value),((lean_object*)&l_Std_HashSet_toList___redArg___closed__6_value)}};
static const lean_object* l_Std_HashSet_toList___redArg___closed__9 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__9_value;
static const lean_closure_object l_Std_HashSet_toList___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_HashSet_toList___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_toList___redArg___closed__10 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__10_value;
static const lean_closure_object l_Std_HashSet_toList___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_HashSet_toList___redArg___lam__1, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_HashSet_toList___redArg___closed__9_value),((lean_object*)&l_Std_HashSet_toList___redArg___closed__10_value)} };
static const lean_object* l_Std_HashSet_toList___redArg___closed__11 = (const lean_object*)&l_Std_HashSet_toList___redArg___closed__11_value;
LEAN_EXPORT lean_object* l_Std_HashSet_toList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_toList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_toList___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_HashSet_ofList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_List_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_HashSet_toList___redArg___closed__9_value)} };
static const lean_object* l_Std_HashSet_ofList___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_ofList___redArg___closed__0_value;
static const lean_closure_object l_Std_HashSet_ofList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instForInOfForIn_x27___redArg___lam__1, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_HashSet_ofList___redArg___closed__0_value)} };
static const lean_object* l_Std_HashSet_ofList___redArg___closed__1 = (const lean_object*)&l_Std_HashSet_ofList___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_HashSet_ofList___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_ofList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_foldM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_foldM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_foldM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_fold___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_fold___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_fold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_fold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_forM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_forM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_forIn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_forIn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_forIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instForMOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instForMOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instForMOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instForMOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instForInOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instForInOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instForInOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instForInOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_filter___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_filter___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_filter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_filter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_filter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_insertMany___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_insertMany(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_toArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_toArray___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_HashSet_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_HashSet_toArray___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_HashSet_toArray___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_toArray___redArg___closed__0_value;
static const lean_closure_object l_Std_HashSet_toArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_HashSet_toArray___redArg___lam__1, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Std_HashSet_toList___redArg___closed__9_value),((lean_object*)&l_Std_HashSet_toArray___redArg___closed__0_value)} };
static const lean_object* l_Std_HashSet_toArray___redArg___closed__1 = (const lean_object*)&l_Std_HashSet_toArray___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_HashSet_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_toArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_toArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_all___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_all___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_all___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_HashSet_all___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_HashSet_all___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_all___redArg___closed__0_value;
LEAN_EXPORT uint8_t l_Std_HashSet_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_all(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_any___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_any___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_any___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_any___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_union___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_union___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_HashSet_union___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DHashMap_Raw_instForInSigmaOfMonad___redArg___lam__2, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_HashSet_toList___redArg___closed__9_value)} };
static const lean_object* l_Std_HashSet_union___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_union___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_HashSet_union___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_union(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instUnion___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instUnion(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_inter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_inter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instInter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instInter(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_HashSet_beq___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_beq___redArg___closed__0;
LEAN_EXPORT uint8_t l_Std_HashSet_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_beq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_beq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instBEq___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instBEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_HashSet_diff___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_diff___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_diff___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_diff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instSDiff___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instSDiff(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_partition___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_partition___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_HashSet_partition___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_HashSet_partition___redArg___closed__0;
LEAN_EXPORT lean_object* l_Std_HashSet_partition___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_partition(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_HashSet_ofArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_instForIn_x27InferInstanceMembershipOfMonad___redArg___lam__0, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_HashSet_toList___redArg___closed__9_value)} };
static const lean_object* l_Std_HashSet_ofArray___redArg___closed__0 = (const lean_object*)&l_Std_HashSet_ofArray___redArg___closed__0_value;
static const lean_closure_object l_Std_HashSet_ofArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instForInOfForIn_x27___redArg___lam__1, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_HashSet_ofArray___redArg___closed__0_value)} };
static const lean_object* l_Std_HashSet_ofArray___redArg___closed__1 = (const lean_object*)&l_Std_HashSet_ofArray___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Std_HashSet_ofArray___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_ofArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Internal_numBuckets___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Internal_numBuckets___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Internal_numBuckets(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_Internal_numBuckets___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_HashSet_instRepr___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.HashSet.ofList "};
static const lean_object* l_Std_HashSet_instRepr___redArg___lam__2___closed__0 = (const lean_object*)&l_Std_HashSet_instRepr___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Std_HashSet_instRepr___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_HashSet_instRepr___redArg___lam__2___closed__0_value)}};
static const lean_object* l_Std_HashSet_instRepr___redArg___lam__2___closed__1 = (const lean_object*)&l_Std_HashSet_instRepr___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Std_HashSet_instRepr___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instRepr___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instRepr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instRepr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_instRepr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_HashSet_emptyWithCapacity___redArg(lean_object* v_capacity_1_){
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
LEAN_EXPORT lean_object* l_Std_HashSet_emptyWithCapacity___redArg___boxed(lean_object* v_capacity_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Std_HashSet_emptyWithCapacity___redArg(v_capacity_11_);
lean_dec(v_capacity_11_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_emptyWithCapacity(lean_object* v_00_u03b1_13_, lean_object* v_inst_14_, lean_object* v_inst_15_, lean_object* v_capacity_16_){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_17_ = lean_unsigned_to_nat(0u);
v___x_18_ = lean_unsigned_to_nat(4u);
v___x_19_ = lean_nat_mul(v_capacity_16_, v___x_18_);
v___x_20_ = lean_unsigned_to_nat(3u);
v___x_21_ = lean_nat_div(v___x_19_, v___x_20_);
lean_dec(v___x_19_);
v___x_22_ = l_Nat_nextPowerOfTwo(v___x_21_);
lean_dec(v___x_21_);
v___x_23_ = lean_box(0);
v___x_24_ = lean_mk_array(v___x_22_, v___x_23_);
v___x_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_25_, 0, v___x_17_);
lean_ctor_set(v___x_25_, 1, v___x_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_emptyWithCapacity___boxed(lean_object* v_00_u03b1_26_, lean_object* v_inst_27_, lean_object* v_inst_28_, lean_object* v_capacity_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Std_HashSet_emptyWithCapacity(v_00_u03b1_26_, v_inst_27_, v_inst_28_, v_capacity_29_);
lean_dec(v_capacity_29_);
lean_dec_ref(v_inst_28_);
lean_dec_ref(v_inst_27_);
return v_res_30_;
}
}
static lean_object* _init_l_Std_HashSet_instEmptyCollection___redArg___closed__0(void){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_31_ = lean_box(0);
v___x_32_ = lean_unsigned_to_nat(16u);
v___x_33_ = lean_mk_array(v___x_32_, v___x_31_);
return v___x_33_;
}
}
static lean_object* _init_l_Std_HashSet_instEmptyCollection___redArg___closed__1(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_obj_once(&l_Std_HashSet_instEmptyCollection___redArg___closed__0, &l_Std_HashSet_instEmptyCollection___redArg___closed__0_once, _init_l_Std_HashSet_instEmptyCollection___redArg___closed__0);
v___x_35_ = lean_unsigned_to_nat(0u);
v___x_36_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
lean_ctor_set(v___x_36_, 1, v___x_34_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = lean_obj_once(&l_Std_HashSet_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_instEmptyCollection___redArg___closed__1);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instEmptyCollection___redArg___boxed(lean_object* v___dummy_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Std_HashSet_instEmptyCollection___redArg();
return v_res_40_;
}
}
static lean_object* _init_l_Std_HashSet_instEmptyCollection___closed__0(void){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Std_HashSet_instEmptyCollection___redArg();
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instEmptyCollection(lean_object* v_00_u03b1_42_, lean_object* v_inst_43_, lean_object* v_inst_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = lean_obj_once(&l_Std_HashSet_instEmptyCollection___closed__0, &l_Std_HashSet_instEmptyCollection___closed__0_once, _init_l_Std_HashSet_instEmptyCollection___closed__0);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instEmptyCollection___boxed(lean_object* v_00_u03b1_46_, lean_object* v_inst_47_, lean_object* v_inst_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l_Std_HashSet_instEmptyCollection(v_00_u03b1_46_, v_inst_47_, v_inst_48_);
lean_dec_ref(v_inst_48_);
lean_dec_ref(v_inst_47_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instInhabited___redArg(){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = lean_obj_once(&l_Std_HashSet_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_instEmptyCollection___redArg___closed__1);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instInhabited___redArg___boxed(lean_object* v___dummy_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = l_Std_HashSet_instInhabited___redArg();
return v_res_53_;
}
}
static lean_object* _init_l_Std_HashSet_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = l_Std_HashSet_instInhabited___redArg();
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instInhabited(lean_object* v_00_u03b1_55_, lean_object* v_inst_56_, lean_object* v_inst_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = lean_obj_once(&l_Std_HashSet_instInhabited___closed__0, &l_Std_HashSet_instInhabited___closed__0_once, _init_l_Std_HashSet_instInhabited___closed__0);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instInhabited___boxed(lean_object* v_00_u03b1_59_, lean_object* v_inst_60_, lean_object* v_inst_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Std_HashSet_instInhabited(v_00_u03b1_59_, v_inst_60_, v_inst_61_);
lean_dec_ref(v_inst_61_);
lean_dec_ref(v_inst_60_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_markLinear___redArg(lean_object* v_m_63_){
_start:
{
lean_object* v_size_64_; lean_object* v_buckets_65_; lean_object* v___x_67_; uint8_t v_isShared_68_; uint8_t v_isSharedCheck_73_; 
v_size_64_ = lean_ctor_get(v_m_63_, 0);
v_buckets_65_ = lean_ctor_get(v_m_63_, 1);
v_isSharedCheck_73_ = !lean_is_exclusive(v_m_63_);
if (v_isSharedCheck_73_ == 0)
{
v___x_67_ = v_m_63_;
v_isShared_68_ = v_isSharedCheck_73_;
goto v_resetjp_66_;
}
else
{
lean_inc(v_buckets_65_);
lean_inc(v_size_64_);
lean_dec(v_m_63_);
v___x_67_ = lean_box(0);
v_isShared_68_ = v_isSharedCheck_73_;
goto v_resetjp_66_;
}
v_resetjp_66_:
{
lean_object* v___x_69_; lean_object* v___x_71_; 
v___x_69_ = lean_array_mark_linear(v_buckets_65_);
if (v_isShared_68_ == 0)
{
lean_ctor_set(v___x_67_, 1, v___x_69_);
v___x_71_ = v___x_67_;
goto v_reusejp_70_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v_size_64_);
lean_ctor_set(v_reuseFailAlloc_72_, 1, v___x_69_);
v___x_71_ = v_reuseFailAlloc_72_;
goto v_reusejp_70_;
}
v_reusejp_70_:
{
return v___x_71_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_markLinear(lean_object* v_00_u03b1_74_, lean_object* v_x_75_, lean_object* v_x_76_, lean_object* v_m_77_){
_start:
{
lean_object* v_size_78_; lean_object* v_buckets_79_; lean_object* v___x_81_; uint8_t v_isShared_82_; uint8_t v_isSharedCheck_87_; 
v_size_78_ = lean_ctor_get(v_m_77_, 0);
v_buckets_79_ = lean_ctor_get(v_m_77_, 1);
v_isSharedCheck_87_ = !lean_is_exclusive(v_m_77_);
if (v_isSharedCheck_87_ == 0)
{
v___x_81_ = v_m_77_;
v_isShared_82_ = v_isSharedCheck_87_;
goto v_resetjp_80_;
}
else
{
lean_inc(v_buckets_79_);
lean_inc(v_size_78_);
lean_dec(v_m_77_);
v___x_81_ = lean_box(0);
v_isShared_82_ = v_isSharedCheck_87_;
goto v_resetjp_80_;
}
v_resetjp_80_:
{
lean_object* v___x_83_; lean_object* v___x_85_; 
v___x_83_ = lean_array_mark_linear(v_buckets_79_);
if (v_isShared_82_ == 0)
{
lean_ctor_set(v___x_81_, 1, v___x_83_);
v___x_85_ = v___x_81_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v_size_78_);
lean_ctor_set(v_reuseFailAlloc_86_, 1, v___x_83_);
v___x_85_ = v_reuseFailAlloc_86_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
return v___x_85_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_markLinear___boxed(lean_object* v_00_u03b1_88_, lean_object* v_x_89_, lean_object* v_x_90_, lean_object* v_m_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l_Std_HashSet_markLinear(v_00_u03b1_88_, v_x_89_, v_x_90_, v_m_91_);
lean_dec_ref(v_x_90_);
lean_dec_ref(v_x_89_);
return v_res_92_;
}
}
static lean_object* _init_l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__6(void){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_131_ = ((lean_object*)(l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__5));
v___x_132_ = l_String_toRawSubstring_x27(v___x_131_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1(lean_object* v_x_153_, lean_object* v_a_154_, lean_object* v_a_155_){
_start:
{
lean_object* v___x_156_; uint8_t v___x_157_; 
v___x_156_ = ((lean_object*)(l_Std_HashSet_term___x7em___00__closed__3));
lean_inc(v_x_153_);
v___x_157_ = l_Lean_Syntax_isOfKind(v_x_153_, v___x_156_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; lean_object* v___x_159_; 
lean_dec(v_x_153_);
v___x_158_ = lean_box(1);
v___x_159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_159_, 0, v___x_158_);
lean_ctor_set(v___x_159_, 1, v_a_155_);
return v___x_159_;
}
else
{
lean_object* v_quotContext_160_; lean_object* v_currMacroScope_161_; lean_object* v_ref_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; uint8_t v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v_quotContext_160_ = lean_ctor_get(v_a_154_, 1);
v_currMacroScope_161_ = lean_ctor_get(v_a_154_, 2);
v_ref_162_ = lean_ctor_get(v_a_154_, 5);
v___x_163_ = lean_unsigned_to_nat(0u);
v___x_164_ = l_Lean_Syntax_getArg(v_x_153_, v___x_163_);
v___x_165_ = lean_unsigned_to_nat(2u);
v___x_166_ = l_Lean_Syntax_getArg(v_x_153_, v___x_165_);
lean_dec(v_x_153_);
v___x_167_ = 0;
v___x_168_ = l_Lean_SourceInfo_fromRef(v_ref_162_, v___x_167_);
v___x_169_ = ((lean_object*)(l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__4));
v___x_170_ = lean_obj_once(&l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__6, &l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__6_once, _init_l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__6);
v___x_171_ = ((lean_object*)(l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__7));
lean_inc(v_currMacroScope_161_);
lean_inc(v_quotContext_160_);
v___x_172_ = l_Lean_addMacroScope(v_quotContext_160_, v___x_171_, v_currMacroScope_161_);
v___x_173_ = ((lean_object*)(l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__12));
lean_inc_n(v___x_168_, 2);
v___x_174_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_174_, 0, v___x_168_);
lean_ctor_set(v___x_174_, 1, v___x_170_);
lean_ctor_set(v___x_174_, 2, v___x_172_);
lean_ctor_set(v___x_174_, 3, v___x_173_);
v___x_175_ = ((lean_object*)(l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__14));
v___x_176_ = l_Lean_Syntax_node2(v___x_168_, v___x_175_, v___x_164_, v___x_166_);
v___x_177_ = l_Lean_Syntax_node2(v___x_168_, v___x_169_, v___x_174_, v___x_176_);
v___x_178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_178_, 0, v___x_177_);
lean_ctor_set(v___x_178_, 1, v_a_155_);
return v___x_178_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___boxed(lean_object* v_x_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1(v_x_179_, v_a_180_, v_a_181_);
lean_dec_ref(v_a_180_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1(lean_object* v_x_186_, lean_object* v_a_187_, lean_object* v_a_188_){
_start:
{
lean_object* v___x_189_; uint8_t v___x_190_; 
v___x_189_ = ((lean_object*)(l_Std_HashSet___aux__Std__Data__HashSet__Basic______macroRules__Std__HashSet__term___x7em____1___closed__4));
lean_inc(v_x_186_);
v___x_190_ = l_Lean_Syntax_isOfKind(v_x_186_, v___x_189_);
if (v___x_190_ == 0)
{
lean_object* v___x_191_; lean_object* v___x_192_; 
lean_dec(v_x_186_);
v___x_191_ = lean_box(0);
v___x_192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_192_, 0, v___x_191_);
lean_ctor_set(v___x_192_, 1, v_a_188_);
return v___x_192_;
}
else
{
lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; uint8_t v___x_196_; 
v___x_193_ = lean_unsigned_to_nat(0u);
v___x_194_ = l_Lean_Syntax_getArg(v_x_186_, v___x_193_);
v___x_195_ = ((lean_object*)(l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1___closed__1));
lean_inc(v___x_194_);
v___x_196_ = l_Lean_Syntax_isOfKind(v___x_194_, v___x_195_);
if (v___x_196_ == 0)
{
lean_object* v___x_197_; lean_object* v___x_198_; 
lean_dec(v___x_194_);
lean_dec(v_x_186_);
v___x_197_ = lean_box(0);
v___x_198_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_198_, 0, v___x_197_);
lean_ctor_set(v___x_198_, 1, v_a_188_);
return v___x_198_;
}
else
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_199_ = lean_unsigned_to_nat(1u);
v___x_200_ = l_Lean_Syntax_getArg(v_x_186_, v___x_199_);
lean_dec(v_x_186_);
v___x_201_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_200_);
v___x_202_ = l_Lean_Syntax_matchesNull(v___x_200_, v___x_201_);
if (v___x_202_ == 0)
{
lean_object* v___x_203_; lean_object* v___x_204_; 
lean_dec(v___x_200_);
lean_dec(v___x_194_);
v___x_203_ = lean_box(0);
v___x_204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_204_, 0, v___x_203_);
lean_ctor_set(v___x_204_, 1, v_a_188_);
return v___x_204_;
}
else
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v_ref_207_; uint8_t v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_205_ = l_Lean_Syntax_getArg(v___x_200_, v___x_193_);
v___x_206_ = l_Lean_Syntax_getArg(v___x_200_, v___x_199_);
lean_dec(v___x_200_);
v_ref_207_ = l_Lean_replaceRef(v___x_194_, v_a_187_);
lean_dec(v___x_194_);
v___x_208_ = 0;
v___x_209_ = l_Lean_SourceInfo_fromRef(v_ref_207_, v___x_208_);
lean_dec(v_ref_207_);
v___x_210_ = ((lean_object*)(l_Std_HashSet_term___x7em___00__closed__3));
v___x_211_ = ((lean_object*)(l_Std_HashSet_term___x7em___00__closed__6));
lean_inc(v___x_209_);
v___x_212_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_212_, 0, v___x_209_);
lean_ctor_set(v___x_212_, 1, v___x_211_);
v___x_213_ = l_Lean_Syntax_node3(v___x_209_, v___x_210_, v___x_205_, v___x_212_, v___x_206_);
v___x_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
lean_ctor_set(v___x_214_, 1, v_a_188_);
return v___x_214_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1___boxed(lean_object* v_x_215_, lean_object* v_a_216_, lean_object* v_a_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l_Std_HashSet___aux__Std__Data__HashSet__Basic______unexpand__Std__HashSet__Equiv__1(v_x_215_, v_a_216_, v_a_217_);
lean_dec(v_a_216_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_insert___redArg(lean_object* v_x_219_, lean_object* v_x_220_, lean_object* v_m_221_, lean_object* v_a_222_){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_223_ = lean_box(0);
v___x_224_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_x_219_, v_x_220_, v_m_221_, v_a_222_, v___x_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_insert(lean_object* v_00_u03b1_225_, lean_object* v_x_226_, lean_object* v_x_227_, lean_object* v_m_228_, lean_object* v_a_229_){
_start:
{
lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_230_ = lean_box(0);
v___x_231_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_x_226_, v_x_227_, v_m_228_, v_a_229_, v___x_230_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instSingleton___redArg___lam__0(lean_object* v_x_232_, lean_object* v_x_233_, lean_object* v_a_234_){
_start:
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_235_ = lean_obj_once(&l_Std_HashSet_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_instEmptyCollection___redArg___closed__1);
v___x_236_ = lean_box(0);
v___x_237_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_x_232_, v_x_233_, v___x_235_, v_a_234_, v___x_236_);
return v___x_237_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instSingleton___redArg(lean_object* v_x_238_, lean_object* v_x_239_){
_start:
{
lean_object* v___f_240_; 
v___f_240_ = lean_alloc_closure((void*)(l_Std_HashSet_instSingleton___redArg___lam__0), 3, 2);
lean_closure_set(v___f_240_, 0, v_x_238_);
lean_closure_set(v___f_240_, 1, v_x_239_);
return v___f_240_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instSingleton(lean_object* v_00_u03b1_241_, lean_object* v_x_242_, lean_object* v_x_243_){
_start:
{
lean_object* v___f_244_; 
v___f_244_ = lean_alloc_closure((void*)(l_Std_HashSet_instSingleton___redArg___lam__0), 3, 2);
lean_closure_set(v___f_244_, 0, v_x_242_);
lean_closure_set(v___f_244_, 1, v_x_243_);
return v___f_244_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instInsert___redArg___lam__0(lean_object* v_x_245_, lean_object* v_x_246_, lean_object* v_a_247_, lean_object* v_s_248_){
_start:
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = lean_box(0);
v___x_250_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_x_245_, v_x_246_, v_s_248_, v_a_247_, v___x_249_);
return v___x_250_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instInsert___redArg(lean_object* v_x_251_, lean_object* v_x_252_){
_start:
{
lean_object* v___f_253_; 
v___f_253_ = lean_alloc_closure((void*)(l_Std_HashSet_instInsert___redArg___lam__0), 4, 2);
lean_closure_set(v___f_253_, 0, v_x_251_);
lean_closure_set(v___f_253_, 1, v_x_252_);
return v___f_253_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instInsert(lean_object* v_00_u03b1_254_, lean_object* v_x_255_, lean_object* v_x_256_){
_start:
{
lean_object* v___f_257_; 
v___f_257_ = lean_alloc_closure((void*)(l_Std_HashSet_instInsert___redArg___lam__0), 4, 2);
lean_closure_set(v___f_257_, 0, v_x_255_);
lean_closure_set(v___f_257_, 1, v_x_256_);
return v___f_257_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_containsThenInsert___redArg(lean_object* v_x_258_, lean_object* v_x_259_, lean_object* v_m_260_, lean_object* v_a_261_){
_start:
{
lean_object* v_size_262_; lean_object* v_buckets_263_; lean_object* v___x_264_; lean_object* v___x_265_; uint64_t v___x_266_; uint64_t v___x_267_; uint64_t v___x_268_; uint64_t v___x_269_; uint64_t v_fold_270_; uint64_t v___x_271_; uint64_t v___x_272_; uint64_t v___x_273_; size_t v___x_274_; size_t v___x_275_; size_t v___x_276_; size_t v___x_277_; size_t v___x_278_; lean_object* v_bkt_279_; uint8_t v___x_280_; 
v_size_262_ = lean_ctor_get(v_m_260_, 0);
v_buckets_263_ = lean_ctor_get(v_m_260_, 1);
v___x_264_ = lean_array_get_size(v_buckets_263_);
lean_inc_ref(v_x_259_);
lean_inc_n(v_a_261_, 2);
v___x_265_ = lean_apply_1(v_x_259_, v_a_261_);
v___x_266_ = 32ULL;
v___x_267_ = lean_unbox_uint64(v___x_265_);
v___x_268_ = lean_uint64_shift_right(v___x_267_, v___x_266_);
v___x_269_ = lean_unbox_uint64(v___x_265_);
lean_dec_ref(v___x_265_);
v_fold_270_ = lean_uint64_xor(v___x_269_, v___x_268_);
v___x_271_ = 16ULL;
v___x_272_ = lean_uint64_shift_right(v_fold_270_, v___x_271_);
v___x_273_ = lean_uint64_xor(v_fold_270_, v___x_272_);
v___x_274_ = lean_uint64_to_usize(v___x_273_);
v___x_275_ = lean_usize_of_nat(v___x_264_);
v___x_276_ = ((size_t)1ULL);
v___x_277_ = lean_usize_sub(v___x_275_, v___x_276_);
v___x_278_ = lean_usize_land(v___x_274_, v___x_277_);
v_bkt_279_ = lean_array_uget_borrowed(v_buckets_263_, v___x_278_);
lean_inc(v_bkt_279_);
v___x_280_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_x_258_, v_a_261_, v_bkt_279_);
if (v___x_280_ == 0)
{
lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_306_; 
lean_inc_ref(v_buckets_263_);
lean_inc(v_size_262_);
v_isSharedCheck_306_ = !lean_is_exclusive(v_m_260_);
if (v_isSharedCheck_306_ == 0)
{
lean_object* v_unused_307_; lean_object* v_unused_308_; 
v_unused_307_ = lean_ctor_get(v_m_260_, 1);
lean_dec(v_unused_307_);
v_unused_308_ = lean_ctor_get(v_m_260_, 0);
lean_dec(v_unused_308_);
v___x_282_ = v_m_260_;
v_isShared_283_ = v_isSharedCheck_306_;
goto v_resetjp_281_;
}
else
{
lean_dec(v_m_260_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_306_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v_size_x27_286_; lean_object* v___x_287_; lean_object* v_buckets_x27_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_284_ = lean_box(0);
v___x_285_ = lean_unsigned_to_nat(1u);
v_size_x27_286_ = lean_nat_add(v_size_262_, v___x_285_);
lean_dec(v_size_262_);
lean_inc(v_bkt_279_);
v___x_287_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_287_, 0, v_a_261_);
lean_ctor_set(v___x_287_, 1, v___x_284_);
lean_ctor_set(v___x_287_, 2, v_bkt_279_);
v_buckets_x27_288_ = lean_array_uset(v_buckets_263_, v___x_278_, v___x_287_);
v___x_289_ = lean_unsigned_to_nat(4u);
v___x_290_ = lean_nat_mul(v_size_x27_286_, v___x_289_);
v___x_291_ = lean_unsigned_to_nat(3u);
v___x_292_ = lean_nat_div(v___x_290_, v___x_291_);
lean_dec(v___x_290_);
v___x_293_ = lean_array_get_size(v_buckets_x27_288_);
v___x_294_ = lean_nat_dec_le(v___x_292_, v___x_293_);
lean_dec(v___x_292_);
if (v___x_294_ == 0)
{
lean_object* v_val_295_; lean_object* v___x_297_; 
v_val_295_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_x_259_, v_buckets_x27_288_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 1, v_val_295_);
lean_ctor_set(v___x_282_, 0, v_size_x27_286_);
v___x_297_ = v___x_282_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v_size_x27_286_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v_val_295_);
v___x_297_ = v_reuseFailAlloc_300_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_298_ = lean_box(v___x_280_);
v___x_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
lean_ctor_set(v___x_299_, 1, v___x_297_);
return v___x_299_;
}
}
else
{
lean_object* v___x_302_; 
lean_dec_ref(v_x_259_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 1, v_buckets_x27_288_);
lean_ctor_set(v___x_282_, 0, v_size_x27_286_);
v___x_302_ = v___x_282_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v_size_x27_286_);
lean_ctor_set(v_reuseFailAlloc_305_, 1, v_buckets_x27_288_);
v___x_302_ = v_reuseFailAlloc_305_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_303_ = lean_box(v___x_280_);
v___x_304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
lean_ctor_set(v___x_304_, 1, v___x_302_);
return v___x_304_;
}
}
}
}
else
{
lean_object* v___x_309_; lean_object* v___x_310_; 
lean_dec(v_a_261_);
lean_dec_ref(v_x_259_);
v___x_309_ = lean_box(v___x_280_);
v___x_310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_310_, 0, v___x_309_);
lean_ctor_set(v___x_310_, 1, v_m_260_);
return v___x_310_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_containsThenInsert(lean_object* v_00_u03b1_311_, lean_object* v_x_312_, lean_object* v_x_313_, lean_object* v_m_314_, lean_object* v_a_315_){
_start:
{
lean_object* v_size_316_; lean_object* v_buckets_317_; lean_object* v___x_318_; lean_object* v___x_319_; uint64_t v___x_320_; uint64_t v___x_321_; uint64_t v___x_322_; uint64_t v___x_323_; uint64_t v_fold_324_; uint64_t v___x_325_; uint64_t v___x_326_; uint64_t v___x_327_; size_t v___x_328_; size_t v___x_329_; size_t v___x_330_; size_t v___x_331_; size_t v___x_332_; lean_object* v_bkt_333_; uint8_t v___x_334_; 
v_size_316_ = lean_ctor_get(v_m_314_, 0);
v_buckets_317_ = lean_ctor_get(v_m_314_, 1);
v___x_318_ = lean_array_get_size(v_buckets_317_);
lean_inc_ref(v_x_313_);
lean_inc_n(v_a_315_, 2);
v___x_319_ = lean_apply_1(v_x_313_, v_a_315_);
v___x_320_ = 32ULL;
v___x_321_ = lean_unbox_uint64(v___x_319_);
v___x_322_ = lean_uint64_shift_right(v___x_321_, v___x_320_);
v___x_323_ = lean_unbox_uint64(v___x_319_);
lean_dec_ref(v___x_319_);
v_fold_324_ = lean_uint64_xor(v___x_323_, v___x_322_);
v___x_325_ = 16ULL;
v___x_326_ = lean_uint64_shift_right(v_fold_324_, v___x_325_);
v___x_327_ = lean_uint64_xor(v_fold_324_, v___x_326_);
v___x_328_ = lean_uint64_to_usize(v___x_327_);
v___x_329_ = lean_usize_of_nat(v___x_318_);
v___x_330_ = ((size_t)1ULL);
v___x_331_ = lean_usize_sub(v___x_329_, v___x_330_);
v___x_332_ = lean_usize_land(v___x_328_, v___x_331_);
v_bkt_333_ = lean_array_uget_borrowed(v_buckets_317_, v___x_332_);
lean_inc(v_bkt_333_);
v___x_334_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_x_312_, v_a_315_, v_bkt_333_);
if (v___x_334_ == 0)
{
lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_360_; 
lean_inc_ref(v_buckets_317_);
lean_inc(v_size_316_);
v_isSharedCheck_360_ = !lean_is_exclusive(v_m_314_);
if (v_isSharedCheck_360_ == 0)
{
lean_object* v_unused_361_; lean_object* v_unused_362_; 
v_unused_361_ = lean_ctor_get(v_m_314_, 1);
lean_dec(v_unused_361_);
v_unused_362_ = lean_ctor_get(v_m_314_, 0);
lean_dec(v_unused_362_);
v___x_336_ = v_m_314_;
v_isShared_337_ = v_isSharedCheck_360_;
goto v_resetjp_335_;
}
else
{
lean_dec(v_m_314_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_360_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v_size_x27_340_; lean_object* v___x_341_; lean_object* v_buckets_x27_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; uint8_t v___x_348_; 
v___x_338_ = lean_box(0);
v___x_339_ = lean_unsigned_to_nat(1u);
v_size_x27_340_ = lean_nat_add(v_size_316_, v___x_339_);
lean_dec(v_size_316_);
lean_inc(v_bkt_333_);
v___x_341_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_341_, 0, v_a_315_);
lean_ctor_set(v___x_341_, 1, v___x_338_);
lean_ctor_set(v___x_341_, 2, v_bkt_333_);
v_buckets_x27_342_ = lean_array_uset(v_buckets_317_, v___x_332_, v___x_341_);
v___x_343_ = lean_unsigned_to_nat(4u);
v___x_344_ = lean_nat_mul(v_size_x27_340_, v___x_343_);
v___x_345_ = lean_unsigned_to_nat(3u);
v___x_346_ = lean_nat_div(v___x_344_, v___x_345_);
lean_dec(v___x_344_);
v___x_347_ = lean_array_get_size(v_buckets_x27_342_);
v___x_348_ = lean_nat_dec_le(v___x_346_, v___x_347_);
lean_dec(v___x_346_);
if (v___x_348_ == 0)
{
lean_object* v_val_349_; lean_object* v___x_351_; 
v_val_349_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_x_313_, v_buckets_x27_342_);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 1, v_val_349_);
lean_ctor_set(v___x_336_, 0, v_size_x27_340_);
v___x_351_ = v___x_336_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_size_x27_340_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_val_349_);
v___x_351_ = v_reuseFailAlloc_354_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_352_ = lean_box(v___x_334_);
v___x_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
lean_ctor_set(v___x_353_, 1, v___x_351_);
return v___x_353_;
}
}
else
{
lean_object* v___x_356_; 
lean_dec_ref(v_x_313_);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 1, v_buckets_x27_342_);
lean_ctor_set(v___x_336_, 0, v_size_x27_340_);
v___x_356_ = v___x_336_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v_size_x27_340_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v_buckets_x27_342_);
v___x_356_ = v_reuseFailAlloc_359_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
lean_object* v___x_357_; lean_object* v___x_358_; 
v___x_357_ = lean_box(v___x_334_);
v___x_358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
lean_ctor_set(v___x_358_, 1, v___x_356_);
return v___x_358_;
}
}
}
}
else
{
lean_object* v___x_363_; lean_object* v___x_364_; 
lean_dec(v_a_315_);
lean_dec_ref(v_x_313_);
v___x_363_ = lean_box(v___x_334_);
v___x_364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_364_, 0, v___x_363_);
lean_ctor_set(v___x_364_, 1, v_m_314_);
return v___x_364_;
}
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_contains___redArg(lean_object* v_x_365_, lean_object* v_x_366_, lean_object* v_m_367_, lean_object* v_a_368_){
_start:
{
uint8_t v___x_369_; 
v___x_369_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_x_365_, v_x_366_, v_m_367_, v_a_368_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_contains___redArg___boxed(lean_object* v_x_370_, lean_object* v_x_371_, lean_object* v_m_372_, lean_object* v_a_373_){
_start:
{
uint8_t v_res_374_; lean_object* v_r_375_; 
v_res_374_ = l_Std_HashSet_contains___redArg(v_x_370_, v_x_371_, v_m_372_, v_a_373_);
lean_dec_ref(v_m_372_);
v_r_375_ = lean_box(v_res_374_);
return v_r_375_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_contains(lean_object* v_00_u03b1_376_, lean_object* v_x_377_, lean_object* v_x_378_, lean_object* v_m_379_, lean_object* v_a_380_){
_start:
{
uint8_t v___x_381_; 
v___x_381_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_x_377_, v_x_378_, v_m_379_, v_a_380_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_contains___boxed(lean_object* v_00_u03b1_382_, lean_object* v_x_383_, lean_object* v_x_384_, lean_object* v_m_385_, lean_object* v_a_386_){
_start:
{
uint8_t v_res_387_; lean_object* v_r_388_; 
v_res_387_ = l_Std_HashSet_contains(v_00_u03b1_382_, v_x_383_, v_x_384_, v_m_385_, v_a_386_);
lean_dec_ref(v_m_385_);
v_r_388_ = lean_box(v_res_387_);
return v_r_388_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instMembership___redArg(){
_start:
{
lean_object* v___x_390_; 
v___x_390_ = lean_box(0);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instMembership___redArg___boxed(lean_object* v___dummy_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = l_Std_HashSet_instMembership___redArg();
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instMembership(lean_object* v_00_u03b1_393_, lean_object* v_inst_394_, lean_object* v_inst_395_){
_start:
{
lean_object* v___x_396_; 
v___x_396_ = lean_box(0);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instMembership___boxed(lean_object* v_00_u03b1_397_, lean_object* v_inst_398_, lean_object* v_inst_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l_Std_HashSet_instMembership(v_00_u03b1_397_, v_inst_398_, v_inst_399_);
lean_dec_ref(v_inst_399_);
lean_dec_ref(v_inst_398_);
return v_res_400_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_instDecidableMem___redArg(lean_object* v_inst_401_, lean_object* v_inst_402_, lean_object* v_m_403_, lean_object* v_a_404_){
_start:
{
uint8_t v___x_405_; 
v___x_405_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_inst_401_, v_inst_402_, v_m_403_, v_a_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instDecidableMem___redArg___boxed(lean_object* v_inst_406_, lean_object* v_inst_407_, lean_object* v_m_408_, lean_object* v_a_409_){
_start:
{
uint8_t v_res_410_; lean_object* v_r_411_; 
v_res_410_ = l_Std_HashSet_instDecidableMem___redArg(v_inst_406_, v_inst_407_, v_m_408_, v_a_409_);
lean_dec_ref(v_m_408_);
v_r_411_ = lean_box(v_res_410_);
return v_r_411_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_instDecidableMem(lean_object* v_00_u03b1_412_, lean_object* v_inst_413_, lean_object* v_inst_414_, lean_object* v_m_415_, lean_object* v_a_416_){
_start:
{
uint8_t v___x_417_; 
v___x_417_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_inst_413_, v_inst_414_, v_m_415_, v_a_416_);
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instDecidableMem___boxed(lean_object* v_00_u03b1_418_, lean_object* v_inst_419_, lean_object* v_inst_420_, lean_object* v_m_421_, lean_object* v_a_422_){
_start:
{
uint8_t v_res_423_; lean_object* v_r_424_; 
v_res_423_ = l_Std_HashSet_instDecidableMem(v_00_u03b1_418_, v_inst_419_, v_inst_420_, v_m_421_, v_a_422_);
lean_dec_ref(v_m_421_);
v_r_424_ = lean_box(v_res_423_);
return v_r_424_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_erase___redArg(lean_object* v_x_425_, lean_object* v_x_426_, lean_object* v_m_427_, lean_object* v_a_428_){
_start:
{
lean_object* v___x_429_; 
v___x_429_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v_x_425_, v_x_426_, v_m_427_, v_a_428_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_erase(lean_object* v_00_u03b1_430_, lean_object* v_x_431_, lean_object* v_x_432_, lean_object* v_m_433_, lean_object* v_a_434_){
_start:
{
lean_object* v___x_435_; 
v___x_435_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v_x_431_, v_x_432_, v_m_433_, v_a_434_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_size___redArg(lean_object* v_m_436_){
_start:
{
lean_object* v_size_437_; 
v_size_437_ = lean_ctor_get(v_m_436_, 0);
lean_inc(v_size_437_);
return v_size_437_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_size___redArg___boxed(lean_object* v_m_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l_Std_HashSet_size___redArg(v_m_438_);
lean_dec_ref(v_m_438_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_size(lean_object* v_00_u03b1_440_, lean_object* v_x_441_, lean_object* v_x_442_, lean_object* v_m_443_){
_start:
{
lean_object* v_size_444_; 
v_size_444_ = lean_ctor_get(v_m_443_, 0);
lean_inc(v_size_444_);
return v_size_444_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_size___boxed(lean_object* v_00_u03b1_445_, lean_object* v_x_446_, lean_object* v_x_447_, lean_object* v_m_448_){
_start:
{
lean_object* v_res_449_; 
v_res_449_ = l_Std_HashSet_size(v_00_u03b1_445_, v_x_446_, v_x_447_, v_m_448_);
lean_dec_ref(v_m_448_);
lean_dec_ref(v_x_447_);
lean_dec_ref(v_x_446_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get_x3f___redArg(lean_object* v_x_450_, lean_object* v_x_451_, lean_object* v_m_452_, lean_object* v_a_453_){
_start:
{
lean_object* v___x_454_; 
v___x_454_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(v_x_450_, v_x_451_, v_m_452_, v_a_453_);
return v___x_454_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get_x3f___redArg___boxed(lean_object* v_x_455_, lean_object* v_x_456_, lean_object* v_m_457_, lean_object* v_a_458_){
_start:
{
lean_object* v_res_459_; 
v_res_459_ = l_Std_HashSet_get_x3f___redArg(v_x_455_, v_x_456_, v_m_457_, v_a_458_);
lean_dec_ref(v_m_457_);
return v_res_459_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get_x3f(lean_object* v_00_u03b1_460_, lean_object* v_x_461_, lean_object* v_x_462_, lean_object* v_m_463_, lean_object* v_a_464_){
_start:
{
lean_object* v___x_465_; 
v___x_465_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(v_x_461_, v_x_462_, v_m_463_, v_a_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get_x3f___boxed(lean_object* v_00_u03b1_466_, lean_object* v_x_467_, lean_object* v_x_468_, lean_object* v_m_469_, lean_object* v_a_470_){
_start:
{
lean_object* v_res_471_; 
v_res_471_ = l_Std_HashSet_get_x3f(v_00_u03b1_466_, v_x_467_, v_x_468_, v_m_469_, v_a_470_);
lean_dec_ref(v_m_469_);
return v_res_471_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get___redArg(lean_object* v_inst_472_, lean_object* v_inst_473_, lean_object* v_m_474_, lean_object* v_a_475_){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg(v_inst_472_, v_inst_473_, v_m_474_, v_a_475_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get___redArg___boxed(lean_object* v_inst_477_, lean_object* v_inst_478_, lean_object* v_m_479_, lean_object* v_a_480_){
_start:
{
lean_object* v_res_481_; 
v_res_481_ = l_Std_HashSet_get___redArg(v_inst_477_, v_inst_478_, v_m_479_, v_a_480_);
lean_dec_ref(v_m_479_);
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get(lean_object* v_00_u03b1_482_, lean_object* v_inst_483_, lean_object* v_inst_484_, lean_object* v_m_485_, lean_object* v_a_486_, lean_object* v_h_487_){
_start:
{
lean_object* v___x_488_; 
v___x_488_ = l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg(v_inst_483_, v_inst_484_, v_m_485_, v_a_486_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get___boxed(lean_object* v_00_u03b1_489_, lean_object* v_inst_490_, lean_object* v_inst_491_, lean_object* v_m_492_, lean_object* v_a_493_, lean_object* v_h_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l_Std_HashSet_get(v_00_u03b1_489_, v_inst_490_, v_inst_491_, v_m_492_, v_a_493_, v_h_494_);
lean_dec_ref(v_m_492_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_getD___redArg(lean_object* v_inst_496_, lean_object* v_inst_497_, lean_object* v_m_498_, lean_object* v_a_499_, lean_object* v_fallback_500_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg(v_inst_496_, v_inst_497_, v_m_498_, v_a_499_, v_fallback_500_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_getD___redArg___boxed(lean_object* v_inst_502_, lean_object* v_inst_503_, lean_object* v_m_504_, lean_object* v_a_505_, lean_object* v_fallback_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l_Std_HashSet_getD___redArg(v_inst_502_, v_inst_503_, v_m_504_, v_a_505_, v_fallback_506_);
lean_dec(v_fallback_506_);
lean_dec_ref(v_m_504_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_getD(lean_object* v_00_u03b1_508_, lean_object* v_inst_509_, lean_object* v_inst_510_, lean_object* v_m_511_, lean_object* v_a_512_, lean_object* v_fallback_513_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg(v_inst_509_, v_inst_510_, v_m_511_, v_a_512_, v_fallback_513_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_getD___boxed(lean_object* v_00_u03b1_515_, lean_object* v_inst_516_, lean_object* v_inst_517_, lean_object* v_m_518_, lean_object* v_a_519_, lean_object* v_fallback_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l_Std_HashSet_getD(v_00_u03b1_515_, v_inst_516_, v_inst_517_, v_m_518_, v_a_519_, v_fallback_520_);
lean_dec(v_fallback_520_);
lean_dec_ref(v_m_518_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get_x21___redArg(lean_object* v_inst_522_, lean_object* v_inst_523_, lean_object* v_inst_524_, lean_object* v_m_525_, lean_object* v_a_526_){
_start:
{
lean_object* v___x_527_; 
v___x_527_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg(v_inst_522_, v_inst_523_, v_inst_524_, v_m_525_, v_a_526_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get_x21___redArg___boxed(lean_object* v_inst_528_, lean_object* v_inst_529_, lean_object* v_inst_530_, lean_object* v_m_531_, lean_object* v_a_532_){
_start:
{
lean_object* v_res_533_; 
v_res_533_ = l_Std_HashSet_get_x21___redArg(v_inst_528_, v_inst_529_, v_inst_530_, v_m_531_, v_a_532_);
lean_dec_ref(v_m_531_);
lean_dec(v_inst_530_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get_x21(lean_object* v_00_u03b1_534_, lean_object* v_inst_535_, lean_object* v_inst_536_, lean_object* v_inst_537_, lean_object* v_m_538_, lean_object* v_a_539_){
_start:
{
lean_object* v___x_540_; 
v___x_540_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg(v_inst_535_, v_inst_536_, v_inst_537_, v_m_538_, v_a_539_);
return v___x_540_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_get_x21___boxed(lean_object* v_00_u03b1_541_, lean_object* v_inst_542_, lean_object* v_inst_543_, lean_object* v_inst_544_, lean_object* v_m_545_, lean_object* v_a_546_){
_start:
{
lean_object* v_res_547_; 
v_res_547_ = l_Std_HashSet_get_x21(v_00_u03b1_541_, v_inst_542_, v_inst_543_, v_inst_544_, v_m_545_, v_a_546_);
lean_dec_ref(v_m_545_);
lean_dec(v_inst_544_);
return v_res_547_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_isEmpty___redArg(lean_object* v_m_548_){
_start:
{
lean_object* v_size_549_; lean_object* v___x_550_; uint8_t v___x_551_; 
v_size_549_ = lean_ctor_get(v_m_548_, 0);
v___x_550_ = lean_unsigned_to_nat(0u);
v___x_551_ = lean_nat_dec_eq(v_size_549_, v___x_550_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_isEmpty___redArg___boxed(lean_object* v_m_552_){
_start:
{
uint8_t v_res_553_; lean_object* v_r_554_; 
v_res_553_ = l_Std_HashSet_isEmpty___redArg(v_m_552_);
lean_dec_ref(v_m_552_);
v_r_554_ = lean_box(v_res_553_);
return v_r_554_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_isEmpty(lean_object* v_00_u03b1_555_, lean_object* v_x_556_, lean_object* v_x_557_, lean_object* v_m_558_){
_start:
{
lean_object* v_size_559_; lean_object* v___x_560_; uint8_t v___x_561_; 
v_size_559_ = lean_ctor_get(v_m_558_, 0);
v___x_560_ = lean_unsigned_to_nat(0u);
v___x_561_ = lean_nat_dec_eq(v_size_559_, v___x_560_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_isEmpty___boxed(lean_object* v_00_u03b1_562_, lean_object* v_x_563_, lean_object* v_x_564_, lean_object* v_m_565_){
_start:
{
uint8_t v_res_566_; lean_object* v_r_567_; 
v_res_566_ = l_Std_HashSet_isEmpty(v_00_u03b1_562_, v_x_563_, v_x_564_, v_m_565_);
lean_dec_ref(v_m_565_);
lean_dec_ref(v_x_564_);
lean_dec_ref(v_x_563_);
v_r_567_ = lean_box(v_res_566_);
return v_r_567_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_toList___redArg___lam__0(lean_object* v_a_568_, lean_object* v_b_569_, lean_object* v_d_570_){
_start:
{
lean_object* v___x_571_; 
v___x_571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_571_, 0, v_a_568_);
lean_ctor_set(v___x_571_, 1, v_d_570_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_toList___redArg___lam__1(lean_object* v___x_572_, lean_object* v___f_573_, lean_object* v_l_574_, lean_object* v_acc_575_){
_start:
{
lean_object* v___x_576_; 
v___x_576_ = l_Std_DHashMap_Internal_AssocList_foldrM___redArg(v___x_572_, v___f_573_, v_acc_575_, v_l_574_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_toList___redArg(lean_object* v_m_600_){
_start:
{
lean_object* v___x_601_; lean_object* v_buckets_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; uint8_t v___x_606_; 
v___x_601_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_buckets_602_ = lean_ctor_get(v_m_600_, 1);
lean_inc_ref(v_buckets_602_);
lean_dec_ref(v_m_600_);
v___x_603_ = lean_box(0);
v___x_604_ = lean_array_get_size(v_buckets_602_);
v___x_605_ = lean_unsigned_to_nat(0u);
v___x_606_ = lean_nat_dec_lt(v___x_605_, v___x_604_);
if (v___x_606_ == 0)
{
lean_dec_ref(v_buckets_602_);
return v___x_603_;
}
else
{
lean_object* v___f_607_; size_t v___x_608_; size_t v___x_609_; lean_object* v___x_610_; 
v___f_607_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__11));
v___x_608_ = lean_usize_of_nat(v___x_604_);
v___x_609_ = ((size_t)0ULL);
v___x_610_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_601_, v___f_607_, v_buckets_602_, v___x_608_, v___x_609_, v___x_603_);
return v___x_610_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_toList(lean_object* v_00_u03b1_611_, lean_object* v_x_612_, lean_object* v_x_613_, lean_object* v_m_614_){
_start:
{
lean_object* v___x_615_; lean_object* v_buckets_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; uint8_t v___x_620_; 
v___x_615_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_buckets_616_ = lean_ctor_get(v_m_614_, 1);
lean_inc_ref(v_buckets_616_);
lean_dec_ref(v_m_614_);
v___x_617_ = lean_box(0);
v___x_618_ = lean_array_get_size(v_buckets_616_);
v___x_619_ = lean_unsigned_to_nat(0u);
v___x_620_ = lean_nat_dec_lt(v___x_619_, v___x_618_);
if (v___x_620_ == 0)
{
lean_dec_ref(v_buckets_616_);
return v___x_617_;
}
else
{
lean_object* v___f_621_; size_t v___x_622_; size_t v___x_623_; lean_object* v___x_624_; 
v___f_621_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__11));
v___x_622_ = lean_usize_of_nat(v___x_618_);
v___x_623_ = ((size_t)0ULL);
v___x_624_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_615_, v___f_621_, v_buckets_616_, v___x_622_, v___x_623_, v___x_617_);
return v___x_624_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_toList___boxed(lean_object* v_00_u03b1_625_, lean_object* v_x_626_, lean_object* v_x_627_, lean_object* v_m_628_){
_start:
{
lean_object* v_res_629_; 
v_res_629_ = l_Std_HashSet_toList(v_00_u03b1_625_, v_x_626_, v_x_627_, v_m_628_);
lean_dec_ref(v_x_627_);
lean_dec_ref(v_x_626_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_ofList___redArg(lean_object* v_inst_634_, lean_object* v_inst_635_, lean_object* v_l_636_){
_start:
{
lean_object* v___f_637_; lean_object* v___x_638_; lean_object* v___x_639_; 
v___f_637_ = ((lean_object*)(l_Std_HashSet_ofList___redArg___closed__1));
v___x_638_ = lean_obj_once(&l_Std_HashSet_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_instEmptyCollection___redArg___closed__1);
v___x_639_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v___f_637_, v_inst_634_, v_inst_635_, v___x_638_, v_l_636_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_ofList(lean_object* v_00_u03b1_640_, lean_object* v_inst_641_, lean_object* v_inst_642_, lean_object* v_l_643_){
_start:
{
lean_object* v___f_644_; lean_object* v___x_645_; lean_object* v___x_646_; 
v___f_644_ = ((lean_object*)(l_Std_HashSet_ofList___redArg___closed__1));
v___x_645_ = lean_obj_once(&l_Std_HashSet_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_instEmptyCollection___redArg___closed__1);
v___x_646_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v___f_644_, v_inst_641_, v_inst_642_, v___x_645_, v_l_643_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_foldM___redArg___lam__0(lean_object* v_f_647_, lean_object* v_b_648_, lean_object* v_a_649_, lean_object* v_x_650_){
_start:
{
lean_object* v___x_651_; 
v___x_651_ = lean_apply_2(v_f_647_, v_b_648_, v_a_649_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_foldM___redArg___lam__1(lean_object* v_inst_652_, lean_object* v___f_653_, lean_object* v_acc_654_, lean_object* v_l_655_){
_start:
{
lean_object* v___x_656_; 
v___x_656_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v_inst_652_, v___f_653_, v_acc_654_, v_l_655_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_foldM___redArg(lean_object* v_inst_657_, lean_object* v_f_658_, lean_object* v_init_659_, lean_object* v_b_660_){
_start:
{
lean_object* v_toApplicative_661_; lean_object* v_buckets_662_; lean_object* v_toPure_663_; lean_object* v___x_664_; lean_object* v___x_665_; uint8_t v___x_666_; 
v_toApplicative_661_ = lean_ctor_get(v_inst_657_, 0);
v_buckets_662_ = lean_ctor_get(v_b_660_, 1);
lean_inc_ref(v_buckets_662_);
lean_dec_ref(v_b_660_);
v_toPure_663_ = lean_ctor_get(v_toApplicative_661_, 1);
v___x_664_ = lean_unsigned_to_nat(0u);
v___x_665_ = lean_array_get_size(v_buckets_662_);
v___x_666_ = lean_nat_dec_lt(v___x_664_, v___x_665_);
if (v___x_666_ == 0)
{
lean_object* v___x_667_; 
lean_inc(v_toPure_663_);
lean_dec_ref(v_buckets_662_);
lean_dec(v_f_658_);
lean_dec_ref(v_inst_657_);
v___x_667_ = lean_apply_2(v_toPure_663_, lean_box(0), v_init_659_);
return v___x_667_;
}
else
{
lean_object* v___f_668_; lean_object* v___f_669_; size_t v___x_670_; size_t v___x_671_; lean_object* v___x_672_; 
v___f_668_ = lean_alloc_closure((void*)(l_Std_HashSet_foldM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_668_, 0, v_f_658_);
lean_inc_ref(v_inst_657_);
v___f_669_ = lean_alloc_closure((void*)(l_Std_HashSet_foldM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_669_, 0, v_inst_657_);
lean_closure_set(v___f_669_, 1, v___f_668_);
v___x_670_ = ((size_t)0ULL);
v___x_671_ = lean_usize_of_nat(v___x_665_);
v___x_672_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_657_, v___f_669_, v_buckets_662_, v___x_670_, v___x_671_, v_init_659_);
return v___x_672_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_foldM(lean_object* v_00_u03b1_673_, lean_object* v_x_674_, lean_object* v_x_675_, lean_object* v_m_676_, lean_object* v_inst_677_, lean_object* v_00_u03b2_678_, lean_object* v_f_679_, lean_object* v_init_680_, lean_object* v_b_681_){
_start:
{
lean_object* v_toApplicative_682_; lean_object* v_buckets_683_; lean_object* v_toPure_684_; lean_object* v___x_685_; lean_object* v___x_686_; uint8_t v___x_687_; 
v_toApplicative_682_ = lean_ctor_get(v_inst_677_, 0);
v_buckets_683_ = lean_ctor_get(v_b_681_, 1);
lean_inc_ref(v_buckets_683_);
lean_dec_ref(v_b_681_);
v_toPure_684_ = lean_ctor_get(v_toApplicative_682_, 1);
v___x_685_ = lean_unsigned_to_nat(0u);
v___x_686_ = lean_array_get_size(v_buckets_683_);
v___x_687_ = lean_nat_dec_lt(v___x_685_, v___x_686_);
if (v___x_687_ == 0)
{
lean_object* v___x_688_; 
lean_inc(v_toPure_684_);
lean_dec_ref(v_buckets_683_);
lean_dec(v_f_679_);
lean_dec_ref(v_inst_677_);
v___x_688_ = lean_apply_2(v_toPure_684_, lean_box(0), v_init_680_);
return v___x_688_;
}
else
{
lean_object* v___f_689_; lean_object* v___f_690_; size_t v___x_691_; size_t v___x_692_; lean_object* v___x_693_; 
v___f_689_ = lean_alloc_closure((void*)(l_Std_HashSet_foldM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_689_, 0, v_f_679_);
lean_inc_ref(v_inst_677_);
v___f_690_ = lean_alloc_closure((void*)(l_Std_HashSet_foldM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_690_, 0, v_inst_677_);
lean_closure_set(v___f_690_, 1, v___f_689_);
v___x_691_ = ((size_t)0ULL);
v___x_692_ = lean_usize_of_nat(v___x_686_);
v___x_693_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_677_, v___f_690_, v_buckets_683_, v___x_691_, v___x_692_, v_init_680_);
return v___x_693_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_foldM___boxed(lean_object* v_00_u03b1_694_, lean_object* v_x_695_, lean_object* v_x_696_, lean_object* v_m_697_, lean_object* v_inst_698_, lean_object* v_00_u03b2_699_, lean_object* v_f_700_, lean_object* v_init_701_, lean_object* v_b_702_){
_start:
{
lean_object* v_res_703_; 
v_res_703_ = l_Std_HashSet_foldM(v_00_u03b1_694_, v_x_695_, v_x_696_, v_m_697_, v_inst_698_, v_00_u03b2_699_, v_f_700_, v_init_701_, v_b_702_);
lean_dec_ref(v_x_696_);
lean_dec_ref(v_x_695_);
return v_res_703_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_fold___redArg___lam__0(lean_object* v_f_704_, lean_object* v_x1_705_, lean_object* v_x2_706_, lean_object* v_x3_707_){
_start:
{
lean_object* v___x_708_; 
v___x_708_ = lean_apply_2(v_f_704_, v_x1_705_, v_x2_706_);
return v___x_708_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_fold___redArg___lam__1(lean_object* v___x_709_, lean_object* v___f_710_, lean_object* v_acc_711_, lean_object* v_l_712_){
_start:
{
lean_object* v___x_713_; 
v___x_713_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_709_, v___f_710_, v_acc_711_, v_l_712_);
return v___x_713_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_fold___redArg(lean_object* v_f_714_, lean_object* v_init_715_, lean_object* v_m_716_){
_start:
{
lean_object* v___x_717_; lean_object* v_buckets_718_; lean_object* v___x_719_; lean_object* v___x_720_; uint8_t v___x_721_; 
v___x_717_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_buckets_718_ = lean_ctor_get(v_m_716_, 1);
lean_inc_ref(v_buckets_718_);
lean_dec_ref(v_m_716_);
v___x_719_ = lean_unsigned_to_nat(0u);
v___x_720_ = lean_array_get_size(v_buckets_718_);
v___x_721_ = lean_nat_dec_lt(v___x_719_, v___x_720_);
if (v___x_721_ == 0)
{
lean_dec_ref(v_buckets_718_);
lean_dec(v_f_714_);
return v_init_715_;
}
else
{
lean_object* v___f_722_; lean_object* v___f_723_; size_t v___x_724_; size_t v___x_725_; lean_object* v___x_726_; 
v___f_722_ = lean_alloc_closure((void*)(l_Std_HashSet_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_722_, 0, v_f_714_);
v___f_723_ = lean_alloc_closure((void*)(l_Std_HashSet_fold___redArg___lam__1), 4, 2);
lean_closure_set(v___f_723_, 0, v___x_717_);
lean_closure_set(v___f_723_, 1, v___f_722_);
v___x_724_ = ((size_t)0ULL);
v___x_725_ = lean_usize_of_nat(v___x_720_);
v___x_726_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_717_, v___f_723_, v_buckets_718_, v___x_724_, v___x_725_, v_init_715_);
return v___x_726_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_fold(lean_object* v_00_u03b1_727_, lean_object* v_x_728_, lean_object* v_x_729_, lean_object* v_00_u03b2_730_, lean_object* v_f_731_, lean_object* v_init_732_, lean_object* v_m_733_){
_start:
{
lean_object* v___x_734_; lean_object* v_buckets_735_; lean_object* v___x_736_; lean_object* v___x_737_; uint8_t v___x_738_; 
v___x_734_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_buckets_735_ = lean_ctor_get(v_m_733_, 1);
lean_inc_ref(v_buckets_735_);
lean_dec_ref(v_m_733_);
v___x_736_ = lean_unsigned_to_nat(0u);
v___x_737_ = lean_array_get_size(v_buckets_735_);
v___x_738_ = lean_nat_dec_lt(v___x_736_, v___x_737_);
if (v___x_738_ == 0)
{
lean_dec_ref(v_buckets_735_);
lean_dec(v_f_731_);
return v_init_732_;
}
else
{
lean_object* v___f_739_; lean_object* v___f_740_; size_t v___x_741_; size_t v___x_742_; lean_object* v___x_743_; 
v___f_739_ = lean_alloc_closure((void*)(l_Std_HashSet_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_739_, 0, v_f_731_);
v___f_740_ = lean_alloc_closure((void*)(l_Std_HashSet_fold___redArg___lam__1), 4, 2);
lean_closure_set(v___f_740_, 0, v___x_734_);
lean_closure_set(v___f_740_, 1, v___f_739_);
v___x_741_ = ((size_t)0ULL);
v___x_742_ = lean_usize_of_nat(v___x_737_);
v___x_743_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_734_, v___f_740_, v_buckets_735_, v___x_741_, v___x_742_, v_init_732_);
return v___x_743_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_fold___boxed(lean_object* v_00_u03b1_744_, lean_object* v_x_745_, lean_object* v_x_746_, lean_object* v_00_u03b2_747_, lean_object* v_f_748_, lean_object* v_init_749_, lean_object* v_m_750_){
_start:
{
lean_object* v_res_751_; 
v_res_751_ = l_Std_HashSet_fold(v_00_u03b1_744_, v_x_745_, v_x_746_, v_00_u03b2_747_, v_f_748_, v_init_749_, v_m_750_);
lean_dec_ref(v_x_746_);
lean_dec_ref(v_x_745_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_forM___redArg___lam__0(lean_object* v_f_752_, lean_object* v_x_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = lean_apply_1(v_f_752_, v___y_754_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_forM___redArg___lam__1(lean_object* v_inst_757_, lean_object* v___f_758_, lean_object* v_x_759_, lean_object* v___y_760_){
_start:
{
lean_object* v___x_761_; lean_object* v___x_762_; 
v___x_761_ = lean_box(0);
v___x_762_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v_inst_757_, v___f_758_, v___x_761_, v___y_760_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_forM___redArg(lean_object* v_inst_763_, lean_object* v_f_764_, lean_object* v_b_765_){
_start:
{
lean_object* v_toApplicative_766_; lean_object* v_buckets_767_; lean_object* v_toPure_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; uint8_t v___x_772_; 
v_toApplicative_766_ = lean_ctor_get(v_inst_763_, 0);
v_buckets_767_ = lean_ctor_get(v_b_765_, 1);
lean_inc_ref(v_buckets_767_);
lean_dec_ref(v_b_765_);
v_toPure_768_ = lean_ctor_get(v_toApplicative_766_, 1);
v___x_769_ = lean_unsigned_to_nat(0u);
v___x_770_ = lean_array_get_size(v_buckets_767_);
v___x_771_ = lean_box(0);
v___x_772_ = lean_nat_dec_lt(v___x_769_, v___x_770_);
if (v___x_772_ == 0)
{
lean_object* v___x_773_; 
lean_inc(v_toPure_768_);
lean_dec_ref(v_buckets_767_);
lean_dec(v_f_764_);
lean_dec_ref(v_inst_763_);
v___x_773_ = lean_apply_2(v_toPure_768_, lean_box(0), v___x_771_);
return v___x_773_;
}
else
{
lean_object* v___f_774_; lean_object* v___f_775_; size_t v___x_776_; size_t v___x_777_; lean_object* v___x_778_; 
v___f_774_ = lean_alloc_closure((void*)(l_Std_HashSet_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_774_, 0, v_f_764_);
lean_inc_ref(v_inst_763_);
v___f_775_ = lean_alloc_closure((void*)(l_Std_HashSet_forM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_775_, 0, v_inst_763_);
lean_closure_set(v___f_775_, 1, v___f_774_);
v___x_776_ = ((size_t)0ULL);
v___x_777_ = lean_usize_of_nat(v___x_770_);
v___x_778_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_763_, v___f_775_, v_buckets_767_, v___x_776_, v___x_777_, v___x_771_);
return v___x_778_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_forM(lean_object* v_00_u03b1_779_, lean_object* v_x_780_, lean_object* v_x_781_, lean_object* v_m_782_, lean_object* v_inst_783_, lean_object* v_f_784_, lean_object* v_b_785_){
_start:
{
lean_object* v_toApplicative_786_; lean_object* v_buckets_787_; lean_object* v_toPure_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; uint8_t v___x_792_; 
v_toApplicative_786_ = lean_ctor_get(v_inst_783_, 0);
v_buckets_787_ = lean_ctor_get(v_b_785_, 1);
lean_inc_ref(v_buckets_787_);
lean_dec_ref(v_b_785_);
v_toPure_788_ = lean_ctor_get(v_toApplicative_786_, 1);
v___x_789_ = lean_unsigned_to_nat(0u);
v___x_790_ = lean_array_get_size(v_buckets_787_);
v___x_791_ = lean_box(0);
v___x_792_ = lean_nat_dec_lt(v___x_789_, v___x_790_);
if (v___x_792_ == 0)
{
lean_object* v___x_793_; 
lean_inc(v_toPure_788_);
lean_dec_ref(v_buckets_787_);
lean_dec(v_f_784_);
lean_dec_ref(v_inst_783_);
v___x_793_ = lean_apply_2(v_toPure_788_, lean_box(0), v___x_791_);
return v___x_793_;
}
else
{
lean_object* v___f_794_; lean_object* v___f_795_; size_t v___x_796_; size_t v___x_797_; lean_object* v___x_798_; 
v___f_794_ = lean_alloc_closure((void*)(l_Std_HashSet_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_794_, 0, v_f_784_);
lean_inc_ref(v_inst_783_);
v___f_795_ = lean_alloc_closure((void*)(l_Std_HashSet_forM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_795_, 0, v_inst_783_);
lean_closure_set(v___f_795_, 1, v___f_794_);
v___x_796_ = ((size_t)0ULL);
v___x_797_ = lean_usize_of_nat(v___x_790_);
v___x_798_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_783_, v___f_795_, v_buckets_787_, v___x_796_, v___x_797_, v___x_791_);
return v___x_798_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_forM___boxed(lean_object* v_00_u03b1_799_, lean_object* v_x_800_, lean_object* v_x_801_, lean_object* v_m_802_, lean_object* v_inst_803_, lean_object* v_f_804_, lean_object* v_b_805_){
_start:
{
lean_object* v_res_806_; 
v_res_806_ = l_Std_HashSet_forM(v_00_u03b1_799_, v_x_800_, v_x_801_, v_m_802_, v_inst_803_, v_f_804_, v_b_805_);
lean_dec_ref(v_x_801_);
lean_dec_ref(v_x_800_);
return v_res_806_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_forIn___redArg___lam__0(lean_object* v_f_807_, lean_object* v_a_808_, lean_object* v_x_809_, lean_object* v_acc_810_){
_start:
{
lean_object* v___x_811_; 
v___x_811_ = lean_apply_2(v_f_807_, v_a_808_, v_acc_810_);
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_forIn___redArg___lam__1(lean_object* v_inst_812_, lean_object* v___f_813_, lean_object* v_a_814_, lean_object* v_x_815_, lean_object* v___y_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_812_, v___f_813_, v_a_814_, v___y_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_forIn___redArg(lean_object* v_inst_818_, lean_object* v_f_819_, lean_object* v_init_820_, lean_object* v_b_821_){
_start:
{
lean_object* v_buckets_822_; lean_object* v___f_823_; lean_object* v___f_824_; size_t v_sz_825_; size_t v___x_826_; lean_object* v___x_827_; 
v_buckets_822_ = lean_ctor_get(v_b_821_, 1);
lean_inc_ref(v_buckets_822_);
lean_dec_ref(v_b_821_);
v___f_823_ = lean_alloc_closure((void*)(l_Std_HashSet_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_823_, 0, v_f_819_);
lean_inc_ref(v_inst_818_);
v___f_824_ = lean_alloc_closure((void*)(l_Std_HashSet_forIn___redArg___lam__1), 5, 2);
lean_closure_set(v___f_824_, 0, v_inst_818_);
lean_closure_set(v___f_824_, 1, v___f_823_);
v_sz_825_ = lean_array_size(v_buckets_822_);
v___x_826_ = ((size_t)0ULL);
v___x_827_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_818_, v_buckets_822_, v___f_824_, v_sz_825_, v___x_826_, v_init_820_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_forIn(lean_object* v_00_u03b1_828_, lean_object* v_x_829_, lean_object* v_x_830_, lean_object* v_m_831_, lean_object* v_inst_832_, lean_object* v_00_u03b2_833_, lean_object* v_f_834_, lean_object* v_init_835_, lean_object* v_b_836_){
_start:
{
lean_object* v_buckets_837_; lean_object* v___f_838_; lean_object* v___f_839_; size_t v_sz_840_; size_t v___x_841_; lean_object* v___x_842_; 
v_buckets_837_ = lean_ctor_get(v_b_836_, 1);
lean_inc_ref(v_buckets_837_);
lean_dec_ref(v_b_836_);
v___f_838_ = lean_alloc_closure((void*)(l_Std_HashSet_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_838_, 0, v_f_834_);
lean_inc_ref(v_inst_832_);
v___f_839_ = lean_alloc_closure((void*)(l_Std_HashSet_forIn___redArg___lam__1), 5, 2);
lean_closure_set(v___f_839_, 0, v_inst_832_);
lean_closure_set(v___f_839_, 1, v___f_838_);
v_sz_840_ = lean_array_size(v_buckets_837_);
v___x_841_ = ((size_t)0ULL);
v___x_842_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_832_, v_buckets_837_, v___f_839_, v_sz_840_, v___x_841_, v_init_835_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_forIn___boxed(lean_object* v_00_u03b1_843_, lean_object* v_x_844_, lean_object* v_x_845_, lean_object* v_m_846_, lean_object* v_inst_847_, lean_object* v_00_u03b2_848_, lean_object* v_f_849_, lean_object* v_init_850_, lean_object* v_b_851_){
_start:
{
lean_object* v_res_852_; 
v_res_852_ = l_Std_HashSet_forIn(v_00_u03b1_843_, v_x_844_, v_x_845_, v_m_846_, v_inst_847_, v_00_u03b2_848_, v_f_849_, v_init_850_, v_b_851_);
lean_dec_ref(v_x_845_);
lean_dec_ref(v_x_844_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instForMOfMonad___redArg___lam__2(lean_object* v_inst_853_, lean_object* v_m_854_, lean_object* v_f_855_){
_start:
{
lean_object* v_toApplicative_856_; lean_object* v_buckets_857_; lean_object* v_toPure_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; uint8_t v___x_862_; 
v_toApplicative_856_ = lean_ctor_get(v_inst_853_, 0);
v_buckets_857_ = lean_ctor_get(v_m_854_, 1);
lean_inc_ref(v_buckets_857_);
lean_dec_ref(v_m_854_);
v_toPure_858_ = lean_ctor_get(v_toApplicative_856_, 1);
v___x_859_ = lean_unsigned_to_nat(0u);
v___x_860_ = lean_array_get_size(v_buckets_857_);
v___x_861_ = lean_box(0);
v___x_862_ = lean_nat_dec_lt(v___x_859_, v___x_860_);
if (v___x_862_ == 0)
{
lean_object* v___x_863_; 
lean_inc(v_toPure_858_);
lean_dec_ref(v_buckets_857_);
lean_dec(v_f_855_);
lean_dec_ref(v_inst_853_);
v___x_863_ = lean_apply_2(v_toPure_858_, lean_box(0), v___x_861_);
return v___x_863_;
}
else
{
lean_object* v___f_864_; lean_object* v___f_865_; size_t v___x_866_; size_t v___x_867_; lean_object* v___x_868_; 
v___f_864_ = lean_alloc_closure((void*)(l_Std_HashSet_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_864_, 0, v_f_855_);
lean_inc_ref(v_inst_853_);
v___f_865_ = lean_alloc_closure((void*)(l_Std_HashSet_forM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_865_, 0, v_inst_853_);
lean_closure_set(v___f_865_, 1, v___f_864_);
v___x_866_ = ((size_t)0ULL);
v___x_867_ = lean_usize_of_nat(v___x_860_);
v___x_868_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_853_, v___f_865_, v_buckets_857_, v___x_866_, v___x_867_, v___x_861_);
return v___x_868_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instForMOfMonad___redArg(lean_object* v_inst_869_){
_start:
{
lean_object* v___f_870_; 
v___f_870_ = lean_alloc_closure((void*)(l_Std_HashSet_instForMOfMonad___redArg___lam__2), 3, 1);
lean_closure_set(v___f_870_, 0, v_inst_869_);
return v___f_870_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instForMOfMonad(lean_object* v_00_u03b1_871_, lean_object* v_inst_872_, lean_object* v_inst_873_, lean_object* v_m_874_, lean_object* v_inst_875_){
_start:
{
lean_object* v___f_876_; 
v___f_876_ = lean_alloc_closure((void*)(l_Std_HashSet_instForMOfMonad___redArg___lam__2), 3, 1);
lean_closure_set(v___f_876_, 0, v_inst_875_);
return v___f_876_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instForMOfMonad___boxed(lean_object* v_00_u03b1_877_, lean_object* v_inst_878_, lean_object* v_inst_879_, lean_object* v_m_880_, lean_object* v_inst_881_){
_start:
{
lean_object* v_res_882_; 
v_res_882_ = l_Std_HashSet_instForMOfMonad(v_00_u03b1_877_, v_inst_878_, v_inst_879_, v_m_880_, v_inst_881_);
lean_dec_ref(v_inst_879_);
lean_dec_ref(v_inst_878_);
return v_res_882_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instForInOfMonad___redArg___lam__2(lean_object* v_inst_883_, lean_object* v_00_u03b2_884_, lean_object* v_m_885_, lean_object* v_init_886_, lean_object* v_f_887_){
_start:
{
lean_object* v_buckets_888_; lean_object* v___f_889_; lean_object* v___f_890_; size_t v_sz_891_; size_t v___x_892_; lean_object* v___x_893_; 
v_buckets_888_ = lean_ctor_get(v_m_885_, 1);
lean_inc_ref(v_buckets_888_);
lean_dec_ref(v_m_885_);
v___f_889_ = lean_alloc_closure((void*)(l_Std_HashSet_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_889_, 0, v_f_887_);
lean_inc_ref(v_inst_883_);
v___f_890_ = lean_alloc_closure((void*)(l_Std_HashSet_forIn___redArg___lam__1), 5, 2);
lean_closure_set(v___f_890_, 0, v_inst_883_);
lean_closure_set(v___f_890_, 1, v___f_889_);
v_sz_891_ = lean_array_size(v_buckets_888_);
v___x_892_ = ((size_t)0ULL);
v___x_893_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_883_, v_buckets_888_, v___f_890_, v_sz_891_, v___x_892_, v_init_886_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instForInOfMonad___redArg(lean_object* v_inst_894_){
_start:
{
lean_object* v___f_895_; 
v___f_895_ = lean_alloc_closure((void*)(l_Std_HashSet_instForInOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_895_, 0, v_inst_894_);
return v___f_895_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instForInOfMonad(lean_object* v_00_u03b1_896_, lean_object* v_inst_897_, lean_object* v_inst_898_, lean_object* v_m_899_, lean_object* v_inst_900_){
_start:
{
lean_object* v___f_901_; 
v___f_901_ = lean_alloc_closure((void*)(l_Std_HashSet_instForInOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_901_, 0, v_inst_900_);
return v___f_901_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instForInOfMonad___boxed(lean_object* v_00_u03b1_902_, lean_object* v_inst_903_, lean_object* v_inst_904_, lean_object* v_m_905_, lean_object* v_inst_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l_Std_HashSet_instForInOfMonad(v_00_u03b1_902_, v_inst_903_, v_inst_904_, v_m_905_, v_inst_906_);
lean_dec_ref(v_inst_904_);
lean_dec_ref(v_inst_903_);
return v_res_907_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_filter___redArg___lam__0(lean_object* v_f_908_, lean_object* v_a_909_, lean_object* v_x_910_){
_start:
{
lean_object* v___x_911_; uint8_t v___x_912_; 
v___x_911_ = lean_apply_1(v_f_908_, v_a_909_);
v___x_912_ = lean_unbox(v___x_911_);
return v___x_912_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_filter___redArg___lam__0___boxed(lean_object* v_f_913_, lean_object* v_a_914_, lean_object* v_x_915_){
_start:
{
uint8_t v_res_916_; lean_object* v_r_917_; 
v_res_916_ = l_Std_HashSet_filter___redArg___lam__0(v_f_913_, v_a_914_, v_x_915_);
v_r_917_ = lean_box(v_res_916_);
return v_r_917_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_filter___redArg(lean_object* v_f_918_, lean_object* v_m_919_){
_start:
{
lean_object* v___f_920_; lean_object* v___x_921_; 
v___f_920_ = lean_alloc_closure((void*)(l_Std_HashSet_filter___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_920_, 0, v_f_918_);
v___x_921_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v___f_920_, v_m_919_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_filter(lean_object* v_00_u03b1_922_, lean_object* v_x_923_, lean_object* v_x_924_, lean_object* v_f_925_, lean_object* v_m_926_){
_start:
{
lean_object* v___f_927_; lean_object* v___x_928_; 
v___f_927_ = lean_alloc_closure((void*)(l_Std_HashSet_filter___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_927_, 0, v_f_925_);
v___x_928_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v___f_927_, v_m_926_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_filter___boxed(lean_object* v_00_u03b1_929_, lean_object* v_x_930_, lean_object* v_x_931_, lean_object* v_f_932_, lean_object* v_m_933_){
_start:
{
lean_object* v_res_934_; 
v_res_934_ = l_Std_HashSet_filter(v_00_u03b1_929_, v_x_930_, v_x_931_, v_f_932_, v_m_933_);
lean_dec_ref(v_x_931_);
lean_dec_ref(v_x_930_);
return v_res_934_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_insertMany___redArg(lean_object* v_x_935_, lean_object* v_x_936_, lean_object* v_inst_937_, lean_object* v_m_938_, lean_object* v_l_939_){
_start:
{
lean_object* v___x_940_; 
v___x_940_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v_inst_937_, v_x_935_, v_x_936_, v_m_938_, v_l_939_);
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_insertMany(lean_object* v_00_u03b1_941_, lean_object* v_x_942_, lean_object* v_x_943_, lean_object* v_00_u03c1_944_, lean_object* v_inst_945_, lean_object* v_m_946_, lean_object* v_l_947_){
_start:
{
lean_object* v___x_948_; 
v___x_948_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v_inst_945_, v_x_942_, v_x_943_, v_m_946_, v_l_947_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_toArray___redArg___lam__0(lean_object* v_x1_949_, lean_object* v_x2_950_, lean_object* v_x3_951_){
_start:
{
lean_object* v___x_952_; 
v___x_952_ = lean_array_push(v_x1_949_, v_x2_950_);
return v___x_952_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_toArray___redArg___lam__1(lean_object* v___x_953_, lean_object* v___f_954_, lean_object* v_acc_955_, lean_object* v_l_956_){
_start:
{
lean_object* v___x_957_; 
v___x_957_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_953_, v___f_954_, v_acc_955_, v_l_956_);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_toArray___redArg(lean_object* v_m_962_){
_start:
{
lean_object* v_size_963_; lean_object* v_buckets_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; uint8_t v___x_969_; 
v_size_963_ = lean_ctor_get(v_m_962_, 0);
lean_inc(v_size_963_);
v_buckets_964_ = lean_ctor_get(v_m_962_, 1);
lean_inc_ref(v_buckets_964_);
lean_dec_ref(v_m_962_);
v___x_965_ = lean_mk_empty_array_with_capacity(v_size_963_);
lean_dec(v_size_963_);
v___x_966_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v___x_967_ = lean_unsigned_to_nat(0u);
v___x_968_ = lean_array_get_size(v_buckets_964_);
v___x_969_ = lean_nat_dec_lt(v___x_967_, v___x_968_);
if (v___x_969_ == 0)
{
lean_dec_ref(v_buckets_964_);
return v___x_965_;
}
else
{
lean_object* v___f_970_; size_t v___x_971_; size_t v___x_972_; lean_object* v___x_973_; 
v___f_970_ = ((lean_object*)(l_Std_HashSet_toArray___redArg___closed__1));
v___x_971_ = ((size_t)0ULL);
v___x_972_ = lean_usize_of_nat(v___x_968_);
v___x_973_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_966_, v___f_970_, v_buckets_964_, v___x_971_, v___x_972_, v___x_965_);
return v___x_973_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_toArray(lean_object* v_00_u03b1_974_, lean_object* v_x_975_, lean_object* v_x_976_, lean_object* v_m_977_){
_start:
{
lean_object* v_size_978_; lean_object* v_buckets_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; uint8_t v___x_984_; 
v_size_978_ = lean_ctor_get(v_m_977_, 0);
lean_inc(v_size_978_);
v_buckets_979_ = lean_ctor_get(v_m_977_, 1);
lean_inc_ref(v_buckets_979_);
lean_dec_ref(v_m_977_);
v___x_980_ = lean_mk_empty_array_with_capacity(v_size_978_);
lean_dec(v_size_978_);
v___x_981_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v___x_982_ = lean_unsigned_to_nat(0u);
v___x_983_ = lean_array_get_size(v_buckets_979_);
v___x_984_ = lean_nat_dec_lt(v___x_982_, v___x_983_);
if (v___x_984_ == 0)
{
lean_dec_ref(v_buckets_979_);
return v___x_980_;
}
else
{
lean_object* v___f_985_; size_t v___x_986_; size_t v___x_987_; lean_object* v___x_988_; 
v___f_985_ = ((lean_object*)(l_Std_HashSet_toArray___redArg___closed__1));
v___x_986_ = ((size_t)0ULL);
v___x_987_ = lean_usize_of_nat(v___x_983_);
v___x_988_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_981_, v___f_985_, v_buckets_979_, v___x_986_, v___x_987_, v___x_980_);
return v___x_988_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_toArray___boxed(lean_object* v_00_u03b1_989_, lean_object* v_x_990_, lean_object* v_x_991_, lean_object* v_m_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_Std_HashSet_toArray(v_00_u03b1_989_, v_x_990_, v_x_991_, v_m_992_);
lean_dec_ref(v_x_991_);
lean_dec_ref(v_x_990_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_all___redArg___lam__0(lean_object* v_p_994_, lean_object* v___x_995_, lean_object* v___x_996_, lean_object* v_a_997_, lean_object* v_b_998_, lean_object* v_acc_999_){
_start:
{
lean_object* v___x_1000_; uint8_t v___x_1001_; 
v___x_1000_ = lean_apply_1(v_p_994_, v_a_997_);
v___x_1001_ = lean_unbox(v___x_1000_);
if (v___x_1001_ == 0)
{
lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; 
lean_dec_ref(v___x_996_);
v___x_1002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1002_, 0, v___x_1000_);
v___x_1003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1002_);
lean_ctor_set(v___x_1003_, 1, v___x_995_);
v___x_1004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1004_, 0, v___x_1003_);
return v___x_1004_;
}
else
{
lean_object* v___x_1005_; 
v___x_1005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1005_, 0, v___x_996_);
return v___x_1005_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_all___redArg___lam__0___boxed(lean_object* v_p_1006_, lean_object* v___x_1007_, lean_object* v___x_1008_, lean_object* v_a_1009_, lean_object* v_b_1010_, lean_object* v_acc_1011_){
_start:
{
lean_object* v_res_1012_; 
v_res_1012_ = l_Std_HashSet_all___redArg___lam__0(v_p_1006_, v___x_1007_, v___x_1008_, v_a_1009_, v_b_1010_, v_acc_1011_);
lean_dec_ref(v_acc_1011_);
return v_res_1012_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_all___redArg___lam__1(lean_object* v___x_1013_, lean_object* v___f_1014_, lean_object* v_a_1015_, lean_object* v_x_1016_, lean_object* v___y_1017_){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v___x_1013_, v___f_1014_, v_a_1015_, v___y_1017_);
return v___x_1018_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_all___redArg(lean_object* v_m_1022_, lean_object* v_p_1023_){
_start:
{
lean_object* v___x_1024_; lean_object* v_buckets_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___f_1028_; lean_object* v___f_1029_; size_t v_sz_1030_; size_t v___x_1031_; lean_object* v___x_1032_; lean_object* v_fst_1033_; 
v___x_1024_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_buckets_1025_ = lean_ctor_get(v_m_1022_, 1);
lean_inc_ref(v_buckets_1025_);
lean_dec_ref(v_m_1022_);
v___x_1026_ = lean_box(0);
v___x_1027_ = ((lean_object*)(l_Std_HashSet_all___redArg___closed__0));
v___f_1028_ = lean_alloc_closure((void*)(l_Std_HashSet_all___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1028_, 0, v_p_1023_);
lean_closure_set(v___f_1028_, 1, v___x_1026_);
lean_closure_set(v___f_1028_, 2, v___x_1027_);
v___f_1029_ = lean_alloc_closure((void*)(l_Std_HashSet_all___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1029_, 0, v___x_1024_);
lean_closure_set(v___f_1029_, 1, v___f_1028_);
v_sz_1030_ = lean_array_size(v_buckets_1025_);
v___x_1031_ = ((size_t)0ULL);
v___x_1032_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1024_, v_buckets_1025_, v___f_1029_, v_sz_1030_, v___x_1031_, v___x_1027_);
v_fst_1033_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_fst_1033_);
lean_dec(v___x_1032_);
if (lean_obj_tag(v_fst_1033_) == 0)
{
uint8_t v___x_1034_; 
v___x_1034_ = 1;
return v___x_1034_;
}
else
{
lean_object* v_val_1035_; uint8_t v___x_1036_; 
v_val_1035_ = lean_ctor_get(v_fst_1033_, 0);
lean_inc(v_val_1035_);
lean_dec_ref_known(v_fst_1033_, 1);
v___x_1036_ = lean_unbox(v_val_1035_);
lean_dec(v_val_1035_);
return v___x_1036_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_all___redArg___boxed(lean_object* v_m_1037_, lean_object* v_p_1038_){
_start:
{
uint8_t v_res_1039_; lean_object* v_r_1040_; 
v_res_1039_ = l_Std_HashSet_all___redArg(v_m_1037_, v_p_1038_);
v_r_1040_ = lean_box(v_res_1039_);
return v_r_1040_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_all(lean_object* v_00_u03b1_1041_, lean_object* v_x_1042_, lean_object* v_x_1043_, lean_object* v_m_1044_, lean_object* v_p_1045_){
_start:
{
lean_object* v___x_1046_; lean_object* v_buckets_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___f_1050_; lean_object* v___f_1051_; size_t v_sz_1052_; size_t v___x_1053_; lean_object* v___x_1054_; lean_object* v_fst_1055_; 
v___x_1046_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_buckets_1047_ = lean_ctor_get(v_m_1044_, 1);
lean_inc_ref(v_buckets_1047_);
lean_dec_ref(v_m_1044_);
v___x_1048_ = lean_box(0);
v___x_1049_ = ((lean_object*)(l_Std_HashSet_all___redArg___closed__0));
v___f_1050_ = lean_alloc_closure((void*)(l_Std_HashSet_all___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1050_, 0, v_p_1045_);
lean_closure_set(v___f_1050_, 1, v___x_1048_);
lean_closure_set(v___f_1050_, 2, v___x_1049_);
v___f_1051_ = lean_alloc_closure((void*)(l_Std_HashSet_all___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1051_, 0, v___x_1046_);
lean_closure_set(v___f_1051_, 1, v___f_1050_);
v_sz_1052_ = lean_array_size(v_buckets_1047_);
v___x_1053_ = ((size_t)0ULL);
v___x_1054_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1046_, v_buckets_1047_, v___f_1051_, v_sz_1052_, v___x_1053_, v___x_1049_);
v_fst_1055_ = lean_ctor_get(v___x_1054_, 0);
lean_inc(v_fst_1055_);
lean_dec(v___x_1054_);
if (lean_obj_tag(v_fst_1055_) == 0)
{
uint8_t v___x_1056_; 
v___x_1056_ = 1;
return v___x_1056_;
}
else
{
lean_object* v_val_1057_; uint8_t v___x_1058_; 
v_val_1057_ = lean_ctor_get(v_fst_1055_, 0);
lean_inc(v_val_1057_);
lean_dec_ref_known(v_fst_1055_, 1);
v___x_1058_ = lean_unbox(v_val_1057_);
lean_dec(v_val_1057_);
return v___x_1058_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_all___boxed(lean_object* v_00_u03b1_1059_, lean_object* v_x_1060_, lean_object* v_x_1061_, lean_object* v_m_1062_, lean_object* v_p_1063_){
_start:
{
uint8_t v_res_1064_; lean_object* v_r_1065_; 
v_res_1064_ = l_Std_HashSet_all(v_00_u03b1_1059_, v_x_1060_, v_x_1061_, v_m_1062_, v_p_1063_);
lean_dec_ref(v_x_1061_);
lean_dec_ref(v_x_1060_);
v_r_1065_ = lean_box(v_res_1064_);
return v_r_1065_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_any___redArg___lam__0(lean_object* v_p_1066_, lean_object* v___x_1067_, lean_object* v___x_1068_, lean_object* v_a_1069_, lean_object* v_b_1070_, lean_object* v_acc_1071_){
_start:
{
lean_object* v___x_1072_; uint8_t v___x_1073_; 
v___x_1072_ = lean_apply_1(v_p_1066_, v_a_1069_);
v___x_1073_ = lean_unbox(v___x_1072_);
if (v___x_1073_ == 0)
{
lean_object* v___x_1074_; 
v___x_1074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1067_);
return v___x_1074_;
}
else
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
lean_dec_ref(v___x_1067_);
v___x_1075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1072_);
v___x_1076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1076_, 0, v___x_1075_);
lean_ctor_set(v___x_1076_, 1, v___x_1068_);
v___x_1077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
return v___x_1077_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_any___redArg___lam__0___boxed(lean_object* v_p_1078_, lean_object* v___x_1079_, lean_object* v___x_1080_, lean_object* v_a_1081_, lean_object* v_b_1082_, lean_object* v_acc_1083_){
_start:
{
lean_object* v_res_1084_; 
v_res_1084_ = l_Std_HashSet_any___redArg___lam__0(v_p_1078_, v___x_1079_, v___x_1080_, v_a_1081_, v_b_1082_, v_acc_1083_);
lean_dec_ref(v_acc_1083_);
return v_res_1084_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_any___redArg(lean_object* v_m_1085_, lean_object* v_p_1086_){
_start:
{
lean_object* v___x_1087_; lean_object* v_buckets_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___f_1091_; lean_object* v___f_1092_; size_t v_sz_1093_; size_t v___x_1094_; lean_object* v___x_1095_; lean_object* v_fst_1096_; 
v___x_1087_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_buckets_1088_ = lean_ctor_get(v_m_1085_, 1);
lean_inc_ref(v_buckets_1088_);
lean_dec_ref(v_m_1085_);
v___x_1089_ = lean_box(0);
v___x_1090_ = ((lean_object*)(l_Std_HashSet_all___redArg___closed__0));
v___f_1091_ = lean_alloc_closure((void*)(l_Std_HashSet_any___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1091_, 0, v_p_1086_);
lean_closure_set(v___f_1091_, 1, v___x_1090_);
lean_closure_set(v___f_1091_, 2, v___x_1089_);
v___f_1092_ = lean_alloc_closure((void*)(l_Std_HashSet_all___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1092_, 0, v___x_1087_);
lean_closure_set(v___f_1092_, 1, v___f_1091_);
v_sz_1093_ = lean_array_size(v_buckets_1088_);
v___x_1094_ = ((size_t)0ULL);
v___x_1095_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1087_, v_buckets_1088_, v___f_1092_, v_sz_1093_, v___x_1094_, v___x_1090_);
v_fst_1096_ = lean_ctor_get(v___x_1095_, 0);
lean_inc(v_fst_1096_);
lean_dec(v___x_1095_);
if (lean_obj_tag(v_fst_1096_) == 0)
{
uint8_t v___x_1097_; 
v___x_1097_ = 0;
return v___x_1097_;
}
else
{
lean_object* v_val_1098_; uint8_t v___x_1099_; 
v_val_1098_ = lean_ctor_get(v_fst_1096_, 0);
lean_inc(v_val_1098_);
lean_dec_ref_known(v_fst_1096_, 1);
v___x_1099_ = lean_unbox(v_val_1098_);
lean_dec(v_val_1098_);
return v___x_1099_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_any___redArg___boxed(lean_object* v_m_1100_, lean_object* v_p_1101_){
_start:
{
uint8_t v_res_1102_; lean_object* v_r_1103_; 
v_res_1102_ = l_Std_HashSet_any___redArg(v_m_1100_, v_p_1101_);
v_r_1103_ = lean_box(v_res_1102_);
return v_r_1103_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_any(lean_object* v_00_u03b1_1104_, lean_object* v_x_1105_, lean_object* v_x_1106_, lean_object* v_m_1107_, lean_object* v_p_1108_){
_start:
{
lean_object* v___x_1109_; lean_object* v_buckets_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___f_1113_; lean_object* v___f_1114_; size_t v_sz_1115_; size_t v___x_1116_; lean_object* v___x_1117_; lean_object* v_fst_1118_; 
v___x_1109_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_buckets_1110_ = lean_ctor_get(v_m_1107_, 1);
lean_inc_ref(v_buckets_1110_);
lean_dec_ref(v_m_1107_);
v___x_1111_ = lean_box(0);
v___x_1112_ = ((lean_object*)(l_Std_HashSet_all___redArg___closed__0));
v___f_1113_ = lean_alloc_closure((void*)(l_Std_HashSet_any___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1113_, 0, v_p_1108_);
lean_closure_set(v___f_1113_, 1, v___x_1112_);
lean_closure_set(v___f_1113_, 2, v___x_1111_);
v___f_1114_ = lean_alloc_closure((void*)(l_Std_HashSet_all___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1114_, 0, v___x_1109_);
lean_closure_set(v___f_1114_, 1, v___f_1113_);
v_sz_1115_ = lean_array_size(v_buckets_1110_);
v___x_1116_ = ((size_t)0ULL);
v___x_1117_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1109_, v_buckets_1110_, v___f_1114_, v_sz_1115_, v___x_1116_, v___x_1112_);
v_fst_1118_ = lean_ctor_get(v___x_1117_, 0);
lean_inc(v_fst_1118_);
lean_dec(v___x_1117_);
if (lean_obj_tag(v_fst_1118_) == 0)
{
uint8_t v___x_1119_; 
v___x_1119_ = 0;
return v___x_1119_;
}
else
{
lean_object* v_val_1120_; uint8_t v___x_1121_; 
v_val_1120_ = lean_ctor_get(v_fst_1118_, 0);
lean_inc(v_val_1120_);
lean_dec_ref_known(v_fst_1118_, 1);
v___x_1121_ = lean_unbox(v_val_1120_);
lean_dec(v_val_1120_);
return v___x_1121_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_any___boxed(lean_object* v_00_u03b1_1122_, lean_object* v_x_1123_, lean_object* v_x_1124_, lean_object* v_m_1125_, lean_object* v_p_1126_){
_start:
{
uint8_t v_res_1127_; lean_object* v_r_1128_; 
v_res_1127_ = l_Std_HashSet_any(v_00_u03b1_1122_, v_x_1123_, v_x_1124_, v_m_1125_, v_p_1126_);
lean_dec_ref(v_x_1124_);
lean_dec_ref(v_x_1123_);
v_r_1128_ = lean_box(v_res_1127_);
return v_r_1128_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_union___redArg___lam__0(lean_object* v_inst_1129_, lean_object* v_inst_1130_, lean_object* v_a_1131_, lean_object* v_b_1132_, lean_object* v_acc_1133_){
_start:
{
lean_object* v_r_1134_; lean_object* v___x_1135_; 
v_r_1134_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_inst_1129_, v_inst_1130_, v_acc_1133_, v_a_1131_, v_b_1132_);
v___x_1135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1135_, 0, v_r_1134_);
return v___x_1135_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_union___redArg___lam__1(lean_object* v___x_1136_, lean_object* v___f_1137_, lean_object* v_a_1138_, lean_object* v_x_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v___x_1136_, v___f_1137_, v_a_1138_, v___y_1140_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_union___redArg(lean_object* v_inst_1144_, lean_object* v_inst_1145_, lean_object* v_m_u2081_1146_, lean_object* v_m_u2082_1147_){
_start:
{
lean_object* v___x_1148_; lean_object* v_size_1149_; lean_object* v_buckets_1150_; lean_object* v_size_1151_; uint8_t v___x_1152_; 
v___x_1148_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_size_1149_ = lean_ctor_get(v_m_u2081_1146_, 0);
v_buckets_1150_ = lean_ctor_get(v_m_u2081_1146_, 1);
v_size_1151_ = lean_ctor_get(v_m_u2082_1147_, 0);
v___x_1152_ = lean_nat_dec_le(v_size_1149_, v_size_1151_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; uint8_t v___x_1154_; 
v___x_1153_ = lean_unsigned_to_nat(0u);
v___x_1154_ = lean_nat_dec_eq(v_size_1151_, v___x_1153_);
if (v___x_1154_ == 0)
{
lean_object* v___f_1155_; lean_object* v___x_1156_; 
v___f_1155_ = ((lean_object*)(l_Std_HashSet_union___redArg___closed__0));
v___x_1156_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_1155_, v_inst_1144_, v_inst_1145_, v_m_u2081_1146_, v_m_u2082_1147_);
return v___x_1156_;
}
else
{
lean_dec_ref(v_m_u2082_1147_);
lean_dec_ref(v_inst_1145_);
lean_dec_ref(v_inst_1144_);
return v_m_u2081_1146_;
}
}
else
{
lean_object* v___x_1157_; uint8_t v___x_1158_; 
lean_inc_ref(v_buckets_1150_);
lean_inc(v_size_1149_);
lean_dec_ref(v_m_u2081_1146_);
v___x_1157_ = lean_unsigned_to_nat(0u);
v___x_1158_ = lean_nat_dec_eq(v_size_1149_, v___x_1157_);
lean_dec(v_size_1149_);
if (v___x_1158_ == 0)
{
lean_object* v___f_1159_; lean_object* v___f_1160_; size_t v_sz_1161_; size_t v___x_1162_; lean_object* v___x_1163_; 
v___f_1159_ = lean_alloc_closure((void*)(l_Std_HashSet_union___redArg___lam__0), 5, 2);
lean_closure_set(v___f_1159_, 0, v_inst_1144_);
lean_closure_set(v___f_1159_, 1, v_inst_1145_);
v___f_1160_ = lean_alloc_closure((void*)(l_Std_HashSet_union___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1160_, 0, v___x_1148_);
lean_closure_set(v___f_1160_, 1, v___f_1159_);
v_sz_1161_ = lean_array_size(v_buckets_1150_);
v___x_1162_ = ((size_t)0ULL);
v___x_1163_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1148_, v_buckets_1150_, v___f_1160_, v_sz_1161_, v___x_1162_, v_m_u2082_1147_);
return v___x_1163_;
}
else
{
lean_dec_ref(v_buckets_1150_);
lean_dec_ref(v_inst_1145_);
lean_dec_ref(v_inst_1144_);
return v_m_u2082_1147_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_union(lean_object* v_00_u03b1_1164_, lean_object* v_inst_1165_, lean_object* v_inst_1166_, lean_object* v_m_u2081_1167_, lean_object* v_m_u2082_1168_){
_start:
{
lean_object* v___x_1169_; lean_object* v_size_1170_; lean_object* v_buckets_1171_; lean_object* v_size_1172_; uint8_t v___x_1173_; 
v___x_1169_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_size_1170_ = lean_ctor_get(v_m_u2081_1167_, 0);
v_buckets_1171_ = lean_ctor_get(v_m_u2081_1167_, 1);
v_size_1172_ = lean_ctor_get(v_m_u2082_1168_, 0);
v___x_1173_ = lean_nat_dec_le(v_size_1170_, v_size_1172_);
if (v___x_1173_ == 0)
{
lean_object* v___x_1174_; uint8_t v___x_1175_; 
v___x_1174_ = lean_unsigned_to_nat(0u);
v___x_1175_ = lean_nat_dec_eq(v_size_1172_, v___x_1174_);
if (v___x_1175_ == 0)
{
lean_object* v___f_1176_; lean_object* v___x_1177_; 
v___f_1176_ = ((lean_object*)(l_Std_HashSet_union___redArg___closed__0));
v___x_1177_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_1176_, v_inst_1165_, v_inst_1166_, v_m_u2081_1167_, v_m_u2082_1168_);
return v___x_1177_;
}
else
{
lean_dec_ref(v_m_u2082_1168_);
lean_dec_ref(v_inst_1166_);
lean_dec_ref(v_inst_1165_);
return v_m_u2081_1167_;
}
}
else
{
lean_object* v___x_1178_; uint8_t v___x_1179_; 
lean_inc_ref(v_buckets_1171_);
lean_inc(v_size_1170_);
lean_dec_ref(v_m_u2081_1167_);
v___x_1178_ = lean_unsigned_to_nat(0u);
v___x_1179_ = lean_nat_dec_eq(v_size_1170_, v___x_1178_);
lean_dec(v_size_1170_);
if (v___x_1179_ == 0)
{
lean_object* v___f_1180_; lean_object* v___f_1181_; size_t v_sz_1182_; size_t v___x_1183_; lean_object* v___x_1184_; 
v___f_1180_ = lean_alloc_closure((void*)(l_Std_HashSet_union___redArg___lam__0), 5, 2);
lean_closure_set(v___f_1180_, 0, v_inst_1165_);
lean_closure_set(v___f_1180_, 1, v_inst_1166_);
v___f_1181_ = lean_alloc_closure((void*)(l_Std_HashSet_union___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1181_, 0, v___x_1169_);
lean_closure_set(v___f_1181_, 1, v___f_1180_);
v_sz_1182_ = lean_array_size(v_buckets_1171_);
v___x_1183_ = ((size_t)0ULL);
v___x_1184_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1169_, v_buckets_1171_, v___f_1181_, v_sz_1182_, v___x_1183_, v_m_u2082_1168_);
return v___x_1184_;
}
else
{
lean_dec_ref(v_buckets_1171_);
lean_dec_ref(v_inst_1166_);
lean_dec_ref(v_inst_1165_);
return v_m_u2082_1168_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instUnion___redArg(lean_object* v_inst_1185_, lean_object* v_inst_1186_){
_start:
{
lean_object* v___x_1187_; 
v___x_1187_ = lean_alloc_closure((void*)(l_Std_HashSet_union), 5, 3);
lean_closure_set(v___x_1187_, 0, lean_box(0));
lean_closure_set(v___x_1187_, 1, v_inst_1185_);
lean_closure_set(v___x_1187_, 2, v_inst_1186_);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instUnion(lean_object* v_00_u03b1_1188_, lean_object* v_inst_1189_, lean_object* v_inst_1190_){
_start:
{
lean_object* v___x_1191_; 
v___x_1191_ = lean_alloc_closure((void*)(l_Std_HashSet_union), 5, 3);
lean_closure_set(v___x_1191_, 0, lean_box(0));
lean_closure_set(v___x_1191_, 1, v_inst_1189_);
lean_closure_set(v___x_1191_, 2, v_inst_1190_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_inter___redArg(lean_object* v_inst_1192_, lean_object* v_inst_1193_, lean_object* v_m_u2081_1194_, lean_object* v_m_u2082_1195_){
_start:
{
lean_object* v___x_1196_; 
v___x_1196_ = l_Std_DHashMap_Internal_Raw_u2080_inter___redArg(v_inst_1192_, v_inst_1193_, v_m_u2081_1194_, v_m_u2082_1195_);
return v___x_1196_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_inter(lean_object* v_00_u03b1_1197_, lean_object* v_inst_1198_, lean_object* v_inst_1199_, lean_object* v_m_u2081_1200_, lean_object* v_m_u2082_1201_){
_start:
{
lean_object* v___x_1202_; 
v___x_1202_ = l_Std_DHashMap_Internal_Raw_u2080_inter___redArg(v_inst_1198_, v_inst_1199_, v_m_u2081_1200_, v_m_u2082_1201_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instInter___redArg(lean_object* v_inst_1203_, lean_object* v_inst_1204_){
_start:
{
lean_object* v___x_1205_; 
v___x_1205_ = lean_alloc_closure((void*)(l_Std_HashSet_inter), 5, 3);
lean_closure_set(v___x_1205_, 0, lean_box(0));
lean_closure_set(v___x_1205_, 1, v_inst_1203_);
lean_closure_set(v___x_1205_, 2, v_inst_1204_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instInter(lean_object* v_00_u03b1_1206_, lean_object* v_inst_1207_, lean_object* v_inst_1208_){
_start:
{
lean_object* v___x_1209_; 
v___x_1209_ = lean_alloc_closure((void*)(l_Std_HashSet_inter), 5, 3);
lean_closure_set(v___x_1209_, 0, lean_box(0));
lean_closure_set(v___x_1209_, 1, v_inst_1207_);
lean_closure_set(v___x_1209_, 2, v_inst_1208_);
return v___x_1209_;
}
}
static lean_object* _init_l_Std_HashSet_beq___redArg___closed__0(void){
_start:
{
lean_object* v___x_1210_; lean_object* v___f_1211_; 
v___x_1210_ = lean_alloc_closure((void*)(l_instDecidableEqPUnit___boxed), 2, 0);
v___f_1211_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1211_, 0, v___x_1210_);
return v___f_1211_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_beq___redArg(lean_object* v_x_1212_, lean_object* v_inst_1213_, lean_object* v_m_u2081_1214_, lean_object* v_m_u2082_1215_){
_start:
{
lean_object* v___f_1216_; uint8_t v___x_1217_; 
v___f_1216_ = lean_obj_once(&l_Std_HashSet_beq___redArg___closed__0, &l_Std_HashSet_beq___redArg___closed__0_once, _init_l_Std_HashSet_beq___redArg___closed__0);
v___x_1217_ = l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg(v_inst_1213_, v_x_1212_, v___f_1216_, v_m_u2081_1214_, v_m_u2082_1215_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_beq___redArg___boxed(lean_object* v_x_1218_, lean_object* v_inst_1219_, lean_object* v_m_u2081_1220_, lean_object* v_m_u2082_1221_){
_start:
{
uint8_t v_res_1222_; lean_object* v_r_1223_; 
v_res_1222_ = l_Std_HashSet_beq___redArg(v_x_1218_, v_inst_1219_, v_m_u2081_1220_, v_m_u2082_1221_);
v_r_1223_ = lean_box(v_res_1222_);
return v_r_1223_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_beq(lean_object* v_00_u03b1_1224_, lean_object* v_x_1225_, lean_object* v_inst_1226_, lean_object* v_m_u2081_1227_, lean_object* v_m_u2082_1228_){
_start:
{
uint8_t v___x_1229_; 
v___x_1229_ = l_Std_HashSet_beq___redArg(v_x_1225_, v_inst_1226_, v_m_u2081_1227_, v_m_u2082_1228_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_beq___boxed(lean_object* v_00_u03b1_1230_, lean_object* v_x_1231_, lean_object* v_inst_1232_, lean_object* v_m_u2081_1233_, lean_object* v_m_u2082_1234_){
_start:
{
uint8_t v_res_1235_; lean_object* v_r_1236_; 
v_res_1235_ = l_Std_HashSet_beq(v_00_u03b1_1230_, v_x_1231_, v_inst_1232_, v_m_u2081_1233_, v_m_u2082_1234_);
v_r_1236_ = lean_box(v_res_1235_);
return v_r_1236_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instBEq___redArg(lean_object* v_x_1237_, lean_object* v_inst_1238_){
_start:
{
lean_object* v___x_1239_; 
v___x_1239_ = lean_alloc_closure((void*)(l_Std_HashSet_beq___boxed), 5, 3);
lean_closure_set(v___x_1239_, 0, lean_box(0));
lean_closure_set(v___x_1239_, 1, v_x_1237_);
lean_closure_set(v___x_1239_, 2, v_inst_1238_);
return v___x_1239_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instBEq(lean_object* v_00_u03b1_1240_, lean_object* v_x_1241_, lean_object* v_inst_1242_){
_start:
{
lean_object* v___x_1243_; 
v___x_1243_ = lean_alloc_closure((void*)(l_Std_HashSet_beq___boxed), 5, 3);
lean_closure_set(v___x_1243_, 0, lean_box(0));
lean_closure_set(v___x_1243_, 1, v_x_1241_);
lean_closure_set(v___x_1243_, 2, v_inst_1242_);
return v___x_1243_;
}
}
LEAN_EXPORT uint8_t l_Std_HashSet_diff___redArg___lam__0(lean_object* v_inst_1244_, lean_object* v_inst_1245_, lean_object* v_m_u2082_1246_, uint8_t v___x_1247_, lean_object* v_k_1248_, lean_object* v_x_1249_){
_start:
{
uint8_t v___x_1250_; 
v___x_1250_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_inst_1244_, v_inst_1245_, v_m_u2082_1246_, v_k_1248_);
if (v___x_1250_ == 0)
{
return v___x_1247_;
}
else
{
uint8_t v___x_1251_; 
v___x_1251_ = 0;
return v___x_1251_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_diff___redArg___lam__0___boxed(lean_object* v_inst_1252_, lean_object* v_inst_1253_, lean_object* v_m_u2082_1254_, lean_object* v___x_1255_, lean_object* v_k_1256_, lean_object* v_x_1257_){
_start:
{
uint8_t v___x_84__boxed_1258_; uint8_t v_res_1259_; lean_object* v_r_1260_; 
v___x_84__boxed_1258_ = lean_unbox(v___x_1255_);
v_res_1259_ = l_Std_HashSet_diff___redArg___lam__0(v_inst_1252_, v_inst_1253_, v_m_u2082_1254_, v___x_84__boxed_1258_, v_k_1256_, v_x_1257_);
lean_dec_ref(v_m_u2082_1254_);
v_r_1260_ = lean_box(v_res_1259_);
return v_r_1260_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_diff___redArg(lean_object* v_inst_1261_, lean_object* v_inst_1262_, lean_object* v_m_u2081_1263_, lean_object* v_m_u2082_1264_){
_start:
{
lean_object* v_size_1265_; lean_object* v_size_1266_; uint8_t v___x_1267_; 
v_size_1265_ = lean_ctor_get(v_m_u2081_1263_, 0);
v_size_1266_ = lean_ctor_get(v_m_u2082_1264_, 0);
v___x_1267_ = lean_nat_dec_le(v_size_1265_, v_size_1266_);
if (v___x_1267_ == 0)
{
lean_object* v___f_1268_; lean_object* v___x_1269_; 
v___f_1268_ = ((lean_object*)(l_Std_HashSet_union___redArg___closed__0));
v___x_1269_ = l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg(v___f_1268_, v_inst_1261_, v_inst_1262_, v_m_u2081_1263_, v_m_u2082_1264_);
return v___x_1269_;
}
else
{
lean_object* v___x_1270_; lean_object* v___f_1271_; lean_object* v___x_1272_; 
v___x_1270_ = lean_box(v___x_1267_);
v___f_1271_ = lean_alloc_closure((void*)(l_Std_HashSet_diff___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1271_, 0, v_inst_1261_);
lean_closure_set(v___f_1271_, 1, v_inst_1262_);
lean_closure_set(v___f_1271_, 2, v_m_u2082_1264_);
lean_closure_set(v___f_1271_, 3, v___x_1270_);
v___x_1272_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v___f_1271_, v_m_u2081_1263_);
return v___x_1272_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_diff(lean_object* v_00_u03b1_1273_, lean_object* v_inst_1274_, lean_object* v_inst_1275_, lean_object* v_m_u2081_1276_, lean_object* v_m_u2082_1277_){
_start:
{
lean_object* v_size_1278_; lean_object* v_size_1279_; uint8_t v___x_1280_; 
v_size_1278_ = lean_ctor_get(v_m_u2081_1276_, 0);
v_size_1279_ = lean_ctor_get(v_m_u2082_1277_, 0);
v___x_1280_ = lean_nat_dec_le(v_size_1278_, v_size_1279_);
if (v___x_1280_ == 0)
{
lean_object* v___f_1281_; lean_object* v___x_1282_; 
v___f_1281_ = ((lean_object*)(l_Std_HashSet_union___redArg___closed__0));
v___x_1282_ = l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg(v___f_1281_, v_inst_1274_, v_inst_1275_, v_m_u2081_1276_, v_m_u2082_1277_);
return v___x_1282_;
}
else
{
lean_object* v___x_1283_; lean_object* v___f_1284_; lean_object* v___x_1285_; 
v___x_1283_ = lean_box(v___x_1280_);
v___f_1284_ = lean_alloc_closure((void*)(l_Std_HashSet_diff___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1284_, 0, v_inst_1274_);
lean_closure_set(v___f_1284_, 1, v_inst_1275_);
lean_closure_set(v___f_1284_, 2, v_m_u2082_1277_);
lean_closure_set(v___f_1284_, 3, v___x_1283_);
v___x_1285_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v___f_1284_, v_m_u2081_1276_);
return v___x_1285_;
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instSDiff___redArg(lean_object* v_inst_1286_, lean_object* v_inst_1287_){
_start:
{
lean_object* v___x_1288_; 
v___x_1288_ = lean_alloc_closure((void*)(l_Std_HashSet_diff), 5, 3);
lean_closure_set(v___x_1288_, 0, lean_box(0));
lean_closure_set(v___x_1288_, 1, v_inst_1286_);
lean_closure_set(v___x_1288_, 2, v_inst_1287_);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instSDiff(lean_object* v_00_u03b1_1289_, lean_object* v_inst_1290_, lean_object* v_inst_1291_){
_start:
{
lean_object* v___x_1292_; 
v___x_1292_ = lean_alloc_closure((void*)(l_Std_HashSet_diff), 5, 3);
lean_closure_set(v___x_1292_, 0, lean_box(0));
lean_closure_set(v___x_1292_, 1, v_inst_1290_);
lean_closure_set(v___x_1292_, 2, v_inst_1291_);
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_partition___redArg___lam__0(lean_object* v_f_1293_, lean_object* v_x_1294_, lean_object* v_x_1295_, lean_object* v_x1_1296_, lean_object* v_x2_1297_, lean_object* v_x3_1298_){
_start:
{
lean_object* v_fst_1299_; lean_object* v_snd_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1314_; 
v_fst_1299_ = lean_ctor_get(v_x1_1296_, 0);
v_snd_1300_ = lean_ctor_get(v_x1_1296_, 1);
v_isSharedCheck_1314_ = !lean_is_exclusive(v_x1_1296_);
if (v_isSharedCheck_1314_ == 0)
{
v___x_1302_ = v_x1_1296_;
v_isShared_1303_ = v_isSharedCheck_1314_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_snd_1300_);
lean_inc(v_fst_1299_);
lean_dec(v_x1_1296_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1314_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1304_; uint8_t v___x_1305_; 
lean_inc(v_x2_1297_);
v___x_1304_ = lean_apply_1(v_f_1293_, v_x2_1297_);
v___x_1305_ = lean_unbox(v___x_1304_);
if (v___x_1305_ == 0)
{
lean_object* v___x_1306_; lean_object* v___x_1308_; 
v___x_1306_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_x_1294_, v_x_1295_, v_snd_1300_, v_x2_1297_, v_x3_1298_);
if (v_isShared_1303_ == 0)
{
lean_ctor_set(v___x_1302_, 1, v___x_1306_);
v___x_1308_ = v___x_1302_;
goto v_reusejp_1307_;
}
else
{
lean_object* v_reuseFailAlloc_1309_; 
v_reuseFailAlloc_1309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1309_, 0, v_fst_1299_);
lean_ctor_set(v_reuseFailAlloc_1309_, 1, v___x_1306_);
v___x_1308_ = v_reuseFailAlloc_1309_;
goto v_reusejp_1307_;
}
v_reusejp_1307_:
{
return v___x_1308_;
}
}
else
{
lean_object* v___x_1310_; lean_object* v___x_1312_; 
v___x_1310_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_x_1294_, v_x_1295_, v_fst_1299_, v_x2_1297_, v_x3_1298_);
if (v_isShared_1303_ == 0)
{
lean_ctor_set(v___x_1302_, 0, v___x_1310_);
v___x_1312_ = v___x_1302_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v___x_1310_);
lean_ctor_set(v_reuseFailAlloc_1313_, 1, v_snd_1300_);
v___x_1312_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
return v___x_1312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_partition___redArg___lam__1(lean_object* v___x_1315_, lean_object* v___f_1316_, lean_object* v_acc_1317_, lean_object* v_l_1318_){
_start:
{
lean_object* v___x_1319_; 
v___x_1319_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_1315_, v___f_1316_, v_acc_1317_, v_l_1318_);
return v___x_1319_;
}
}
static lean_object* _init_l_Std_HashSet_partition___redArg___closed__0(void){
_start:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1320_ = lean_obj_once(&l_Std_HashSet_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_instEmptyCollection___redArg___closed__1);
v___x_1321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
lean_ctor_set(v___x_1321_, 1, v___x_1320_);
return v___x_1321_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_partition___redArg(lean_object* v_x_1322_, lean_object* v_x_1323_, lean_object* v_f_1324_, lean_object* v_m_1325_){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v_buckets_1329_; lean_object* v___x_1330_; uint8_t v___x_1331_; 
v___x_1326_ = lean_unsigned_to_nat(0u);
v___x_1327_ = lean_obj_once(&l_Std_HashSet_partition___redArg___closed__0, &l_Std_HashSet_partition___redArg___closed__0_once, _init_l_Std_HashSet_partition___redArg___closed__0);
v___x_1328_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_buckets_1329_ = lean_ctor_get(v_m_1325_, 1);
lean_inc_ref(v_buckets_1329_);
lean_dec_ref(v_m_1325_);
v___x_1330_ = lean_array_get_size(v_buckets_1329_);
v___x_1331_ = lean_nat_dec_lt(v___x_1326_, v___x_1330_);
if (v___x_1331_ == 0)
{
lean_dec_ref(v_buckets_1329_);
lean_dec_ref(v_f_1324_);
lean_dec_ref(v_x_1323_);
lean_dec_ref(v_x_1322_);
return v___x_1327_;
}
else
{
lean_object* v___f_1332_; lean_object* v___f_1333_; size_t v___x_1334_; size_t v___x_1335_; lean_object* v___x_1336_; lean_object* v_fst_1337_; lean_object* v_snd_1338_; lean_object* v___x_1340_; uint8_t v_isShared_1341_; uint8_t v_isSharedCheck_1345_; 
v___f_1332_ = lean_alloc_closure((void*)(l_Std_HashSet_partition___redArg___lam__0), 6, 3);
lean_closure_set(v___f_1332_, 0, v_f_1324_);
lean_closure_set(v___f_1332_, 1, v_x_1322_);
lean_closure_set(v___f_1332_, 2, v_x_1323_);
v___f_1333_ = lean_alloc_closure((void*)(l_Std_HashSet_partition___redArg___lam__1), 4, 2);
lean_closure_set(v___f_1333_, 0, v___x_1328_);
lean_closure_set(v___f_1333_, 1, v___f_1332_);
v___x_1334_ = ((size_t)0ULL);
v___x_1335_ = lean_usize_of_nat(v___x_1330_);
v___x_1336_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1328_, v___f_1333_, v_buckets_1329_, v___x_1334_, v___x_1335_, v___x_1327_);
v_fst_1337_ = lean_ctor_get(v___x_1336_, 0);
v_snd_1338_ = lean_ctor_get(v___x_1336_, 1);
v_isSharedCheck_1345_ = !lean_is_exclusive(v___x_1336_);
if (v_isSharedCheck_1345_ == 0)
{
v___x_1340_ = v___x_1336_;
v_isShared_1341_ = v_isSharedCheck_1345_;
goto v_resetjp_1339_;
}
else
{
lean_inc(v_snd_1338_);
lean_inc(v_fst_1337_);
lean_dec(v___x_1336_);
v___x_1340_ = lean_box(0);
v_isShared_1341_ = v_isSharedCheck_1345_;
goto v_resetjp_1339_;
}
v_resetjp_1339_:
{
lean_object* v___x_1343_; 
if (v_isShared_1341_ == 0)
{
v___x_1343_ = v___x_1340_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v_fst_1337_);
lean_ctor_set(v_reuseFailAlloc_1344_, 1, v_snd_1338_);
v___x_1343_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
return v___x_1343_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_partition(lean_object* v_00_u03b1_1346_, lean_object* v_x_1347_, lean_object* v_x_1348_, lean_object* v_f_1349_, lean_object* v_m_1350_){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v_buckets_1354_; lean_object* v___x_1355_; uint8_t v___x_1356_; 
v___x_1351_ = lean_unsigned_to_nat(0u);
v___x_1352_ = lean_obj_once(&l_Std_HashSet_partition___redArg___closed__0, &l_Std_HashSet_partition___redArg___closed__0_once, _init_l_Std_HashSet_partition___redArg___closed__0);
v___x_1353_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_buckets_1354_ = lean_ctor_get(v_m_1350_, 1);
lean_inc_ref(v_buckets_1354_);
lean_dec_ref(v_m_1350_);
v___x_1355_ = lean_array_get_size(v_buckets_1354_);
v___x_1356_ = lean_nat_dec_lt(v___x_1351_, v___x_1355_);
if (v___x_1356_ == 0)
{
lean_dec_ref(v_buckets_1354_);
lean_dec_ref(v_f_1349_);
lean_dec_ref(v_x_1348_);
lean_dec_ref(v_x_1347_);
return v___x_1352_;
}
else
{
lean_object* v___f_1357_; lean_object* v___f_1358_; size_t v___x_1359_; size_t v___x_1360_; lean_object* v___x_1361_; lean_object* v_fst_1362_; lean_object* v_snd_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1370_; 
v___f_1357_ = lean_alloc_closure((void*)(l_Std_HashSet_partition___redArg___lam__0), 6, 3);
lean_closure_set(v___f_1357_, 0, v_f_1349_);
lean_closure_set(v___f_1357_, 1, v_x_1347_);
lean_closure_set(v___f_1357_, 2, v_x_1348_);
v___f_1358_ = lean_alloc_closure((void*)(l_Std_HashSet_partition___redArg___lam__1), 4, 2);
lean_closure_set(v___f_1358_, 0, v___x_1353_);
lean_closure_set(v___f_1358_, 1, v___f_1357_);
v___x_1359_ = ((size_t)0ULL);
v___x_1360_ = lean_usize_of_nat(v___x_1355_);
v___x_1361_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1353_, v___f_1358_, v_buckets_1354_, v___x_1359_, v___x_1360_, v___x_1352_);
v_fst_1362_ = lean_ctor_get(v___x_1361_, 0);
v_snd_1363_ = lean_ctor_get(v___x_1361_, 1);
v_isSharedCheck_1370_ = !lean_is_exclusive(v___x_1361_);
if (v_isSharedCheck_1370_ == 0)
{
v___x_1365_ = v___x_1361_;
v_isShared_1366_ = v_isSharedCheck_1370_;
goto v_resetjp_1364_;
}
else
{
lean_inc(v_snd_1363_);
lean_inc(v_fst_1362_);
lean_dec(v___x_1361_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1370_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v___x_1368_; 
if (v_isShared_1366_ == 0)
{
v___x_1368_ = v___x_1365_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v_fst_1362_);
lean_ctor_set(v_reuseFailAlloc_1369_, 1, v_snd_1363_);
v___x_1368_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
return v___x_1368_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_ofArray___redArg(lean_object* v_inst_1375_, lean_object* v_inst_1376_, lean_object* v_l_1377_){
_start:
{
lean_object* v___f_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___f_1378_ = ((lean_object*)(l_Std_HashSet_ofArray___redArg___closed__1));
v___x_1379_ = lean_obj_once(&l_Std_HashSet_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_instEmptyCollection___redArg___closed__1);
v___x_1380_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v___f_1378_, v_inst_1375_, v_inst_1376_, v___x_1379_, v_l_1377_);
return v___x_1380_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_ofArray(lean_object* v_00_u03b1_1381_, lean_object* v_inst_1382_, lean_object* v_inst_1383_, lean_object* v_l_1384_){
_start:
{
lean_object* v___f_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___f_1385_ = ((lean_object*)(l_Std_HashSet_ofArray___redArg___closed__1));
v___x_1386_ = lean_obj_once(&l_Std_HashSet_instEmptyCollection___redArg___closed__1, &l_Std_HashSet_instEmptyCollection___redArg___closed__1_once, _init_l_Std_HashSet_instEmptyCollection___redArg___closed__1);
v___x_1387_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v___f_1385_, v_inst_1382_, v_inst_1383_, v___x_1386_, v_l_1384_);
return v___x_1387_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Internal_numBuckets___redArg(lean_object* v_m_1388_){
_start:
{
lean_object* v___x_1389_; 
v___x_1389_ = l_Std_DHashMap_Raw_Internal_numBuckets___redArg(v_m_1388_);
return v___x_1389_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Internal_numBuckets___redArg___boxed(lean_object* v_m_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_Std_HashSet_Internal_numBuckets___redArg(v_m_1390_);
lean_dec_ref(v_m_1390_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Internal_numBuckets(lean_object* v_00_u03b1_1392_, lean_object* v_x_1393_, lean_object* v_x_1394_, lean_object* v_m_1395_){
_start:
{
lean_object* v___x_1396_; 
v___x_1396_ = l_Std_DHashMap_Raw_Internal_numBuckets___redArg(v_m_1395_);
return v___x_1396_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_Internal_numBuckets___boxed(lean_object* v_00_u03b1_1397_, lean_object* v_x_1398_, lean_object* v_x_1399_, lean_object* v_m_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l_Std_HashSet_Internal_numBuckets(v_00_u03b1_1397_, v_x_1398_, v_x_1399_, v_m_1400_);
lean_dec_ref(v_m_1400_);
lean_dec_ref(v_x_1399_);
lean_dec_ref(v_x_1398_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instRepr___redArg___lam__2(lean_object* v_inst_1405_, lean_object* v___f_1406_, lean_object* v_m_1407_, lean_object* v_prec_1408_){
_start:
{
lean_object* v___x_1409_; lean_object* v_buckets_1410_; lean_object* v___x_1412_; uint8_t v_isShared_1413_; uint8_t v_isSharedCheck_1430_; 
v___x_1409_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__9));
v_buckets_1410_ = lean_ctor_get(v_m_1407_, 1);
v_isSharedCheck_1430_ = !lean_is_exclusive(v_m_1407_);
if (v_isSharedCheck_1430_ == 0)
{
lean_object* v_unused_1431_; 
v_unused_1431_ = lean_ctor_get(v_m_1407_, 0);
lean_dec(v_unused_1431_);
v___x_1412_ = v_m_1407_;
v_isShared_1413_ = v_isSharedCheck_1430_;
goto v_resetjp_1411_;
}
else
{
lean_inc(v_buckets_1410_);
lean_dec(v_m_1407_);
v___x_1412_ = lean_box(0);
v_isShared_1413_ = v_isSharedCheck_1430_;
goto v_resetjp_1411_;
}
v_resetjp_1411_:
{
lean_object* v___x_1414_; lean_object* v___y_1416_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; uint8_t v___x_1425_; 
v___x_1414_ = ((lean_object*)(l_Std_HashSet_instRepr___redArg___lam__2___closed__1));
v___x_1422_ = lean_box(0);
v___x_1423_ = lean_array_get_size(v_buckets_1410_);
v___x_1424_ = lean_unsigned_to_nat(0u);
v___x_1425_ = lean_nat_dec_lt(v___x_1424_, v___x_1423_);
if (v___x_1425_ == 0)
{
lean_dec_ref(v_buckets_1410_);
lean_dec_ref(v___f_1406_);
v___y_1416_ = v___x_1422_;
goto v___jp_1415_;
}
else
{
lean_object* v___f_1426_; size_t v___x_1427_; size_t v___x_1428_; lean_object* v___x_1429_; 
v___f_1426_ = lean_alloc_closure((void*)(l_Std_HashSet_toList___redArg___lam__1), 4, 2);
lean_closure_set(v___f_1426_, 0, v___x_1409_);
lean_closure_set(v___f_1426_, 1, v___f_1406_);
v___x_1427_ = lean_usize_of_nat(v___x_1423_);
v___x_1428_ = ((size_t)0ULL);
v___x_1429_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1409_, v___f_1426_, v_buckets_1410_, v___x_1427_, v___x_1428_, v___x_1422_);
v___y_1416_ = v___x_1429_;
goto v___jp_1415_;
}
v___jp_1415_:
{
lean_object* v___x_1417_; lean_object* v___x_1419_; 
v___x_1417_ = l_List_repr___redArg(v_inst_1405_, v___y_1416_);
if (v_isShared_1413_ == 0)
{
lean_ctor_set_tag(v___x_1412_, 5);
lean_ctor_set(v___x_1412_, 1, v___x_1417_);
lean_ctor_set(v___x_1412_, 0, v___x_1414_);
v___x_1419_ = v___x_1412_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v___x_1414_);
lean_ctor_set(v_reuseFailAlloc_1421_, 1, v___x_1417_);
v___x_1419_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
lean_object* v___x_1420_; 
v___x_1420_ = l_Repr_addAppParen(v___x_1419_, v_prec_1408_);
return v___x_1420_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instRepr___redArg___lam__2___boxed(lean_object* v_inst_1432_, lean_object* v___f_1433_, lean_object* v_m_1434_, lean_object* v_prec_1435_){
_start:
{
lean_object* v_res_1436_; 
v_res_1436_ = l_Std_HashSet_instRepr___redArg___lam__2(v_inst_1432_, v___f_1433_, v_m_1434_, v_prec_1435_);
lean_dec(v_prec_1435_);
return v_res_1436_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instRepr___redArg(lean_object* v_inst_1437_){
_start:
{
lean_object* v___f_1438_; lean_object* v___f_1439_; 
v___f_1438_ = ((lean_object*)(l_Std_HashSet_toList___redArg___closed__10));
v___f_1439_ = lean_alloc_closure((void*)(l_Std_HashSet_instRepr___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_1439_, 0, v_inst_1437_);
lean_closure_set(v___f_1439_, 1, v___f_1438_);
return v___f_1439_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instRepr(lean_object* v_00_u03b1_1440_, lean_object* v_inst_1441_, lean_object* v_inst_1442_, lean_object* v_inst_1443_){
_start:
{
lean_object* v___x_1444_; 
v___x_1444_ = l_Std_HashSet_instRepr___redArg(v_inst_1443_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* l_Std_HashSet_instRepr___boxed(lean_object* v_00_u03b1_1445_, lean_object* v_inst_1446_, lean_object* v_inst_1447_, lean_object* v_inst_1448_){
_start:
{
lean_object* v_res_1449_; 
v_res_1449_ = l_Std_HashSet_instRepr(v_00_u03b1_1445_, v_inst_1446_, v_inst_1447_, v_inst_1448_);
lean_dec_ref(v_inst_1447_);
lean_dec_ref(v_inst_1446_);
return v_res_1449_;
}
}
lean_object* runtime_initialize_Std_Data_HashMap_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_HashSet_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_HashSet_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_HashMap_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_HashSet_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_HashSet_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
